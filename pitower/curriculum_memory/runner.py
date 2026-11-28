"""8-Rung Curriculum Runner gating progression across Rungs 1-8 (Round 1 + Round 2).

Usage:
    python -m curriculum_memory.runner --rung 1
    python -m curriculum_memory.runner --rung 2 --rung 3
    python -m curriculum_memory.runner --rung 4 --generations 25
    python -m curriculum_memory.runner --rung 5 --rung 6 --rung 7 --rung 8
    python -m curriculum_memory.runner --all --generate-report
    python -m curriculum_memory.runner --round2 --generate-round2-report
"""

from __future__ import annotations

import argparse
import importlib
import inspect
import json
import subprocess
import sys
import uuid
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Callable

from contracts.schemas import (
    CANDIDATES_DIR,
    DIOPHANTINE_DIR,
    LEAN_RESULTS_DIR,
    REPO_ROOT,
    VERDICTS_DIR,
    CandidateRecord,
    DiophantineReport,
    RedteamVerdict,
    load_candidate,
    utc_now_iso,
)
from curriculum_memory.memory import (
    DEFAULT_EVOLUTION_HISTORY,
    DEFAULT_OBSTRUCTION_LOG,
    DEFAULT_REPORT_PATH,
    DEFAULT_ROUND2_REPORT_PATH,
    DEFAULT_VERIFIED_LEAN_DIR,
    DEFAULT_VERIFIED_LEMMAS,
    audit_verified_lean_dir,
    index_verified_lemmas,
    ingest_verdict,
    load_diophantine_reports,
    record_asymptotic_obstruction,
    synthesize_negative_constraints,
)

MAX_RUNG4_GENERATIONS = 25
MAX_BATCH_GENERATIONS = 25


@dataclass
class RungResult:
    """Structured outcome of executing a single curriculum rung."""

    rung: int
    name: str
    passed: bool
    summary: str
    details: dict[str, Any] = field(default_factory=dict)
    executed_at: str = field(default_factory=utc_now_iso)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _call_with_supported_kwargs(fn: Callable[..., Any], **kwargs: Any) -> Any:
    """Invoke `fn` passing only keyword arguments accepted by its signature."""
    sig = inspect.signature(fn)
    accepts_var_kw = any(
        p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.parameters.values()
    )
    if accepts_var_kw:
        return fn(**kwargs)
    filtered = {k: v for k, v in kwargs.items() if k in sig.parameters}
    return fn(**filtered)


def _extract_candidates_and_curve(
    result: Any,
    candidates_dir: Path,
    target_rung: int,
) -> tuple[list[CandidateRecord], list[dict[str, Any]]]:
    """Normalize diverse return payloads from witness_search entrypoints into (candidates, curve)."""
    candidates: list[CandidateRecord] = []
    curve: list[dict[str, Any]] = []

    def _add_candidate(item: Any) -> None:
        if isinstance(item, CandidateRecord):
            candidates.append(item)
        elif isinstance(item, (str, Path)):
            p = Path(item)
            if p.exists() and p.is_file():
                candidates.append(load_candidate(p))
        elif isinstance(item, dict) and "candidate_id" in item:
            candidates.append(CandidateRecord.model_validate(item))

    if isinstance(result, CandidateRecord):
        candidates.append(result)
    elif isinstance(result, list):
        for item in result:
            _add_candidate(item)
    elif isinstance(result, tuple):
        for part in result:
            if isinstance(part, list):
                if part and isinstance(part[0], dict) and "generation" in part[0]:
                    curve = part
                else:
                    for item in part:
                        _add_candidate(item)
            elif isinstance(part, dict):
                if "candidates" in part:
                    for item in part["candidates"]:
                        _add_candidate(item)
                if "curve" in part or "history" in part:
                    curve = part.get("curve") or part.get("history") or curve
    elif isinstance(result, dict):
        for key in ("candidates", "emitted_candidates", "emitted", "records"):
            if key in result and isinstance(result[key], list):
                for item in result[key]:
                    _add_candidate(item)
        for key in ("curve", "history", "generation_history", "fitness_curve", "generations"):
            if key in result and isinstance(result[key], list):
                curve = result[key]
                break
    elif hasattr(result, "candidates") or hasattr(result, "history") or hasattr(result, "curve"):
        for attr in ("emitted_candidates", "candidates", "records"):
            val = getattr(result, attr, None)
            if isinstance(val, list) and val:
                for item in val:
                    _add_candidate(item)
                break
        for attr in ("curve", "history", "generation_history", "fitness_curve"):
            val = getattr(result, attr, None)
            if isinstance(val, list) and val:
                curve = [
                    x.model_dump()
                    if hasattr(x, "model_dump")
                    else (asdict(x) if hasattr(x, "__dataclass_fields__") else x)
                    for x in val
                ]
                break

    # Deduplicate candidates while preserving order, plus include any on-disk candidates for this rung
    deduped: list[CandidateRecord] = []
    seen_ids: set[str] = set()
    for c in candidates:
        if c.candidate_id not in seen_ids:
            deduped.append(c)
            seen_ids.add(c.candidate_id)
    candidates = deduped
    if candidates_dir.exists():
        for cp in sorted(candidates_dir.glob("*.json")):
            try:
                cand = load_candidate(cp)
            except Exception:
                continue
            if cand.rung == target_rung and cand.candidate_id not in seen_ids:
                candidates.append(cand)
                seen_ids.add(cand.candidate_id)

    # Normalize curve entries to plain JSON-serializable dicts
    normalized_curve: list[dict[str, Any]] = []
    for idx, entry in enumerate(curve):
        if hasattr(entry, "model_dump"):
            d = entry.model_dump()
        elif hasattr(entry, "__dataclass_fields__"):
            d = asdict(entry)
        elif isinstance(entry, dict):
            d = dict(entry)
        else:
            continue
        d.setdefault("generation", idx)
        # Sanitize inf/nan floats for strict JSON
        for k, v in list(d.items()):
            if isinstance(v, float) and (v != v or v == float("inf") or v == float("-inf")):
                d[k] = None
        normalized_curve.append(d)

    return candidates, normalized_curve


def _load_evolution_history(history_path: Path) -> dict[str, Any]:
    if not history_path.exists():
        return {
            "schema_version": "1.0",
            "updated_at": utc_now_iso(),
            "rung1": None,
            "rung4_batches": [],
        }
    try:
        data = json.loads(history_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            data.setdefault("rung4_batches", [])
            return data
    except Exception:
        pass
    return {
        "schema_version": "1.0",
        "updated_at": utc_now_iso(),
        "rung1": None,
        "rung4_batches": [],
    }


def _save_evolution_history(history_path: Path, data: dict[str, Any]) -> Path:
    history_path.parent.mkdir(parents=True, exist_ok=True)
    data["updated_at"] = utc_now_iso()
    history_path.write_text(
        json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    return history_path


def _default_run_prove_tet3() -> dict[str, Any]:
    """Execute redteam_filter.prove_tet3_nonint and return structured certificate."""
    try:
        mod = importlib.import_module("redteam_filter.prove_tet3_nonint")
        for fn_name in (
            "prove_tet2_and_tet3_nonint",
            "prove_tet3_nonint",
            "prove_all",
            "run_proof",
            "generate_certificate",
        ):
            fn = getattr(mod, fn_name, None)
            if callable(fn):
                res = fn()
                if isinstance(res, dict):
                    ok = bool(res.get("all_proved", res.get("ok", True)))
                    return {"ok": ok, "certificate": res}
                return {"ok": bool(res), "certificate": res}
    except ImportError as exc:
        return {"ok": False, "error": f"redteam_filter.prove_tet3_nonint not available: {exc}"}

    proc = subprocess.run(
        [sys.executable, "-m", "redteam_filter.prove_tet3_nonint"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )
    return {
        "ok": proc.returncode == 0,
        "returncode": proc.returncode,
        "stdout": proc.stdout[-2000:],
        "stderr": proc.stderr[-2000:],
    }


def _default_evaluate_candidate(
    candidate: CandidateRecord,
    verdicts_dir: Path | None = None,
) -> RedteamVerdict:
    mod = importlib.import_module("redteam_filter.gatekeeper")
    fn = getattr(mod, "evaluate_candidate")
    return _call_with_supported_kwargs(
        fn,
        candidate=candidate,
        verdicts_dir=verdicts_dir,
        save=True,
    )


def _default_run_rung1_calibration(candidates_dir: Path | None = None) -> Any:
    mod = importlib.import_module("witness_search.evolver")
    fn = getattr(mod, "run_rung1_calibration")
    return _call_with_supported_kwargs(fn, candidates_dir=candidates_dir, output_dir=candidates_dir)


def _default_run_rung4_batch(
    generations: int,
    obstruction_log_path: Path,
    negative_constraints: list[str],
    candidates_dir: Path | None = None,
) -> Any:
    mod = importlib.import_module("witness_search.evolver")
    fn = getattr(mod, "run_rung4_batch")
    return _call_with_supported_kwargs(
        fn,
        generations=generations,
        obstruction_log_path=obstruction_log_path,
        negative_constraints=negative_constraints,
        candidates_dir=candidates_dir,
        output_dir=candidates_dir,
    )


def _default_run_rung7_batch(
    generations: int,
    obstruction_log_path: Path,
    negative_constraints: list[str],
    candidates_dir: Path | None = None,
    diophantine_dir: Path | None = None,
    batch_mode: str = "constrained",
) -> Any:
    mod = importlib.import_module("witness_search.ast_synthesizer")
    if batch_mode == "exploratory" and hasattr(mod, "run_rung7_batch1_exploratory"):
        fn = getattr(mod, "run_rung7_batch1_exploratory")
    elif hasattr(mod, "run_rung7_batch2_constrained"):
        fn = getattr(mod, "run_rung7_batch2_constrained")
    elif hasattr(mod, "run_rung7_batch1_exploratory"):
        fn = getattr(mod, "run_rung7_batch1_exploratory")
    else:
        fn = getattr(mod, "run_rung7_batch")
    return _call_with_supported_kwargs(
        fn,
        generations=generations,
        obstruction_log_path=obstruction_log_path,
        negative_constraints=negative_constraints,
        candidates_dir=candidates_dir,
        output_dir=candidates_dir,
        diophantine_dir=diophantine_dir,
    )


def _default_run_rung8_batch(
    generations: int,
    obstruction_log_path: Path,
    negative_constraints: list[str],
    candidates_dir: Path | None = None,
    diophantine_dir: Path | None = None,
) -> Any:
    mod = importlib.import_module("witness_search.ast_synthesizer")
    for fn_name in ("run_rung8_track_v_moonshot", "run_rung8_batch"):
        fn = getattr(mod, fn_name, None)
        if callable(fn):
            return _call_with_supported_kwargs(
                fn,
                generations=generations,
                obstruction_log_path=obstruction_log_path,
                negative_constraints=negative_constraints,
                candidates_dir=candidates_dir,
                output_dir=candidates_dir,
                diophantine_dir=diophantine_dir,
            )
    raise AttributeError("witness_search.ast_synthesizer has no Rung 8 entrypoint")


def _default_lake_build(
    formal_lean_dir: Path,
    targets: list[str] | None = None,
) -> tuple[bool, str]:
    if not formal_lean_dir.exists():
        return False, f"formal_lean directory missing: {formal_lean_dir}"
    cmd = ["lake", "build"] + (targets or [])
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(formal_lean_dir),
            capture_output=True,
            text=True,
            timeout=600,
        )
    except FileNotFoundError:
        return False, "lake executable not found on PATH"
    except subprocess.TimeoutExpired:
        return False, "lake build timed out after 600s"
    output = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode == 0, output[-4000:]


def run_rung1(
    *,
    candidates_dir: Path | None = None,
    verdicts_dir: Path | None = None,
    obstruction_log_path: Path | None = None,
    evolution_history_path: Path | None = None,
    prove_tet3_fn: Callable[[], dict[str, Any]] | None = None,
    calibration_fn: Callable[..., Any] | None = None,
    gatekeeper_fn: Callable[..., RedteamVerdict] | None = None,
) -> RungResult:
    """Execute Rung 1: tet2/tet3 baseline proof + witness_search calibration + gatekeeper audit."""
    c_dir = candidates_dir or CANDIDATES_DIR
    v_dir = verdicts_dir or VERDICTS_DIR
    obs_log = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    hist_path = evolution_history_path or DEFAULT_EVOLUTION_HISTORY

    # Step 1: Rigorous 500-dps baseline proof for tet2_pi and tet3_pi
    tet3_outcome = (prove_tet3_fn or _default_run_prove_tet3)()
    tet3_ok = bool(tet3_outcome.get("ok", False))

    # Step 2: Run witness_search Rung 1 calibration
    cal_error: str | None = None
    candidates: list[CandidateRecord] = []
    curve: list[dict[str, Any]] = []
    try:
        cal_runner = calibration_fn or (lambda: _default_run_rung1_calibration(c_dir))
        raw_cal = _call_with_supported_kwargs(cal_runner, candidates_dir=c_dir)
        candidates, curve = _extract_candidates_and_curve(raw_cal, c_dir, target_rung=1)
    except Exception as exc:
        cal_error = str(exc)

    # Step 3: Evaluate emitted Rung 1 candidates through redteam_filter.gatekeeper
    gk = gatekeeper_fn or (lambda cand: _default_evaluate_candidate(cand, v_dir))
    passed_ids: list[str] = []
    rejected_ids: list[str] = []
    obstructions_logged: list[str] = []
    gatekeeper_errors: list[str] = []

    for cand in candidates:
        try:
            verdict = _call_with_supported_kwargs(gk, candidate=cand)
        except TypeError:
            verdict = gk(cand)
        except Exception as exc:
            gatekeeper_errors.append(f"{cand.candidate_id}: {exc}")
            continue

        if verdict.status == "REDTEAM_PASSED":
            passed_ids.append(cand.candidate_id)
        else:
            rejected_ids.append(cand.candidate_id)
            obs = ingest_verdict(verdict, cand, log_path=obs_log)
            if obs is not None:
                obstructions_logged.append(obs.entry_id)

    # Record Rung 1 evolutionary curve
    history = _load_evolution_history(hist_path)
    history["rung1"] = {
        "recorded_at": utc_now_iso(),
        "tet3_baseline_ok": tet3_ok,
        "curve": curve,
        "candidates_evaluated": len(candidates),
        "candidates_passed": len(passed_ids),
        "candidates_rejected": len(rejected_ids),
        "passed_candidate_ids": passed_ids,
        "rejected_candidate_ids": rejected_ids,
    }
    _save_evolution_history(hist_path, history)

    passed = tet3_ok and cal_error is None and len(passed_ids) > 0 and not gatekeeper_errors
    summary = (
        f"Rung 1 {'PASSED' if passed else 'FAILED'}: "
        f"tet2/tet3 baseline={'OK' if tet3_ok else 'FAIL'}, "
        f"candidates={len(candidates)}, passed={len(passed_ids)}, "
        f"rejected={len(rejected_ids)}, obstructions_logged={len(obstructions_logged)}"
    )
    if cal_error:
        summary += f" | calibration_error={cal_error}"

    return RungResult(
        rung=1,
        name="Calibration (tet2_pi & tet3_pi)",
        passed=passed,
        summary=summary,
        details={
            "tet3_baseline": tet3_outcome,
            "calibration_error": cal_error,
            "gatekeeper_errors": gatekeeper_errors,
            "candidates_evaluated": len(candidates),
            "passed_candidate_ids": passed_ids,
            "rejected_candidate_ids": rejected_ids,
            "obstructions_logged": obstructions_logged,
            "curve_points": len(curve),
        },
    )


def _run_lean_rung(
    *,
    rung: int,
    name: str,
    target_filename: str,
    required_theorems: list[str],
    require_unconditional: bool,
    formal_lean_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    lemmas_path: Path | None = None,
    lake_build_fn: Callable[[Path], tuple[bool, str]] | None = None,
) -> RungResult:
    fl_dir = formal_lean_dir or (REPO_ROOT / "formal_lean")
    verified_dir = fl_dir / "PiTower" / "Verified"
    target_file = verified_dir / target_filename
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    lem_path = lemmas_path or DEFAULT_VERIFIED_LEMMAS

    if not target_file.exists():
        return RungResult(
            rung=rung,
            name=name,
            passed=False,
            summary=f"Rung {rung} FAILED: missing {target_file}",
            details={"target_file": str(target_file), "exists": False},
        )

    audit = audit_verified_lean_dir(verified_dir)
    if not audit["clean"]:
        return RungResult(
            rung=rung,
            name=name,
            passed=False,
            summary=f"Rung {rung} FAILED: banned token(s) found in PiTower/Verified/",
            details={"audit": audit},
        )

    build_ok, build_output = (lake_build_fn or _default_lake_build)(fl_dir)
    lemmas = index_verified_lemmas(
        lean_results_dir=lr_dir,
        verified_lean_dir=verified_dir,
        output_path=lem_path,
    )

    found_by_name = {
        lem.theorem_name: lem
        for lem in lemmas
        if target_filename in lem.module_path
    }
    missing_theorems = [t for t in required_theorems if t not in found_by_name]

    hypothesis_issues: list[str] = []
    if require_unconditional:
        for t in required_theorems:
            lem = found_by_name.get(t)
            if lem is not None and not lem.unconditional:
                hypothesis_issues.append(f"{t} has unexpected hypotheses: {lem.hypotheses}")
    else:
        for t in required_theorems:
            lem = found_by_name.get(t)
            if lem is not None and "SchanuelConjecture" not in " ".join(lem.hypotheses):
                hypothesis_issues.append(
                    f"{t} missing explicit SchanuelConjecture hypothesis (got {lem.hypotheses})"
                )

    passed = build_ok and audit["clean"] and not missing_theorems and not hypothesis_issues
    summary = (
        f"Rung {rung} {'PASSED' if passed else 'FAILED'}: "
        f"lake_build={'OK' if build_ok else 'FAIL'}, "
        f"zero_sorry={'OK' if audit['clean'] else 'FAIL'}, "
        f"indexed_theorems={len(found_by_name)}, missing={missing_theorems}"
    )
    return RungResult(
        rung=rung,
        name=name,
        passed=passed,
        summary=summary,
        details={
            "target_file": str(target_file),
            "lake_build_ok": build_ok,
            "lake_build_output": build_output,
            "zero_sorry_audit": audit,
            "indexed_theorems": sorted(found_by_name.keys()),
            "missing_theorems": missing_theorems,
            "hypothesis_issues": hypothesis_issues,
        },
    )


def run_rung2(
    *,
    formal_lean_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    lemmas_path: Path | None = None,
    lake_build_fn: Callable[[Path], tuple[bool, str]] | None = None,
) -> RungResult:
    """Execute Rung 2: verify ConsecutiveExclusion.lean builds cleanly with zero sorry/axiom."""
    return _run_lean_rung(
        rung=2,
        name="Unconditional Consecutive Exclusion",
        target_filename="ConsecutiveExclusion.lean",
        required_theorems=[
            "consecutive_tetration_pi_not_both_int",
            "tet3_and_tet4_pi_not_both_int",
        ],
        require_unconditional=True,
        formal_lean_dir=formal_lean_dir,
        lean_results_dir=lean_results_dir,
        lemmas_path=lemmas_path,
        lake_build_fn=lake_build_fn,
    )


def run_rung3(
    *,
    formal_lean_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    lemmas_path: Path | None = None,
    lake_build_fn: Callable[[Path], tuple[bool, str]] | None = None,
) -> RungResult:
    """Execute Rung 3: verify SchanuelImpliesTet4.lean builds cleanly with explicit Prop hypothesis."""
    return _run_lean_rung(
        rung=3,
        name="Conditional Schanuel -> tet4(pi) not in Z",
        target_filename="SchanuelImpliesTet4.lean",
        required_theorems=[
            "schanuel_implies_transcendental_tet4",
            "schanuel_implies_not_int_tet4",
        ],
        require_unconditional=False,
        formal_lean_dir=formal_lean_dir,
        lean_results_dir=lean_results_dir,
        lemmas_path=lemmas_path,
        lake_build_fn=lake_build_fn,
    )


def run_rung4(
    *,
    generations: int = MAX_RUNG4_GENERATIONS,
    candidates_dir: Path | None = None,
    verdicts_dir: Path | None = None,
    obstruction_log_path: Path | None = None,
    evolution_history_path: Path | None = None,
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    lemmas_path: Path | None = None,
    batch_fn: Callable[..., Any] | None = None,
    gatekeeper_fn: Callable[..., RedteamVerdict] | None = None,
) -> RungResult:
    """Execute bounded Rung 4 open discovery batch (capped at 25 generations per batch).

    Feeds active negative constraints from `obstruction_log.jsonl` into `witness_search`,
    audits all emitted candidates via `redteam_filter.gatekeeper`, logs every rejection to
    `obstruction_log.jsonl`, and appends evolutionary curves to `evolution_history.json`.
    """
    c_dir = candidates_dir or CANDIDATES_DIR
    v_dir = verdicts_dir or VERDICTS_DIR
    obs_log = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    hist_path = evolution_history_path or DEFAULT_EVOLUTION_HISTORY

    bounded_generations = max(1, min(int(generations), MAX_RUNG4_GENERATIONS))
    active_constraints = synthesize_negative_constraints(log_path=obs_log)

    batch_error: str | None = None
    candidates: list[CandidateRecord] = []
    curve: list[dict[str, Any]] = []
    try:
        runner = batch_fn or _default_run_rung4_batch
        raw_batch = _call_with_supported_kwargs(
            runner,
            generations=bounded_generations,
            obstruction_log_path=obs_log,
            negative_constraints=active_constraints,
            candidates_dir=c_dir,
        )
        candidates, curve = _extract_candidates_and_curve(raw_batch, c_dir, target_rung=4)
    except Exception as exc:
        batch_error = str(exc)

    gk = gatekeeper_fn or (lambda cand: _default_evaluate_candidate(cand, v_dir))
    passed_ids: list[str] = []
    rejected_ids: list[str] = []
    obstructions_logged: list[str] = []
    gatekeeper_errors: list[str] = []

    for cand in candidates:
        try:
            verdict = _call_with_supported_kwargs(gk, candidate=cand)
        except TypeError:
            verdict = gk(cand)
        except Exception as exc:
            gatekeeper_errors.append(f"{cand.candidate_id}: {exc}")
            continue

        if verdict.status == "REDTEAM_PASSED":
            passed_ids.append(cand.candidate_id)
            if (
                cand.fitness.is_infinite_penalty
                or (cand.fitness.margin is not None and cand.fitness.margin >= 0.0)
            ):
                obs = record_asymptotic_obstruction(cand, log_path=obs_log)
                obstructions_logged.append(obs.entry_id)
        else:
            rejected_ids.append(cand.candidate_id)
            obs = ingest_verdict(verdict, cand, log_path=obs_log)
            if obs is not None:
                obstructions_logged.append(obs.entry_id)

    batch_record = {
        "batch_id": f"rung4_{uuid.uuid4().hex[:8]}",
        "recorded_at": utc_now_iso(),
        "generations_requested": int(generations),
        "generations_executed": bounded_generations,
        "negative_constraints_count": len(active_constraints),
        "negative_constraints": active_constraints,
        "curve": curve,
        "candidates_evaluated": len(candidates),
        "candidates_passed": len(passed_ids),
        "candidates_rejected": len(rejected_ids),
        "passed_candidate_ids": passed_ids,
        "rejected_candidate_ids": rejected_ids,
        "obstructions_logged": len(obstructions_logged),
    }

    history = _load_evolution_history(hist_path)
    history.setdefault("rung4_batches", []).append(batch_record)
    _save_evolution_history(hist_path, history)

    # Refresh verified lemma index in case Rung 4 conditional reductions exist
    index_verified_lemmas(
        lean_results_dir=lean_results_dir or LEAN_RESULTS_DIR,
        verified_lean_dir=verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR,
        output_path=lemmas_path or DEFAULT_VERIFIED_LEMMAS,
    )

    passed = batch_error is None and not gatekeeper_errors and (
        len(candidates) > 0 or len(curve) > 0
    )
    summary = (
        f"Rung 4 {'COMPLETED' if passed else 'FAILED'} "
        f"(gens={bounded_generations}/{MAX_RUNG4_GENERATIONS} max): "
        f"candidates={len(candidates)}, passed={len(passed_ids)}, "
        f"rejected={len(rejected_ids)}, obstructions_logged={len(obstructions_logged)}"
    )
    if batch_error:
        summary += f" | batch_error={batch_error}"

    return RungResult(
        rung=4,
        name="Bounded Open Discovery (tet4_pi)",
        passed=passed,
        summary=summary,
        details={
            "batch_id": batch_record["batch_id"],
            "generations_executed": bounded_generations,
            "negative_constraints_fed": len(active_constraints),
            "batch_error": batch_error,
            "gatekeeper_errors": gatekeeper_errors,
            "passed_candidate_ids": passed_ids,
            "rejected_candidate_ids": rejected_ids,
            "obstructions_logged": obstructions_logged,
            "curve_points": len(curve),
        },
    )


def run_rung5(
    *,
    formal_lean_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    lemmas_path: Path | None = None,
    lake_build_fn: Callable[[Path], tuple[bool, str]] | None = None,
) -> RungResult:
    """Execute Rung 5 (Track I): Unconditional Lean 4 Interval Closure & Hermite-Lindemann."""
    fl_dir = formal_lean_dir or (REPO_ROOT / "formal_lean")
    verified_dir = fl_dir / "PiTower" / "Verified"
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    lem_path = lemmas_path or DEFAULT_VERIFIED_LEMMAS

    audit = audit_verified_lean_dir(verified_dir)
    if not audit["clean"]:
        return RungResult(
            rung=5,
            name="Unconditional Lean 4 Interval & Transcendence Closure",
            passed=False,
            summary="Rung 5 FAILED: banned token(s) or missing Verified/ directory",
            details={"audit": audit},
        )

    r5_files = [
        "IntervalBounds.lean",
        "Tet2Tet3NonInt.lean",
        "HermiteLindemann.lean",
        "GelfondSchneider.lean",
    ]
    present_files = [f for f in r5_files if (verified_dir / f).exists()]
    if not present_files:
        return RungResult(
            rung=5,
            name="Unconditional Lean 4 Interval & Transcendence Closure",
            passed=False,
            summary="Rung 5 FAILED: no Rung 5 Lean modules present in PiTower/Verified/",
            details={"present_files": present_files},
        )

    if lake_build_fn is not None:
        build_ok, build_output = lake_build_fn(fl_dir)
    else:
        targets = [f"PiTower.Verified.{Path(f).stem}" for f in present_files]
        build_ok, build_output = _default_lake_build(fl_dir, targets=targets)

    lemmas = index_verified_lemmas(
        lean_results_dir=lr_dir,
        verified_lean_dir=verified_dir,
        output_path=lem_path,
    )
    r5_lemmas = {
        lem.theorem_name: lem
        for lem in lemmas
        if lem.rung == 5 or any(f in lem.module_path for f in r5_files)
    }

    mandatory = ["tet2_pi_bounds", "tet2_pi_not_int"]
    missing_mandatory = [t for t in mandatory if t not in r5_lemmas]
    stretch_found = [
        t
        for t in (
            "tet3_pi_bounds",
            "tet3_pi_not_int",
            "tet4_pi_exact_digit_bounds",
            "transcendental_exp_of_isAlgebraic_ne_zero",
            "exists_transcendental_tet2_eq_two",
        )
        if t in r5_lemmas
    ]

    passed = build_ok and audit["clean"] and len(missing_mandatory) == 0
    summary = (
        f"Rung 5 {'PASSED' if passed else 'FAILED'}: "
        f"lake_build={'OK' if build_ok else 'FAIL'}, "
        f"zero_sorry={'OK' if audit['clean'] else 'FAIL'}, "
        f"r5_theorems={len(r5_lemmas)}, missing_mandatory={missing_mandatory}, "
        f"stretch={stretch_found}"
    )
    return RungResult(
        rung=5,
        name="Unconditional Lean 4 Interval & Transcendence Closure",
        passed=passed,
        summary=summary,
        details={
            "present_files": present_files,
            "lake_build_ok": build_ok,
            "lake_build_output": build_output,
            "zero_sorry_audit": audit,
            "indexed_r5_theorems": sorted(r5_lemmas.keys()),
            "missing_mandatory": missing_mandatory,
            "stretch_theorems_found": stretch_found,
        },
    )


def run_rung6(
    *,
    formal_lean_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    lemmas_path: Path | None = None,
    lake_build_fn: Callable[[Path], tuple[bool, str]] | None = None,
) -> RungResult:
    """Execute Rung 6 (Track II): Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems."""
    fl_dir = formal_lean_dir or (REPO_ROOT / "formal_lean")
    verified_dir = fl_dir / "PiTower" / "Verified"
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    lem_path = lemmas_path or DEFAULT_VERIFIED_LEMMAS

    audit = audit_verified_lean_dir(verified_dir)
    if not audit["clean"]:
        return RungResult(
            rung=6,
            name="Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems",
            passed=False,
            summary="Rung 6 FAILED: banned token(s) or missing Verified/ directory",
            details={"audit": audit},
        )

    r6_files = ["MinimalHypotheses.lean", "ObstructionTheory.lean"]
    present_files = [f for f in r6_files if (verified_dir / f).exists()]
    missing_files = [f for f in r6_files if f not in present_files]
    if missing_files:
        return RungResult(
            rung=6,
            name="Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems",
            passed=False,
            summary=f"Rung 6 FAILED: missing {missing_files}",
            details={"present_files": present_files, "missing_files": missing_files},
        )

    if lake_build_fn is not None:
        build_ok, build_output = lake_build_fn(fl_dir)
    else:
        targets = [f"PiTower.Verified.{Path(f).stem}" for f in present_files]
        build_ok, build_output = _default_lake_build(fl_dir, targets=targets)

    lemmas = index_verified_lemmas(
        lean_results_dir=lr_dir,
        verified_lean_dir=verified_dir,
        output_path=lem_path,
    )
    r6_lemmas = {
        lem.theorem_name: lem
        for lem in lemmas
        if lem.rung == 6 or any(f in lem.module_path for f in r6_files)
    }

    passed = build_ok and audit["clean"] and len(r6_lemmas) > 0
    summary = (
        f"Rung 6 {'PASSED' if passed else 'FAILED'}: "
        f"lake_build={'OK' if build_ok else 'FAIL'}, "
        f"zero_sorry={'OK' if audit['clean'] else 'FAIL'}, "
        f"r6_theorems={len(r6_lemmas)}"
    )
    return RungResult(
        rung=6,
        name="Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems",
        passed=passed,
        summary=summary,
        details={
            "present_files": present_files,
            "lake_build_ok": build_ok,
            "lake_build_output": build_output,
            "zero_sorry_audit": audit,
            "indexed_r6_theorems": sorted(r6_lemmas.keys()),
        },
    )


def _summarize_diophantine_reports(reports: list[DiophantineReport]) -> list[dict[str, Any]]:
    summaries: list[dict[str, Any]] = []
    for rep in reports:
        summaries.append(
            {
                "report_id": rep.report_id,
                "rung": rep.rung,
                "experiment_type": rep.experiment_type,
                "precision_dps": rep.precision_dps,
                "target_quantity": rep.target_quantity,
                "certified_norm_lower_bound": rep.certified_norm_lower_bound,
                "top_convergents_count": len(rep.top_convergents),
                "summary": rep.summary,
                "created_at": rep.created_at,
            }
        )
    return summaries


def run_rung7(
    *,
    generations: int = MAX_BATCH_GENERATIONS,
    batch_mode: str = "constrained",
    candidates_dir: Path | None = None,
    verdicts_dir: Path | None = None,
    diophantine_dir: Path | None = None,
    obstruction_log_path: Path | None = None,
    evolution_history_path: Path | None = None,
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    lemmas_path: Path | None = None,
    batch_fn: Callable[..., Any] | None = None,
    gatekeeper_fn: Callable[..., RedteamVerdict] | None = None,
) -> RungResult:
    """Execute Rung 7 (Tracks III & IV): Open-Ended AST Synthesis + Deep Diophantine/PSLQ Lab."""
    c_dir = candidates_dir or CANDIDATES_DIR
    v_dir = verdicts_dir or VERDICTS_DIR
    d_dir = diophantine_dir or DIOPHANTINE_DIR
    obs_log = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    hist_path = evolution_history_path or DEFAULT_EVOLUTION_HISTORY

    bounded_generations = max(1, min(int(generations), MAX_BATCH_GENERATIONS))
    active_constraints = synthesize_negative_constraints(log_path=obs_log)
    diophantine_reports = load_diophantine_reports(d_dir)

    batch_error: str | None = None
    candidates: list[CandidateRecord] = []
    curve: list[dict[str, Any]] = []
    try:
        runner = batch_fn or _default_run_rung7_batch
        raw_batch = _call_with_supported_kwargs(
            runner,
            generations=bounded_generations,
            obstruction_log_path=obs_log,
            negative_constraints=active_constraints,
            candidates_dir=c_dir,
            diophantine_dir=d_dir,
            batch_mode=batch_mode,
        )
        candidates, curve = _extract_candidates_and_curve(raw_batch, c_dir, target_rung=7)
    except Exception as exc:
        batch_error = str(exc)
        # Fallback: still pick up any existing on-disk Rung 7 candidates
        candidates, _ = _extract_candidates_and_curve([], c_dir, target_rung=7)

    gk = gatekeeper_fn or (lambda cand: _default_evaluate_candidate(cand, v_dir))
    passed_ids: list[str] = []
    rejected_ids: list[str] = []
    obstructions_logged: list[str] = []
    gatekeeper_errors: list[str] = []

    for cand in candidates:
        try:
            verdict = _call_with_supported_kwargs(gk, candidate=cand)
        except TypeError:
            verdict = gk(cand)
        except Exception as exc:
            gatekeeper_errors.append(f"{cand.candidate_id}: {exc}")
            continue

        if verdict.status == "REDTEAM_PASSED":
            passed_ids.append(cand.candidate_id)
            if (
                cand.fitness.is_infinite_penalty
                or (cand.fitness.margin is not None and cand.fitness.margin >= 0.0)
            ):
                obs = record_asymptotic_obstruction(cand, log_path=obs_log)
                obstructions_logged.append(obs.entry_id)
        else:
            rejected_ids.append(cand.candidate_id)
            obs = ingest_verdict(verdict, cand, log_path=obs_log)
            if obs is not None:
                obstructions_logged.append(obs.entry_id)

    batch_record = {
        "batch_id": f"rung7_{batch_mode}_{uuid.uuid4().hex[:8]}",
        "batch_mode": batch_mode,
        "recorded_at": utc_now_iso(),
        "generations_requested": int(generations),
        "generations_executed": bounded_generations,
        "negative_constraints_count": len(active_constraints),
        "negative_constraints": active_constraints,
        "diophantine_reports_indexed": len(diophantine_reports),
        "curve": curve,
        "candidates_evaluated": len(candidates),
        "candidates_passed": len(passed_ids),
        "candidates_rejected": len(rejected_ids),
        "passed_candidate_ids": passed_ids,
        "rejected_candidate_ids": rejected_ids,
        "obstructions_logged": len(obstructions_logged),
    }

    history = _load_evolution_history(hist_path)
    history.setdefault("rung7_batches", []).append(batch_record)
    history["diophantine_reports"] = _summarize_diophantine_reports(diophantine_reports)
    _save_evolution_history(hist_path, history)

    index_verified_lemmas(
        lean_results_dir=lean_results_dir or LEAN_RESULTS_DIR,
        verified_lean_dir=verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR,
        output_path=lemmas_path or DEFAULT_VERIFIED_LEMMAS,
    )

    passed = (
        not gatekeeper_errors
        and (len(candidates) > 0 or len(curve) > 0 or len(diophantine_reports) > 0)
        and (batch_error is None or len(candidates) > 0 or len(diophantine_reports) > 0)
    )
    summary = (
        f"Rung 7 {'COMPLETED' if passed else 'FAILED'} "
        f"(gens={bounded_generations}/{MAX_BATCH_GENERATIONS} max): "
        f"candidates={len(candidates)}, passed={len(passed_ids)}, "
        f"rejected={len(rejected_ids)}, obstructions_logged={len(obstructions_logged)}, "
        f"diophantine_reports={len(diophantine_reports)}"
    )
    if batch_error and not candidates:
        summary += f" | batch_error={batch_error}"

    return RungResult(
        rung=7,
        name="Open-Ended AST Witness Synthesis & Deep Diophantine Lab",
        passed=passed,
        summary=summary,
        details={
            "batch_id": batch_record["batch_id"],
            "generations_executed": bounded_generations,
            "negative_constraints_fed": len(active_constraints),
            "diophantine_reports_indexed": len(diophantine_reports),
            "diophantine_report_ids": [r.report_id for r in diophantine_reports],
            "batch_error": batch_error,
            "gatekeeper_errors": gatekeeper_errors,
            "passed_candidate_ids": passed_ids,
            "rejected_candidate_ids": rejected_ids,
            "obstructions_logged": obstructions_logged,
            "curve_points": len(curve),
        },
    )


def run_rung8(
    *,
    generations: int = MAX_BATCH_GENERATIONS,
    candidates_dir: Path | None = None,
    verdicts_dir: Path | None = None,
    diophantine_dir: Path | None = None,
    obstruction_log_path: Path | None = None,
    evolution_history_path: Path | None = None,
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    lemmas_path: Path | None = None,
    batch_fn: Callable[..., Any] | None = None,
    gatekeeper_fn: Callable[..., RedteamVerdict] | None = None,
) -> RungResult:
    """Execute Rung 8 (Track V): Moonshot Beyond exp(i*pi) = -1 (Nesterenko Modular / Elliptic)."""
    c_dir = candidates_dir or CANDIDATES_DIR
    v_dir = verdicts_dir or VERDICTS_DIR
    d_dir = diophantine_dir or DIOPHANTINE_DIR
    obs_log = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    hist_path = evolution_history_path or DEFAULT_EVOLUTION_HISTORY

    bounded_generations = max(1, min(int(generations), MAX_BATCH_GENERATIONS))
    active_constraints = synthesize_negative_constraints(log_path=obs_log)
    diophantine_reports = load_diophantine_reports(d_dir)

    batch_error: str | None = None
    candidates: list[CandidateRecord] = []
    curve: list[dict[str, Any]] = []
    try:
        runner = batch_fn or _default_run_rung8_batch
        raw_batch = _call_with_supported_kwargs(
            runner,
            generations=bounded_generations,
            obstruction_log_path=obs_log,
            negative_constraints=active_constraints,
            candidates_dir=c_dir,
            diophantine_dir=d_dir,
        )
        candidates, curve = _extract_candidates_and_curve(raw_batch, c_dir, target_rung=8)
    except Exception as exc:
        batch_error = str(exc)
        candidates, _ = _extract_candidates_and_curve([], c_dir, target_rung=8)

    gk = gatekeeper_fn or (lambda cand: _default_evaluate_candidate(cand, v_dir))
    passed_ids: list[str] = []
    rejected_ids: list[str] = []
    obstructions_logged: list[str] = []
    gatekeeper_errors: list[str] = []

    for cand in candidates:
        try:
            verdict = _call_with_supported_kwargs(gk, candidate=cand)
        except TypeError:
            verdict = gk(cand)
        except Exception as exc:
            gatekeeper_errors.append(f"{cand.candidate_id}: {exc}")
            continue

        if verdict.status == "REDTEAM_PASSED":
            passed_ids.append(cand.candidate_id)
            if (
                cand.fitness.is_infinite_penalty
                or (cand.fitness.margin is not None and cand.fitness.margin >= 0.0)
            ):
                obs = record_asymptotic_obstruction(cand, log_path=obs_log)
                obstructions_logged.append(obs.entry_id)
        else:
            rejected_ids.append(cand.candidate_id)
            obs = ingest_verdict(verdict, cand, log_path=obs_log)
            if obs is not None:
                obstructions_logged.append(obs.entry_id)

    batch_record = {
        "batch_id": f"rung8_trackV_{uuid.uuid4().hex[:8]}",
        "recorded_at": utc_now_iso(),
        "generations_requested": int(generations),
        "generations_executed": bounded_generations,
        "negative_constraints_count": len(active_constraints),
        "negative_constraints": active_constraints,
        "diophantine_reports_indexed": len(diophantine_reports),
        "curve": curve,
        "candidates_evaluated": len(candidates),
        "candidates_passed": len(passed_ids),
        "candidates_rejected": len(rejected_ids),
        "passed_candidate_ids": passed_ids,
        "rejected_candidate_ids": rejected_ids,
        "obstructions_logged": len(obstructions_logged),
    }

    history = _load_evolution_history(hist_path)
    history.setdefault("rung8_batches", []).append(batch_record)
    if diophantine_reports:
        history["diophantine_reports"] = _summarize_diophantine_reports(diophantine_reports)
    _save_evolution_history(hist_path, history)

    index_verified_lemmas(
        lean_results_dir=lean_results_dir or LEAN_RESULTS_DIR,
        verified_lean_dir=verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR,
        output_path=lemmas_path or DEFAULT_VERIFIED_LEMMAS,
    )

    passed = (
        not gatekeeper_errors
        and (len(candidates) > 0 or len(curve) > 0)
        and (batch_error is None or len(candidates) > 0)
    )
    summary = (
        f"Rung 8 {'COMPLETED' if passed else 'FAILED'} "
        f"(gens={bounded_generations}/{MAX_BATCH_GENERATIONS} max): "
        f"candidates={len(candidates)}, passed={len(passed_ids)}, "
        f"rejected={len(rejected_ids)}, obstructions_logged={len(obstructions_logged)}"
    )
    if batch_error and not candidates:
        summary += f" | batch_error={batch_error}"

    return RungResult(
        rung=8,
        name="Track V Moonshot Beyond exp(i*pi) = -1 (Nesterenko Modular)",
        passed=passed,
        summary=summary,
        details={
            "batch_id": batch_record["batch_id"],
            "generations_executed": bounded_generations,
            "negative_constraints_fed": len(active_constraints),
            "batch_error": batch_error,
            "gatekeeper_errors": gatekeeper_errors,
            "passed_candidate_ids": passed_ids,
            "rejected_candidate_ids": rejected_ids,
            "obstructions_logged": obstructions_logged,
            "curve_points": len(curve),
        },
    )


def run_all_rungs(
    *,
    generations: int = MAX_RUNG4_GENERATIONS,
    stop_on_failure: bool = True,
    generate_report: bool = False,
) -> list[RungResult]:
    """Run Round 1 Rungs 1 -> 2 -> 3 -> 4 in gated order."""
    results: list[RungResult] = []
    runners = [
        lambda: run_rung1(),
        lambda: run_rung2(),
        lambda: run_rung3(),
        lambda: run_rung4(generations=generations),
    ]
    for fn in runners:
        res = fn()
        results.append(res)
        if stop_on_failure and not res.passed:
            break

    if generate_report:
        from curriculum_memory.report_generator import generate_discovery_report

        generate_discovery_report()

    return results


def run_round2_rungs(
    *,
    generations: int = MAX_BATCH_GENERATIONS,
    stop_on_failure: bool = False,
    generate_round2_report_flag: bool = False,
) -> list[RungResult]:
    """Run Round 2 Rungs 5 -> 6 -> 7 -> 8."""
    results: list[RungResult] = []
    runners = [
        lambda: run_rung5(),
        lambda: run_rung6(),
        lambda: run_rung7(generations=generations),
        lambda: run_rung8(generations=generations),
    ]
    for fn in runners:
        res = fn()
        results.append(res)
        if stop_on_failure and not res.passed:
            break

    if generate_round2_report_flag:
        from curriculum_memory.report_generator import generate_round2_report

        generate_round2_report(output_path=DEFAULT_ROUND2_REPORT_PATH)

    return results


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m curriculum_memory.runner",
        description="PiTower 8-Rung Curriculum Runner (Round 1 + Round 2)",
    )
    parser.add_argument(
        "--rung",
        type=int,
        choices=[1, 2, 3, 4, 5, 6, 7, 8],
        action="append",
        help="Run specific curriculum rung(s). May be specified multiple times.",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Run Round 1 rungs 1..4 sequentially with gating.",
    )
    parser.add_argument(
        "--round2",
        action="store_true",
        help="Run Round 2 rungs 5..8 sequentially.",
    )
    parser.add_argument(
        "--generations",
        type=int,
        default=MAX_RUNG4_GENERATIONS,
        help=f"Generations per evolutionary batch (capped at {MAX_RUNG4_GENERATIONS}).",
    )
    parser.add_argument(
        "--no-gate",
        action="store_true",
        help="Continue running subsequent rungs even if an earlier rung fails.",
    )
    parser.add_argument(
        "--generate-report",
        action="store_true",
        help="Regenerate curriculum_memory/DISCOVERY_REPORT.md (or ROUND2_DISCOVERY_REPORT.md with --round2).",
    )
    parser.add_argument(
        "--generate-round2-report",
        action="store_true",
        help="Regenerate curriculum_memory/ROUND2_DISCOVERY_REPORT.md after execution.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print structured JSON output.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.rung:
        rungs = args.rung
    elif args.round2:
        rungs = [5, 6, 7, 8]
    else:
        rungs = [1, 2, 3, 4]

    results: list[RungResult] = []

    for r in rungs:
        if r == 1:
            res = run_rung1()
        elif r == 2:
            res = run_rung2()
        elif r == 3:
            res = run_rung3()
        elif r == 4:
            res = run_rung4(generations=args.generations)
        elif r == 5:
            res = run_rung5()
        elif r == 6:
            res = run_rung6()
        elif r == 7:
            res = run_rung7(generations=args.generations)
        elif r == 8:
            res = run_rung8(generations=args.generations)
        else:
            raise ValueError(f"Unsupported rung: {r}")
        results.append(res)
        if not args.no_gate and not res.passed:
            break

    if args.generate_report and not args.round2:
        from curriculum_memory.report_generator import generate_discovery_report

        generate_discovery_report(output_path=DEFAULT_REPORT_PATH)

    if args.generate_round2_report or (args.round2 and args.generate_report):
        from curriculum_memory.report_generator import generate_round2_report

        generate_round2_report(output_path=DEFAULT_ROUND2_REPORT_PATH)

    if args.json:
        print(json.dumps([r.to_dict() for r in results], indent=2, sort_keys=True))
    else:
        for r in results:
            print(r.summary)

    return 0 if all(r.passed for r in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
