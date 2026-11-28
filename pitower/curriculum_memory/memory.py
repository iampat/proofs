"""Append-only obstruction memory, negative-constraint synthesis, and verified lemma index.

Ownership: `@obstruction-curator-r2` (writes strictly inside `curriculum_memory/`).
"""

from __future__ import annotations

import json
import re
import uuid
from collections import defaultdict
from pathlib import Path
from typing import Any

from contracts.schemas import (
    CANDIDATES_DIR,
    DIOPHANTINE_DIR,
    LEAN_RESULTS_DIR,
    REPO_ROOT,
    VERDICTS_DIR,
    CandidateRecord,
    DiophantineReport,
    FailureCategory,
    LeanResult,
    ObstructionEntry,
    RedteamVerdict,
    TrackType,
    VerifiedLemmaEntry,
    append_obstruction,
    load_candidate,
    load_diophantine_report,
    load_lean_result,
    load_obstructions,
    load_verdict,
    utc_now_iso,
)

CURRICULUM_DIR = Path(__file__).resolve().parent
DEFAULT_OBSTRUCTION_LOG = CURRICULUM_DIR / "obstruction_log.jsonl"
DEFAULT_VERIFIED_LEMMAS = CURRICULUM_DIR / "verified_lemmas.json"
DEFAULT_EVOLUTION_HISTORY = CURRICULUM_DIR / "evolution_history.json"
DEFAULT_REPORT_PATH = CURRICULUM_DIR / "DISCOVERY_REPORT.md"
DEFAULT_ROUND2_REPORT_PATH = CURRICULUM_DIR / "ROUND2_DISCOVERY_REPORT.md"
DEFAULT_VERIFIED_LEAN_DIR = REPO_ROOT / "formal_lean" / "PiTower" / "Verified"

_BANNED_LEAN_TOKENS_RE = re.compile(
    r"\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\b"
)
_LEAN_DECL_START_RE = re.compile(
    r"^(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)

_ASYMPTOTIC_KEYWORDS = (
    "asymptotic",
    "squeeze",
    "margin",
    "cauchy",
    "siegel",
    "upper_bound",
    "lower_bound",
    "upper bound",
    "lower bound",
    "growth",
    "decay",
)

_CONDITIONAL_HYP_KEYWORDS = (
    "Conjecture",
    "Hypothesis",
    "FourExp",
    "SixExp",
    "Subgroup",
    "TowerSchanuel",
    "RestrictedSchanuel",
    "SchanuelAtPiTower",
    "Schanuel",
    "GelfondSchneider",
    "AlgebraicIndependent",
    "LinearIndependent",
    "Algebra.adjoin",
    "IntermediateField.adjoin",
    "Nesterenko",
)


def _format_float(value: float | None) -> str:
    if value is None:
        return "None(+inf)"
    return f"{value:.6g}"


def classify_verdict_failure(
    verdict: RedteamVerdict,
    candidate: CandidateRecord,
) -> FailureCategory | None:
    """Classify a non-passing RedteamVerdict into an exact FailureCategory.

    Returns ``None`` when ``verdict.status == "REDTEAM_PASSED"``.
    """
    if verdict.status == "REDTEAM_PASSED":
        return None

    # 1. Explicit Round 2 sandbox timeout
    if verdict.status == "REJECTED_SANDBOX_TIMEOUT":
        return "SANDBOX_TIMEOUT"

    # 2. Explicit Round 2 odd-multiple (2k+1)*pi ambiguous period branch failure
    if verdict.status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH":
        return "AMBIGUOUS_PERIOD_BRANCH"

    # 3. Fake-pi decoy gate & defining pi identity failures
    if verdict.status == "REJECTED_MISSING_PI_IDENTITY" or not verdict.decoy_gate_passed:
        failure_mode_upper = (verdict.failure_mode or "").upper()
        if "AMBIGUOUS_PERIOD_BRANCH" in failure_mode_upper:
            return "AMBIGUOUS_PERIOD_BRANCH"

        identity_name = (candidate.pi_identity.identity_name or "").strip().lower()
        residual_expr = (candidate.pi_identity.residual_expr_sympy or "").strip()
        hook = candidate.decoy_test_hook or {}
        explicitly_omits_pi = (
            (not candidate.pi_identity.uses_pi_identity)
            or identity_name in {"", "none", "n/a"}
            or (not residual_expr)
            or bool(hook.get("uses_only_transcendence", False))
            or (hook.get("step_depends_on_euler_period") is False)
        )
        if explicitly_omits_pi:
            return "MISSING_PI_IDENTITY"

        survived_decoys = [d for d in verdict.decoy_outcomes if not d.proof_broke_on_decoy]
        if survived_decoys:
            if all(d.decoy_family == "odd_multiple_pi" for d in survived_decoys):
                return "AMBIGUOUS_PERIOD_BRANCH"
            return "DECOY_SURVIVAL"
        return "MISSING_PI_IDENTITY"

    # 4. Zero-estimate / identical vanishing failures
    if verdict.status == "REJECTED_ZERO_ESTIMATE" or (
        candidate.fitness.vanished_identically
        and not candidate.fitness.non_vanishing_certificate
    ):
        return "ZERO_ESTIMATE_FAILURE"

    # 5. Interval audit failures vs asymptotic squeeze / modular decoupling failures
    text_blob = " ".join(
        [
            verdict.failure_mode or "",
            verdict.counterexample_trace or "",
            verdict.interval_audit.summary or "",
            " ".join(json.dumps(f, sort_keys=True) for f in verdict.interval_audit.failures),
        ]
    ).lower()
    has_asymptotic_signal = any(kw in text_blob for kw in _ASYMPTOTIC_KEYWORDS)
    non_negative_margin = (
        candidate.fitness.is_infinite_penalty
        or (candidate.fitness.margin is not None and candidate.fitness.margin >= 0.0)
    )

    if "timeout" in text_blob and verdict.status == "REJECTED_MALFORMED":
        return "SANDBOX_TIMEOUT"

    if verdict.status == "REJECTED_INTERVAL_FAILURE" or not verdict.interval_audit.all_passed:
        if candidate.track == "V_nesterenko_modular" and (
            non_negative_margin
            or has_asymptotic_signal
            or "decoupl" in text_blob
            or "modular" in text_blob
        ):
            return "MODULAR_DECOUPLING"
        if (
            candidate.track == "A_auxiliary_squeeze"
            and (non_negative_margin or has_asymptotic_signal)
        ) or ("asymptotic" in text_blob or "squeeze" in text_blob):
            return "ASYMPTOTIC_SQUEEZE_FAILURE"
        return "INTERVAL_VIOLATION"

    # 6. Malformed / fallback
    if candidate.fitness.vanished_identically:
        return "ZERO_ESTIMATE_FAILURE"
    if candidate.track == "V_nesterenko_modular" and non_negative_margin:
        return "MODULAR_DECOUPLING"
    if candidate.track == "A_auxiliary_squeeze" and non_negative_margin:
        return "ASYMPTOTIC_SQUEEZE_FAILURE"
    return "INTERVAL_VIOLATION"


def _build_asymptotic_detail(
    category: FailureCategory,
    verdict: RedteamVerdict,
    candidate: CandidateRecord,
) -> str:
    parts: list[str] = [f"verdict={verdict.status}", f"target={candidate.target}"]

    if candidate.pi_identity_family:
        parts.append(f"pi_family={candidate.pi_identity_family}")
    if candidate.branch_pinning_condition is not None or category == "AMBIGUOUS_PERIOD_BRANCH":
        parts.append(f"branch_pin={candidate.branch_pinning_condition!r}")

    fit = candidate.fitness
    if (
        fit.margin is not None
        or fit.log_analytic_upper_bound is not None
        or fit.log_integrality_lower_bound is not None
        or fit.is_infinite_penalty
    ):
        parts.append(
            "fitness("
            f"margin={_format_float(fit.margin)}, "
            f"log_upper={_format_float(fit.log_analytic_upper_bound)}, "
            f"log_lower={_format_float(fit.log_integrality_lower_bound)}, "
            f"vanished={fit.vanished_identically}, "
            f"inf_penalty={fit.is_infinite_penalty})"
        )

    survived = [d for d in verdict.decoy_outcomes if not d.proof_broke_on_decoy]
    if survived:
        decoy_strs = [
            f"{d.decoy_name}[{d.decoy_family}≈{d.decoy_value_approx}, "
            f"|e^(i*a)+1|={d.euler_residual_abs}]: {d.reason}"
            for d in survived[:4]
        ]
        parts.append("survived_decoys=[" + "; ".join(decoy_strs) + "]")
    elif category in {"MISSING_PI_IDENTITY", "AMBIGUOUS_PERIOD_BRANCH"}:
        parts.append(
            f"pi_identity(uses={candidate.pi_identity.uses_pi_identity}, "
            f"name={candidate.pi_identity.identity_name!r}, "
            f"residual={candidate.pi_identity.residual_expr_sympy!r})"
        )

    if verdict.interval_audit.failures:
        fail_strs: list[str] = []
        for f in verdict.interval_audit.failures[:4]:
            name = f.get("check_name") or f.get("name") or f.get("check") or "inequality"
            reason = f.get("reason") or f.get("error") or json.dumps(f, sort_keys=True)
            fail_strs.append(f"{name}: {reason}")
        parts.append(
            f"interval_failures({len(verdict.interval_audit.failures)}/"
            f"{verdict.interval_audit.checks_run}@{verdict.interval_audit.precision_dps}dps)=["
            + "; ".join(fail_strs)
            + "]"
        )
    elif verdict.interval_audit.summary and not verdict.interval_audit.all_passed:
        parts.append(f"interval_summary={verdict.interval_audit.summary}")

    if verdict.failure_mode:
        parts.append(f"failure_mode={verdict.failure_mode}")
    if verdict.counterexample_trace:
        trace_trimmed = verdict.counterexample_trace.strip().replace("\n", " ")
        if len(trace_trimmed) > 300:
            trace_trimmed = trace_trimmed[:297] + "..."
        parts.append(f"trace={trace_trimmed}")

    return " | ".join(parts)


def _synthesize_single_constraint(
    category: FailureCategory,
    verdict: RedteamVerdict,
    candidate: CandidateRecord,
) -> str:
    track = candidate.track
    if category == "MISSING_PI_IDENTITY":
        return (
            f"For {track} targeting {candidate.target}, require an explicit defining analytic "
            "identity of pi (uses_pi_identity=True, non-empty residual_expr_sympy such as "
            "'exp(I*x) + 1' vanishing at x=pi, step_depends_on_euler_period=True) and forbid "
            "transcendence-only arguments that ignore exp(i*pi) = -1."
        )

    if category == "AMBIGUOUS_PERIOD_BRANCH":
        survived = [d for d in verdict.decoy_outcomes if not d.proof_broke_on_decoy]
        decoy_list = ", ".join(
            f"{d.decoy_name} ({d.decoy_family})" for d in survived[:3]
        ) or "odd-multiple period decoys (2k+1)*pi"
        return (
            f"For {track} targeting {candidate.target}, candidate invoked a 2*pi-periodic Euler "
            f"identity (e.g. exp(i*x) + 1 = 0) without branch pinning and survived on [{decoy_list}]; "
            "require explicit branch pinning `branch_pinning_condition='3 < x < 4'` (minimal positive "
            "half-period enclosure) or a non-periodic analytic identity (such as Nesterenko's "
            "q = exp(-2*x) modular relation or Gamma(1/2)^2 = x) to exclude (2k+1)*pi decoys."
        )

    if category == "DECOY_SURVIVAL":
        survived = [d for d in verdict.decoy_outcomes if not d.proof_broke_on_decoy]
        decoy_list = ", ".join(
            f"{d.decoy_name} ({d.decoy_family})" for d in survived[:3]
        ) or "fake-pi super-root decoys"
        return (
            f"For {track} targeting {candidate.target}, candidate survived fake-pi decoys "
            f"[{decoy_list}] where |exp(i*alpha)+1| != 0; bind the auxiliary identity or "
            "algebraic relation directly to the Euler period exp(i*pi) + 1 = 0 so substitution "
            "of any decoy alpha with exp(i*alpha) != -1 invalidates the proof step."
        )

    if category == "SANDBOX_TIMEOUT":
        return (
            f"For {track} targeting {candidate.target}, synthesized proof-kernel program exceeded "
            "the 5.0s isolated subprocess sandbox timeout or resource budget; simplify symbolic "
            "AST depth, bound series truncation order, and avoid unguarded symbolic integration."
        )

    if category == "MODULAR_DECOUPLING":
        fit = candidate.fitness
        return (
            f"For {track} targeting {candidate.target}, positive-margin modular decoupling barrier "
            f"persists (margin={_format_float(fit.margin)}): ln(pi) decouples tet4_pi = exp(tet3_pi * ln(pi)) "
            "from the Eisenstein modular algebra Q(pi, exp(pi), Gamma(1/4)) at q = exp(-2*pi) "
            "because modular forms in q = exp(-2*pi) do not generate ln(pi); pair Nesterenko "
            "algebraic independence {pi, exp(pi), Gamma(1/4)} with an explicit log-bridge "
            "hypothesis or pivot to orthogonal conditional reductions."
        )

    if category == "ASYMPTOTIC_SQUEEZE_FAILURE":
        fit = candidate.fitness
        gap_msg = (
            f"margin={fit.margin:.4g} (log_upper={_format_float(fit.log_analytic_upper_bound)} "
            f"vs log_lower={_format_float(fit.log_integrality_lower_bound)})"
            if fit.margin is not None
            else "penalized/non-finite squeeze margin"
        )
        return (
            f"For {track} targeting {candidate.target}, avoid parameterizations with {gap_msg}; "
            "increase analytic decay (higher zero multiplicity / sharper Cauchy radius / Padé "
            "degree balance) so log_analytic_upper_bound strictly beats log_integrality_lower_bound "
            "(margin < 0) without exceeding Siegel height growth."
        )

    if category == "ZERO_ESTIMATE_FAILURE":
        return (
            f"For {track} targeting {candidate.target}, reject trivial/identically vanishing "
            "constructions (A_m == 0); attach an explicit non-vanishing certificate (Wronskian / "
            "multiplicity zero estimate or 500-dps interval lower bound > 0) before emitting."
        )

    if category == "INTERVAL_VIOLATION":
        failed_names = [
            str(f.get("check_name") or f.get("name") or f.get("check") or "inequality")
            for f in verdict.interval_audit.failures[:3]
        ]
        names_str = ", ".join(failed_names) if failed_names else "claimed intermediate bounds"
        return (
            f"For {track} targeting {candidate.target}, tighten or repair inequalities "
            f"[{names_str}] so every inequality holds rigorously under 500-digit mpmath.iv "
            "interval arithmetic across the entire parameter sweep."
        )

    return (
        f"For {track} targeting {candidate.target}, resolve Lean formalization obstruction "
        "before emitting structurally identical candidates."
    )


def ingest_verdict(
    verdict: RedteamVerdict,
    candidate: CandidateRecord,
    log_path: Path | None = None,
) -> ObstructionEntry | None:
    """Classify a rejected candidate verdict and append an ObstructionEntry to the JSONL log.

    Never truncates or rewrites existing log entries; strictly appends via
    ``contracts.schemas.append_obstruction``.
    Returns ``None`` if ``verdict.status == "REDTEAM_PASSED"``.
    """
    category = classify_verdict_failure(verdict, candidate)
    if category is None:
        return None

    target_log = log_path or DEFAULT_OBSTRUCTION_LOG
    entry = ObstructionEntry(
        entry_id=f"obs_{candidate.candidate_id}_{uuid.uuid4().hex[:8]}",
        candidate_id=candidate.candidate_id,
        rung=candidate.rung,
        track=candidate.track,
        failure_category=category,
        asymptotic_detail=_build_asymptotic_detail(category, verdict, candidate),
        negative_constraint=_synthesize_single_constraint(category, verdict, candidate),
        margin=candidate.fitness.margin,
    )
    append_obstruction(entry, target_log)
    return entry


def record_asymptotic_obstruction(
    candidate: CandidateRecord,
    detail: str | None = None,
    log_path: Path | None = None,
) -> ObstructionEntry:
    """Append an obstruction for a candidate whose fitness failed to squeeze or vanished."""
    target_log = log_path or DEFAULT_OBSTRUCTION_LOG
    fit = candidate.fitness
    if fit.vanished_identically and not fit.non_vanishing_certificate:
        category: FailureCategory = "ZERO_ESTIMATE_FAILURE"
        constraint = (
            f"For {candidate.track} targeting {candidate.target}, auxiliary construction vanished "
            "identically (A_m == 0); enforce non-trivial coefficient normalization and attach a "
            "verified zero-estimate / non-vanishing certificate."
        )
    elif candidate.track == "V_nesterenko_modular":
        category = "MODULAR_DECOUPLING"
        constraint = (
            f"For {candidate.track} targeting {candidate.target}, positive-margin modular decoupling "
            f"barrier persists (margin={_format_float(fit.margin)}, "
            f"log_upper={_format_float(fit.log_analytic_upper_bound)}, "
            f"log_lower={_format_float(fit.log_integrality_lower_bound)}): ln(pi) decouples "
            "tet4_pi = exp(tet3_pi * ln(pi)) from the Eisenstein modular algebra "
            "Q(pi, exp(pi), Gamma(1/4)) at q = exp(-2*pi); pair Nesterenko algebraic independence "
            "with an explicit log-bridge hypothesis or pivot to orthogonal conditional reductions."
        )
    else:
        category = "ASYMPTOTIC_SQUEEZE_FAILURE"
        if candidate.track == "B_algebraic_independence":
            constraint = (
                f"For {candidate.track} targeting {candidate.target}, hypothesis rank/transcendence-degree "
                f"deficit remains non-negative (margin={_format_float(fit.margin)}); pivot from "
                "rank-deficient 4/6-exponentials templates toward restricted 5-tuple Tower-Schanuel, "
                "single-step lift from AlgebraicIndependent {pi, tet2, tet3}, or unconditional "
                "Lindemann-Weierstrass consequences (Irrational tet3_pi, Transcendental(tet3_pi*ln pi))."
            )
        elif candidate.track == "C_sublinear_fractional":
            constraint = (
                f"For {candidate.track} targeting {candidate.target}, sublinear continued-fraction / "
                f"fractional resolution barrier persists (margin={_format_float(fit.margin)} vs "
                "tet3*ln(pi) ~ 1.534e18); pair convergents of tet3_pi with conditional "
                "linear-forms-in-logarithms exclusion bridges |q*ln(N) - p*ln(pi)| or unconditional "
                "height/digit enclosures."
            )
        else:
            constraint = (
                f"For {candidate.track} targeting {candidate.target}, asymptotic squeeze failed "
                f"(margin={_format_float(fit.margin)}, log_upper={_format_float(fit.log_analytic_upper_bound)}, "
                f"log_lower={_format_float(fit.log_integrality_lower_bound)}); explore parameter regimes "
                "where analytic upper-bound decay outpaces Siegel/Liouville integrality lower bounds."
            )

    asymptotic_detail = detail or (
        f"title={candidate.title} | target={candidate.target} | margin={_format_float(fit.margin)} | "
        f"log_upper={_format_float(fit.log_analytic_upper_bound)} | "
        f"log_lower={_format_float(fit.log_integrality_lower_bound)} | "
        f"vanished={fit.vanished_identically} | inf_penalty={fit.is_infinite_penalty}"
    )

    entry = ObstructionEntry(
        entry_id=f"obs_{candidate.candidate_id}_{uuid.uuid4().hex[:8]}",
        candidate_id=candidate.candidate_id,
        rung=candidate.rung,
        track=candidate.track,
        failure_category=category,
        asymptotic_detail=asymptotic_detail,
        negative_constraint=constraint,
        margin=fit.margin,
    )
    append_obstruction(entry, target_log)
    return entry


def record_lean_obstruction(
    lean_result: LeanResult,
    track: TrackType = "B_algebraic_independence",
    log_path: Path | None = None,
) -> ObstructionEntry | None:
    """Append a LEAN_PROOF_BLOCKED obstruction when a LeanResult fails formalization."""
    if lean_result.status != "LEAN_BLOCKED":
        return None
    target_log = log_path or DEFAULT_OBSTRUCTION_LOG
    cand_id = lean_result.candidate_id or lean_result.result_id
    theorems_str = ", ".join(lean_result.theorem_names) or "unnamed_goal"
    entry = ObstructionEntry(
        entry_id=f"obs_lean_{lean_result.result_id}_{uuid.uuid4().hex[:8]}",
        candidate_id=cand_id,
        rung=lean_result.rung,
        track=track,
        failure_category="LEAN_PROOF_BLOCKED",
        asymptotic_detail=(
            f"module={lean_result.module_path} | theorems=[{theorems_str}] | "
            f"lake_build_ok={lean_result.lake_build_ok} | "
            f"zero_sorry={lean_result.zero_sorry_verified} | notes={lean_result.notes}"
        ),
        negative_constraint=(
            f"For {track} (Rung {lean_result.rung}), Lean 4 formalization blocked on "
            f"[{theorems_str}] in {lean_result.module_path}; decompose into smaller "
            "Mathlib-compatible subgoals or strengthen explicit hypotheses."
        ),
        margin=None,
    )
    append_obstruction(entry, target_log)
    return entry


def synthesize_negative_constraints(
    log_path: Path | None = None,
    track: TrackType | None = None,
    max_per_group: int = 3,
) -> list[str]:
    """Summarize active negative constraints grouped by (track, failure_category).

    Designed for direct injection into `@program-evolver` / `@witness-evolver` mutation prompts.
    """
    target_log = log_path or DEFAULT_OBSTRUCTION_LOG
    entries = load_obstructions(target_log)
    if track is not None:
        entries = [e for e in entries if e.track == track]
    if not entries:
        return []

    grouped: dict[tuple[str, str], list[ObstructionEntry]] = defaultdict(list)
    for entry in entries:
        grouped[(entry.track, entry.failure_category)].append(entry)

    constraints: list[str] = []
    for (grp_track, grp_cat) in sorted(grouped.keys()):
        group_entries = grouped[(grp_track, grp_cat)]
        finite_margins = [e.margin for e in group_entries if e.margin is not None]
        margin_note = ""
        if finite_margins:
            margin_note = (
                f", best_margin={min(finite_margins):.4g}, "
                f"worst_margin={max(finite_margins):.4g}"
            )

        # Preserve order of most recent distinct constraints
        seen_texts: set[str] = set()
        distinct_directives: list[str] = []
        for e in reversed(group_entries):
            norm = " ".join(e.negative_constraint.strip().split())
            if norm and norm not in seen_texts:
                seen_texts.add(norm)
                distinct_directives.append(norm)
            if len(distinct_directives) >= max_per_group:
                break

        header = f"[{grp_track} | {grp_cat} | count={len(group_entries)}{margin_note}]"
        for directive in distinct_directives:
            constraints.append(f"{header} {directive}")

    return constraints


def _strip_lean_comments(source: str) -> str:
    """Remove Lean block comments `/- ... -/` and line comments `-- ...` for declaration parsing."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if source[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif source[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(source[i])
            i += 1
        else:
            i += 1
    no_blocks = "".join(out)
    return re.sub(r"--[^\n]*", "", no_blocks)


def audit_verified_lean_dir(verified_lean_dir: Path | None = None) -> dict[str, Any]:
    """Audit all `.lean` files in `PiTower/Verified/` for banned tokens.

    Checks for `sorry`, `axiom`, `admit`, `unsafe`, `native_decide`, and `implemented_by`.
    """
    vdir = verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR
    if not vdir.exists():
        return {
            "exists": False,
            "clean": False,
            "files_checked": 0,
            "violations": [{"file": str(vdir), "reason": "Verified directory does not exist"}],
        }

    lean_files = sorted(vdir.rglob("*.lean"))
    violations: list[dict[str, Any]] = []
    for lf in lean_files:
        raw_text = lf.read_text(encoding="utf-8")
        for lineno, line in enumerate(raw_text.splitlines(), start=1):
            m = _BANNED_LEAN_TOKENS_RE.search(line)
            if m:
                violations.append(
                    {
                        "file": str(lf),
                        "line": lineno,
                        "token": m.group(1),
                        "text": line.strip(),
                    }
                )

    return {
        "exists": True,
        "clean": len(violations) == 0 and len(lean_files) > 0,
        "files_checked": len(lean_files),
        "files": [str(f) for f in lean_files],
        "violations": violations,
    }


def _infer_rung_from_module(module_path: str) -> int:
    lower = module_path.lower()
    if "consecutiveexclusion" in lower or "defs" in lower or "pitranscendental" in lower:
        return 2
    if "schanuel" in lower and "minimal" not in lower and "obstruction" not in lower:
        return 3
    if "conditionalreduction" in lower or "logtranscendence" in lower:
        return 4
    if (
        "intervalbounds" in lower
        or "tet2tet3nonint" in lower
        or "hermitelindemann" in lower
        or "gelfondschneider" in lower
        or "rung5" in lower
    ):
        return 5
    if (
        "minimalhypotheses" in lower
        or "obstructiontheory" in lower
        or "rung6" in lower
    ):
        return 6
    if "rung7" in lower:
        return 7
    if "rung8" in lower or "nesterenko" in lower or "modular" in lower:
        return 8
    return 4


def _split_signature_binders_and_type(signature: str) -> tuple[list[str], str]:
    """Split a Lean theorem signature into top-level explicit `( ... )` binders and return type."""
    binders: list[str] = []
    paren_depth = 0
    brace_depth = 0
    bracket_depth = 0
    current_paren_start: int | None = None
    top_colon_idx: int | None = None

    i = 0
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch == "(":
            if paren_depth == 0 and brace_depth == 0 and bracket_depth == 0:
                current_paren_start = i + 1
            paren_depth += 1
        elif ch == ")":
            if paren_depth > 0:
                paren_depth -= 1
                if (
                    paren_depth == 0
                    and brace_depth == 0
                    and bracket_depth == 0
                    and current_paren_start is not None
                ):
                    content = signature[current_paren_start:i].strip()
                    if ":" in content:
                        binders.append(content)
                    current_paren_start = None
        elif ch == "{":
            brace_depth += 1
        elif ch == "}":
            if brace_depth > 0:
                brace_depth -= 1
        elif ch == "[":
            bracket_depth += 1
        elif ch == "]":
            if bracket_depth > 0:
                bracket_depth -= 1
        elif (
            ch == ":"
            and paren_depth == 0
            and brace_depth == 0
            and bracket_depth == 0
            and signature[i : i + 2] != ":="
        ):
            top_colon_idx = i
            break
        i += 1

    ret_type = signature[top_colon_idx + 1 :].strip() if top_colon_idx is not None else ""
    return binders, ret_type


def _find_signature_end(block: str) -> int:
    """Find the index where the theorem signature ends (`:=`, `where`, or pattern arm `|`),
    ignoring any `let <var> := <val>` bindings inside the type signature.
    """
    masked = re.sub(
        r"\blet\s+[^:=\n]+:=",
        lambda m: " " * len(m.group(0)),
        block,
    )
    sig_end_match = re.search(r":=|\bwhere\b|\n[ \t]*\|", masked)
    if sig_end_match:
        return sig_end_match.start()
    first_line = block.splitlines()[0] if block else ""
    return len(first_line)


def _is_conditional_hypothesis_binder(binder: str) -> bool:
    """Return True if a binder represents an explicit conditional conjecture/independence hypothesis
    on pi-tower constants (rather than a generic transfer lemma over arbitrary quantified functions).
    """
    if not any(kw in binder for kw in _CONDITIONAL_HYP_KEYWORDS):
        return False
    # Generic transfer lemmas over arbitrary `v : Fin m → ℝ` or `f : Fin m → ℂ`
    if any(
        kw in binder
        for kw in (
            "AlgebraicIndependent",
            "LinearIndependent",
            "Algebra.adjoin",
            "IntermediateField.adjoin",
        )
    ) and not any(
        anchor in binder
        for anchor in (
            "Real.pi",
            "tetration",
            "piTower",
            "piSchanuel",
            "piLog",
            "piTet",
            "Conjecture",
            "Hypothesis",
            "Schanuel",
            "GelfondSchneider",
            "FourExp",
            "SixExp",
            "Nesterenko",
        )
    ):
        return False
    return True


def _extract_lean_theorems_from_file(
    lean_file: Path,
    formal_lean_root: Path | None = None,
) -> list[dict[str, Any]]:
    """Extract theorem/lemma names, type signatures, and explicit hypotheses from a clean `.lean` file."""
    raw = lean_file.read_text(encoding="utf-8")
    cleaned = _strip_lean_comments(raw)
    if _BANNED_LEAN_TOKENS_RE.search(cleaned):
        return []

    if formal_lean_root and formal_lean_root in lean_file.parents:
        rel_module = lean_file.relative_to(formal_lean_root).as_posix()
    elif "PiTower" in lean_file.parts:
        idx = lean_file.parts.index("PiTower")
        rel_module = Path(*lean_file.parts[idx:]).as_posix()
    else:
        rel_module = lean_file.name

    results: list[dict[str, Any]] = []
    matches = list(_LEAN_DECL_START_RE.finditer(cleaned))
    for i, m in enumerate(matches):
        thm_name = m.group(1)
        start = m.start()
        end = matches[i + 1].start() if i + 1 < len(matches) else len(cleaned)
        block = cleaned[start:end]

        sig_end = _find_signature_end(block)
        sig_raw = block[:sig_end]
        signature = " ".join(sig_raw.split())

        hypotheses: list[str] = []
        if "SchanuelConjecture" in signature:
            hypotheses.append("SchanuelConjecture")

        binders, ret_type = _split_signature_binders_and_type(signature)
        for binder in binders:
            if _is_conditional_hypothesis_binder(binder):
                b_clean = " ".join(binder.split())
                if b_clean not in hypotheses and not (
                    "SchanuelConjecture" in b_clean and "SchanuelConjecture" in hypotheses
                ):
                    hypotheses.append(b_clean)

        # Also detect arrow-style conditional reductions targeting tetration Real.pi 4
        if not hypotheses and "→" in ret_type and "tetration Real.pi 4" in ret_type:
            parts = [p.strip() for p in ret_type.split("→")]
            if len(parts) >= 2:
                conclusion = parts[-1]
                if any(
                    target_pat in conclusion
                    for target_pat in ("tetration Real.pi 4", "Transcendental", "AlgebraicIndependent")
                ):
                    for premise in parts[:-1]:
                        if _is_conditional_hypothesis_binder(premise):
                            p_clean = " ".join(premise.split())
                            if p_clean not in hypotheses:
                                hypotheses.append(p_clean)

        results.append(
            {
                "module_path": rel_module,
                "theorem_name": thm_name,
                "statement_summary": signature,
                "hypotheses": hypotheses,
                "unconditional": len(hypotheses) == 0,
                "rung": _infer_rung_from_module(rel_module),
            }
        )
    return results


def _normalize_module_path(module_path: str) -> str:
    norm = module_path.replace("\\", "/").strip()
    if "PiTower/" in norm:
        return norm[norm.index("PiTower/") :]
    return norm


def index_verified_lemmas(
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    output_path: Path | None = None,
) -> list[VerifiedLemmaEntry]:
    """Index all machine-verified Lean 4 theorems from `contracts/lean_results/` and `PiTower/Verified/`.

    Any `.lean` file containing `sorry`, `axiom`, `admit`, `unsafe`, `native_decide`, or
    `implemented_by` is strictly excluded. Writes the sorted index to
    `curriculum_memory/verified_lemmas.json`.
    """
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    v_dir = verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR
    out_path = output_path or DEFAULT_VERIFIED_LEMMAS

    formal_lean_root = v_dir.parent.parent if v_dir.name == "Verified" else v_dir.parent

    # 1. Scan clean `.lean` files in Verified/
    by_key: dict[tuple[str, str], VerifiedLemmaEntry] = {}
    clean_modules: set[str] = set()
    dirty_modules: set[str] = set()

    if v_dir.exists():
        for lf in sorted(v_dir.rglob("*.lean")):
            rel_mod = _normalize_module_path(
                lf.relative_to(formal_lean_root).as_posix()
                if formal_lean_root in lf.parents
                else lf.name
            )
            raw = lf.read_text(encoding="utf-8")
            cleaned = _strip_lean_comments(raw)
            if _BANNED_LEAN_TOKENS_RE.search(cleaned):
                dirty_modules.add(rel_mod)
                continue
            clean_modules.add(rel_mod)
            for item in _extract_lean_theorems_from_file(lf, formal_lean_root):
                mod_norm = _normalize_module_path(item["module_path"])
                key = (mod_norm, item["theorem_name"])
                lemma_id = f"{Path(mod_norm).stem}.{item['theorem_name']}"
                by_key[key] = VerifiedLemmaEntry(
                    lemma_id=lemma_id,
                    rung=item["rung"],
                    module_path=mod_norm,
                    theorem_name=item["theorem_name"],
                    statement_summary=item["statement_summary"],
                    unconditional=item["unconditional"],
                    hypotheses=item["hypotheses"],
                )

    # 2. Merge certified LeanResult JSON records from contracts/lean_results/
    if lr_dir.exists():
        for jp in sorted(lr_dir.glob("*.json")):
            try:
                res = load_lean_result(jp)
            except Exception:
                continue
            if not (res.status == "LEAN_PROVED" and res.lake_build_ok and res.zero_sorry_verified):
                continue
            mod_norm = _normalize_module_path(res.module_path)
            if mod_norm in dirty_modules:
                continue
            for thm in res.theorem_names:
                short_thm = thm.split(".")[-1]
                key = (mod_norm, short_thm)
                existing = by_key.get(key)
                if existing:
                    # Trust the exact per-theorem Lean binder hypotheses parsed from Verified/*.lean
                    merged_hyps = list(existing.hypotheses)
                    statement_summary = existing.statement_summary
                else:
                    merged_hyps = list(res.explicit_hypotheses)
                    statement_summary = res.notes or f"theorem {thm} (verified in {mod_norm})"
                lemma_id = f"{Path(mod_norm).stem}.{short_thm}"
                by_key[key] = VerifiedLemmaEntry(
                    lemma_id=lemma_id,
                    rung=res.rung,
                    module_path=mod_norm,
                    theorem_name=short_thm,
                    statement_summary=statement_summary,
                    unconditional=len(merged_hyps) == 0,
                    hypotheses=merged_hyps,
                    verified_at=res.checked_at,
                )

    entries = sorted(by_key.values(), key=lambda e: (e.rung, e.module_path, e.theorem_name))

    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "schema_version": "1.0",
        "updated_at": utc_now_iso(),
        "total_verified": len(entries),
        "unconditional_count": sum(1 for e in entries if e.unconditional),
        "conditional_count": sum(1 for e in entries if not e.unconditional),
        "lemmas": [e.model_dump() for e in entries],
    }
    out_path.write_text(
        json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    return entries


def load_verified_lemmas(index_path: Path | None = None) -> list[VerifiedLemmaEntry]:
    """Load indexed verified lemmas from `curriculum_memory/verified_lemmas.json`."""
    path = index_path or DEFAULT_VERIFIED_LEMMAS
    if not path.exists():
        return []
    raw = json.loads(path.read_text(encoding="utf-8"))
    items = raw.get("lemmas", []) if isinstance(raw, dict) else raw
    return [VerifiedLemmaEntry.model_validate(item) for item in items]


def load_diophantine_reports(diophantine_dir: Path | None = None) -> list[DiophantineReport]:
    """Load all schema-validated `DiophantineReport` JSONs from `contracts/diophantine/`."""
    d_dir = diophantine_dir or DIOPHANTINE_DIR
    if not d_dir.exists():
        return []
    reports: list[DiophantineReport] = []
    for rp in sorted(d_dir.glob("*.json")):
        try:
            reports.append(load_diophantine_report(rp))
        except Exception:
            continue
    return reports


def sync_contracts_to_memory(
    candidates_dir: Path | None = None,
    verdicts_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    diophantine_dir: Path | None = None,
    log_path: Path | None = None,
    lemmas_path: Path | None = None,
) -> dict[str, Any]:
    """Idempotently ingest all unlogged rejected verdicts and refresh the verified lemma index.

    Strictly append-only on `obstruction_log.jsonl`: skips any `(candidate_id, failure_category)`
    already recorded in the log.
    """
    c_dir = candidates_dir or CANDIDATES_DIR
    v_dir = verdicts_dir or VERDICTS_DIR
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    vl_dir = verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR
    d_dir = diophantine_dir or DIOPHANTINE_DIR
    obs_log = log_path or DEFAULT_OBSTRUCTION_LOG
    lem_idx = lemmas_path or DEFAULT_VERIFIED_LEMMAS

    existing = load_obstructions(obs_log)
    logged_keys = {(e.candidate_id, e.failure_category) for e in existing}

    new_obstructions: list[ObstructionEntry] = []
    verdicts_scanned = 0
    passed_count = 0
    rejected_count = 0

    if v_dir.exists():
        for vp in sorted(v_dir.glob("*.json")):
            try:
                verdict = load_verdict(vp)
            except Exception:
                continue
            verdicts_scanned += 1
            cand_path = c_dir / f"{verdict.candidate_id}.json"
            if verdict.status == "REDTEAM_PASSED":
                passed_count += 1
                if cand_path.exists():
                    candidate = load_candidate(cand_path)
                    non_neg_barrier = (
                        candidate.rung in {4, 7, 8}
                        and (
                            candidate.fitness.is_infinite_penalty
                            or (
                                candidate.fitness.margin is not None
                                and candidate.fitness.margin >= 0.0
                            )
                        )
                    )
                    if non_neg_barrier:
                        if (
                            candidate.fitness.vanished_identically
                            and not candidate.fitness.non_vanishing_certificate
                        ):
                            cat: FailureCategory = "ZERO_ESTIMATE_FAILURE"
                        elif candidate.track == "V_nesterenko_modular":
                            cat = "MODULAR_DECOUPLING"
                        else:
                            cat = "ASYMPTOTIC_SQUEEZE_FAILURE"
                        if (candidate.candidate_id, cat) not in logged_keys:
                            entry = record_asymptotic_obstruction(candidate, log_path=obs_log)
                            logged_keys.add((entry.candidate_id, entry.failure_category))
                            new_obstructions.append(entry)
                continue
            rejected_count += 1
            if not cand_path.exists():
                continue
            candidate = load_candidate(cand_path)
            cat = classify_verdict_failure(verdict, candidate)
            if cat is None or (candidate.candidate_id, cat) in logged_keys:
                continue
            entry = ingest_verdict(verdict, candidate, log_path=obs_log)
            if entry is not None:
                logged_keys.add((entry.candidate_id, entry.failure_category))
                new_obstructions.append(entry)

    # Also log any LEAN_BLOCKED results not yet recorded
    if lr_dir.exists():
        for lp in sorted(lr_dir.glob("*.json")):
            try:
                lres = load_lean_result(lp)
            except Exception:
                continue
            if lres.status == "LEAN_BLOCKED":
                cand_id = lres.candidate_id or lres.result_id
                if (cand_id, "LEAN_PROOF_BLOCKED") not in logged_keys:
                    entry = record_lean_obstruction(lres, log_path=obs_log)
                    if entry is not None:
                        logged_keys.add((entry.candidate_id, entry.failure_category))
                        new_obstructions.append(entry)

    lemmas = index_verified_lemmas(
        lean_results_dir=lr_dir,
        verified_lean_dir=vl_dir,
        output_path=lem_idx,
    )
    diophantine_reports = load_diophantine_reports(d_dir)

    return {
        "verdicts_scanned": verdicts_scanned,
        "verdicts_passed": passed_count,
        "verdicts_rejected": rejected_count,
        "new_obstructions_logged": len(new_obstructions),
        "total_obstructions": len(existing) + len(new_obstructions),
        "total_verified_lemmas": len(lemmas),
        "diophantine_reports_indexed": len(diophantine_reports),
    }
