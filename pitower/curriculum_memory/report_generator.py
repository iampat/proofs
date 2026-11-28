"""Discovery report generator producing `DISCOVERY_REPORT.md` (Round 1) and `ROUND2_DISCOVERY_REPORT.md` (Round 2).

Usage:
    python -m curriculum_memory.report_generator
    python -m curriculum_memory.report_generator --round2
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any

from contracts.schemas import (
    CANDIDATES_DIR,
    DIOPHANTINE_DIR,
    LEAN_RESULTS_DIR,
    VERDICTS_DIR,
    CandidateRecord,
    DiophantineReport,
    ObstructionEntry,
    RedteamVerdict,
    VerifiedLemmaEntry,
    load_candidate,
    load_obstructions,
    load_verdict,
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
    load_diophantine_reports,
    load_verified_lemmas,
    synthesize_negative_constraints,
)


def _escape_md(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ").strip()


def _fmt_num(val: Any) -> str:
    if val is None:
        return "—"
    if isinstance(val, float):
        return f"{val:.6g}"
    return str(val)


def _load_verdicts(verdicts_dir: Path) -> list[RedteamVerdict]:
    if not verdicts_dir.exists():
        return []
    verdicts: list[RedteamVerdict] = []
    for vp in sorted(verdicts_dir.glob("*.json")):
        try:
            verdicts.append(load_verdict(vp))
        except Exception:
            continue
    return verdicts


def _load_candidates(candidates_dir: Path) -> list[CandidateRecord]:
    if not candidates_dir.exists():
        return []
    candidates: list[CandidateRecord] = []
    for cp in sorted(candidates_dir.glob("*.json")):
        try:
            candidates.append(load_candidate(cp))
        except Exception:
            continue
    return candidates


def _load_history(history_path: Path) -> dict[str, Any]:
    if not history_path.exists():
        return {}
    try:
        data = json.loads(history_path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def _render_curve_table(curve: list[dict[str, Any]]) -> list[str]:
    if not curve:
        return ["_No generation curve points recorded yet._", ""]
    lines = [
        "| Gen | Best Margin | Mean Margin | Evaluated | Finite / Emitted |",
        "|---:|---:|---:|---:|---:|",
    ]
    for idx, pt in enumerate(curve):
        gen = pt.get("generation", idx)
        best = _fmt_num(pt.get("best_margin"))
        mean = _fmt_num(pt.get("mean_margin"))
        evaluated = _fmt_num(
            pt.get(
                "total_evaluated",
                pt.get("evaluated", pt.get("candidates_evaluated", pt.get("population_size"))),
            )
        )
        emitted = _fmt_num(
            pt.get("finite_count", pt.get("emitted", pt.get("emitted_count")))
        )
        lines.append(f"| {gen} | {best} | {mean} | {evaluated} | {emitted} |")
    lines.append("")
    return lines


def generate_discovery_report(
    *,
    output_path: Path | None = None,
    lemmas_path: Path | None = None,
    obstruction_log_path: Path | None = None,
    evolution_history_path: Path | None = None,
    verdicts_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    refresh_lemmas: bool = True,
) -> Path:
    """Generate `curriculum_memory/DISCOVERY_REPORT.md` from all verified artifacts (Round 1)."""
    out_path = output_path or DEFAULT_REPORT_PATH
    lem_path = lemmas_path or DEFAULT_VERIFIED_LEMMAS
    obs_path = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    hist_path = evolution_history_path or DEFAULT_EVOLUTION_HISTORY
    v_dir = verdicts_dir or VERDICTS_DIR
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    vl_dir = verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR

    if refresh_lemmas and (lr_dir.exists() or vl_dir.exists()):
        lemmas: list[VerifiedLemmaEntry] = index_verified_lemmas(
            lean_results_dir=lr_dir,
            verified_lean_dir=vl_dir,
            output_path=lem_path,
        )
    else:
        lemmas = load_verified_lemmas(lem_path)

    lean_audit = audit_verified_lean_dir(vl_dir)
    obstructions: list[ObstructionEntry] = load_obstructions(obs_path)
    constraints = synthesize_negative_constraints(log_path=obs_path)
    history = _load_history(hist_path)
    verdicts = _load_verdicts(v_dir)

    # Aggregate verdict & decoy stats
    status_counts = Counter(v.status for v in verdicts)
    decoy_family_total: Counter[str] = Counter()
    decoy_family_broke: Counter[str] = Counter()
    decoy_family_survived: Counter[str] = Counter()
    runtimes = [v.elapsed_seconds for v in verdicts]
    for v in verdicts:
        for d in v.decoy_outcomes:
            decoy_family_total[d.decoy_family] += 1
            if d.proof_broke_on_decoy:
                decoy_family_broke[d.decoy_family] += 1
            else:
                decoy_family_survived[d.decoy_family] += 1

    obs_by_cat = Counter(o.failure_category for o in obstructions)
    obs_by_track = Counter(o.track for o in obstructions)

    lines: list[str] = []
    lines.append("# PiTower Discovery Report: Investigating ${}^4\\pi = \\pi^{\\pi^{\\pi^\\pi}} \\notin \\mathbb{Z}$")
    lines.append("")
    lines.append(f"_Generated at: `{utc_now_iso()}`_")
    lines.append("")

    # 1. Executive Summary
    lines.append("## 1. Executive Summary")
    lines.append("")
    uncond_count = sum(1 for lem in lemmas if lem.unconditional)
    cond_count = sum(1 for lem in lemmas if not lem.unconditional)
    lines.append("| Metric | Value |")
    lines.append("|---|---:|")
    lines.append(f"| Machine-Verified Lean 4 Theorems (Total) | {len(lemmas)} |")
    lines.append(f"| Unconditional Lean 4 Theorems | {uncond_count} |")
    lines.append(f"| Conditional Lean 4 Theorems (Explicit `Prop` Hypotheses) | {cond_count} |")
    lines.append(
        f"| `PiTower/Verified/` Zero-`sorry`/`axiom`/`admit` Audit | "
        f"{'PASS' if lean_audit['clean'] else 'PENDING / ISSUES'} ({lean_audit['files_checked']} files) |"
    )
    lines.append(f"| Redteam Verdicts Audited | {len(verdicts)} |")
    lines.append(f"| Candidates Passed Redteam (`REDTEAM_PASSED`) | {status_counts.get('REDTEAM_PASSED', 0)} |")
    lines.append(f"| Candidates Rejected Missing $\\pi$-Identity | {status_counts.get('REJECTED_MISSING_PI_IDENTITY', 0)} |")
    lines.append(f"| Mathematical Obstructions Cataloged | {len(obstructions)} |")
    lines.append(f"| Active Synthesized Negative Constraints | {len(constraints)} |")
    lines.append("")

    # 2. Machine-Verified Lean 4 Theorems (Rungs 2-4)
    lines.append("## 2. Machine-Verified Lean 4 Theorems (Rungs 2–4)")
    lines.append("")
    if not lemmas:
        lines.append("_No verified Lean 4 theorems indexed yet._")
        lines.append("")
    else:
        lines.append("| Rung | File Path | Theorem | Kind | Explicit Hypotheses |")
        lines.append("|---:|---|---|---|---|")
        for lem in lemmas:
            kind = "Unconditional" if lem.unconditional else "Conditional"
            hyps = ", ".join(f"`{h}`" for h in lem.hypotheses) if lem.hypotheses else "_None_"
            lines.append(
                f"| {lem.rung} | `formal_lean/{_escape_md(lem.module_path)}` | "
                f"`{_escape_md(lem.theorem_name)}` | {kind} | {hyps} |"
            )
        lines.append("")
        lines.append("### Formal Theorem Signatures")
        lines.append("")
        for lem in lemmas:
            hyps_str = ", ".join(lem.hypotheses) if lem.hypotheses else "None (unconditional)"
            lines.append(f"- **`{lem.theorem_name}`** (Rung {lem.rung}, `formal_lean/{lem.module_path}`)")
            lines.append(f"  - Hypotheses: {hyps_str}")
            lines.append("  ```lean")
            lines.append(f"  {lem.statement_summary}")
            lines.append("  ```")
        lines.append("")

    # 3. Empirical Evolutionary Curves (Rung 1 & Rung 4)
    lines.append("## 3. Empirical Evolutionary Curves (Rung 1 & Rung 4)")
    lines.append("")

    rung1_hist = history.get("rung1")
    lines.append("### 3.1 Rung 1 Calibration Curve ($^2\\pi$ & $^3\\pi$)")
    lines.append("")
    if isinstance(rung1_hist, dict):
        lines.append(
            f"- Recorded at: `{rung1_hist.get('recorded_at', '—')}` | "
            f"Baseline `tet2`/`tet3` proof: `{'PASS' if rung1_hist.get('tet3_baseline_ok') else 'FAIL'}` | "
            f"Candidates evaluated: `{rung1_hist.get('candidates_evaluated', 0)}` | "
            f"Passed: `{rung1_hist.get('candidates_passed', 0)}` | "
            f"Rejected: `{rung1_hist.get('candidates_rejected', 0)}`"
        )
        lines.append("")
        lines.extend(_render_curve_table(rung1_hist.get("curve", [])))
    else:
        lines.append("_No Rung 1 evolutionary calibration run recorded yet._")
        lines.append("")

    rung4_batches = history.get("rung4_batches", [])
    lines.append("### 3.2 Rung 4 Open Discovery Batches ($^4\\pi$)")
    lines.append("")
    if not rung4_batches:
        lines.append("_No Rung 4 evolutionary batches recorded yet._")
        lines.append("")
    else:
        for idx, batch in enumerate(rung4_batches, start=1):
            lines.append(
                f"#### Batch {idx}: `{batch.get('batch_id', f'batch_{idx}')}` "
                f"(Generations: {batch.get('generations_executed', 0)}, "
                f"Negative Constraints Fed: {batch.get('negative_constraints_count', 0)})"
            )
            lines.append("")
            lines.append(
                f"- Recorded at: `{batch.get('recorded_at', '—')}` | "
                f"Candidates evaluated: `{batch.get('candidates_evaluated', 0)}` | "
                f"Passed redteam: `{batch.get('candidates_passed', 0)}` | "
                f"Rejected: `{batch.get('candidates_rejected', 0)}` | "
                f"Obstructions logged: `{batch.get('obstructions_logged', 0)}`"
            )
            lines.append("")
            lines.extend(_render_curve_table(batch.get("curve", [])))

    # 4. Decoy-Gate & 500-Digit Interval Audit Statistics
    lines.append("## 4. Fake-$\\pi$ Decoy-Gate & 500-Digit Interval Audit Statistics")
    lines.append("")
    if not verdicts:
        lines.append("_No Redteam verdicts recorded yet._")
        lines.append("")
    else:
        mean_rt = sum(runtimes) / len(runtimes) if runtimes else 0.0
        max_rt = max(runtimes) if runtimes else 0.0
        lines.append(
            f"- Total verdicts: **{len(verdicts)}** | "
            f"Mean runtime: **{mean_rt:.3f}s** | Max runtime: **{max_rt:.3f}s** (SLA: `< 5.0s`)"
        )
        lines.append("")
        lines.append("### Verdict Breakdown")
        lines.append("")
        lines.append("| Verdict Status | Count |")
        lines.append("|---|---:|")
        for status in (
            "REDTEAM_PASSED",
            "REJECTED_MISSING_PI_IDENTITY",
            "REJECTED_INTERVAL_FAILURE",
            "REJECTED_ZERO_ESTIMATE",
            "REJECTED_MALFORMED",
        ):
            lines.append(f"| `{status}` | {status_counts.get(status, 0)} |")
        lines.append("")

        if decoy_family_total:
            lines.append("### Decoy Family Audit Breakdown")
            lines.append("")
            lines.append("| Decoy Family | Substitutions | Proof Broke (Expected) | Proof Survived (Caught!) |")
            lines.append("|---|---:|---:|---:|")
            for fam in sorted(decoy_family_total.keys()):
                lines.append(
                    f"| `{fam}` | {decoy_family_total[fam]} | "
                    f"{decoy_family_broke[fam]} | {decoy_family_survived[fam]} |"
                )
            lines.append("")

    # 5. Catalog of Mathematical Obstructions
    lines.append("## 5. Catalog of Mathematical Obstructions Mapped")
    lines.append("")
    if not obstructions:
        lines.append("_No obstructions logged in `curriculum_memory/obstruction_log.jsonl` yet._")
        lines.append("")
    else:
        lines.append("### 5.1 Obstruction Distribution")
        lines.append("")
        lines.append("| Failure Category | Count |")
        lines.append("|---|---:|")
        for cat, cnt in sorted(obs_by_cat.items()):
            lines.append(f"| `{cat}` | {cnt} |")
        lines.append("")
        lines.append("| Search Track | Count |")
        lines.append("|---|---:|")
        for trk, cnt in sorted(obs_by_track.items()):
            lines.append(f"| `{trk}` | {cnt} |")
        lines.append("")

        lines.append("### 5.2 Active Synthesized Negative Constraints")
        lines.append("")
        for c in constraints:
            lines.append(f"- {c}")
        lines.append("")

        lines.append("### 5.3 Detailed Obstruction Log")
        lines.append("")
        lines.append("| Entry ID | Candidate | Rung | Track | Category | Margin | Asymptotic / Decoy Detail |")
        lines.append("|---|---|---:|---|---|---:|---|")
        for o in obstructions:
            detail_short = _escape_md(o.asymptotic_detail)
            if len(detail_short) > 180:
                detail_short = detail_short[:177] + "..."
            lines.append(
                f"| `{_escape_md(o.entry_id)}` | `{_escape_md(o.candidate_id)}` | {o.rung} | "
                f"`{o.track}` | `{o.failure_category}` | {_fmt_num(o.margin)} | {detail_short} |"
            )
        lines.append("")

    # 6. Verification Gates
    lines.append("## 6. Mandatory Acceptance Gates")
    lines.append("")
    lines.append("```bash")
    lines.append("pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ -v")
    lines.append("python -m redteam_filter.self_test")
    lines.append("(cd formal_lean && lake build)")
    lines.append('! grep -rnE "\\b(sorry|axiom|admit)\\b" formal_lean/PiTower/Verified/')
    lines.append("```")
    lines.append("")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines), encoding="utf-8")
    return out_path


def generate_round2_report(
    *,
    output_path: Path | None = None,
    lemmas_path: Path | None = None,
    obstruction_log_path: Path | None = None,
    evolution_history_path: Path | None = None,
    candidates_dir: Path | None = None,
    verdicts_dir: Path | None = None,
    lean_results_dir: Path | None = None,
    verified_lean_dir: Path | None = None,
    diophantine_dir: Path | None = None,
    refresh_lemmas: bool = True,
) -> Path:
    """Generate `curriculum_memory/ROUND2_DISCOVERY_REPORT.md` covering the Rung 1–8 Frontier Map."""
    out_path = output_path or DEFAULT_ROUND2_REPORT_PATH
    lem_path = lemmas_path or DEFAULT_VERIFIED_LEMMAS
    obs_path = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    hist_path = evolution_history_path or DEFAULT_EVOLUTION_HISTORY
    c_dir = candidates_dir or CANDIDATES_DIR
    v_dir = verdicts_dir or VERDICTS_DIR
    lr_dir = lean_results_dir or LEAN_RESULTS_DIR
    vl_dir = verified_lean_dir or DEFAULT_VERIFIED_LEAN_DIR
    d_dir = diophantine_dir or DIOPHANTINE_DIR

    if refresh_lemmas and (lr_dir.exists() or vl_dir.exists()):
        lemmas: list[VerifiedLemmaEntry] = index_verified_lemmas(
            lean_results_dir=lr_dir,
            verified_lean_dir=vl_dir,
            output_path=lem_path,
        )
    else:
        lemmas = load_verified_lemmas(lem_path)

    lean_audit = audit_verified_lean_dir(vl_dir)
    obstructions: list[ObstructionEntry] = load_obstructions(obs_path)
    constraints = synthesize_negative_constraints(log_path=obs_path)
    history = _load_history(hist_path)
    candidates = _load_candidates(c_dir)
    verdicts = _load_verdicts(v_dir)
    diophantine_reports: list[DiophantineReport] = load_diophantine_reports(d_dir)

    uncond_count = sum(1 for lem in lemmas if lem.unconditional)
    cond_count = sum(1 for lem in lemmas if not lem.unconditional)
    r1_lemmas = [lem for lem in lemmas if lem.rung <= 4]
    r2_lemmas = [lem for lem in lemmas if lem.rung >= 5]

    status_counts = Counter(v.status for v in verdicts)
    decoy_family_total: Counter[str] = Counter()
    decoy_family_broke: Counter[str] = Counter()
    decoy_family_survived: Counter[str] = Counter()
    precision_counts: Counter[int] = Counter()
    runtimes = [v.elapsed_seconds for v in verdicts]
    for v in verdicts:
        precision_counts[v.interval_audit.precision_dps] += 1
        for d in v.decoy_outcomes:
            decoy_family_total[d.decoy_family] += 1
            if d.proof_broke_on_decoy:
                decoy_family_broke[d.decoy_family] += 1
            else:
                decoy_family_survived[d.decoy_family] += 1

    obs_by_cat = Counter(o.failure_category for o in obstructions)
    obs_by_track = Counter(o.track for o in obstructions)
    obs_by_rung = Counter(o.rung for o in obstructions)

    ast_candidates = [c for c in candidates if c.synthesized_program_source]
    branch_pinned_candidates = [c for c in candidates if c.branch_pinning_condition]

    lines: list[str] = []
    lines.append(
        "# PiTower Round 2 Discovery Report: Complete Rung 1–8 Frontier Map for ${}^4\\pi = \\pi^{\\pi^{\\pi^\\pi}} \\notin \\mathbb{Z}$"
    )
    lines.append("")
    lines.append(f"_Generated at: `{utc_now_iso()}`_")
    lines.append("")

    # 1. Executive Summary & Rung 1-8 Frontier Map
    lines.append("## 1. Executive Summary & Rung 1–8 Frontier Map")
    lines.append("")
    lines.append("| Metric | Value |")
    lines.append("|---|---:|")
    lines.append(f"| Machine-Verified Lean 4 Theorems (Rungs 2–8 Total) | {len(lemmas)} |")
    lines.append(f"| Unconditional Lean 4 Theorems | {uncond_count} |")
    lines.append(f"| Conditional Lean 4 Theorems (Explicit `Prop` Hypotheses) | {cond_count} |")
    lines.append(f"| Round 1 Lean 4 Theorems (Rungs 2–4) | {len(r1_lemmas)} |")
    lines.append(f"| Round 2 New Lean 4 Theorems (Rungs 5–8) | {len(r2_lemmas)} |")
    lines.append(
        f"| `PiTower/Verified/` Zero-Forbidden-Token Audit (`sorry`/`axiom`/`admit`/`unsafe`/`native_decide`/`implemented_by`) | "
        f"{'PASS' if lean_audit['clean'] else 'PENDING / ISSUES'} ({lean_audit['files_checked']} files) |"
    )
    lines.append(f"| Total Candidate Witnesses & Reductions Emitted | {len(candidates)} |")
    lines.append(f"| Synthesized Executable AST Proof-Kernel Candidates | {len(ast_candidates)} |")
    lines.append(f"| Explicit Branch-Pinned Candidates (`3 < x < 4`) | {len(branch_pinned_candidates)} |")
    lines.append(f"| Redteam Verdicts Audited | {len(verdicts)} |")
    lines.append(f"| Candidates Passed Redteam (`REDTEAM_PASSED`) | {status_counts.get('REDTEAM_PASSED', 0)} |")
    lines.append(
        f"| Rejected Missing $\\pi$-Identity (`REJECTED_MISSING_PI_IDENTITY`) | "
        f"{status_counts.get('REJECTED_MISSING_PI_IDENTITY', 0)} |"
    )
    lines.append(
        f"| Rejected Ambiguous $(2k+1)\\pi$ Branch (`REJECTED_AMBIGUOUS_PERIOD_BRANCH`) | "
        f"{status_counts.get('REJECTED_AMBIGUOUS_PERIOD_BRANCH', 0)} |"
    )
    lines.append(
        f"| Rejected Sandbox Timeout (`REJECTED_SANDBOX_TIMEOUT`) | "
        f"{status_counts.get('REJECTED_SANDBOX_TIMEOUT', 0)} |"
    )
    lines.append(f"| High-Precision Diophantine & PSLQ Reports Indexed | {len(diophantine_reports)} |")
    lines.append(f"| Mathematical Obstructions Cataloged (Append-Only JSONL) | {len(obstructions)} |")
    lines.append(f"| Active Synthesized Negative-Constraint Groups | {len(constraints)} |")
    lines.append("")

    lines.append("### 1.1 Rung 1–8 Curriculum Frontier Map")
    lines.append("")
    lines.append("| Rung | Track / Domain | Core Mathematical Frontier Deliverable | Verified Lean Theorems | Obstructions Logged |")
    lines.append("|---:|---|---|---:|---:|")
    lemmas_by_rung = Counter(lem.rung for lem in lemmas)
    rung_descriptions = [
        (1, "Calibration (`mpmath.iv`)", "$36 < {}^2\\pi < 37$ and $1340164183006357435 < {}^3\\pi < 1340164183006357436$ at 500 dps"),
        (2, "Unconditional Consecutive Exclusion", "$\\forall n,\\; \\neg({}^n\\pi \\in \\mathbb{Z} \\wedge {}^{n+1}\\pi \\in \\mathbb{Z})$ & `Transcendental ℚ Real.pi`"),
        (3, "Full Schanuel Reduction", "`SchanuelConjecture` $\\Rightarrow$ `Transcendental ℚ (tetration Real.pi 4)` $\\Rightarrow {}^4\\pi \\notin \\mathbb{Z}$"),
        (4, "Bounded Open Discovery (Round 1)", "`TowerSchanuelUpTo4`, single-step `SchanuelAtPiTower 4`, $3^{3^{27}} < N$, `Irrational ({}^3\\pi)`"),
        (5, "Track I: Unconditional Lean 4 Closure (Gold Milestone)", "Kernel-checked Taylor/Machin bounds (`tet2_pi_not_int`, `tet3_pi_not_int`, `tet4_pi_decimal_digit_bounds`), General Hermite–Lindemann & Full Unconditional Gelfond–Schneider (`gelfond_schneider_complex`, `exists_transcendental_tet2_eq_two`, `transcendental_exp_pi`)"),
        (6, "Track II: Minimal Hypothesis Lattice & Obstruction Theory", "`LinearIndependent` downgrade, $(\\pi, {}^5\\pi)$ collapse, 2/3-tuple Schanuel, ultra-close super-root & $(2k+1)\\pi$ meta-theorems, Dim-5 sharpness & Matrix Vacuum"),
        (7, "Tracks III & IV: MAP-Elites AST Synthesis & Deep Diophantine Lab", "Executable SymPy/mpmath proof-kernel synthesis (`x`-parameterized + branch-pinned) & 25k–50k-digit CF / 2,000-dps PSLQ certificates"),
        (8, "Track V: Moonshot Beyond $e^{i\\pi}=-1$", "Nesterenko modular algebra $\\mathbb{Q}(\\pi, e^\\pi, \\Gamma(1/4))$ (`transcendental_modular_nome_q`, `nesterenko_modular_lift_implies_not_int_tet4`) & proved `nesterenko_modular_decoupling_obstruction` ($\\mathrm{trdeg} \\le 3 < 4$)"),
    ]
    for r_num, r_track, r_desc in rung_descriptions:
        lines.append(
            f"| {r_num} | {r_track} | {r_desc} | {lemmas_by_rung.get(r_num, 0)} | {obs_by_rung.get(r_num, 0)} |"
        )
    lines.append("")

    # 2. Machine-Verified Lean 4 Theorems (Rungs 2-8)
    lines.append("## 2. Machine-Verified Lean 4 Theorems (Rungs 2–8)")
    lines.append("")
    if not lemmas:
        lines.append("_No verified Lean 4 theorems indexed yet._")
        lines.append("")
    else:
        lines.append("| Rung | File Path | Theorem | Kind | Explicit Hypotheses |")
        lines.append("|---:|---|---|---|---|")
        for lem in lemmas:
            kind = "Unconditional" if lem.unconditional else "Conditional"
            hyps = ", ".join(f"`{h}`" for h in lem.hypotheses) if lem.hypotheses else "_None_"
            lines.append(
                f"| {lem.rung} | `formal_lean/{_escape_md(lem.module_path)}` | "
                f"`{_escape_md(lem.theorem_name)}` | {kind} | {hyps} |"
            )
        lines.append("")

        # Highlight Round 2 Rung 5 & Rung 6 modules specifically
        r5_only = [lem for lem in lemmas if lem.rung == 5]
        if r5_only:
            lines.append("### 2.1 Track I (Rung 5): Unconditional Interval & Transcendence Closure")
            lines.append("")
            for lem in r5_only:
                hyps_str = ", ".join(lem.hypotheses) if lem.hypotheses else "None (unconditional)"
                lines.append(f"- **`{lem.theorem_name}`** (`formal_lean/{lem.module_path}`) — Hypotheses: {hyps_str}")
                lines.append("  ```lean")
                lines.append(f"  {lem.statement_summary}")
                lines.append("  ```")
            lines.append("")

        r6_only = [lem for lem in lemmas if lem.rung == 6]
        if r6_only:
            lines.append("### 2.2 Track II (Rung 6): Minimal Hypothesis Lattice & Formal Obstruction Meta-Theorems")
            lines.append("")
            for lem in r6_only:
                hyps_str = ", ".join(lem.hypotheses) if lem.hypotheses else "None (unconditional)"
                lines.append(f"- **`{lem.theorem_name}`** (`formal_lean/{lem.module_path}`) — Hypotheses: {hyps_str}")
                lines.append("  ```lean")
                lines.append(f"  {lem.statement_summary}")
                lines.append("  ```")
            lines.append("")

        r78_only = [lem for lem in lemmas if lem.rung >= 7]
        if r78_only:
            lines.append("### 2.3 Track V (Rung 8): Nesterenko Modular Reductions & Formal Decoupling Obstructions")
            lines.append("")
            for lem in r78_only:
                hyps_str = ", ".join(lem.hypotheses) if lem.hypotheses else "None (unconditional)"
                lines.append(f"- **`{lem.theorem_name}`** (`formal_lean/{lem.module_path}`) — Hypotheses: {hyps_str}")
                lines.append("  ```lean")
                lines.append(f"  {lem.statement_summary}")
                lines.append("  ```")
            lines.append("")

        sig_sub_idx = 4 if r78_only else 3
        lines.append(f"### 2.{sig_sub_idx} Complete Formal Theorem Signatures (Rungs 2–8)")
        lines.append("")
        for lem in lemmas:
            hyps_str = ", ".join(lem.hypotheses) if lem.hypotheses else "None (unconditional)"
            lines.append(f"- **`{lem.theorem_name}`** (Rung {lem.rung}, `formal_lean/{lem.module_path}`)")
            lines.append(f"  - Hypotheses: {hyps_str}")
            lines.append("  ```lean")
            lines.append(f"  {lem.statement_summary}")
            lines.append("  ```")
        lines.append("")

    # 3. Track IV (Rung 7): High-Precision Diophantine & PSLQ Laboratory
    lines.append("## 3. Track IV (Rung 7): 25,000–50,000-Digit Diophantine & 2,000-dps PSLQ Laboratory")
    lines.append("")
    if not diophantine_reports:
        lines.append("_No Diophantine/PSLQ reports indexed in `contracts/diophantine/` yet._")
        lines.append("")
    else:
        lines.append("| Report ID | Experiment Type | Precision (dps) | Target Quantity | Certified Lower Bound | Summary |")
        lines.append("|---|---|---:|---|---|---|")
        for rep in diophantine_reports:
            lines.append(
                f"| `{_escape_md(rep.report_id)}` | `{rep.experiment_type}` | {rep.precision_dps} | "
                f"`{_escape_md(rep.target_quantity)}` | `{_escape_md(rep.certified_norm_lower_bound or '—')}` | "
                f"{_escape_md(rep.summary)} |"
            )
        lines.append("")

        for rep in diophantine_reports:
            lines.append(f"### 3.{diophantine_reports.index(rep) + 1} Report `{rep.report_id}` (`{rep.experiment_type}`)")
            lines.append("")
            lines.append(f"- **Target Quantity:** `{rep.target_quantity}` | **Precision:** `{rep.precision_dps}` dps")
            if rep.certified_norm_lower_bound:
                lines.append(f"- **Certified Lower Bound:** `{rep.certified_norm_lower_bound}`")
            lines.append(f"- **Summary:** {rep.summary}")
            if rep.metrics:
                lines.append("- **Key Metrics:**")
                for mk, mv in sorted(rep.metrics.items()):
                    if isinstance(mv, (int, float, str, bool)):
                        lines.append(f"  - `{mk}`: `{_fmt_num(mv)}`")
                    else:
                        val_str = json.dumps(mv, sort_keys=True)
                        if len(val_str) > 220:
                            val_str = val_str[:217] + "..."
                        lines.append(f"  - `{mk}`: `{val_str}`")
            lines.append("")
            if rep.top_convergents:
                lines.append("#### Top Convergents / Partial Quotient Spikes")
                lines.append("")
                sample_keys = list(rep.top_convergents[0].keys())[:6]
                header_row = "| " + " | ".join(f"`{_escape_md(str(k))}`" for k in sample_keys) + " |"
                sep_row = "|" + "|".join("---" for _ in sample_keys) + "|"
                lines.append(header_row)
                lines.append(sep_row)
                for conv in rep.top_convergents[:15]:
                    row_vals = [_escape_md(_fmt_num(conv.get(k))) for k in sample_keys]
                    lines.append("| " + " | ".join(row_vals) + " |")
                lines.append("")

    # 4. Track III & V: MAP-Elites AST Synthesis & Evolutionary Curves (Rungs 1, 4, 7, 8)
    lines.append("## 4. Tracks III & V: MAP-Elites AST Synthesis & Evolutionary Curves (Rungs 1, 4, 7, 8)")
    lines.append("")

    rung1_hist = history.get("rung1")
    lines.append("### 4.1 Rung 1 Calibration Curve ($^2\\pi$ & $^3\\pi$)")
    lines.append("")
    if isinstance(rung1_hist, dict):
        lines.append(
            f"- Recorded at: `{rung1_hist.get('recorded_at', '—')}` | "
            f"Baseline `tet2`/`tet3` proof: `{'PASS' if rung1_hist.get('tet3_baseline_ok') else 'FAIL'}` | "
            f"Candidates evaluated: `{rung1_hist.get('candidates_evaluated', 0)}` | "
            f"Passed: `{rung1_hist.get('candidates_passed', 0)}` | "
            f"Rejected: `{rung1_hist.get('candidates_rejected', 0)}`"
        )
        lines.append("")
        lines.extend(_render_curve_table(rung1_hist.get("curve", [])))
    else:
        lines.append("_No Rung 1 calibration run recorded yet._")
        lines.append("")

    rung4_batches = history.get("rung4_batches", [])
    lines.append("### 4.2 Rung 4 Open Discovery Batches (Round 1 Baseline)")
    lines.append("")
    if not rung4_batches:
        lines.append("_No Rung 4 batches recorded yet._")
        lines.append("")
    else:
        for idx, batch in enumerate(rung4_batches, start=1):
            lines.append(
                f"#### Rung 4 Batch {idx}: `{batch.get('batch_id', f'r4_batch_{idx}')}` "
                f"(Generations: {batch.get('generations_executed', 0)}, "
                f"Negative Constraints Fed: {batch.get('negative_constraints_count', 0)})"
            )
            lines.append("")
            lines.append(
                f"- Candidates evaluated: `{batch.get('candidates_evaluated', 0)}` | "
                f"Passed redteam: `{batch.get('candidates_passed', 0)}` | "
                f"Rejected: `{batch.get('candidates_rejected', 0)}` | "
                f"Obstructions logged: `{batch.get('obstructions_logged', 0)}`"
            )
            lines.append("")
            lines.extend(_render_curve_table(batch.get("curve", [])))

    rung7_batches = history.get("rung7_batches", [])
    lines.append("### 4.3 Rung 7 Open-Ended AST Witness Synthesis Batches (Track III)")
    lines.append("")
    if not rung7_batches:
        lines.append("_No Rung 7 AST synthesis batches recorded in `evolution_history.json` yet._")
        lines.append("")
    else:
        for idx, batch in enumerate(rung7_batches, start=1):
            lines.append(
                f"#### Rung 7 Batch {idx}: `{batch.get('batch_id', f'r7_batch_{idx}')}` "
                f"(Generations: {batch.get('generations_executed', 0)}, "
                f"Negative Constraints Fed: {batch.get('negative_constraints_count', 0)})"
            )
            lines.append("")
            lines.append(
                f"- Recorded at: `{batch.get('recorded_at', '—')}` | "
                f"Candidates evaluated: `{batch.get('candidates_evaluated', 0)}` | "
                f"Passed redteam: `{batch.get('candidates_passed', 0)}` | "
                f"Rejected: `{batch.get('candidates_rejected', 0)}` | "
                f"Obstructions logged: `{batch.get('obstructions_logged', 0)}`"
            )
            lines.append("")
            lines.extend(_render_curve_table(batch.get("curve", [])))

    rung8_batches = history.get("rung8_batches", [])
    lines.append("### 4.4 Rung 8 Track V Nesterenko Modular Moonshot Batches")
    lines.append("")
    if not rung8_batches:
        lines.append("_No Rung 8 Track V batches recorded in `evolution_history.json` yet._")
        lines.append("")
    else:
        for idx, batch in enumerate(rung8_batches, start=1):
            lines.append(
                f"#### Rung 8 Batch {idx}: `{batch.get('batch_id', f'r8_batch_{idx}')}` "
                f"(Generations: {batch.get('generations_executed', 0)}, "
                f"Negative Constraints Fed: {batch.get('negative_constraints_count', 0)})"
            )
            lines.append("")
            lines.append(
                f"- Recorded at: `{batch.get('recorded_at', '—')}` | "
                f"Candidates evaluated: `{batch.get('candidates_evaluated', 0)}` | "
                f"Passed redteam: `{batch.get('candidates_passed', 0)}` | "
                f"Rejected: `{batch.get('candidates_rejected', 0)}` | "
                f"Obstructions logged: `{batch.get('obstructions_logged', 0)}`"
            )
            lines.append("")
            lines.extend(_render_curve_table(batch.get("curve", [])))

    if ast_candidates:
        lines.append("### 4.5 Synthesized Round 2 AST Proof-Kernel Candidates")
        lines.append("")
        lines.append("| Candidate ID | Rung | Track | Target | $\\pi$-Identity Family | Branch Pin | Margin | Lean Hint |")
        lines.append("|---|---:|---|---|---|---|---:|---|")
        for c in ast_candidates:
            lines.append(
                f"| `{_escape_md(c.candidate_id)}` | {c.rung} | `{c.track}` | `{c.target}` | "
                f"`{_escape_md(c.pi_identity_family or c.pi_identity.identity_name)}` | "
                f"`{_escape_md(c.branch_pinning_condition or '—')}` | "
                f"{_fmt_num(c.fitness.margin)} | `{_escape_md(c.lean_statement_hint or '—')}` |"
            )
        lines.append("")

    # 5. Hardened 18-Decoy Gate & 2,000-dps Interval Audit Statistics
    lines.append("## 5. Hardened 18-Decoy Gate, $(2k+1)\\pi$ Branch-Pinning & 2,000-dps Interval Audit Statistics")
    lines.append("")
    if not verdicts:
        lines.append("_No Redteam verdicts recorded yet._")
        lines.append("")
    else:
        mean_rt = sum(runtimes) / len(runtimes) if runtimes else 0.0
        max_rt = max(runtimes) if runtimes else 0.0
        prec_summary = ", ".join(f"{dps} dps: {cnt}" for dps, cnt in sorted(precision_counts.items()))
        lines.append(
            f"- Total verdicts: **{len(verdicts)}** | "
            f"Mean runtime: **{mean_rt:.3f}s** | Max runtime: **{max_rt:.3f}s** (SLA: `< 5.0s`) | "
            f"Interval precisions: `{prec_summary}`"
        )
        lines.append("")
        lines.append("### 5.1 Verdict Breakdown")
        lines.append("")
        lines.append("| Verdict Status | Count |")
        lines.append("|---|---:|")
        for status in (
            "REDTEAM_PASSED",
            "REJECTED_MISSING_PI_IDENTITY",
            "REJECTED_AMBIGUOUS_PERIOD_BRANCH",
            "REJECTED_INTERVAL_FAILURE",
            "REJECTED_ZERO_ESTIMATE",
            "REJECTED_SANDBOX_TIMEOUT",
            "REJECTED_MALFORMED",
        ):
            lines.append(f"| `{status}` | {status_counts.get(status, 0)} |")
        lines.append("")

        if decoy_family_total:
            lines.append("### 5.2 Hardened 18-Decoy Suite Audit Breakdown")
            lines.append("")
            lines.append("| Decoy Family | Substitutions | Proof Broke (Expected) | Proof Survived (Caught!) |")
            lines.append("|---|---:|---:|---:|")
            for fam in sorted(decoy_family_total.keys()):
                lines.append(
                    f"| `{fam}` | {decoy_family_total[fam]} | "
                    f"{decoy_family_broke[fam]} | {decoy_family_survived[fam]} |"
                )
            lines.append("")

    # 6. Complete Catalog of Mathematical Obstructions
    lines.append("## 6. Complete Catalog of Mathematical Obstructions Mapped (Round 1 + Round 2)")
    lines.append("")
    if not obstructions:
        lines.append("_No obstructions logged in `curriculum_memory/obstruction_log.jsonl` yet._")
        lines.append("")
    else:
        lines.append("### 6.1 Obstruction Distribution")
        lines.append("")
        lines.append("| Failure Category | Count |")
        lines.append("|---|---:|")
        for cat, cnt in sorted(obs_by_cat.items()):
            lines.append(f"| `{cat}` | {cnt} |")
        lines.append("")
        lines.append("| Search Track | Count |")
        lines.append("|---|---:|")
        for trk, cnt in sorted(obs_by_track.items()):
            lines.append(f"| `{trk}` | {cnt} |")
        lines.append("")

        lines.append("### 6.2 Active Synthesized Negative Constraints")
        lines.append("")
        for c in constraints:
            lines.append(f"- {c}")
        lines.append("")

        lines.append("### 6.3 Detailed Append-Only Obstruction Log")
        lines.append("")
        lines.append("| Entry ID | Candidate | Rung | Track | Category | Margin | Asymptotic / Decoy Detail |")
        lines.append("|---|---|---:|---|---|---:|---|")
        for o in obstructions:
            detail_short = _escape_md(o.asymptotic_detail)
            if len(detail_short) > 180:
                detail_short = detail_short[:177] + "..."
            lines.append(
                f"| `{_escape_md(o.entry_id)}` | `{_escape_md(o.candidate_id)}` | {o.rung} | "
                f"`{o.track}` | `{o.failure_category}` | {_fmt_num(o.margin)} | {detail_short} |"
            )
        lines.append("")

    # 7. Mandatory Round 2 Acceptance Gates
    lines.append("## 7. Mandatory Round 2 Acceptance Gates")
    lines.append("")
    lines.append("```bash")
    lines.append("pytest witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ -v")
    lines.append("python -m redteam_filter.self_test")
    lines.append("(cd formal_lean && lake build)")
    lines.append('! grep -rnE "\\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\\b" formal_lean/PiTower/Verified/')
    lines.append("```")
    lines.append("")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines), encoding="utf-8")
    return out_path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m curriculum_memory.report_generator",
        description="Generate DISCOVERY_REPORT.md and/or ROUND2_DISCOVERY_REPORT.md",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Output path for the generated markdown report.",
    )
    parser.add_argument(
        "--round2",
        action="store_true",
        help="Generate curriculum_memory/ROUND2_DISCOVERY_REPORT.md covering Rungs 1-8.",
    )
    args = parser.parse_args(argv)
    if args.round2 or (args.output and args.output.name == "ROUND2_DISCOVERY_REPORT.md"):
        out = args.output or DEFAULT_ROUND2_REPORT_PATH
        written = generate_round2_report(output_path=out)
        print(f"Generated Round 2 discovery report: {written}")
    else:
        out = args.output or DEFAULT_REPORT_PATH
        written = generate_discovery_report(output_path=out)
        print(f"Generated discovery report: {written}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
