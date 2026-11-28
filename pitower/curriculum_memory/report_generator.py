"""Discovery report generator producing `curriculum_memory/DISCOVERY_REPORT.md`.

Usage:
    python -m curriculum_memory.report_generator
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any

from contracts.schemas import (
    LEAN_RESULTS_DIR,
    VERDICTS_DIR,
    ObstructionEntry,
    RedteamVerdict,
    VerifiedLemmaEntry,
    load_obstructions,
    load_verdict,
    utc_now_iso,
)
from curriculum_memory.memory import (
    DEFAULT_EVOLUTION_HISTORY,
    DEFAULT_OBSTRUCTION_LOG,
    DEFAULT_REPORT_PATH,
    DEFAULT_VERIFIED_LEAN_DIR,
    DEFAULT_VERIFIED_LEMMAS,
    audit_verified_lean_dir,
    index_verified_lemmas,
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
    """Generate `curriculum_memory/DISCOVERY_REPORT.md` from all verified artifacts."""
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


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m curriculum_memory.report_generator",
        description="Generate curriculum_memory/DISCOVERY_REPORT.md",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_REPORT_PATH,
        help="Output path for the generated markdown report.",
    )
    args = parser.parse_args(argv)
    written = generate_discovery_report(output_path=args.output)
    print(f"Generated discovery report: {written}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
