"""Combined deterministic PiTower Redteam Gatekeeper (< 5s per candidate).

Combines:
  1. Fake-pi decoy substitution & odd-multiple branch-pinning gate (redteam_filter.decoy_bases)
  2. Safe isolated subprocess sandbox gate for synthesized kernels (redteam_filter.sandbox_gate)
  3. 500–2000 digit mpmath.iv interval fuzzer & zero-estimate auditor (redteam_filter.interval_audit)

Persists schema-validated RedteamVerdict JSON files to contracts/verdicts/<candidate_id>.json.
"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

from contracts.schemas import (
    CANDIDATES_DIR,
    VERDICTS_DIR,
    CandidateRecord,
    IntervalAuditOutcome,
    RedteamVerdict,
    VerdictStatus,
    load_candidate,
    save_verdict,
)
from redteam_filter.decoy_bases import evaluate_decoy_gate, get_decoy_suite
from redteam_filter.interval_audit import (
    audit_intervals,
    has_zero_estimate_violation,
    resolve_precision_dps,
)
from redteam_filter.sandbox_gate import DEFAULT_SANDBOX_TIMEOUT_SECONDS, run_sandbox_gate


def evaluate_candidate(
    candidate: CandidateRecord,
    *,
    save: bool = True,
    verdicts_dir: Path | None = None,
    precision_dps: int | None = None,
    sandbox_timeout: float = DEFAULT_SANDBOX_TIMEOUT_SECONDS,
) -> RedteamVerdict:
    """Run the full deterministic redteam gatekeeper on a CandidateRecord."""
    t0 = time.perf_counter()
    resolved_dps = resolve_precision_dps(candidate, requested_dps=precision_dps)

    # 1. If candidate includes synthesized_program_source, run AST + isolated subprocess sandbox first
    sandbox_res = None
    if candidate.synthesized_program_source is not None and candidate.synthesized_program_source.strip():
        sandbox_res = run_sandbox_gate(
            candidate,
            decoys=get_decoy_suite(),
            precision_dps=resolved_dps,
            timeout_seconds=sandbox_timeout,
        )
        if not sandbox_res.passed and sandbox_res.status in ("REJECTED_SANDBOX_TIMEOUT", "REJECTED_MALFORMED"):
            elapsed = round(time.perf_counter() - t0, 6)
            verdict = RedteamVerdict(
                candidate_id=candidate.candidate_id,
                status=sandbox_res.status,
                decoy_gate_passed=False,
                decoy_outcomes=[],
                interval_audit=IntervalAuditOutcome(
                    precision_dps=resolved_dps,
                    all_passed=False,
                    checks_run=0,
                    failures=[
                        {
                            "check_name": "sandbox_gate",
                            "failure_type": sandbox_res.status,
                            "reason": sandbox_res.failure_mode or "",
                        }
                    ],
                    summary=sandbox_res.failure_mode or sandbox_res.status,
                ),
                failure_mode=sandbox_res.failure_mode,
                counterexample_trace=sandbox_res.counterexample_trace,
                elapsed_seconds=elapsed,
            )
            if save:
                save_verdict(verdict, directory=verdicts_dir or VERDICTS_DIR)
            return verdict

    # 2. Fake-pi decoy + odd-multiple branch-pinning gate
    decoy_passed, decoy_outcomes, decoy_failure_mode, decoy_trace = evaluate_decoy_gate(candidate)

    # 3. High-precision (500–2000 dps) interval fuzzer & zero-estimate audit
    interval_outcome = audit_intervals(candidate, precision_dps=resolved_dps)

    status: VerdictStatus
    failure_mode: str | None = None
    counterexample_trace: str | None = None
    final_decoy_passed = decoy_passed

    if not decoy_passed:
        if decoy_failure_mode and decoy_failure_mode.startswith("AMBIGUOUS_PERIOD_BRANCH"):
            status = "REJECTED_AMBIGUOUS_PERIOD_BRANCH"
        else:
            status = "REJECTED_MISSING_PI_IDENTITY"
        failure_mode = decoy_failure_mode or "MISSING_PI_IDENTITY"
        counterexample_trace = decoy_trace
    elif sandbox_res is not None and not sandbox_res.passed:
        status = sandbox_res.status
        final_decoy_passed = False
        failure_mode = sandbox_res.failure_mode
        counterexample_trace = sandbox_res.counterexample_trace
    elif has_zero_estimate_violation(candidate):
        status = "REJECTED_ZERO_ESTIMATE"
        failure_mode = (
            "ZERO_ESTIMATE_FAILURE: auxiliary construction vanished identically "
            "without a non-vanishing certificate."
        )
        counterexample_trace = interval_outcome.summary
    elif not interval_outcome.all_passed:
        status = "REJECTED_INTERVAL_FAILURE"
        first_fail = interval_outcome.failures[0] if interval_outcome.failures else {}
        failure_mode = (
            f"INTERVAL_VIOLATION at {resolved_dps} dps on check "
            f"'{first_fail.get('check_name', 'unknown')}': {first_fail.get('reason', '')}"
        )
        trace_lines = [
            f"REJECTED_INTERVAL_FAILURE for candidate '{candidate.candidate_id}' "
            f"at {resolved_dps} dps:",
        ]
        for fail in interval_outcome.failures:
            trace_lines.append(
                f"  - [{fail.get('failure_type')}] {fail.get('check_name')}: "
                f"{fail.get('lhs_expr', '')} {fail.get('relation', '')} {fail.get('rhs_expr', '')} "
                f"params={fail.get('parameters', {})} -> {fail.get('reason', '')}"
            )
        counterexample_trace = "\n".join(trace_lines)
    else:
        status = "REDTEAM_PASSED"

    elapsed = round(time.perf_counter() - t0, 6)

    verdict = RedteamVerdict(
        candidate_id=candidate.candidate_id,
        status=status,
        decoy_gate_passed=final_decoy_passed,
        decoy_outcomes=decoy_outcomes,
        interval_audit=interval_outcome,
        failure_mode=failure_mode,
        counterexample_trace=counterexample_trace,
        elapsed_seconds=elapsed,
    )

    if save:
        save_verdict(verdict, directory=verdicts_dir or VERDICTS_DIR)

    return verdict


def evaluate_candidate_file(
    candidate_path: Path,
    *,
    save: bool = True,
    verdicts_dir: Path | None = None,
    precision_dps: int | None = None,
) -> RedteamVerdict:
    """Load a candidate JSON file and run evaluate_candidate (emitting REJECTED_MALFORMED on schema error)."""
    t0 = time.perf_counter()
    try:
        candidate = load_candidate(candidate_path)
    except Exception as exc:
        elapsed = round(time.perf_counter() - t0, 6)
        fallback_dps = precision_dps if precision_dps is not None else 500
        verdict = RedteamVerdict(
            candidate_id=candidate_path.stem,
            status="REJECTED_MALFORMED",
            decoy_gate_passed=False,
            decoy_outcomes=[],
            interval_audit=IntervalAuditOutcome(
                precision_dps=fallback_dps,
                all_passed=False,
                checks_run=0,
                failures=[{"check_name": "schema_load", "failure_type": "MALFORMED", "reason": str(exc)}],
                summary=f"Malformed candidate JSON: {exc}",
            ),
            failure_mode=f"MALFORMED_CANDIDATE: {exc}",
            counterexample_trace=f"Failed to validate {candidate_path}: {exc}",
            elapsed_seconds=elapsed,
        )
        if save:
            save_verdict(verdict, directory=verdicts_dir or VERDICTS_DIR)
        return verdict

    return evaluate_candidate(
        candidate,
        save=save,
        verdicts_dir=verdicts_dir,
        precision_dps=precision_dps,
    )


def evaluate_candidates_dir(
    candidates_dir: Path = CANDIDATES_DIR,
    *,
    save: bool = True,
    verdicts_dir: Path | None = None,
    precision_dps: int | None = None,
) -> list[RedteamVerdict]:
    """Audit all candidate JSON files in a directory in deterministic sorted order."""
    if not candidates_dir.exists():
        return []
    verdicts: list[RedteamVerdict] = []
    for path in sorted(candidates_dir.glob("*.json")):
        verdicts.append(
            evaluate_candidate_file(
                path,
                save=save,
                verdicts_dir=verdicts_dir,
                precision_dps=precision_dps,
            )
        )
    return verdicts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run PiTower redteam gatekeeper on candidate JSON(s).")
    parser.add_argument(
        "target",
        nargs="?",
        default=str(CANDIDATES_DIR),
        help="Path to a candidate JSON file or directory of candidate JSONs.",
    )
    parser.add_argument("--no-save", action="store_true", help="Do not write verdict JSON files.")
    parser.add_argument(
        "--dps",
        type=int,
        default=None,
        help="Decimal digits for mpmath.iv audit (default: auto 500–2000 dps).",
    )
    args = parser.parse_args(argv)

    target_path = Path(args.target)
    if target_path.is_dir():
        verdicts = evaluate_candidates_dir(
            target_path, save=not args.no_save, precision_dps=args.dps
        )
    else:
        verdicts = [
            evaluate_candidate_file(
                target_path, save=not args.no_save, precision_dps=args.dps
            )
        ]

    for v in verdicts:
        print(
            f"[{v.status}] {v.candidate_id} "
            f"(decoy={v.decoy_gate_passed}, iv={v.interval_audit.all_passed}, "
            f"dps={v.interval_audit.precision_dps}, checks={v.interval_audit.checks_run}, {v.elapsed_seconds:.3f}s)"
        )
        if v.failure_mode:
            print(f"    failure_mode: {v.failure_mode}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
