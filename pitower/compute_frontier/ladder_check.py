"""Track V (`T5.1`): Super-Exponential Four-Rung Calibration Ladder & Brute-Force Cost Model.

Evaluates ${}^4 r = r^{r^{r^r}}$ and its fractional part $\\{{}^4 r\\} = {}^4 r - \\lfloor {}^4 r \\rfloor$
using `gmpy2` (`gmpy2.mpfr` / `gmpy2.get_context().precision`) at two distinct guard precisions
($g_{\\text{low}} = 256$ bits and $g_{\\text{high}} = 1024$ bits beyond $K = \\lfloor \\log_2({}^4 r) \\rfloor$).

To avoid argument reduction inside `mpfr_exp` at up to $K = 144{,}895{,}704$ bits ($r = 14/5$),
this module computes:
    L_2 = {}^3 r * log_2(r)
    K   = floor(L_2)
    u   = (L_2 - K) * ln(2) in [0, ln(2))
    {}^4 r = 2^K * exp(u) = gmpy2.mul_2exp(gmpy2.exp(u), K)
    { {}^4 r } = gmpy2.frac({}^4 r)
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

import gmpy2
from gmpy2 import mpfr, mpz

from contracts.schemas import (
    ComputeLadderReport,
    ComputeLadderRungResult,
    utc_now_iso,
)

# Backward-compatible alias referenced in task specifications
LadderRungEntry = ComputeLadderRungResult

COMPUTE_FRONTIER_DIR = Path(__file__).resolve().parent
DEFAULT_REPORT_PATH = COMPUTE_FRONTIER_DIR / "t5_1_ladder_report.json"

DEFAULT_GUARD_LOW_BITS = 256
DEFAULT_GUARD_HIGH_BITS = 1024
FRAC_PREFIX_DIGITS = 32


@dataclass(frozen=True)
class RungSpec:
    """Specification of a super-exponential calibration ladder rung."""

    label: str
    numerator: int | None
    denominator: int | None
    expected_decimal_digits: int
    expected_frac_prefix8: str
    expected_k_bits: int


FAST_RUNGS: tuple[RungSpec, ...] = (
    RungSpec(
        label="5/2",
        numerator=5,
        denominator=2,
        expected_decimal_digits=3_407,
        expected_frac_prefix8="0.26501519",
        expected_k_bits=11_316,
    ),
    RungSpec(
        label="27/10",
        numerator=27,
        denominator=10,
        expected_decimal_digits=866_028,
        expected_frac_prefix8="0.57142477",
        expected_k_bits=2_876_882,
    ),
    RungSpec(
        label="e",
        numerator=None,
        denominator=None,
        expected_decimal_digits=1_656_521,
        expected_frac_prefix8="0.22120299",
        expected_k_bits=5_502_841,
    ),
)

FULL_RUNG_14_5 = RungSpec(
    label="14/5",
    numerator=14,
    denominator=5,
    expected_decimal_digits=43_617_952,
    expected_frac_prefix8="0.50574803",
    expected_k_bits=144_895_704,
)

ALL_RUNGS: tuple[RungSpec, ...] = (*FAST_RUNGS, FULL_RUNG_14_5)


@dataclass(frozen=True)
class SingleGuardEval:
    """Result of evaluating a ladder rung at a single guard precision."""

    base_label: str
    guard_bits: int
    working_precision_bits: int
    k_bits: int
    total_decimal_digits: int
    frac_prefix: str
    elapsed_seconds: float


@dataclass(frozen=True)
class BruteForceCostMetrics:
    """Engineering cost model metrics for direct floor certification of ${}^4\\pi$."""

    p_star_bits_exact_str: str
    p_star_bits_ceil: int
    total_decimal_digits_pi: int
    gap_to_round2_superroot_bits: float
    p_base_bits_float: float
    operand_bytes: int
    operand_petabytes_si: float
    operand_pebibytes_iec: float
    working_ram_exabytes_range: tuple[float, float]
    scale_ratio_vs_314t_record: float


def compute_pi_cost_model(precision_bits: int = 512) -> BruteForceCostMetrics:
    """Compute the exact precision, memory, and scaling metrics for ${}^4\\pi$."""
    ctx = gmpy2.get_context()
    prev_prec = ctx.precision
    try:
        ctx.precision = max(256, precision_bits)
        pi = gmpy2.const_pi()
        ln_pi = gmpy2.log(pi)
        log2_pi = gmpy2.log2(pi)
        pi2 = pi**pi
        pi3 = pi**pi2

        p_star_exact = pi3 * log2_pi
        p_star_ceil = int(gmpy2.ceil(p_star_exact))
        dec_digits_pi = int(gmpy2.floor(p_star_exact * gmpy2.log10(mpfr(2)))) + 1

        # Jacobian condition-number gap: log2(|d(tet4(x))/dx|_{x=pi}) - log2(tet4(pi))
        d_tet2 = pi2 * (1 + ln_pi)
        d_tet3 = pi3 * (pi2 / pi + ln_pi * d_tet2)
        gap_mpfr = gmpy2.log2(pi3 / pi + ln_pi * d_tet3)
        gap_float = float(gap_mpfr)

        operand_bytes = (p_star_ceil + 7) // 8
        operand_pb_si = float(mpfr(operand_bytes) / mpfr(10**15))
        operand_pib_iec = float(mpfr(operand_bytes) / mpfr(2**50))
        working_eb_low = (8.0 * operand_pb_si) / 1000.0
        working_eb_high = (12.0 * operand_pb_si) / 1000.0

        record_314t_digits = mpfr("3.14e14")
        scale_ratio = float(mpfr(dec_digits_pi) / record_314t_digits)

        digits_str, exp10, _ = gmpy2.digits(p_star_exact, 10, 22)
        p_star_sci = f"{digits_str[0]}.{digits_str[1:]}e+{exp10 - 1}"

        return BruteForceCostMetrics(
            p_star_bits_exact_str=p_star_sci,
            p_star_bits_ceil=p_star_ceil,
            total_decimal_digits_pi=dec_digits_pi,
            gap_to_round2_superroot_bits=gap_float,
            p_base_bits_float=float(p_star_exact + gap_mpfr),
            operand_bytes=operand_bytes,
            operand_petabytes_si=operand_pb_si,
            operand_pebibytes_iec=operand_pib_iec,
            working_ram_exabytes_range=(working_eb_low, working_eb_high),
            scale_ratio_vs_314t_record=scale_ratio,
        )
    finally:
        ctx.precision = prev_prec


def _bs_atanh_series(p_sq: mpz, q_sq: mpz, a: int, b: int) -> tuple[mpz, mpz, mpz, mpz]:
    """Binary splitting for $\\sum_{k=a}^{b-1} \\frac{p^{2k}}{(2k+1) q^{2k}}$."""
    if b - a == 1:
        P = p_sq if a > 0 else mpz(1)
        Q = q_sq if a > 0 else mpz(1)
        B = mpz(2 * a + 1)
        return P, Q, B, P
    m = (a + b) // 2
    P1, Q1, B1, T1 = _bs_atanh_series(p_sq, q_sq, a, m)
    P2, Q2, B2, T2 = _bs_atanh_series(p_sq, q_sq, m, b)
    P = P1 * P2
    Q = Q1 * Q2
    B = B1 * B2
    if p_sq == 1:
        T = T1 * B2 * Q2 + T2 * B1
    else:
        T = T1 * B2 * Q2 + T2 * B1 * P1
    return P, Q, B, T


def _fast_log_rational(num: int, den: int, prec_bits: int, ln2: mpfr) -> mpfr:
    """Compute $\\ln(\\text{num}/\\text{den})$ at `prec_bits` via $\\ln 2 + 2\\operatorname{atanh}((u-v)/(u+v))$."""
    if prec_bits < 1_000_000:
        return gmpy2.log(mpfr(num) / mpfr(den))
    # Reduce num/den = 2 * (num / (2*den)) since all ladder rationals (2.5, 2.7, 2.8) lie in (2, 4)
    u = num
    v = 2 * den
    g = math.gcd(u, v)
    u //= g
    v //= g
    p = u - v
    q = u + v
    g2 = math.gcd(abs(p), q)
    p //= g2
    q //= g2
    bits_per_term = 2.0 * math.log2(q / abs(p))
    n_terms = int(prec_bits / bits_per_term) + 16
    sys.setrecursionlimit(max(10_000, n_terms.bit_length() * 6 + 256))
    _, Q, B, T = _bs_atanh_series(mpz(p * p), mpz(q * q), 0, n_terms)
    ctx = gmpy2.get_context()
    ctx.precision = prec_bits
    series_val = (mpfr(T) * (2 * p)) / (mpfr(Q * B) * q)
    return ln2 + series_val


def evaluate_rung_at_guard(
    spec: RungSpec,
    guard_bits: int,
    prefix_digits: int = FRAC_PREFIX_DIGITS,
) -> SingleGuardEval:
    """Evaluate ${}^4 r$ and $\\{{}^4 r\\}$ at a single guard precision `K + guard_bits`."""
    if guard_bits < 32:
        raise ValueError(f"guard_bits must be >= 32, got {guard_bits}")

    t0 = time.perf_counter()
    ctx = gmpy2.get_context()
    prev_prec = ctx.precision
    try:
        # Stage 1: 512-bit bootstrap to estimate K = floor(log2(tet4(r)))
        ctx.precision = 512
        if spec.label == "e":
            r0 = gmpy2.exp(mpfr(1))
            ln_r0 = mpfr(1)
        else:
            assert spec.numerator is not None and spec.denominator is not None
            r0 = mpfr(spec.numerator) / mpfr(spec.denominator)
            ln_r0 = gmpy2.log(r0)
        r2_0 = gmpy2.exp(r0 * ln_r0)
        r3_0 = gmpy2.exp(r2_0 * ln_r0)
        l2_0 = (r3_0 * ln_r0) / gmpy2.const_log2()
        k_est = int(gmpy2.floor(l2_0))

        # Stage 2: Full working precision K + guard_bits + cancellation headroom
        headroom = max(64, k_est.bit_length() + 32)
        working_prec = max(512, k_est + guard_bits + headroom)
        ctx.precision = working_prec

        ln2 = gmpy2.const_log2()
        if spec.label == "e":
            r = gmpy2.exp(mpfr(1))
            r2 = gmpy2.exp(r)
            y_val = gmpy2.exp(r2)
        else:
            assert spec.numerator is not None and spec.denominator is not None
            ln_r = _fast_log_rational(spec.numerator, spec.denominator, working_prec, ln2)
            r2 = gmpy2.exp((mpfr(spec.numerator) * ln_r) / mpfr(spec.denominator))
            r3 = gmpy2.exp(r2 * ln_r)
            y_val = r3 * ln_r

        l2_full = y_val / ln2
        k_full = int(gmpy2.floor(l2_full))
        u_val = (l2_full - k_full) * ln2
        tet4 = gmpy2.mul_2exp(gmpy2.exp(u_val), k_full)
        frac_part = gmpy2.frac(tet4)

        # Stage 3: Extract certified decimal digit count and fractional prefix
        ctx.precision = max(512, guard_bits)
        l2_rounded = mpfr(l2_full)
        total_decimal_digits = int(gmpy2.floor(l2_rounded * gmpy2.log10(mpfr(2)))) + 1

        frac_rounded = mpfr(frac_part)
        scale10 = mpz(10) ** prefix_digits
        scaled_prefix = int(gmpy2.floor(frac_rounded * scale10))
        frac_prefix = f"0.{scaled_prefix:0{prefix_digits}d}"

        elapsed = time.perf_counter() - t0
        return SingleGuardEval(
            base_label=spec.label,
            guard_bits=guard_bits,
            working_precision_bits=working_prec,
            k_bits=k_full,
            total_decimal_digits=total_decimal_digits,
            frac_prefix=frac_prefix,
            elapsed_seconds=elapsed,
        )
    finally:
        ctx.precision = prev_prec


def reconcile_dual_guard_evaluations(
    low_eval: SingleGuardEval,
    high_eval: SingleGuardEval,
    spec: RungSpec | None = None,
) -> ComputeLadderRungResult:
    """Validate dual-guard agreement on integer digit count and fractional prefix."""
    if low_eval.base_label != high_eval.base_label:
        raise ValueError(
            f"Mismatched base labels: {low_eval.base_label!r} vs {high_eval.base_label!r}"
        )
    if low_eval.guard_bits == high_eval.guard_bits:
        raise ValueError(
            f"Guard precisions must be distinct, got {low_eval.guard_bits} == {high_eval.guard_bits}"
        )
    if low_eval.k_bits != high_eval.k_bits:
        raise ValueError(
            f"Guard-precision binary exponent K disagreement on {low_eval.base_label}: "
            f"{low_eval.k_bits} (g={low_eval.guard_bits}) != {high_eval.k_bits} (g={high_eval.guard_bits})"
        )
    if low_eval.total_decimal_digits != high_eval.total_decimal_digits:
        raise ValueError(
            f"Guard-precision integer decimal digit count disagreement on {low_eval.base_label}: "
            f"{low_eval.total_decimal_digits} (g={low_eval.guard_bits}) != "
            f"{high_eval.total_decimal_digits} (g={high_eval.guard_bits})"
        )
    if low_eval.frac_prefix != high_eval.frac_prefix:
        raise ValueError(
            f"Guard-precision fractional-part disagreement on {low_eval.base_label}: "
            f"{low_eval.frac_prefix!r} (g={low_eval.guard_bits}) != "
            f"{high_eval.frac_prefix!r} (g={high_eval.guard_bits})"
        )

    if spec is not None:
        if low_eval.total_decimal_digits != spec.expected_decimal_digits:
            raise ValueError(
                f"Rung {spec.label} decimal digits {low_eval.total_decimal_digits} "
                f"!= expected {spec.expected_decimal_digits}"
            )
        if not low_eval.frac_prefix.startswith(spec.expected_frac_prefix8):
            raise ValueError(
                f"Rung {spec.label} fractional prefix {low_eval.frac_prefix!r} "
                f"does not start with expected {spec.expected_frac_prefix8!r}"
            )

    digits_only = low_eval.frac_prefix.split(".", 1)[1]
    non_integer = (
        low_eval.frac_prefix == high_eval.frac_prefix
        and any(ch != "0" for ch in digits_only)
        and any(ch != "9" for ch in digits_only)
    )
    if not non_integer:
        raise ValueError(
            f"Rung {low_eval.base_label} fractional prefix {low_eval.frac_prefix!r} does not certify non-integrality"
        )

    return ComputeLadderRungResult(
        base_label=low_eval.base_label,
        total_decimal_digits=low_eval.total_decimal_digits,
        guard_precision_low_bits=low_eval.guard_bits,
        guard_precision_high_bits=high_eval.guard_bits,
        frac_prefix_low=low_eval.frac_prefix,
        frac_prefix_high=high_eval.frac_prefix,
        prefixes_agree=True,
        non_integer_certified=True,
    )


def _worker_eval_job(args: tuple[RungSpec, int, int]) -> SingleGuardEval:
    spec, guard_bits, prefix_digits = args
    return evaluate_rung_at_guard(spec, guard_bits, prefix_digits=prefix_digits)


def run_ladder_verification(
    full: bool = False,
    guard_low_bits: int = DEFAULT_GUARD_LOW_BITS,
    guard_high_bits: int = DEFAULT_GUARD_HIGH_BITS,
    prefix_digits: int = FRAC_PREFIX_DIGITS,
    parallel: bool = True,
    max_workers: int | None = None,
) -> tuple[ComputeLadderReport, dict[tuple[str, int], SingleGuardEval]]:
    """Run dual-guard verification across the 3-rung fast ladder (or 4-rung `--full` ladder)."""
    if guard_low_bits == guard_high_bits:
        raise ValueError("guard_low_bits and guard_high_bits must be distinct")

    rungs_to_run = ALL_RUNGS if full else FAST_RUNGS
    # Order heavier jobs first so parallel worker queues pack optimally
    ordered_specs = sorted(rungs_to_run, key=lambda s: s.expected_k_bits, reverse=True)
    jobs: list[tuple[RungSpec, int, int]] = []
    for spec in ordered_specs:
        jobs.append((spec, guard_high_bits, prefix_digits))
        jobs.append((spec, guard_low_bits, prefix_digits))

    eval_map: dict[tuple[str, int], SingleGuardEval] = {}
    if parallel and len(jobs) > 1:
        workers = max_workers or min(len(jobs), 4)
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for res in pool.map(_worker_eval_job, jobs):
                eval_map[(res.base_label, res.guard_bits)] = res
    else:
        for job in jobs:
            res = _worker_eval_job(job)
            eval_map[(res.base_label, res.guard_bits)] = res

    rung_results: list[ComputeLadderRungResult] = []
    for spec in rungs_to_run:
        low_eval = eval_map[(spec.label, guard_low_bits)]
        high_eval = eval_map[(spec.label, guard_high_bits)]
        rung_results.append(reconcile_dual_guard_evaluations(low_eval, high_eval, spec=spec))

    cost = compute_pi_cost_model()
    report = ComputeLadderReport(
        report_id="t5_1_ladder_report",
        deliverable_id="T5.1",
        p_star_bits_pi=str(cost.p_star_bits_ceil),
        gap_to_round2_superroot_bits=f"{cost.gap_to_round2_superroot_bits:.2f}",
        operand_bytes_pb=f"{cost.operand_petabytes_si:.2f}",
        scale_ratio_vs_314t_record=f"{cost.scale_ratio_vs_314t_record:.1f}",
        rungs=rung_results,
        all_rungs_verified=all(r.prefixes_agree and r.non_integer_certified for r in rung_results),
        created_at=utc_now_iso(),
    )
    return report, eval_map


def save_ladder_report(report: ComputeLadderReport, path: Path = DEFAULT_REPORT_PATH) -> Path:
    """Serialize a validated `ComputeLadderReport` to disk."""
    path.parent.mkdir(parents=True, exist_ok=True)
    payload: dict[str, Any] = report.model_dump()
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    path.write_text(text, encoding="utf-8")
    return path


def load_ladder_report(path: Path = DEFAULT_REPORT_PATH) -> ComputeLadderReport:
    """Load and validate a `ComputeLadderReport` JSON artifact."""
    return ComputeLadderReport.model_validate_json(path.read_text(encoding="utf-8"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track V (T5.1) two-precision super-exponential calibration ladder."
    )
    parser.add_argument(
        "--full",
        action="store_true",
        help="Include the 4th rung 14/5 (43,617,952 decimal digits; ~144.9M bits) and save report.",
    )
    parser.add_argument(
        "--guard-low",
        type=int,
        default=DEFAULT_GUARD_LOW_BITS,
        help=f"Low guard precision in bits (default: {DEFAULT_GUARD_LOW_BITS}).",
    )
    parser.add_argument(
        "--guard-high",
        type=int,
        default=DEFAULT_GUARD_HIGH_BITS,
        help=f"High guard precision in bits (default: {DEFAULT_GUARD_HIGH_BITS}).",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional output JSON path (defaults to compute_frontier/t5_1_ladder_report.json when --full is passed).",
    )
    parser.add_argument(
        "--no-parallel",
        action="store_true",
        help="Run guard evaluations sequentially in a single process.",
    )
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    report, eval_map = run_ladder_verification(
        full=args.full,
        guard_low_bits=args.guard_low,
        guard_high_bits=args.guard_high,
        parallel=not args.no_parallel,
    )
    total_dt = time.perf_counter() - t0

    print(
        f"T5.1 Cost Model: p* = {report.p_star_bits_pi} bits | "
        f"gap = {report.gap_to_round2_superroot_bits} bits | "
        f"operand = {report.operand_bytes_pb} PB | "
        f"scale_vs_314T = {report.scale_ratio_vs_314t_record}x"
    )
    for r in report.rungs:
        low_ev = eval_map[(r.base_label, r.guard_precision_low_bits)]
        high_ev = eval_map[(r.base_label, r.guard_precision_high_bits)]
        print(
            f"  Rung {r.base_label:5s}: digits={r.total_decimal_digits:>10,d} | "
            f"frac={r.frac_prefix_low[:18]}... | "
            f"g_low({r.guard_precision_low_bits})={low_ev.elapsed_seconds:.2f}s | "
            f"g_high({r.guard_precision_high_bits})={high_ev.elapsed_seconds:.2f}s | "
            f"agree={r.prefixes_agree}"
        )
    print(f"All rungs verified: {report.all_rungs_verified} (wall time: {total_dt:.2f}s)")

    out_path = args.output or (DEFAULT_REPORT_PATH if args.full else None)
    if out_path is not None:
        saved = save_ladder_report(report, out_path)
        print(f"Saved validated ComputeLadderReport to {saved}")

    return 0 if report.all_rungs_verified else 1


if __name__ == "__main__":
    raise SystemExit(main())
