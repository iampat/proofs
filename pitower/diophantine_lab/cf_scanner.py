"""25,000-50,000 Digit Certified Continued-Fraction Scanner for PiTower Round 2 (Track IV / Rung 7).

Uses C-accelerated `gmpy2` multiprecision arithmetic with dual-precision interval bracketing
`[lo, hi]` and Lehmer's exact stopping criterion `floor(lo_k) == floor(hi_k)` to extract
10,000+ certified exact partial quotients of `tet3_pi = pi^(pi^pi)`, `ln(pi)`, `tet2_pi = pi^pi`,
`pi`, and `log_tet4 = tet3_pi * ln(pi)`.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass, field
from typing import Any

import gmpy2
from gmpy2 import mpz

from contracts.schemas import DiophantineReport, utc_now_iso

KHINCHIN_CONSTANT = 2.6854520010653064
LEVY_CONSTANT = (math.pi ** 2) / (12.0 * math.log(2.0))  # ~ 1.1865691104156254
LN_10 = math.log(10.0)


@dataclass
class HighPrecisionPiTowerConstants:
    """Dual-precision interval-bracketed constants of the pi-tower at `precision_dps` digits."""

    precision_dps: int
    fractional_bits: int
    scale: Any  # gmpy2.mpz = 2^fractional_bits
    # Pairs of (lo_num, hi_num) over common denominator `scale = 2^fractional_bits`
    pi_interval: tuple[Any, Any]
    ln_pi_interval: tuple[Any, Any]
    tet2_pi_interval: tuple[Any, Any]
    tet3_pi_interval: tuple[Any, Any]
    log_tet4_interval: tuple[Any, Any]
    elapsed_seconds: float


@dataclass
class CertifiedCFScanResult:
    """Result of an interval-certified continued-fraction expansion."""

    target_name: str
    precision_dps: int
    fractional_bits: int
    quotients: list[int]
    num_certified_quotients: int  # count of partial quotients a_1, ..., a_N (excluding a_0)
    a0: int
    khinchin_geometric_mean: float
    khinchin_relative_error: float
    levy_growth_rate: float
    levy_relative_error: float
    log10_q_max: float
    ln_q_max: float
    q_max_scientific: str
    q_max_leading_digits: str
    q_max_trailing_digits: str
    q_max_decimal_digits: int
    max_partial_quotient: int
    max_partial_quotient_index: int
    top_spikes: list[dict[str, Any]] = field(default_factory=list)
    initial_convergents: list[dict[str, Any]] = field(default_factory=list)
    gauss_kuzmin_diagnostics: dict[str, Any] = field(default_factory=dict)
    elapsed_seconds: float = 0.0


def _dps_to_bits(precision_dps: int) -> int:
    """Convert decimal digits of precision to fractional binary bits with safety guard."""
    return int(math.ceil(precision_dps * math.log2(10.0))) + 64


def compute_pi_tower_intervals(precision_dps: int = 36000) -> HighPrecisionPiTowerConstants:
    """Compute rigorous dual-precision rational brackets `[lo_num / 2^B, hi_num / 2^B]` for
    `pi`, `ln(pi)`, `tet2_pi`, `tet3_pi`, and `log_tet4 = tet3_pi * ln(pi)`.

    We evaluate the tower at two distinct guard precisions (`B + 512` and `B + 1024` bits)
    and pad by a conservative safety margin of `+/- 8` ULPs at scale `2^B`, guaranteeing
    true mathematical inclusion of the real constants inside `[lo_num / 2^B, hi_num / 2^B]`.
    """
    if precision_dps < 100:
        raise ValueError(f"precision_dps must be >= 100 (got {precision_dps})")

    t0 = time.perf_counter()
    fractional_bits = _dps_to_bits(precision_dps)
    scale = mpz(1) << fractional_bits

    # Guard evaluation 1
    with gmpy2.context(gmpy2.get_context(), precision=fractional_bits + 512):
        pi_1 = gmpy2.const_pi()
        ln_pi_1 = gmpy2.log(pi_1)
        tet2_1 = gmpy2.exp(pi_1 * ln_pi_1)
        tet3_1 = gmpy2.exp(tet2_1 * ln_pi_1)
        log_tet4_1 = tet3_1 * ln_pi_1

        pi_n1 = mpz(gmpy2.floor(pi_1 * scale))
        ln_pi_n1 = mpz(gmpy2.floor(ln_pi_1 * scale))
        tet2_n1 = mpz(gmpy2.floor(tet2_1 * scale))
        tet3_n1 = mpz(gmpy2.floor(tet3_1 * scale))
        log_tet4_n1 = mpz(gmpy2.floor(log_tet4_1 * scale))

    # Guard evaluation 2 (independent higher precision)
    with gmpy2.context(gmpy2.get_context(), precision=fractional_bits + 1024):
        pi_2 = gmpy2.const_pi()
        ln_pi_2 = gmpy2.log(pi_2)
        tet2_2 = gmpy2.exp(pi_2 * ln_pi_2)
        tet3_2 = gmpy2.exp(tet2_2 * ln_pi_2)
        log_tet4_2 = tet3_2 * ln_pi_2

        pi_n2 = mpz(gmpy2.floor(pi_2 * scale))
        ln_pi_n2 = mpz(gmpy2.floor(ln_pi_2 * scale))
        tet2_n2 = mpz(gmpy2.floor(tet2_2 * scale))
        tet3_n2 = mpz(gmpy2.floor(tet3_2 * scale))
        log_tet4_n2 = mpz(gmpy2.floor(log_tet4_2 * scale))

    def _bracket(n1: Any, n2: Any, pad: int = 8) -> tuple[Any, Any]:
        lo = (n1 if n1 <= n2 else n2) - pad
        hi = (n2 if n1 <= n2 else n1) + pad + 1
        return lo, hi

    elapsed = time.perf_counter() - t0
    return HighPrecisionPiTowerConstants(
        precision_dps=precision_dps,
        fractional_bits=fractional_bits,
        scale=scale,
        pi_interval=_bracket(pi_n1, pi_n2),
        ln_pi_interval=_bracket(ln_pi_n1, ln_pi_n2),
        tet2_pi_interval=_bracket(tet2_n1, tet2_n2),
        tet3_pi_interval=_bracket(tet3_n1, tet3_n2),
        log_tet4_interval=_bracket(log_tet4_n1, log_tet4_n2),
        elapsed_seconds=elapsed,
    )


def extract_certified_cf_from_interval(
    lo_num: int | Any,
    hi_num: int | Any,
    common_den: int | Any,
    max_terms: int | None = None,
) -> list[int]:
    """Extract 100% certified exact partial quotients `[a_0, a_1, ..., a_N]` for any real
    `x in [lo_num / common_den, hi_num / common_den]`.

    At step `k`, `[lo_num / lo_den, hi_num / hi_den]` encloses the k-th Gauss-map iterate `x_k`.
    When `q_lo = floor(lo_num / lo_den) == floor(hi_num / hi_den) = q_hi`, monotonicity of
    `T(u) = 1 / (u - q)` on `[q, q + 1)` implies:
      - `a_k = q_lo` is unconditionally exact for all `x` in the initial interval, and
      - `x_{k+1} in [1 / (hi_k - q), 1 / (lo_k - q)] = [hi_den / r_hi, lo_den / r_lo]`.
    Stopping immediately when `q_lo != q_hi` (Lehmer's criterion) guarantees zero false quotients.
    """
    lo_n = mpz(lo_num)
    hi_n = mpz(hi_num)
    lo_d = mpz(common_den)
    hi_d = mpz(common_den)

    if lo_d <= 0 or hi_d <= 0:
        raise ValueError("common_den must be positive")
    if lo_n > hi_n:
        raise ValueError("Interval must satisfy lo_num <= hi_num")

    f_divmod = gmpy2.f_divmod
    quotients: list[int] = []

    while lo_d > 0 and hi_d > 0:
        q_lo, r_lo = f_divmod(lo_n, lo_d)
        q_hi, r_hi = f_divmod(hi_n, hi_d)
        if q_lo != q_hi:
            break
        quotients.append(int(q_lo))
        if max_terms is not None and len(quotients) >= max_terms:
            break
        # Reciprocal of [r_lo / lo_d, r_hi / hi_d] flips endpoint order to [hi_d / r_hi, lo_d / r_lo]
        lo_n, lo_d, hi_n, hi_d = hi_d, r_hi, lo_d, r_lo

    return quotients


def analyze_certified_cf(
    target_name: str,
    quotients: list[int],
    precision_dps: int,
    fractional_bits: int,
    linear_form_scale: float = math.log(math.pi),
    top_k_spikes: int = 15,
    initial_k_convergents: int = 12,
    elapsed_seconds: float = 0.0,
) -> CertifiedCFScanResult:
    """Compute Khinchin/Lévy statistics, Gauss-Kuzmin distribution diagnostics, top record spikes,
    and the exact rational-denominator exclusion radius `Q_max = q_N`.
    """
    if len(quotients) < 2:
        raise ValueError(f"Need at least 2 partial quotients to analyze CF for {target_name}")

    a0 = quotients[0]
    partial_quotients = quotients[1:]
    n_terms = len(partial_quotients)

    # Track log(q_k) incrementally via ratio r_k = q_k / q_{k-1} = a_k + 1 / r_{k-1},
    # and also compute exact mpz q_N (plus exact p_k, q_k for initial_k_convergents).
    sum_ln_a = 0.0
    ln_q_curr = 0.0  # ln(q_0) = ln(1) = 0
    r_prev = 0.0  # 1 / r_0 = q_{-1} / q_0 = 0
    ln_scale = math.log(linear_form_scale)

    # Collect (a_k, k, ln_q_prev, ln_q_curr) for spike ranking
    spike_candidates: list[tuple[int, int, float, float]] = []
    counts_small = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
    max_a = 0
    max_a_idx = 1

    for k, a_k in enumerate(partial_quotients, start=1):
        ln_a = math.log(a_k)
        sum_ln_a += ln_a
        ln_q_prev = ln_q_curr
        r_curr = a_k + (1.0 / r_prev if r_prev > 0.0 else 0.0)
        ln_q_curr += math.log(r_curr)
        r_prev = r_curr

        if a_k in counts_small:
            counts_small[a_k] += 1
        if a_k > max_a:
            max_a = a_k
            max_a_idx = k

        if a_k >= 10 or n_terms <= 50:
            spike_candidates.append((a_k, k, ln_q_prev, ln_q_curr))

    # Compute exact mpz q_N and initial exact convergents p_k / q_k
    p_prev, p_curr = mpz(1), mpz(a0)
    q_prev, q_curr = mpz(0), mpz(1)
    initial_convergents: list[dict[str, Any]] = [
        {
            "index": 0,
            "a_k": a0,
            "p_k": str(p_curr),
            "q_k": str(q_curr),
            "log10_q_k": 0.0,
        }
    ]

    for k, a_k in enumerate(partial_quotients, start=1):
        q_prev, q_curr = q_curr, a_k * q_curr + q_prev
        if k <= initial_k_convergents:
            p_prev, p_curr = p_curr, a_k * p_curr + p_prev
            initial_convergents.append(
                {
                    "index": k,
                    "a_k": a_k,
                    "p_k": str(p_curr),
                    "q_k": str(q_curr),
                    "log10_q_k": round(float(gmpy2.log10(q_curr)), 6),
                }
            )

    # Exact ln(q_N) and log10(q_N) from the exact mpz denominator q_curr
    ln_q_max = float(gmpy2.log(q_curr))
    log10_q_max = float(gmpy2.log10(q_curr))
    q_str = str(q_curr)
    q_digits = len(q_str)
    q_lead = q_str[:25]
    q_trail = q_str[-25:] if q_digits > 25 else q_str
    mantissa = f"{q_str[0]}.{q_str[1:16]}" if q_digits > 1 else q_str
    q_max_scientific = f"{mantissa}e+{q_digits - 1}"

    khinchin_mean = math.exp(sum_ln_a / n_terms)
    khinchin_rel_err = abs(khinchin_mean - KHINCHIN_CONSTANT) / KHINCHIN_CONSTANT
    levy_rate = ln_q_max / n_terms
    levy_rel_err = abs(levy_rate - LEVY_CONSTANT) / LEVY_CONSTANT

    # Sort top spikes by a_k descending, then index k ascending
    if len(spike_candidates) < top_k_spikes:
        # Rebuild full list if n_terms was large and had few a_k >= 10 (unlikely)
        spike_candidates = []
        ln_q_c = 0.0
        r_p = 0.0
        for k, a_k in enumerate(partial_quotients, start=1):
            ln_q_p = ln_q_c
            r_c = a_k + (1.0 / r_p if r_p > 0.0 else 0.0)
            ln_q_c += math.log(r_c)
            r_p = r_c
            spike_candidates.append((a_k, k, ln_q_p, ln_q_c))

    spike_candidates.sort(key=lambda item: (-item[0], item[1]))
    top_spikes: list[dict[str, Any]] = []
    for rank, (a_k, k, ln_q_p, ln_q_c) in enumerate(spike_candidates[:top_k_spikes], start=1):
        # Upper bound on linear form:
        # |q_{k-1} * ln(N) - p_{k-1} * ln(pi)| < ln(pi) / (a_k * q_{k-1})
        ln_linear_form_ub = ln_scale - math.log(a_k) - ln_q_p
        log10_linear_form_ub = ln_linear_form_ub / LN_10
        top_spikes.append(
            {
                "rank": rank,
                "index": k,
                "a_k": a_k,
                "log10_q_prev": round(ln_q_p / LN_10, 4),
                "log10_q_k": round(ln_q_c / LN_10, 4),
                "ln_linear_form_upper_bound": round(ln_linear_form_ub, 4),
                "log10_linear_form_upper_bound": round(log10_linear_form_ub, 4),
                "effective_irrationality_exponent_at_k": round(
                    1.0 + (ln_q_c / ln_q_p if ln_q_p > 0 else 1.0), 6
                ),
            }
        )

    # Gauss-Kuzmin distribution check: P(a_k = m) = log2(1 + 1 / (m * (m + 2)))
    gk_diagnostics: dict[str, Any] = {}
    max_abs_dev = 0.0
    for m in (1, 2, 3, 4, 5):
        emp = counts_small[m] / n_terms
        theo = math.log2(1.0 + 1.0 / (m * (m + 2)))
        dev = abs(emp - theo)
        max_abs_dev = max(max_abs_dev, dev)
        gk_diagnostics[f"freq_a_eq_{m}"] = {
            "count": counts_small[m],
            "empirical_prob": round(emp, 6),
            "gauss_kuzmin_prob": round(theo, 6),
            "abs_deviation": round(dev, 6),
        }
    gk_diagnostics["max_abs_deviation_m1_to_5"] = round(max_abs_dev, 6)

    return CertifiedCFScanResult(
        target_name=target_name,
        precision_dps=precision_dps,
        fractional_bits=fractional_bits,
        quotients=quotients,
        num_certified_quotients=n_terms,
        a0=a0,
        khinchin_geometric_mean=khinchin_mean,
        khinchin_relative_error=khinchin_rel_err,
        levy_growth_rate=levy_rate,
        levy_relative_error=levy_rel_err,
        log10_q_max=log10_q_max,
        ln_q_max=ln_q_max,
        q_max_scientific=q_max_scientific,
        q_max_leading_digits=q_lead,
        q_max_trailing_digits=q_trail,
        q_max_decimal_digits=q_digits,
        max_partial_quotient=max_a,
        max_partial_quotient_index=max_a_idx,
        top_spikes=top_spikes,
        initial_convergents=initial_convergents,
        gauss_kuzmin_diagnostics=gk_diagnostics,
        elapsed_seconds=elapsed_seconds,
    )


def scan_pi_tower_continued_fractions(
    precision_dps: int = 36000,
) -> dict[str, CertifiedCFScanResult]:
    """Compute dual-precision intervals at `precision_dps` digits and run certified CF scans
    for `tet3_pi`, `ln(pi)`, `tet2_pi`, `pi`, and `log_tet4 = tet3_pi * ln(pi)`.
    """
    constants = compute_pi_tower_intervals(precision_dps=precision_dps)
    results: dict[str, CertifiedCFScanResult] = {}

    targets = [
        ("tet3_pi", constants.tet3_pi_interval, math.log(math.pi)),
        ("ln_pi", constants.ln_pi_interval, 1.0),
        ("tet2_pi", constants.tet2_pi_interval, 1.0),
        ("log_tet4", constants.log_tet4_interval, 1.0),
        ("pi", constants.pi_interval, 1.0),
    ]

    for name, (lo_num, hi_num), scale_factor in targets:
        t0 = time.perf_counter()
        quotients = extract_certified_cf_from_interval(lo_num, hi_num, constants.scale)
        dt = time.perf_counter() - t0
        results[name] = analyze_certified_cf(
            target_name=name,
            quotients=quotients,
            precision_dps=precision_dps,
            fractional_bits=constants.fractional_bits,
            linear_form_scale=scale_factor,
            elapsed_seconds=dt + constants.elapsed_seconds,
        )

    return results


def build_cf_report(
    scan: CertifiedCFScanResult,
    report_id: str,
    target_quantity: str,
    extra_metrics: dict[str, Any] | None = None,
) -> DiophantineReport:
    """Wrap a `CertifiedCFScanResult` into a schema-validated `DiophantineReport`."""
    metrics: dict[str, Any] = {
        "a0": scan.a0,
        "num_certified_partial_quotients": scan.num_certified_quotients,
        "total_quotients_including_a0": len(scan.quotients),
        "precision_dps": scan.precision_dps,
        "fractional_bits": scan.fractional_bits,
        "khinchin_geometric_mean": round(scan.khinchin_geometric_mean, 8),
        "khinchin_constant_reference": round(KHINCHIN_CONSTANT, 8),
        "khinchin_relative_error": round(scan.khinchin_relative_error, 8),
        "levy_growth_rate": round(scan.levy_growth_rate, 8),
        "levy_constant_reference": round(LEVY_CONSTANT, 8),
        "levy_relative_error": round(scan.levy_relative_error, 8),
        "max_partial_quotient": scan.max_partial_quotient,
        "max_partial_quotient_index": scan.max_partial_quotient_index,
        "log10_q_max": round(scan.log10_q_max, 4),
        "ln_q_max": round(scan.ln_q_max, 4),
        "q_max_decimal_digits": scan.q_max_decimal_digits,
        "q_max_scientific": scan.q_max_scientific,
        "q_max_leading_digits": scan.q_max_leading_digits,
        "q_max_trailing_digits": scan.q_max_trailing_digits,
        "first_30_quotients": scan.quotients[:30],
        "initial_convergents": scan.initial_convergents,
        "gauss_kuzmin_diagnostics": scan.gauss_kuzmin_diagnostics,
        "lehmer_interval_certified": True,
        "elapsed_seconds": round(scan.elapsed_seconds, 4),
    }
    if extra_metrics:
        metrics.update(extra_metrics)

    summary = (
        f"Lehmer interval-certified {scan.precision_dps}-digit continued-fraction scan of {target_quantity}: "
        f"extracted {scan.num_certified_quotients} exact partial quotients (a_0 = {scan.a0}, "
        f"max spike a_{scan.max_partial_quotient_index} = {scan.max_partial_quotient}). "
        f"Empirical Khinchin mean = {scan.khinchin_geometric_mean:.6f} (rel err {scan.khinchin_relative_error:.4%}), "
        f"Levy growth rate ln(q_N)/N = {scan.levy_growth_rate:.6f} (rel err {scan.levy_relative_error:.4%}). "
        f"Unconditional rational denominator exclusion: {target_quantity} != p/q for all 1 <= q <= Q_max "
        f"with Q_max = {scan.q_max_scientific} ({scan.q_max_decimal_digits} decimal digits, log10(Q_max) = {scan.log10_q_max:.2f})."
    )

    return DiophantineReport(
        schema_version="1.0",
        report_id=report_id,
        rung=7,
        experiment_type="continued_fraction_scan",
        precision_dps=scan.precision_dps,
        target_quantity=target_quantity,
        summary=summary,
        metrics=metrics,
        top_convergents=scan.top_spikes,
        certified_norm_lower_bound=f"Q_max = {scan.q_max_scientific} (10^{scan.log10_q_max:.2f})",
        created_at=utc_now_iso(),
    )
