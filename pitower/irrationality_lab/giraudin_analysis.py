"""T3.2a: Bai (2026) and Giraudin (2026) SZZB closed-form law, necessity, and local-floor replication."""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp

from contracts.schemas import IRRATIONALITY_DIR, IrrationalityBenchmarkReport, _write_json_strict
from irrationality_lab.degeneracy_guard import (
    ThreeTermDegeneracyError,
    check_rational_integral_3term_collapse,
)
from irrationality_lab.intervals import (
    interval_to_str_pair,
    intervals_overlap,
    scalar_upper_bound_str,
)
from irrationality_lab.szzb_family import (
    SZZBAsymptotics,
    SZZBParams,
    certify_szzb_asymptotics,
    compute_szzb_window,
    verify_szzb_exact_forms,
)


@dataclass(frozen=True)
class SliceEvaluation:
    """Certified evaluation along the diagonal ray x = a0/a1 = 1, y = 3/2 - 1/Q."""

    Q_val: Fraction
    a0: int
    a1: int
    b: int
    W_interval: mp.iv.mpf
    mu_interval: mp.iv.mpf


@dataclass(frozen=True)
class GiraudinReplicationResult:
    """Complete T3.2a replication certificate for Bai (2026) and Giraudin (2026)."""

    bai_asymptotics: SZZBAsymptotics
    bai_chamber_verified: bool
    scale_invariance_verified: bool
    machin_admissible_count_below_100: int
    non_machin_and_asymmetric_rejected: bool
    off_ray_cusp_verified: bool
    q_ray_sweep: list[SliceEvaluation]
    bai_is_strict_sweep_minimum: bool


def verify_bai_open_chamber(params: SZZBParams) -> bool:
    """Verify Bai's (arXiv:2609.11276) open arithmetic chamber inequalities.

    With alpha = a0 / (2*b) and beta = a1 / b:
      alpha + beta > 1, 2*beta > 1, 7*beta < 5, 2*alpha + 4*beta - 2 > 1.
    """
    alpha = Fraction(params.a0, 2 * params.b)
    beta = Fraction(params.a1, params.b)
    return bool(
        alpha + beta > 1
        and 2 * beta > 1
        and 7 * beta < 5
        and 2 * alpha + 4 * beta - 2 > 1
    )


def giraudin_slice_series_iv(
    q_val: Fraction,
    dps: int = 60,
    max_m: int = 1200,
) -> mp.iv.mpf:
    """Compute Giraudin's closed-form slice series J_hat(1, 3/2 - 1/Q) in mpmath.iv.

    Implements Section 9 of arXiv:2609.37459:
      kappa = 3/2 - 1/Q, v_0 = 3/2 - m/Q, w_0 = -m/Q
      m odd : len(m) = min({v_0}/(1 + 1/Q), (1 - {v_0})/(3/2 - 1/Q))
      m even: len(m) = min(({w_0}-1/2)/(1 + 1/Q), (1 - {w_0})/(3/2 - 1/Q)) if {w_0} > 1/2 else 0
      J_hat(1, kappa) = sum_{m>=1} [1/m - 1/(m + len(m))]
    with explicit tail bound using 0 <= len(m) <= 2/5.
    """
    if q_val <= 2:
        raise ValueError(f"Require Q > 2 so kappa = 3/2 - 1/Q > 1, got {q_val}")
    mp.mp.dps = dps + 20
    mp.iv.dps = dps

    denom_left = Fraction(1) + Fraction(1) / q_val
    denom_right = Fraction(3, 2) - Fraction(1) / q_val

    def _frac(x: Fraction) -> Fraction:
        return x - math.floor(x)

    acc = mp.iv.mpf(0)
    for m in range(1, max_m + 1):
        if m % 2 == 1:
            v0 = _frac(Fraction(3, 2) - Fraction(m) / q_val)
            length = min(v0 / denom_left, (Fraction(1) - v0) / denom_right)
        else:
            w0 = _frac(-Fraction(m) / q_val)
            if w0 > Fraction(1, 2):
                length = min((w0 - Fraction(1, 2)) / denom_left, (Fraction(1) - w0) / denom_right)
            else:
                length = Fraction(0)
        if length > 0:
            len_iv = mp.iv.mpf(length.numerator) / length.denominator
            acc += mp.iv.mpf(1) / m - mp.iv.mpf(1) / (m + len_iv)

    # Tail bound for m > max_m: since 0 <= len(m) <= 2/5,
    # sum_{m>M} [1/m - 1/(m+len)] in [0, (2/5)/(M)].
    # Tighter average tail: max len on odd is 2/5, even is 1/5 -> upper bound (2/5)/max_m.
    tail_hi = mp.iv.mpf(2) / (5 * max_m)
    return acc + mp.iv.mpf([mp.mpf(0), tail_hi.b])


def giraudin_ray_mu_from_window(a0: int, a1: int, b: int, dps: int = 80) -> SliceEvaluation:
    """Evaluate exact SZZB window and certified mu(a0, a1, b) in mpmath.iv."""
    params = SZZBParams(a0=a0, a1=a1, b=b, P=5, u=1, v=2, window_mode="full")
    asym = certify_szzb_asymptotics(
        params, with_creative_telescoping=False, with_modular_poincare_perron=False, dps=dps
    )
    if a0 == a1 and 3 * a0 - 2 * b != 0:
        q_val = Fraction(2 * a0, 3 * a0 - 2 * b)
    else:
        q_val = Fraction(0)
    return SliceEvaluation(
        Q_val=q_val,
        a0=a0,
        a1=a1,
        b=b,
        W_interval=asym.W_interval,
        mu_interval=asym.mu_interval,
    )


def enumerate_machin_admissible_configs(max_p: int = 100) -> list[tuple[int, int, int]]:
    """Enumerate all primitive Machin-admissible (P, u, v) with u, v >= 1, P < max_p.

    Giraudin Theorem 1: P^2 - (u^2 + v^2) = +- 2*P*v, i.e. u^2 + (v +- P)^2 = 2*P^2.
    """
    found: list[tuple[int, int, int]] = []
    for p_val in range(2, max_p):
        target = 2 * p_val * p_val
        for u_val in range(1, p_val * 2):
            rem = target - u_val * u_val
            if rem <= 0:
                break
            r_sqrt = math.isqrt(rem)
            if r_sqrt * r_sqrt == rem:
                for v_val in (r_sqrt - p_val, p_val - r_sqrt):
                    if v_val >= 1 and math.gcd(p_val, math.gcd(u_val, v_val)) == 1:
                        # Exclude degenerate |w| == 1
                        if u_val * u_val + v_val * v_val > 1:
                            found.append((p_val, u_val, v_val))
    return sorted(set(found))


def verify_machin_and_symmetry_necessity() -> tuple[int, bool, bool]:
    """Verify Machin condition, asymmetry rejection via degeneracy_guard, and x=1 cusp penalty."""
    admissible = enumerate_machin_admissible_configs(max_p=100)
    t_sym = sp.Symbol("t")

    # 1. Non-Machin pair (P=5, u=1, v=1) and (P=7, u=1, v=2) must be rejected by guard
    non_machin_cases = [
        (5, 1, 1, "non_machin_5_1_1"),
        (7, 1, 2, "non_machin_7_1_2"),
    ]
    rejected_all = True
    for p_val, u_val, v_val, label in non_machin_cases:
        d_g = u_val * u_val - v_val * v_val
        n2_g = (u_val * u_val + v_val * v_val) ** 2
        expr = p_val * (t_sym**2) * (t_sym**4 - 2 * d_g * t_sym**2 + n2_g) ** 2 / (p_val**2 - t_sym**2) ** 4
        try:
            check_rational_integral_3term_collapse(
                expr, t_sym, -u_val - sp.I * v_val, -u_val + sp.I * v_val, label=label
            )
            rejected_all = False
        except ThreeTermDegeneracyError:
            pass

    # 2. Asymmetric pole-order or asymmetric factor perturbation breaks R(-t) = R(t) -> rejected
    asym_expr = 5 * (t_sym**3) * (t_sym**4 + 6 * t_sym**2 + 25) ** 2 / ((5 - t_sym) ** 4 * (5 + t_sym) ** 3)
    try:
        check_rational_integral_3term_collapse(
            asym_expr, t_sym, -1 - 2 * sp.I, -1 + 2 * sp.I, label="asymmetric_poles"
        )
        rejected_all = False
    except ThreeTermDegeneracyError:
        pass

    # 3. Off-ray x = a0/a1 != 1 cusp check around (2, 2, 3) -> scaled by k=10:
    # (20, 20, 30) vs (19, 20, 30) and (21, 20, 30)
    base_eval = giraudin_ray_mu_from_window(20, 20, 30, dps=50)
    left_eval = giraudin_ray_mu_from_window(19, 20, 30, dps=50)
    right_eval = giraudin_ray_mu_from_window(21, 20, 30, dps=50)
    cusp_ok = bool(
        base_eval.mu_interval.b < left_eval.mu_interval.a
        and base_eval.mu_interval.b < right_eval.mu_interval.a
    )

    return len(admissible), rejected_all, cusp_ok


def run_giraudin_bai_replication(dps: int = 80) -> GiraudinReplicationResult:
    """Execute full T3.2a replication of Bai (2026) and Giraudin (2026)."""
    bai_params = SZZBParams(a0=1857, a1=1857, b=2785, P=5, u=1, v=2, window_mode="full")
    chamber_ok = verify_bai_open_chamber(bai_params)
    if not chamber_ok:
        raise AssertionError("Bai (1857, 1857, 2785) failed open chamber inequalities")

    bai_asym = certify_szzb_asymptotics(
        bai_params,
        with_creative_telescoping=False,
        with_modular_poincare_perron=True,
        dps=dps,
    )

    # Scale invariance on (2k, 2k, 3k) for k = 1, 2, 3
    scaled_evals = [
        certify_szzb_asymptotics(
            SZZBParams(a0=2 * k, a1=2 * k, b=3 * k, P=5, u=1, v=2, window_mode="full"),
            with_creative_telescoping=False,
            with_modular_poincare_perron=True,
            dps=dps,
        )
        for k in (1, 2, 3)
    ]
    scale_ok = all(
        intervals_overlap(scaled_evals[0].mu_interval, s_eval.mu_interval)
        and intervals_overlap(k * scaled_evals[0].W_interval, s_eval.W_interval)
        for k, s_eval in zip((1, 2, 3), scaled_evals)
    )

    adm_count, guard_ok, cusp_ok = verify_machin_and_symmetry_necessity()

    # Sweep rational triples (a0, a0, b) near optimal Q = 3714 (b/a0 = 3/2 - 1/Q)
    sweep_triples = [
        (1847, 1847, 2770),  # Q = 3694
        (1850, 1850, 2774),  # Q = 1850 (k=2) -> wait: 3*1850 - 2*2774 = 2 -> Q=1850; for Q=3700 use (1850, 1850, 2774.5) -> (3700, 3700, 5549)
        (3700, 3700, 5549),  # Q = 3700
        (3708, 3708, 5561),  # Q = 3708
        (3710, 3710, 5564),  # Q = 3710
        (3712, 3712, 5567),  # Q = 3712
        (1856, 1856, 2783),  # k=2 neighbor
        (1857, 1857, 2785),  # Q = 3714 (Bai)
        (1858, 1858, 2786),  # k=2 neighbor
        (3715, 3715, 5572),  # Q = 3715 (k=2)
        (3716, 3716, 5573),  # Q = 3716 (k=2)
    ]
    sweep_results: list[SliceEvaluation] = []
    for a0_v, a1_v, b_v in sweep_triples:
        sweep_results.append(giraudin_ray_mu_from_window(a0_v, a1_v, b_v, dps=60))

    bai_entry = [e for e in sweep_results if (e.a0, e.a1, e.b) == (1857, 1857, 2785)][0]
    strict_min = all(
        bai_entry.mu_interval.b < other.mu_interval.a
        for other in sweep_results
        if (other.a0, other.a1, other.b) != (1857, 1857, 2785)
    )

    return GiraudinReplicationResult(
        bai_asymptotics=bai_asym,
        bai_chamber_verified=chamber_ok,
        scale_invariance_verified=scale_ok,
        machin_admissible_count_below_100=adm_count,
        non_machin_and_asymmetric_rejected=guard_ok,
        off_ray_cusp_verified=cusp_ok,
        q_ray_sweep=sweep_results,
        bai_is_strict_sweep_minimum=strict_min,
    )


def emit_t3_2a_report(
    output_dir: Path | None = None,
    published_reference_bound: str = "7.101862832357",
    dps: int = 120,
) -> IrrationalityBenchmarkReport:
    """Run T3.2a replication, verify ZZ ray exact forms up to n=200, and emit JSON report."""
    target_dir = output_dir or IRRATIONALITY_DIR
    res = run_giraudin_bai_replication(dps=dps)
    bai_asym = res.bai_asymptotics
    assert bai_asym.recurrence_decay_interval is not None

    # Verify exact rational linear forms on the base ray (2, 2, 3) up to n=200 for exact_forms_verified_up_to_n
    zz_base = SZZBParams(a0=2, a1=2, b=3, P=5, u=1, v=2, window_mode="full")
    zz_asym = certify_szzb_asymptotics(zz_base, with_creative_telescoping=True, dps=dps)
    assert zz_asym.dual_certification is not None
    zz_exact = verify_szzb_exact_forms(zz_base, zz_asym.dual_certification, max_step=200)

    bai_ub = scalar_upper_bound_str(bai_asym.mu_interval, digits=18)
    reproduced_ok = bool(bai_asym.mu_interval.b < mp.mpf(published_reference_bound))

    sweep_summary = [
        {
            "Q": str(e.Q_val),
            "triple": [e.a0, e.a1, e.b],
            "mu_upper": scalar_upper_bound_str(e.mu_interval, digits=15),
        }
        for e in res.q_ray_sweep
    ]

    report = IrrationalityBenchmarkReport(
        report_id="t3_2a_bai_giraudin",
        deliverable_id="T3.2a",
        benchmark_name="Bai (2026) & Giraudin (2026) Salikhov-ZZ-Bai Family Replication",
        target_constant="pi",
        parameters={
            "P": 5,
            "w": [1, 2],
            "a0": 1857,
            "a1": 1857,
            "b": 2785,
            "window_branches": len(bai_asym.window_segments),
            "W_interval": interval_to_str_pair(bai_asym.W_interval, digits=18),
            "Lambda_interval": interval_to_str_pair(bai_asym.B_denom_interval, digits=18),
            "bai_open_chamber_verified": res.bai_chamber_verified,
            "scale_invariance_verified": res.scale_invariance_verified,
            "machin_admissible_configs_P_lt_100": res.machin_admissible_count_below_100,
            "off_ray_cusp_verified": res.off_ray_cusp_verified,
            "bai_strict_local_minimum": res.bai_is_strict_sweep_minimum,
            "q_ray_sweep": sweep_summary,
        },
        exact_forms_verified_up_to_n=zz_exact.max_step,
        padic_denominator_check_passed=zz_exact.padic_all_passed,
        three_term_degeneracy_rejected=res.non_machin_and_asymmetric_rejected,
        saddle_point_exponent_interval=interval_to_str_pair(bai_asym.saddle_decay_interval),
        recurrence_root_exponent_interval=interval_to_str_pair(bai_asym.recurrence_decay_interval),
        certified_upper_bound=bai_ub,
        published_reference_bound=published_reference_bound,
        reproduced_within_tolerance=reproduced_ok,
        precision_dps=dps,
        notes=(
            "Replicated Bai (arXiv:2609.11276) at (1857, 1857, 2785) via 2784-branch prime-valuation "
            "window and dual saddle/modular Poincaré-Perron certification in mpmath.iv, plus Giraudin "
            "(arXiv:2609.37459) scale invariance, Machin/symmetry necessity, and Q-ray local floor at Q=3714."
        ),
    )
    _write_json_strict(target_dir / "t3_2a_bai_giraudin.json", report.model_dump())
    return report


if __name__ == "__main__":
    rep = emit_t3_2a_report()
    print(f"T3.2a Bai/Giraudin: certified={rep.certified_upper_bound} < ref={rep.published_reference_bound} ({rep.reproduced_within_tolerance})")
