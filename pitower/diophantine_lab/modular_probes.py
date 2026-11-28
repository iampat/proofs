"""Prime-Power Counter-Assumption CF Probes & Nesterenko Modular Diagnostics (Tracks IV & V).

1. Prime-Power / Perfect-Power CF Probes:
   Under the counter-assumption `tet4_pi = m^k` for an integer `m >= 2` and exponent
   `k in {2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64}`, taking logarithms yields
   `(tet3_pi / k) * ln(pi) = ln(m)`, so `ln(m) / ln(pi) = tet3_pi / k`.
   We extract Lehmer interval-certified continued fractions of `tet3_pi / k` across all 11
   exponents, identifying record partial quotient spikes `a_j(tet3_pi / k)`, Khinchin/Levy
   statistics, and unconditional rational-denominator exclusion radii `Q_max(k)`.

2. Nesterenko / Ramanujan Eisenstein Modular Invariants (Track V):
   Evaluates `E_2(q), E_4(q), E_6(q)` and `Delta(q)` at `q = exp(-2*pi)` (where `tau = i`)
   at high precision (`500` to `2,000` dps), verifying Ramanujan's CM identities
   `E_2(e^{-2*pi}) = 3 / pi`, `E_4(e^{-2*pi}) = 3 * Gamma(1/4)^8 / (64 * pi^6)`, `E_6(e^{-2*pi}) = 0`,
   and quantifying the structural `ln(pi)` decoupling between the Nesterenko ring
   `Q[pi, e^pi, Gamma(1/4)]` and the pi-tower generators `tet2_pi = exp(pi * ln(pi))`
   and `tet3_pi = exp(tet2_pi * ln(pi))`.
"""

from __future__ import annotations

import math
import time
from typing import Any

import mpmath

from contracts.schemas import DiophantineReport, utc_now_iso
from diophantine_lab.cf_scanner import (
    analyze_certified_cf,
    compute_pi_tower_intervals,
    extract_certified_cf_from_interval,
)
from diophantine_lab.pslq_bounds import run_instrumented_pslq

PRIME_POWER_EXPONENTS: tuple[int, ...] = (2, 3, 4, 5, 6, 8, 10, 12, 16, 32, 64)


def probe_prime_power_continued_fractions(
    exponents: tuple[int, ...] = PRIME_POWER_EXPONENTS,
    precision_dps: int = 10000,
) -> dict[str, Any]:
    """Extract Lehmer interval-certified continued fractions for `tet3_pi / k` across all
    exponents `k`, testing the perfect-power counter-assumption `tet4_pi = m^k`.
    """
    t0 = time.perf_counter()
    constants = compute_pi_tower_intervals(precision_dps=precision_dps)
    lo_num, hi_num = constants.tet3_pi_interval
    base_scale = constants.scale

    per_exponent: list[dict[str, Any]] = []
    global_max_spike = 0
    global_max_spike_k = 2
    global_max_spike_idx = 1

    for k in exponents:
        # Interval for tet3_pi / k is [lo_num / (k * 2^B), hi_num / (k * 2^B)]
        den_k = base_scale * k
        quotients = extract_certified_cf_from_interval(lo_num, hi_num, den_k)
        scan = analyze_certified_cf(
            target_name=f"tet3_pi_div_{k}",
            quotients=quotients,
            precision_dps=precision_dps,
            fractional_bits=constants.fractional_bits,
            linear_form_scale=math.log(math.pi),
            top_k_spikes=5,
            initial_k_convergents=5,
        )
        if scan.max_partial_quotient > global_max_spike:
            global_max_spike = scan.max_partial_quotient
            global_max_spike_k = k
            global_max_spike_idx = scan.max_partial_quotient_index

        top_spike = scan.top_spikes[0] if scan.top_spikes else {}
        per_exponent.append(
            {
                "exponent_k": k,
                "counter_assumption": f"tet4_pi = m^{k} <=> (tet3_pi / {k}) * ln(pi) = ln(m)",
                "a0": scan.a0,
                "num_certified_quotients": scan.num_certified_quotients,
                "khinchin_geometric_mean": round(scan.khinchin_geometric_mean, 6),
                "levy_growth_rate": round(scan.levy_growth_rate, 6),
                "max_partial_quotient": scan.max_partial_quotient,
                "max_partial_quotient_index": scan.max_partial_quotient_index,
                "log10_q_max": round(scan.log10_q_max, 2),
                "q_max_scientific": scan.q_max_scientific,
                "sharpest_linear_form_bound_log10": top_spike.get("log10_linear_form_upper_bound"),
                "top_3_spikes": scan.top_spikes[:3],
            }
        )

    elapsed = time.perf_counter() - t0
    return {
        "precision_dps": precision_dps,
        "exponents_probed": list(exponents),
        "global_max_spike": global_max_spike,
        "global_max_spike_exponent_k": global_max_spike_k,
        "global_max_spike_index": global_max_spike_idx,
        "per_exponent_results": per_exponent,
        "elapsed_seconds": round(elapsed, 4),
    }


def evaluate_eisenstein_modular_invariants(precision_dps: int = 1000) -> dict[str, Any]:
    """Evaluate Ramanujan/Eisenstein series `E_2(q), E_4(q), E_6(q)` at `q = exp(-2*pi)` (`tau = i`)
    and `q_half = exp(-pi)` (`tau = i/2`) to `precision_dps` decimal digits, verify CM closed
    forms in `(pi, Gamma(1/4))`, and run PSLQ independence diagnostics against `(ln(pi), tet2_pi, tet3_pi)`.
    """
    t0 = time.perf_counter()
    with mpmath.workdps(precision_dps + 30):
        pi = mpmath.pi()
        ln_pi = mpmath.log(pi)
        tet2 = mpmath.power(pi, pi)
        tet3 = mpmath.power(pi, tet2)
        q = mpmath.exp(-2 * pi)  # q = e^{-2*pi} ~ 1.8674427317e-3
        gamma_1_4 = mpmath.gamma(mpmath.mpf("0.25"))

        # Since q = e^{-2*pi} < 1.87e-3, q^M < 10^{-2.728 * M}.
        # For precision_dps = 1000, M = 400 terms gives q^400 < 10^{-1091}.
        max_n = int(math.ceil((precision_dps + 50) / (2.0 * math.pi / math.log(10.0)))) + 10

        # Precompute q^m and Divisor sums via sieve accumulation:
        # sum_{n>=1} sigma_k(n) q^n = sum_{m>=1} m^k * q^m / (1 - q^m)
        # Using Lambert series sum_{m>=1} m^k * q^m / (1 - q^m) is O(max_n) terms!
        s1 = mpmath.mpf(0)
        s3 = mpmath.mpf(0)
        s5 = mpmath.mpf(0)
        q_pow = q
        one = mpmath.mpf(1)
        for m in range(1, max_n + 1):
            qm_over_1_minus_qm = q_pow / (one - q_pow)
            m_mp = mpmath.mpf(m)
            m2 = m_mp * m_mp
            s1 += m_mp * qm_over_1_minus_qm
            s3 += (m_mp * m2) * qm_over_1_minus_qm
            s5 += (m_mp * m2 * m2) * qm_over_1_minus_qm
            q_pow *= q

        e2_q = one - 24 * s1
        e4_q = one + 240 * s3
        e6_q = one - 504 * s5
        delta_q = (e4_q**3 - e6_q**2) / mpmath.mpf(1728)
        j_inv_q = (mpmath.mpf(1728) * (e4_q**3)) / (e4_q**3 - e6_q**2)

        # Exact CM identities at tau = i (q = e^{-2*pi}):
        # 1) E_2(e^{-2*pi}) = 3 / pi
        e2_cm_exact = mpmath.mpf(3) / pi
        e2_residual = abs(e2_q - e2_cm_exact)

        # 2) E_4(e^{-2*pi}) = 3 * Gamma(1/4)^8 / (64 * pi^6) = 3 * (Gamma(1/4) / (2 * pi^(3/4)))^8 * 4
        e4_cm_exact = mpmath.mpf(3) * (gamma_1_4**8) / (mpmath.mpf(64) * (pi**6))
        e4_residual = abs(e4_q - e4_cm_exact)

        # 3) E_6(e^{-2*pi}) = 0 (and j(i) = 1728)
        e6_residual = abs(e6_q)
        j_residual = abs(j_inv_q - mpmath.mpf(1728))

        # Gauss AGM lemniscate period check:
        # agm(1, sqrt(2)) = pi / (2 * Lemniscate_constant) = (2 * pi)^(3/2) / Gamma(1/4)^2
        agm_val = mpmath.agm(one, mpmath.sqrt(2))
        agm_cm_exact = ((2 * pi) ** mpmath.mpf("1.5")) / (gamma_1_4**2)
        agm_residual = abs(agm_val - agm_cm_exact)

        # Run PSLQ on the modular + pi-tower basis {1, pi, ln(pi), E_4(e^{-2*pi}), q=e^{-2*pi}, tet2_pi, tet3_pi}
        pslq_cert = run_instrumented_pslq(
            values=[one, pi, ln_pi, e4_q, q, tet2, tet3],
            basis_name="eisenstein_modular_pi_tower_7tuple",
            basis_labels=["1", "pi", "ln(pi)", "E_4(e^-2pi)", "q=e^-2pi", "tet2_pi", "tet3_pi"],
            precision_dps=min(precision_dps, 1000),
            maxcoeff=10**45,
            maxsteps=500,
        )

        def _safe_log10(x: Any) -> float:
            return float(mpmath.log10(x)) if x > 0 else -float(precision_dps)

        elapsed = time.perf_counter() - t0
        return {
            "precision_dps": precision_dps,
            "lambert_terms_summed": max_n,
            "q_exp_minus_2pi_approx": mpmath.nstr(q, 30),
            "E2_at_q_approx": mpmath.nstr(e2_q, 30),
            "E2_cm_3_over_pi_residual_log10": round(_safe_log10(e2_residual), 2),
            "E4_at_q_approx": mpmath.nstr(e4_q, 30),
            "E4_cm_gamma14_residual_log10": round(_safe_log10(e4_residual), 2),
            "E6_at_q_residual_log10": round(_safe_log10(e6_residual), 2),
            "Delta_at_q_approx": mpmath.nstr(delta_q, 30),
            "j_invariant_at_i_approx": mpmath.nstr(j_inv_q, 30),
            "j_invariant_minus_1728_residual_log10": round(_safe_log10(j_residual), 2),
            "gauss_agm_1_sqrt2_residual_log10": round(_safe_log10(agm_residual), 2),
            "modular_decoupling_diagnosis": (
                "At tau = i (q = e^{-2*pi}), the Ramanujan-Eisenstein differential algebra "
                "Q[q, E_2(q), E_4(q), E_6(q)] is transcended by tr.deg_Q Q(pi, e^pi, Gamma(1/4)) = 3 "
                "(Nesterenko 1996). However, tet2_pi = exp(pi * ln(pi)) and tet3_pi = exp(tet2_pi * ln(pi)) "
                "require the multiplicative logarithm ln(pi), whereas q = exp(-2*pi) is additive in pi. "
                "Because the Ramanujan derivation D = q d/dq closes inside Q[E_2, E_4, E_6] with algebraic "
                "weights in pi and Gamma(1/4) (E_2 = 3/pi, E_4 = 3*Gamma(1/4)^8/(64*pi^6), E_6 = 0), "
                "ln(pi) does not enter the modular differential field without an extra logarithmic extension."
            ),
            "modular_pi_tower_pslq_certificate": pslq_cert.to_dict(),
            "elapsed_seconds": round(elapsed, 4),
        }


def build_prime_power_and_modular_report(
    cf_precision_dps: int = 10000,
    modular_precision_dps: int = 1000,
    report_id: str = "prime_power_and_nesterenko_probes",
) -> DiophantineReport:
    """Run prime-power CF scans and Nesterenko modular diagnostics, returning a schema-validated
    `DiophantineReport`.
    """
    pp_data = probe_prime_power_continued_fractions(
        exponents=PRIME_POWER_EXPONENTS,
        precision_dps=cf_precision_dps,
    )
    mod_data = evaluate_eisenstein_modular_invariants(precision_dps=modular_precision_dps)

    pslq_cert = mod_data["modular_pi_tower_pslq_certificate"]
    summary = (
        f"Prime-power counter-assumption CF scan across 11 exponents k in {list(PRIME_POWER_EXPONENTS)} "
        f"at {cf_precision_dps} dps (~{pp_data['per_exponent_results'][0]['num_certified_quotients']} "
        f"certified quotients per k; largest spike a_{pp_data['global_max_spike_index']}(tet3_pi/{pp_data['global_max_spike_exponent_k']}) "
        f"= {pp_data['global_max_spike']}) plus {modular_precision_dps}-dps Ramanujan-Eisenstein modular "
        f"evaluation at q = exp(-2*pi): verified E_2(q) = 3/pi (residual 10^{mod_data['E2_cm_3_over_pi_residual_log10']}), "
        f"E_4(q) = 3*Gamma(1/4)^8/(64*pi^6) (residual 10^{mod_data['E4_cm_gamma14_residual_log10']}), "
        f"E_6(q) = 0 (residual 10^{mod_data['E6_at_q_residual_log10']}), and PSLQ norm lower bound "
        f"||m||_2 >= 10^{pslq_cert['log10_norm_lower_bound']:.2f} on {{1, pi, ln(pi), E_4(e^-2pi), e^-2pi, tet2_pi, tet3_pi}}."
    )

    return DiophantineReport(
        schema_version="1.0",
        report_id=report_id,
        rung=7,
        experiment_type="prime_power_modular_probe",
        precision_dps=cf_precision_dps,
        target_quantity="tet3_pi / k (k in {2..64}) & Eisenstein E_2, E_4, E_6 at q = exp(-2*pi)",
        summary=summary,
        metrics={
            "prime_power_cf_probes": pp_data,
            "nesterenko_eisenstein_diagnostics": mod_data,
        },
        top_convergents=pp_data["per_exponent_results"],
        certified_norm_lower_bound=(
            f"tet3_pi/k != p/q for q <= 10^{pp_data['per_exponent_results'][0]['log10_q_max']:.1f}; "
            f"PSLQ modular 7-tuple ||m||_2 >= 10^{pslq_cert['log10_norm_lower_bound']:.2f}"
        ),
        created_at=utc_now_iso(),
    )
