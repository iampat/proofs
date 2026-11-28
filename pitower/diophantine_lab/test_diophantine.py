"""Comprehensive unit test suite for `diophantine_lab` and `contracts/diophantine/*.json`."""

from __future__ import annotations

import math
from pathlib import Path

from contracts.schemas import (
    DIOPHANTINE_DIR,
    DiophantineReport,
    load_diophantine_report,
)
from diophantine_lab.cf_scanner import (
    KHINCHIN_CONSTANT,
    LEVY_CONSTANT,
    analyze_certified_cf,
    compute_pi_tower_intervals,
    extract_certified_cf_from_interval,
)
from diophantine_lab.modular_probes import (
    evaluate_eisenstein_modular_invariants,
    probe_prime_power_continued_fractions,
)
from diophantine_lab.pslq_bounds import (
    run_instrumented_pslq,
)


def test_lehmer_interval_cf_exact_on_pi() -> None:
    """Verify that interval-certified CF extraction on pi matches known OEIS A001203 partial quotients."""
    constants = compute_pi_tower_intervals(precision_dps=500)
    lo_num, hi_num = constants.pi_interval
    quotients = extract_certified_cf_from_interval(lo_num, hi_num, constants.scale, max_terms=20)
    # Known continued fraction of pi: [3; 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2]
    expected_pi_cf = [3, 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, 1, 14, 2, 1, 1, 2, 2, 2, 2]
    assert quotients == expected_pi_cf


def test_lehmer_stopping_criterion_never_emits_uncertified_quotient() -> None:
    """Verify that widening an interval causes extraction to halt strictly at the divergence boundary."""
    constants = compute_pi_tower_intervals(precision_dps=2000)
    lo_full, hi_full = constants.tet3_pi_interval
    q_full = extract_certified_cf_from_interval(lo_full, hi_full, constants.scale)
    assert len(q_full) > 1800

    # Artificially widen the interval at 500 digits and check every emitted quotient matches q_full prefix
    c_500 = compute_pi_tower_intervals(precision_dps=500)
    q_500 = extract_certified_cf_from_interval(
        c_500.tet3_pi_interval[0],
        c_500.tet3_pi_interval[1],
        c_500.scale,
    )
    assert len(q_500) > 400
    assert q_500 == q_full[: len(q_500)]


def test_cf_analysis_khinchin_and_levy_metrics() -> None:
    """Verify Khinchin geometric mean, Levy growth rate, and rational exclusion radius Q_max."""
    constants = compute_pi_tower_intervals(precision_dps=1500)
    lo_num, hi_num = constants.tet3_pi_interval
    quotients = extract_certified_cf_from_interval(lo_num, hi_num, constants.scale)
    scan = analyze_certified_cf(
        target_name="tet3_pi",
        quotients=quotients,
        precision_dps=1500,
        fractional_bits=constants.fractional_bits,
    )
    assert scan.a0 == 1340164183006357435
    assert scan.num_certified_quotients >= 1400
    assert abs(scan.khinchin_geometric_mean - KHINCHIN_CONSTANT) < 0.25
    assert abs(scan.levy_growth_rate - LEVY_CONSTANT) < 0.08
    assert scan.log10_q_max > 700.0
    assert len(scan.top_spikes) == 15
    assert scan.top_spikes[0]["a_k"] == scan.max_partial_quotient


def test_instrumented_pslq_excludes_false_relations_and_finds_true_relation() -> None:
    """Verify instrumented PSLQ finds a planted relation and certifies a strong norm bound on {1, pi, tet2, tet3}."""
    import mpmath

    with mpmath.workdps(250):
        pi = mpmath.pi()
        tet2 = mpmath.power(pi, pi)
        tet3 = mpmath.power(pi, tet2)
        # 1) Planted relation: 3*1 - 5*pi + 2*(5*pi - 3)/2 = 0
        planted = [mpmath.mpf(1), pi, (5 * pi - 3) / 2]
        cert_planted = run_instrumented_pslq(
            values=planted,
            basis_name="planted_relation",
            basis_labels=["1", "pi", "(5*pi-3)/2"],
            precision_dps=250,
            maxcoeff=1000,
            maxsteps=100,
        )
        assert cert_planted.relation_found is not None
        assert not cert_planted.mpmath_pslq_returned_none

        # 2) Pi-tower 4-tuple exclusion at 250 dps
        cert_tower = run_instrumented_pslq(
            values=[mpmath.mpf(1), pi, tet2, tet3],
            basis_name="pi_tower_4tuple_test",
            basis_labels=["1", "pi", "tet2_pi", "tet3_pi"],
            precision_dps=250,
            maxcoeff=10**25,
            maxsteps=250,
        )
        assert cert_tower.mpmath_pslq_returned_none
        assert cert_tower.log10_norm_lower_bound > 15.0


def test_eisenstein_modular_cm_identities_and_prime_power_probes() -> None:
    """Verify Ramanujan/Eisenstein CM identities at q = exp(-2*pi) and prime-power CF probes."""
    mod_res = evaluate_eisenstein_modular_invariants(precision_dps=200)
    assert mod_res["E2_cm_3_over_pi_residual_log10"] < -190.0
    assert mod_res["E4_cm_gamma14_residual_log10"] < -190.0
    assert mod_res["E6_at_q_residual_log10"] < -190.0
    assert mod_res["j_invariant_minus_1728_residual_log10"] < -190.0
    assert mod_res["gauss_agm_1_sqrt2_residual_log10"] < -190.0

    pp_res = probe_prime_power_continued_fractions(exponents=(2, 3), precision_dps=600)
    assert len(pp_res["per_exponent_results"]) == 2
    for entry in pp_res["per_exponent_results"]:
        assert entry["num_certified_quotients"] > 500
        assert entry["a0"] == 1340164183006357435 // entry["exponent_k"]


def test_emitted_diophantine_contract_reports_schema_and_thresholds() -> None:
    """Validate all 4 required DiophantineReport JSON files in contracts/diophantine/."""
    required_ids = [
        "cf_tet3_deep_scan",
        "cf_lnpi_deep_scan",
        "pslq_pi_tower_relations",
        "prime_power_and_nesterenko_probes",
    ]
    for rid in required_ids:
        path: Path = DIOPHANTINE_DIR / f"{rid}.json"
        assert path.exists(), f"Missing required Diophantine report: {path}"
        report: DiophantineReport = load_diophantine_report(path)
        assert report.report_id == rid
        assert report.rung == 7

    tet3_rep = load_diophantine_report(DIOPHANTINE_DIR / "cf_tet3_deep_scan.json")
    assert tet3_rep.precision_dps >= 25000
    assert tet3_rep.metrics["num_certified_partial_quotients"] >= 10000
    assert tet3_rep.metrics["log10_q_max"] > 10000.0
    assert len(tet3_rep.top_convergents) == 15

    lnpi_rep = load_diophantine_report(DIOPHANTINE_DIR / "cf_lnpi_deep_scan.json")
    assert lnpi_rep.precision_dps >= 25000
    assert lnpi_rep.metrics["num_certified_partial_quotients"] >= 10000
    assert lnpi_rep.metrics["log10_q_max"] > 10000.0

    pslq_rep = load_diophantine_report(DIOPHANTINE_DIR / "pslq_pi_tower_relations.json")
    assert pslq_rep.precision_dps >= 2000
    assert pslq_rep.metrics["all_relations_excluded"] is True
    assert pslq_rep.metrics["pi_tower_4tuple_log10_norm_bound"] > 50.0
    assert not math.isnan(pslq_rep.metrics["nesterenko_7tuple_log10_norm_bound"])
