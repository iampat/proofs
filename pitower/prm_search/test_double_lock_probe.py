"""Unit tests for prm_search.double_lock_coupling_probe (< 5s deterministic gate)."""

from __future__ import annotations

import math
import time

from prm_search.double_lock_coupling_probe import (
    analyze_ominimal_pila_wilkie,
    build_coupled_pfaffian_chain,
    compute_omega4_and_jensen_profile,
    evaluate_double_lock_candidates_against_decoys,
    run_full_double_lock_probe,
)


def test_gabrielov_khovanskii_pfaffian_chain_order_and_degrees() -> None:
    """Verify the exact order-6 triangular Pfaffian chain on [2, 4] coupling tan(x/4) and tet_4(x)."""
    chain = build_coupled_pfaffian_chain()
    assert len(chain) == 6
    assert tuple(link.chain_degree_alpha_i for link in chain) == (2, 2, 1, 2, 4, 6)
    assert chain[0].value_at_pi_approx == "1.0"
    assert chain[3].value_at_pi_approx.startswith("36.4621596072")
    assert chain[4].value_at_pi_approx.startswith("1.340164183006")
    assert "6.662624529708" in chain[5].value_at_pi_approx


def test_ominimal_pila_wilkie_single_point_obstruction() -> None:
    """Verify Khovanskii zero bound and single-point Pila-Wilkie non-effectiveness metadata."""
    pw = analyze_ominimal_pila_wilkie()
    assert pw.chain_order_r == 6
    assert pw.sum_alpha == 17
    assert pw.max_alpha == 6
    assert pw.equation_degree_beta == 1
    assert pw.khovanskii_pfaffian_zero_bound == 98_662_363_430_912
    assert pw.galois_orbit_degree_for_rational_N == 1
    assert pw.pila_wilkie_constant_lower_bound >= 1.0
    assert not pw.can_exclude_single_integer_point
    assert len(pw.special_rational_points_tested) == 3


def test_jensen_nevanlinna_phase_wrapping_scales() -> None:
    """Verify complex logarithmic derivative Omega_4 and phase-wrapping radius rho_phase for pi and 22/7."""
    j_pi = compute_omega4_and_jensen_profile("pi", None)
    assert j_pi.omega4_log_derivative_approx.startswith("1.555663687562")
    assert j_pi.phase_wrap_radius_rho_phase_approx.startswith("2.019454898064")
    assert j_pi.superroot_separation_log10_radius_approx.startswith("-6.662624529708")

    j_r = compute_omega4_and_jensen_profile("22/7", 22 / 7)
    assert float(j_r.omega4_log_derivative_approx) > float(j_pi.omega4_log_derivative_approx)
    assert float(j_r.phase_wrap_radius_rho_phase_approx) < float(j_pi.phase_wrap_radius_rho_phase_approx)


def test_double_lock_candidates_against_23_redteam_decoys_under_5s() -> None:
    """Verify all 4 Wave 2 Double-Lock invariants against the 23 redteam_filter decoys in < 5s."""
    t0 = time.perf_counter()
    report = run_full_double_lock_probe()
    elapsed = time.perf_counter() - t0
    assert elapsed < 5.0, f"Double-lock probe exceeded 5s budget: {elapsed:.3f}s"

    outcomes = {c.invariant_id: c for c in evaluate_double_lock_candidates_against_decoys()}
    assert len(outcomes) == 4

    # 1. Unpinned Pila-Wilkie curve is killed by all 12 fourth super-roots
    c1 = outcomes["pila_wilkie_unpinned_tet4_curve"]
    assert c1.status == "PROVABLY_KILLED"
    assert not c1.survives_redteam_23
    assert c1.fourth_superroots_broken == 0
    assert math.isinf(c1.prm_step_reward) and c1.prm_step_reward < 0

    # 2. Pure R_exp Pfaffian chain without trig link survives 4 near-pi / ultra-near-pi super-roots
    c2 = outcomes["pfaffian_tower_chain_without_trig_link"]
    assert c2.status == "PROVABLY_KILLED"
    assert not c2.survives_redteam_23
    assert c2.decoys_broken_count == 19
    assert c2.fourth_superroots_broken == 8
    assert len(c2.surviving_decoy_names) == 4

    # 3. Macroscopic Jensen contour (rho = 1e-3) is killed by the 4 near-pi / ultra-near-pi super-roots
    c3 = outcomes["jensen_contour_macroscopic_rho_1e_3"]
    assert c3.status == "PROVABLY_KILLED"
    assert not c3.survives_redteam_23
    assert c3.decoys_broken_count == 19
    assert c3.fourth_superroots_broken == 8

    # 4. Full Double-Lock Pfaffian + Jensen coupled probe survives all 23/23 decoys (12/12 super-roots)
    c4 = outcomes["double_lock_pfaffian_jensen_coupled"]
    assert c4.status == "SURVIVES_DECOYS_BLOCKED_BY_PILA_WILKIE_AND_JENSEN_SCALE"
    assert c4.survives_redteam_23
    assert c4.couples_order and c4.couples_integer_part and c4.couples_euler_period
    assert c4.decoys_broken_count == 23
    assert c4.fourth_superroots_broken == 12
    assert c4.surviving_decoy_names == ()
    assert c4.prm_step_reward > 0
    assert not c4.survives_single_point_effectiveness_barrier
    assert len(report["double_lock_candidates"]) == 4
