"""Certified O3 + O4 test suite for prm_search.moonshot_zero_defect_probe (R6.M1b)."""

from __future__ import annotations

from fractions import Fraction
import math

import mpmath as mp
import pytest
import sympy as sp

from prm_search import moonshot_zero_defect_probe as M


# =============================================================================================
# Part 1 — Lock-1 & Lock-2 Gatekeeper + O3 True-Negative Controls
# =============================================================================================
def test_lock_gatekeeper_default_suite_classifications() -> None:
    results = {r.candidate_id: r for r in M.default_lock_gatekeeper_suite()}
    assert results["decoy_6e_unordered_ela"].status == "BLOCKED_BY_LOCK_1_AND_LOCK_2"
    assert results["decoy_real_order_superroot_germ"].status == "BLOCKED_BY_LOCK_2"
    assert results["decoy_unpinned_euler_odd_pi"].status == "BLOCKED_BY_LOCK_2"
    assert results["decoy_macroscopic_jensen_rho_1e3"].status == "BLOCKED_BY_LOCK_2"
    assert results["decoy_galois_torus_22_7_defect1"].status == "BLOCKED_BY_LOCK_1"
    assert results["decoy_defect1_pinned_euler_tet4_pi"].status == "BLOCKED_BY_LOCK_1"
    assert results["moonshot_zero_defect_strong_4e_pi_pow_pi"].status == "ESCAPES_LOCK_1_AND_LOCK_2"
    assert results["moonshot_certified_effective_5_2"].status == "ESCAPES_LOCK_1_AND_LOCK_2"


def test_lock2_catches_520dps_ultra_near_pi_separation_on_pinned_euler() -> None:
    """Pinned exp(I*x)+1=0 with 3<x<4 must break on ultra-near-pi t_N (|t_N - pi| ~ 1e-156)."""
    cand = M.MoonshotCandidateSpec(
        candidate_id="test_pinned_zero_defect_tet4_pi",
        target="tet4_pi",
        mechanism_kind="zero_defect_complex_analytic",
        identity_sympy="exp(I*x) + 1",
        branch_pin="3 < x < 4",
        claimed_defect_bound=0,
        uses_complex_period_and_order=True,
        uses_analytic_derivative_pin=True,
        uses_zero_defect_estimate=True,
    )
    res = M.evaluate_lock1_and_lock2_candidate(cand)
    assert res.superroots_tested == 15
    assert res.superroots_surviving == 0
    assert res.status == "ESCAPES_LOCK_1_AND_LOCK_2"


def test_lock2_rejects_odd_multiple_pi_without_branch_pin() -> None:
    cand = M.MoonshotCandidateSpec(
        candidate_id="test_unpinned_sin",
        target="tet4_pi",
        mechanism_kind="unpinned_period_identity",
        identity_sympy="sin(x)",
        branch_pin=None,
        uses_analytic_derivative_pin=True,
        uses_zero_defect_estimate=True,
    )
    res = M.evaluate_lock1_and_lock2_candidate(cand)
    assert res.status == "BLOCKED_BY_LOCK_2"
    assert res.superroots_surviving == 3
    assert all("odd_multiple" in name for name in res.surviving_decoy_names)

    # cos(x) + 1 has quadratic zero O((x-pi)^2) at pi (~6.6e-313 at ultra-near-pi), still caught at 520 dps
    cand_cos = M.MoonshotCandidateSpec(
        candidate_id="test_pinned_cos_plus_one",
        target="tet4_pi",
        mechanism_kind="zero_defect_complex_analytic",
        identity_sympy="cos(x) + 1",
        branch_pin="3 < x < 4",
        claimed_defect_bound=0,
        uses_complex_period_and_order=True,
        uses_analytic_derivative_pin=True,
        uses_zero_defect_estimate=True,
    )
    res_cos = M.evaluate_lock1_and_lock2_candidate(cand_cos)
    assert res_cos.superroots_surviving == 0
    assert res_cos.status == "ESCAPES_LOCK_1_AND_LOCK_2"


# =============================================================================================
# Part 2 — Multi-Branch Galois Torus & Exact Defect-1 Proof
# =============================================================================================
@pytest.mark.parametrize(
    "a,p,exp_primes,exp_vp_base,exp_vp_prime",
    [
        (3, 2, (2, 3), 4, 4),
        (4, 3, (2, 3), 5, 5),
        (5, 3, (3, 5), 5, 5),
        (22, 7, (2, 7, 11), 9, 10),
        (7, 5, (5, 7), 7, 7),
    ],
)
def test_galois_torus_stays_strictly_at_defect_1(
    a: int,
    p: int,
    exp_primes: tuple[int, ...],
    exp_vp_base: int,
    exp_vp_prime: int,
) -> None:
    rep = M.analyze_galois_torus_case(a, p)
    assert rep.prime_factors_ap == exp_primes
    assert rep.beta0_degree_over_Q == p
    assert rep.beta0_min_poly_irreducible is True
    assert rep.sum_beta_conjugates_is_zero is True
    assert rep.dim_span_beta_conjugates == p - 1
    assert rep.vp_base_dim == exp_vp_base
    assert rep.vp_prime_dim == exp_vp_prime
    # Before adjoining gamma_0*log(a/p): zero defect (trdeg == dim)
    assert rep.exact_jacobian_rank_before == exp_vp_prime
    # After adjoining gamma_0*log(a/p) = log(N): trdeg stays exp_vp_prime while dim rises by 1 => delta = 1
    assert rep.extended_dim_non_smooth == exp_vp_prime + 1
    assert rep.exact_jacobian_rank_after == exp_vp_prime
    assert rep.defect_non_smooth == 1
    assert rep.defect_smooth == 1
    assert rep.defect_all_branches == 1
    assert rep.core_defect == 1
    assert rep.no_lambda_subspace_dim == p + 1
    assert rep.no_lambda_subspace_trdeg == p + 1
    assert rep.no_lambda_subspace_defect == 0
    # 120-dps SVD confirms full rank with zero float64 collapse even at r = 22/7
    assert rep.svd_singular_values_min_nonzero >= 0.99
    assert rep.svd_smallest_singular_value_of_full_rows > 0.0
    assert rep.escapes_lock_1_defect_wall is False


# =============================================================================================
# Part 3 — Dual-Method 600 & 1200 dps Certified Frontiers (O4 Compliant)
# =============================================================================================
def test_fourth_and_third_super_roots_of_2_certified_above_1000_digits_and_q_gt_1e480() -> None:
    t2 = M.certify_super_root_cf("t_2 (^4 t_2 = 2)", height=4, target_n=2, lo_init=1.40, hi_init=1.50)
    s2 = M.certify_super_root_cf("s_2 (^3 s_2 = 2)", height=3, target_n=2, lo_init=1.45, hi_init=1.50)

    assert t2["prefix_agrees_across_guards"] is True
    assert s2["prefix_agrees_across_guards"] is True

    t2_1200 = t2["cf_1200"]
    s2_1200 = s2["cf_1200"]
    assert t2_1200["certified_digits"] >= 1000.0
    assert s2_1200["certified_digits"] >= 1000.0
    assert t2_1200["exceeds_10_pow_480"] is True
    assert s2_1200["exceeds_10_pow_480"] is True
    assert t2_1200["log10_q_min_excluded"] > 600.0
    assert s2_1200["log10_q_min_excluded"] > 600.0
    # Verify exact decimal prefixes distinguish ^4 t_2 = 2 (1.446601...) from ^3 s_2 = 2 (1.476684...)
    assert t2_1200["value_prefix_50"].startswith("1.446601432429864174597333987597661480687")
    assert s2_1200["value_prefix_50"].startswith("1.476684337357869947089235585373889838655")
    # Independent Farey determinant identity on returned convergents
    assert abs(t2_1200["farey_p_curr"] * t2_1200["farey_q_prev"] - t2_1200["farey_p_prev"] * t2_1200["farey_q_curr"]) == 1


def test_pi_pow_pi_and_two_two_sqrt2_certified_q_gt_1e480() -> None:
    res = M.certify_pi_pow_pi_and_two_two_sqrt2()
    for key, expected_prefix, expected_a0 in [
        ("pi_pow_pi", "36.46215960720791177099082602269", 36),
        ("two_two_sqrt2", "6.34290679435819175903097765083", 6),
    ]:
        entry = res[key]
        assert entry["prefix_agrees_across_guards"] is True
        c1200 = entry["cf_1200"]
        assert c1200["certified_digits"] >= 1000.0
        assert c1200["exceeds_10_pow_480"] is True
        assert c1200["first_20_quotients"][0] == expected_a0
        assert c1200["value_prefix_50"].startswith(expected_prefix)
        assert abs(c1200["farey_p_curr"] * c1200["farey_q_prev"] - c1200["farey_p_prev"] * c1200["farey_q_curr"]) == 1


def test_rational_transition_curve_all_68_rationals_certified_including_5_2() -> None:
    curve = M.certify_rational_transition_curve(max_b=12)
    assert curve["count_certified_non_integral"] == 68
    assert curve["all_non_integral_certified"] is True
    # Parameter-only reproduction of compute_frontier/ladder_check.py benchmark for r = 5/2 (O4):
    r52 = curve["r_5_2_entry"]
    assert r52["label"] == "5/2"
    assert r52["decimal_digits"] == 3407
    assert r52["bit_length_k"] == 11316
    assert r52["frac_prefix_20_low"].startswith("0.26501519114847")
    assert r52["frac_prefix_20_high"].startswith("0.26501519114847")
    assert r52["fractional_log_enclosed"] is True
    assert r52["non_integer_certified"] is True

    # O3 integer-base control: r = 2 is an exact integer (tet4(2) = 65536)
    assert 2 ** (2 ** (2**2)) == curve["integer_control_r_eq_2"]["tet4_of_2"] == 65536


# =============================================================================================
# Part 4 — Complex-Analytic 2x2 Kronecker / Hormander dbar / Arakelov Slope Probe
# =============================================================================================
def test_two_var_lp_matches_closed_forms_and_quantifies_exponent_gaps() -> None:
    # Closed form check in 2 variables when ell/2 >= d0
    assert M.two_var_aux_exponent_lp(1, 2, 4, "schneider", n_vars=2) == Fraction(3 * 4, 4 + 4)
    assert M.two_var_aux_exponent_lp(1, 2, 4, "gelfond", n_vars=2) == Fraction(3 * 4 + 4, 4 + 4)
    assert M.two_var_aux_exponent_lp(2, 2, 4, "gelfond", n_vars=2) == Fraction(4 * 4 + 4, 4 + 4)

    # 2-var Laurent determinant drops below 1-var 4/3 ceiling (6/5 for d1=2, 9/8 for d1=1)
    assert M.two_var_determinant_exponent_lp(4, d1=2, multiplicities=False) == Fraction(12, 11)
    assert M.two_var_determinant_exponent_lp(4, d1=2, multiplicities=True) == Fraction(15, 13)
    assert M.two_var_determinant_exponent_lp(1000, d1=2, multiplicities=False) < Fraction(6, 5)
    assert M.two_var_determinant_exponent_lp(1000, d1=1, multiplicities=False) < Fraction(9, 8)

    rep = M.probe_2x2_kronecker_hormander_arakelov()
    rows = {r["config_id"]: r for r in rep["exponent_table"]}
    assert all(r["unconditional_strict_exceedance"] is False for r in rep["exponent_table"])
    assert Fraction(rows["pi_pow_pi_full_lattice"]["exponent_gap_aux_to_target"]) == Fraction(3, 2)
    assert Fraction(rows["pi_pow_pi_1x4_ray"]["exponent_gap_aux_to_target"]) == Fraction(5, 3)
    assert Fraction(rows["two_two_sqrt2_height3_extended"]["exponent_gap_aux_to_target"]) == Fraction(5, 7)

    orders = rep["determinant_orders"]
    assert orders["pi_grid_1var_vandermonde_exp_order"] == 6
    assert orders["pi_grid_2var_kronecker_exp_order"] == 4
    assert orders["sqrt2_grid_1var_collapses_identically"] is True
    assert orders["sqrt2_grid_2var_kronecker_exp_order"] == 4
    assert orders["sqrt2_grid_2var_leading_abs"] > 0.01
