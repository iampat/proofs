"""Unit tests for prm_search.mahler_functional_probe (< 5s deterministic gate)."""

from __future__ import annotations

from fractions import Fraction
import math
import time

from prm_search.mahler_functional_probe import (
    RATIONAL_BASE_22_7,
    TARGET_PRIMES,
    analyze_all_primes_for_22_7,
    analyze_mahler_and_holonomy_series,
    compute_archimedean_tower_profile,
    compute_p_adic_tower_contraction,
    evaluate_candidate_invariants_against_decoys,
    p_adic_valuation,
    p_adic_valuation_rational,
    run_full_mahler_probe,
)


def test_p_adic_valuations_of_22_7_across_target_primes() -> None:
    """Verify exact p-adic valuations and domain obstructions for r = 22/7 across p in {2, 3, 5, 7, 11}."""
    profiles = {p.prime: p for p in analyze_all_primes_for_22_7()}
    assert tuple( sorted(profiles.keys()) ) == TARGET_PRIMES

    # p = 2: 22/7 = 2 * (11/7), v_2(22/7) = +1 (non-unit uniformizer; unit part 11/7 in 1 + 4 Z_2)
    p2 = profiles[2]
    assert p2.v_p_base == 1
    assert not p2.is_p_adic_unit
    assert p2.v_p_iwasawa_log == 2
    assert not p2.direct_log_series_converges
    assert p2.local_obstruction_type == "NON_UNIT_UNIFORMIZER"

    # p = 3: 22/7 = 1 + 15/7 in 1 + 3 Z_3, v_3(ln_3(22/7)) = 1 > 1/2
    p3 = profiles[3]
    assert p3.v_p_base == 0
    assert p3.is_p_adic_unit
    assert p3.is_principal_unit
    assert p3.v_p_iwasawa_log == 1
    assert p3.exp_convergence_valuation_bound == 0.5
    assert p3.direct_log_series_converges
    assert p3.direct_exp_iteration_converges_on_zp
    assert p3.local_obstruction_type == "ARCHIMEDEAN_PADIC_BRANCH_DISCONNECTION"

    # p = 5: 22/7 = 1 + 15/7 in 1 + 5 Z_5, v_5(ln_5(22/7)) = 1 > 1/4
    p5 = profiles[5]
    assert p5.v_p_base == 0
    assert p5.is_p_adic_unit
    assert p5.is_principal_unit
    assert p5.v_p_iwasawa_log == 1
    assert p5.exp_convergence_valuation_bound == 0.25
    assert p5.direct_log_series_converges
    assert p5.direct_exp_iteration_converges_on_zp
    assert p5.local_obstruction_type == "ARCHIMEDEAN_PADIC_BRANCH_DISCONNECTION"

    # p = 7: v_7(22/7) = -1 (denominator pole)
    p7 = profiles[7]
    assert p7.v_p_base == -1
    assert not p7.is_p_adic_unit
    assert p7.v_p_iwasawa_log == 1
    assert not p7.direct_log_series_converges
    assert p7.local_obstruction_type == "DENOMINATOR_POLE"

    # p = 11: v_11(22/7) = +1, unit part 2/7 mod 11 == 5 has multiplicative order 5
    p11 = profiles[11]
    assert p11.v_p_base == 1
    assert not p11.is_p_adic_unit
    assert p11.teichmuller_order == 5
    assert p11.v_p_iwasawa_log == 1
    assert not p11.direct_log_series_converges
    assert p11.local_obstruction_type == "TEICHMULLER_AND_UNIFORMIZER"


def test_p_adic_tower_contraction_at_p3_and_p5() -> None:
    """Verify that u_{h+1} = exp_p(u_h ln_p(22/7)) is a strict p-adic contraction on Z_p for p in {3, 5}."""
    for p in (3, 5):
        c = compute_p_adic_tower_contraction(RATIONAL_BASE_22_7, p, mod_exp=6)
        assert c.prime == p
        assert c.is_strict_p_adic_contraction
        assert c.consecutive_diff_valuations == (1, 2, 3, 4)
        assert p_adic_valuation(c.log_r_mod_p_pow, p) == 1
        # Every rung u_h is a principal unit congruent to 1 mod p
        for u_h in c.rungs_mod_p_pow:
            assert u_h % p == 1


def test_archimedean_tower_profile_22_7() -> None:
    """Verify archimedean magnitude and bit-complexity ladder for tet_h(22/7), h = 1..4."""
    rungs = compute_archimedean_tower_profile(RATIONAL_BASE_22_7)
    assert len(rungs) == 4
    assert rungs[0].height == 1 and rungs[0].binary_bits_required == 2
    assert rungs[1].height == 2 and rungs[1].binary_bits_required == 6
    assert rungs[2].height == 3 and rungs[2].binary_bits_required == 61
    assert rungs[3].height == 4
    assert rungs[3].binary_bits_required == 2_516_575_257_081_630_248
    assert rungs[3].log10_value_approx.startswith("7.575646387273")


def test_mahler_and_holonomy_series_growth_obstruction() -> None:
    """Verify zero Cauchy-Hadamard convergence radius and non-Mahler/non-D-finite flags for pi and 22/7."""
    m_pi = analyze_mahler_and_holonomy_series("pi", None)
    m_r = analyze_mahler_and_holonomy_series("22/7", Fraction(22, 7).numerator / Fraction(22, 7).denominator)

    for analysis in (m_pi, m_r):
        assert analysis.ordinary_series_arch_radius == 0.0
        assert analysis.log_series_arch_radius == 0.0
        assert analysis.reciprocal_series_arch_radius == "inf"
        assert not analysis.is_mahler_d_regular
        assert not analysis.is_d_finite_holonomic
        assert float(analysis.hankel_det_h2) > 4.0e18


def test_candidate_invariants_against_23_redteam_decoys_under_5s() -> None:
    """Verify all 5 candidate invariants against the 23 redteam_filter decoys in < 5s."""
    t0 = time.perf_counter()
    report = run_full_mahler_probe()
    elapsed = time.perf_counter() - t0
    assert elapsed < 5.0, f"Mahler probe exceeded 5s budget: {elapsed:.3f}s"

    outcomes = {item.invariant_id: item for item in evaluate_candidate_invariants_against_decoys()}
    assert len(outcomes) == 5

    # 1. Unpinned Mahler functional residual is killed by all 23 decoys (0/12 fourth super-roots broken)
    c1 = outcomes["mahler_unpinned_trunc_degree_d2"]
    assert c1.status == "PROVABLY_KILLED"
    assert not c1.survives_redteam_23
    assert c1.total_decoys_tested == 23
    assert c1.fourth_superroots_broken == 0
    assert math.isinf(c1.prm_step_reward) and c1.prm_step_reward < 0

    # 2. p-adic rational-convergent valuation is killed by the 2 ultra-near-pi fourth super-roots
    c2 = outcomes["padic_rational_convergent_valuation_22_7"]
    assert c2.status == "PROVABLY_KILLED"
    assert not c2.survives_redteam_23
    assert c2.decoys_broken_count == 21
    assert c2.fourth_superroots_broken == 10
    assert set(c2.surviving_decoy_names) == {
        "ultra_near_pi_fourth_super_root_below",
        "ultra_near_pi_fourth_super_root_above",
    }

    # 3. Ostrowski/Holder D-finite Wronskian defect is killed by all 23 decoys
    c3 = outcomes["ostrowski_holder_dfinite_wronskian_defect"]
    assert c3.status == "PROVABLY_KILLED"
    assert not c3.survives_redteam_23
    assert c3.fourth_superroots_broken == 0

    # 4. Unpinned Euler-coupled Mahler probe breaks 12/12 fourth super-roots but fails on 3 odd multiples
    c4 = outcomes["periodic_euler_mahler_unpinned"]
    assert c4.status == "PROVABLY_KILLED"
    assert not c4.survives_redteam_23
    assert c4.fourth_superroots_broken == 12
    assert set(c4.surviving_decoy_names) == {
        "odd_multiple_pi_3pi",
        "odd_multiple_pi_5pi",
        "odd_multiple_pi_7pi",
    }

    # 5. Order-pinned Euler + archimedean holonomy envelope survives all 23/23 decoys (12/12 super-roots)
    c5 = outcomes["order_pinned_euler_holonomy_envelope"]
    assert c5.status == "SURVIVES_DECOYS_BLOCKED_BY_BRANCH_DISCONNECTION"
    assert c5.survives_redteam_23
    assert c5.decoys_broken_count == 23
    assert c5.fourth_superroots_broken == 12
    assert c5.surviving_decoy_names == ()
    assert c5.prm_step_reward > 0
    assert not c5.survives_global_proof_barrier
    assert len(report["candidate_invariants"]) == 5


def test_p_adic_valuation_helpers_edge_cases() -> None:
    """Verify exact rational p-adic valuation helper on positive, negative, and fractional inputs."""
    assert p_adic_valuation(24, 2) == 3
    assert p_adic_valuation(-27, 3) == 3
    assert p_adic_valuation_rational(Fraction(22, 7), 7) == -1
    assert p_adic_valuation_rational(Fraction(15, 7), 3) == 1
    assert p_adic_valuation_rational(Fraction(15, 7), 5) == 1
