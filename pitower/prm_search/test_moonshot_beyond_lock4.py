"""Deterministic unit tests for Moonshot Track R6.M3b (`moonshot_beyond_lock4_probe.py`).

Covers all 3 discovery missions (100% Moonshot scope; 0% classical side tracks):
  - Mission 1 (Lock 1C Conjecture Taxonomy): Lock-1 defect-1 models, (AIL) => Strong4EFull => Strong5E/6E,
    canonical 2x2 matrix rank audits (pi^pi, 2^(2^sqrt2), ^4(22/7), ^3_ell sqrt(3) + O3 violation control),
    9-row taxonomy truth table, and Galois-branch defect-1 cross-check.
  - Mission 2 (Universal Lock 4C): Exhaustive scan across all 27 (d0, d1) dimension pairs and 74 (d0, d1, m)
    triples (573 group instances) plus O3 controls (HL, GS, FiveExp, Schanuel n=3) and custom A1+A2 checks.
  - Mission 3 (Stage-2B Obstruction & Chardin-Philippon Check): Symbolic D_W coprimality & Res_{X0} drop,
    complete 10-case Philippon 1986 subgroup table (including 0 x G_2 torsion & G_a x G_2 lattice collapse),
    and 120-dps row-normalized mpmath SVD positive & O3 negative controls outside Part 2's ODE bound.
"""

from __future__ import annotations

import json
import time

import pytest
import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

from prm_search.moonshot_beyond_lock4_probe import (
    _rational_nullspace_of_qbar_matrix,
    audit_canonical_rank_matrices,
    build_conjecture_taxonomy_table,
    build_philippon_subgroup_table,
    run_small_degree_zero_estimate_benchmarks,
    scan_all_groups_universal_lock_4c,
    verify_dw_coprimality_and_resultant_drop,
    verify_lock1_explicit_models,
    verify_rule_a1_a2_governed_by_ail,
    verify_strong_4e_5e_6e_from_ail,
)
from prm_search.moonshot_zero_defect_probe import analyze_galois_torus_case


@pytest.fixture(scope="module")
def m2_scan_result() -> dict:
    return scan_all_groups_universal_lock_4c()


@pytest.fixture(scope="module")
def m3_svd_result() -> dict:
    return run_small_degree_zero_estimate_benchmarks(dps=120)


# ---------------------------------------------------------------------------------------------
# Mission 1 Tests — Lock 1C Conjecture Taxonomy
# ---------------------------------------------------------------------------------------------
def test_mission1_lock1_explicit_models_defect_one() -> None:
    models = verify_lock1_explicit_models()
    by_id = {m.model_id: m for m in models}
    assert set(by_id) == {
        "h2_pi_pow_pi",
        "h4_tet4_pi",
        "R4_1b_tet4_22_div_7",
        "s2_alg_base_sqrt3",
        "two_two_sqrt2",
    }
    for m in models:
        assert m.defect == 1
        assert m.dim_d0 - m.trdeg_d0 == 1
        assert m.schanuel_zero_defect_up_to == m.trdeg_d0
        assert m.satisfies_ail is True
        assert m.satisfies_lw_qbar is True
        assert m.all_proper_subspaces_nonneg_predim is True
    assert by_id["h4_tet4_pi"].dim_d0 == 5
    assert by_id["h4_tet4_pi"].trdeg_d0 == 4
    assert by_id["h4_tet4_pi"].cyclic_kernel is True
    assert by_id["R4_1b_tet4_22_div_7"].cyclic_kernel is True


def test_mission1_canonical_rank_matrices_and_o3_control() -> None:
    audits = audit_canonical_rank_matrices()
    by_id = {a.matrix_id: a for a in audits}
    assert len(audits) == 5

    # pi^pi = p/q has log(pi) NOT in L_tilde
    m_pi = by_id["M_pi_pow_pi"]
    assert m_pi.all_entries_in_qbar_span_1_and_logs is False
    assert "log(pi)" in m_pi.non_l_tilde_entries
    assert m_pi.matrix_rank_over_K == 1
    assert m_pi.violates_strong_4e_full is False

    # 2^(2^sqrt2), ^4(22/7), ^3 sqrt(3) lie in M_{2x2}(L_tilde) with rk = r_str = 1 >= 1, Qbar-col-rank = 1
    for mid in ("M_two_two_sqrt2", "M_tet4_22_div_7", "M_s2_sqrt3"):
        row = by_id[mid]
        assert row.all_entries_in_qbar_span_1_and_logs is True
        assert row.non_l_tilde_entries == ()
        assert row.matrix_rank_over_K == 1
        assert row.structural_rank_r_str == 1
        assert row.rank_equals_structural_rank is True
        assert row.rank_ge_dl_over_d_plus_l is True
        assert row.qbar_column_rank == 1
        assert row.q_column_rank == 2
        assert row.violates_strong_4e_full is False

    # O3 positive control: AIL violation u_2 = u_1^2 MUST violate Strong4EFull and Structural Rank
    o3 = by_id["O3_control_ail_violation"]
    assert o3.all_entries_in_qbar_span_1_and_logs is True
    assert o3.matrix_rank_over_K == 1
    assert o3.structural_rank_r_str == 2
    assert o3.rank_equals_structural_rank is False
    assert o3.violates_strong_4e_full is True


def test_mission1_strong_4e_5e_6e_symbolic_implications() -> None:
    res = verify_strong_4e_5e_6e_from_ail()
    assert res["affine_det_factorization_verified"] is True
    assert res["ail_implies_strong_4e_full"] is True
    assert res["strong_4e_full_implies_strong_6e_full"] is True
    assert res["strong_4e_full_implies_strong_5e_full"] is True
    assert res["ail_implies_strong_5e_shift_with_one_qbar_indep_axis"] is True


def test_mission1_conjecture_taxonomy_truth_table_and_minimal_escape() -> None:
    rows = build_conjecture_taxonomy_table()
    by_id = {r.conjecture_id: r for r in rows}
    assert len(rows) == 9
    assert by_id["4E"].verdict_pi_pow_pi == "VACUOUS"
    assert by_id["4E"].governed_by_ail is True

    holds_ids = (
        "Strong4E",
        "Strong5E",
        "Strong6E",
        "RoyStructuralRank",
        "SharpRankBound_dl_d_plus_l",
        "AnalyticSubgroupMult_QbarLie",
        "AnalyticSubgroup_NonQbarLie_RuleA2",
    )
    for cid in holds_ids:
        r = by_id[cid]
        assert r.governed_by_ail is True
        assert r.verdict_pi_pow_pi == "HOLDS_IN_LOCK_1"
        assert r.verdict_two_two_sqrt2 == "HOLDS_IN_LOCK_1"
        assert r.verdict_tet4_22_div_7 == "HOLDS_IN_LOCK_1"
        assert r.verdict_tet4_pi == "HOLDS_IN_LOCK_1"
        assert r.minimal_escaping_dim is None

    esc = by_id["Roy2001_SchanuelSubgroup_SmallTrdeg"]
    assert esc.governed_by_ail is False
    assert esc.verdict_pi_pow_pi == "REFUTES_LOCK_1"
    assert esc.verdict_two_two_sqrt2 == "REFUTES_LOCK_1"
    assert esc.verdict_tet4_22_div_7 == "REFUTES_LOCK_1"
    assert esc.verdict_tet4_pi == "REFUTES_LOCK_1"
    assert esc.minimal_escaping_dim == (3, 3, 1)
    assert esc.minimal_lattice_dim_and_rank == (1, 1, 1, 3)


def test_mission1_galois_22_7_lock1b_and_exact_q_nullspace() -> None:
    gal = analyze_galois_torus_case(22, 7, prime_split=True)
    assert gal.core_defect == 1
    assert gal.defect_non_smooth == 1
    assert gal.defect_all_branches == 1
    assert gal.core_trdeg == 2
    assert gal.core_dim == 3

    # Exact rational nullspace of [[1, sqrt(2)], [I, I*sqrt(2)]] over Q^2 must be 0,
    # whereas [[1, -1, sqrt(2)], [I, -I, beta]] must have 1-dim Q-kernel spanned by (1, 1, 0)^T.
    H_trivial = sp.Matrix([[1, sp.sqrt(2)], [sp.I, sp.I * sp.sqrt(2)]])
    ns0 = _rational_nullspace_of_qbar_matrix(H_trivial, ())
    assert ns0.cols == 0

    beta = sp.root(sp.Rational(22, 7) ** 22, 7)
    H_nontrivial = sp.Matrix([[1, -1, sp.sqrt(2)], [sp.I, -sp.I, beta]])
    ns1 = _rational_nullspace_of_qbar_matrix(H_nontrivial, ())
    assert ns1.cols == 1
    assert sp.simplify(ns1[0, 0] - ns1[1, 0]) == 0
    assert ns1[2, 0] == 0


# ---------------------------------------------------------------------------------------------
# Mission 2 Tests — Universal Lock 4C Across G_a^{d0} x G_m^{d1}
# ---------------------------------------------------------------------------------------------
def test_mission2_universal_lock_4c_exhaustive_scan(m2_scan_result: dict) -> None:
    assert m2_scan_result["universal_lock_4c_holds"] is True
    assert m2_scan_result["dim_pairs_scanned"] == 27
    assert m2_scan_result["dim_param_triples_scanned"] == 74
    assert m2_scan_result["total_group_instances_verified"] == 573
    assert m2_scan_result["counterexamples_found"] == []
    assert len(m2_scan_result["sample_verified_instances"]) == 12
    assert all(s["governed_by_ail"] is True for s in m2_scan_result["sample_verified_instances"])


def test_mission2_o3_positive_controls(m2_scan_result: dict) -> None:
    controls = {c["instance_id"]: c for c in m2_scan_result["positive_controls"]}
    assert len(controls) == 4

    hl = controls["O3_HermiteLindemann_GaGm"]
    assert hl["lattice_rank_l"] == 0
    assert (hl["h_sub_additive_dim"], hl["h_sub_torus_dim"]) == (0, 0)
    assert hl["governed_by_ail"] is True
    assert hl["escapes_lock_1"] is False

    gs = controls["O3_GelfondSchneider_Gm2"]
    assert gs["lattice_rank_l"] == 0
    assert (gs["h_sub_additive_dim"], gs["h_sub_torus_dim"]) == (0, 0)
    assert gs["governed_by_ail"] is True
    assert gs["escapes_lock_1"] is False

    five_exp = controls["O3_FiveExponentials_GaGm3_RuleA1_partial"]
    assert five_exp["rule_a1_qbar_lie_subalgebra"] is False
    assert five_exp["rule_a2_qbar_valued_lattice"] is True
    assert five_exp["governed_by_ail"] is True
    assert five_exp["escapes_lock_1"] is False

    sch3 = controls["O3_Schanuel_n3_GaGm_RuleA2_dropped"]
    assert sch3["rule_a1_qbar_lie_subalgebra"] is True
    assert sch3["rule_a2_qbar_valued_lattice"] is False
    assert sch3["lattice_rank_l"] == 3
    assert sch3["governed_by_ail"] is False
    assert sch3["escapes_lock_1"] is True


def test_mission2_custom_coupled_ga_gm3_and_non_ail_detector() -> None:
    # d0=2, d1=3, m=3 with Q(sqrt(3), beta_{22/7}) algebraic couplings inside Lie(G)
    beta = sp.root(sp.Rational(22, 7) ** 22, 7)
    L_custom = sp.Matrix(
        [
            [1, 0, 0],
            [sp.sqrt(3), 1, 0],
            [0, 1, 0],
            [0, 0, 1],
            [0, beta, 2 * sp.sqrt(3)],
        ]
    )
    assert L_custom.rank() == 3

    # Any AIL-admissible Gamma point inside W = im(L_custom) must lie in H_sub <= W:
    # Notice row3=col2, row4=col3, and row5 = beta*row3 + 2*sqrt(3)*row4 forces
    # H_m * q = 0 for rational q => q3 = q4 = q5 = 0 unless W_a adds additive directions.
    # Actually row1 + 0*row2? row1 = z1, row2 = sqrt(3)*z1 + z2 => W_a = span{(0,1)} has dim 1 if z1=0 -> wait
    # only z2 with row3=z2! No: H_a acts on (x1, x2) via H = [sqrt(3), -1, 1, 0, 0; 0, 0, -beta, -2*sqrt(3), 1]
    # Look! On (x1, x2, y1, y2, y3): y1 = -sqrt(3)*x1 + x2 has algebraic mix when z1, z2 != 0!
    # So rational Q inside W_m alone is (0,0,0), and additive x inside W_a alone has z1=1, z2=-sqrt(3) =>
    # wait (x1=1, x2=0, y=0) lies in W_a? Check L*[1, -sqrt(3), 0]^T = (1, 0, -sqrt(3), 0, ...), NOT y=0!
    # Test directly with an admissible Q_s vs an AIL-violating Q_s!
    gov, ha_dim, hm_dim, in_sub = verify_rule_a1_a2_governed_by_ail(
        2,
        3,
        L_custom,
        (),
        x_coords_of_Lgamma=[sp.Matrix([[0], [0]])],
        y_coords_of_Lgamma_in_u=[DomainMatrix.zeros((3, 2), QQ)],
    )
    assert gov is True and in_sub is True
    assert ha_dim == 1 and hm_dim == 0

    # Inject a fake non-AIL vector outside H_sub (e.g. y = [1, 0, 0] * u_1 while W_m has q = 0):
    # verifier MUST catch in_sub == False!
    bad_Q = DomainMatrix({0: {0: QQ(1)}}, (3, 2), QQ)
    gov_bad, _, _, in_bad = verify_rule_a1_a2_governed_by_ail(
        2,
        3,
        L_custom,
        (),
        x_coords_of_Lgamma=[sp.Matrix([[0], [0]])],
        y_coords_of_Lgamma_in_u=[bad_Q],
    )
    assert in_bad is False and gov_bad is False


# ---------------------------------------------------------------------------------------------
# Mission 3 Tests — Stage-2B Obstruction & Chardin-Philippon Analysis
# ---------------------------------------------------------------------------------------------
def test_mission3_dw_coprimality_and_resultant_drop() -> None:
    dw = verify_dw_coprimality_and_resultant_drop()
    assert dw["darboux_eigenvalue_verified"] is True
    assert dw["deg_x0_ge_1_dvd_dW_impossible"] is True
    assert dw["irreducible_x0_dep_coprime_to_dW"] is True
    assert dw["resultant_vanishing_orders_by_T"] == {1: 0, 2: 1, 3: 2}
    assert dw["resultant_order_formula"] == "T - 1"
    assert dw["small_scale_2_1_3_5_naive_res_degree"] == 4
    assert dw["small_scale_2_1_3_5_naive_res_fails_pure_torus"] is True
    assert dw["asymptotic_scale_naive_res_deg_exp"] == 25
    assert dw["asymptotic_scale_naive_res_grid_needed_exp"] == 50
    assert dw["asymptotic_scale_iterated_res_deg_exp"] == 50
    assert dw["asymptotic_scale_iterated_res_grid_needed_exp"] == 100


def test_mission3_philippon_subgroup_table_completeness_and_tightness() -> None:
    rows = build_philippon_subgroup_table()
    assert len(rows) == 10
    assert all(r.passes_on_scale for r in rows)
    assert all(r.exponent_slack_N == r.lhs_exponent_N - r.rhs_exponent_N for r in rows)
    assert all(r.exponent_slack_N >= 1 for r in rows)

    pairs_covered = {(r.h0, r.h1) for r in rows}
    assert pairs_covered == {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)}

    by_id = {r.subgroup_id: r for r in rows}
    assert min(r.exponent_slack_N for r in rows) == 1
    assert by_id["H_0_0_trivial"].exponent_slack_N == 1
    assert by_id["H_0_0_trivial"].lhs_exponent_N == 40
    assert by_id["H_0_0_trivial"].rhs_exponent_N == 39


def test_mission3_critical_subtle_subgroups_0_G2_and_Ga_G2() -> None:
    by_id = {r.subgroup_id: r for r in build_philippon_subgroup_table()}

    # {0} x G_2 with torsion (e.g. e^{i*pi} = -1): lattice rank drops to 1 mod H, yet T survives!
    g02_tor = by_id["H_0_2_point_x_G2_torsion"]
    assert g02_tor.w_in_lie_h is False
    assert g02_tor.m_w_factor == 1
    assert g02_tor.orbit_rank_min == 1
    assert g02_tor.lhs_exponent_N == 29
    assert g02_tor.rhs_exponent_N == 25
    assert g02_tor.exponent_slack_N == 4

    # G_a x G_2 with n3 != 0: whole Z^2 lattice can collapse to 1 coset, yet T=N^18 > D1=N^7!
    ga_g2_tr = by_id["H_1_2_Ga_x_G2_transverse"]
    assert ga_g2_tr.w_in_lie_h is False
    assert ga_g2_tr.m_w_factor == 1
    assert ga_g2_tr.orbit_rank_min == 0
    assert ga_g2_tr.lhs_exponent_N == 18
    assert ga_g2_tr.rhs_exponent_N == 7
    assert ga_g2_tr.exponent_slack_N == 11

    # G_a x G_2 with n3 = 0: W <= Lie(H) drops T, yet Q+Q*tau independence keeps >= S' ~ N^11 > D1=N^7!
    ga_g2_winv = by_id["H_1_2_Ga_x_G2_W_invariant"]
    assert ga_g2_winv.w_in_lie_h is True
    assert ga_g2_winv.m_w_factor == 0
    assert ga_g2_winv.orbit_rank_min == 1
    assert ga_g2_winv.lhs_exponent_N == 11
    assert ga_g2_winv.rhs_exponent_N == 7
    assert ga_g2_winv.exponent_slack_N == 4


def test_mission3_small_degree_svd_positive_controls_outside_part2(m3_svd_result: dict) -> None:
    pos = m3_svd_result["positive_controls_outside_part2"]
    assert set(pos) == {
        "log2_log3_1_sqrt2_at_1_1_2_4",
        "pi_data_at_1_1_3_4",
        "pi_data_at_2_1_3_5",
        "generic_nontorsion_at_0_2_1_6",
    }
    for key, rec in pos.items():
        assert rec["outside_part2_ode_bound"] is True, key
        assert rec["row_normalized"] is True, key
        assert rec["dps"] == 120, key
        assert rec["num_cols"] >= rec["num_rows"], key
        assert rec["full_row_rank"] is True, key
        assert rec["sigma_min"] > 1e-25, key
        assert rec["condition_number"] < 1e25, key


def test_mission3_small_degree_svd_o3_negative_controls(m3_svd_result: dict) -> None:
    neg = m3_svd_result["o3_negative_controls"]
    pos = m3_svd_result["positive_controls_outside_part2"]
    assert set(neg) == {
        "tau_zero_1_1_2_3",
        "ab_zero_1_1_2_3",
        "hl_dependent_triple_2_1_2_4",
        "pi_torsion_D1_2_T_1_S_6",
    }
    for key, rec in neg.items():
        assert rec["num_cols"] >= rec["num_rows"], key
        assert rec["row_normalized"] is True, key
        assert rec["full_row_rank"] is False, key
        assert rec["sigma_min"] < 1e-100, key

    # Exact apples-to-apples comparison at (D0=0, D1=2, T=1, S=6) (both 27x36):
    # non-torsion generic datum passes cleanly, whereas pi torsion datum collapses via X3^2 - 1 = 0!
    tor = neg["pi_torsion_D1_2_T_1_S_6"]
    gen = pos["generic_nontorsion_at_0_2_1_6"]
    assert (tor["num_rows"], tor["num_cols"]) == (gen["num_rows"], gen["num_cols"]) == (27, 36)
    assert tor["sigma_min"] < 1e-200
    assert gen["sigma_min"] > 1e-12


def test_mission3_closure_assessment_and_json_roundtrip(
    m2_scan_result: dict,
    m3_svd_result: dict,
) -> None:
    t0 = time.perf_counter()
    msg = m3_svd_result["lean_closure_assessment"]
    assert "Chardin" in msg and "Philippon" in msg
    assert "Ideal.minimalPrimes" in msg
    assert "Submodule.finrank" in msg

    payload = {
        "m2_holds": m2_scan_result["universal_lock_4c_holds"],
        "m2_instances": m2_scan_result["total_group_instances_verified"],
        "m3_pos": list(m3_svd_result["positive_controls_outside_part2"].keys()),
        "m3_neg": list(m3_svd_result["o3_negative_controls"].keys()),
    }
    decoded = json.loads(json.dumps(payload))
    assert decoded == payload
    assert time.perf_counter() - t0 < 1.0
