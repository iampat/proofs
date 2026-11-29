"""Tests for prm_search.double_lock_laurent_probe.

Each block pairs a claim of curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md with a
control: a true negative that the same code must reject (O3), or a published threshold that the
same code must reproduce from its parameters alone (O4).
"""

from __future__ import annotations

import json
import time
from fractions import Fraction

import mpmath as mp
import sympy as sp
from mpmath import iv

from prm_search import double_lock_laurent_probe as probe


# ---------------------------------------------------------------------------------------------
# 1. Tower constants
# ---------------------------------------------------------------------------------------------
def test_two_enclosure_methods_overlap_and_are_tight() -> None:
    a = probe.pi_tower_enclosure_iv()
    b = probe.pi_tower_enclosure_mpfr()
    dual = probe.pi_tower_dual()
    for name in probe.TOWER_NAMES:
        assert max(a[name][0], b[name][0]) <= min(a[name][1], b[name][1]), name
        lo, hi = dual[name]
        assert lo <= hi
        assert hi - lo < Fraction(1, 2**700), name  # more than 200 decimal digits


def test_tower_constants_match_the_round_4_values() -> None:
    rep = probe.tower_constants_report()
    assert rep["w2"]["value"].startswith("36.46215960720791")
    assert rep["w3"]["value"].startswith("1340164183006357435.297")
    assert rep["lnN_H"]["value"].startswith("1534125992232322191.60")
    assert rep["log10_tet4_pi"].startswith("666262452970848503.9")


# ---------------------------------------------------------------------------------------------
# 2. Rank audit
# ---------------------------------------------------------------------------------------------
def test_rank_facts_separate_proved_from_open() -> None:
    status = {f["statement"]: f["status"] for f in probe.RANK_FACTS}
    assert sum(s.startswith("proved") for s in status.values()) == 4
    assert status["rank_Q(Sigma) = 5"] == "open"
    lean = [f for f in probe.RANK_FACTS if "Lean" in f["status"]]
    assert len(lean) == 1 and "dim_span_superroot_ge_three" in lean[0]["reason"]


def test_no_small_integer_relation_among_tower_numbers() -> None:
    rep = probe.bounded_relation_exclusion()
    assert rep["lattice_is_unchanged"]
    assert int(rep["certified_bound_M"]) > 10**33
    assert rep["pslq_relation_found_up_to_1e18"] is None
    assert "not a rank certificate" in rep["meaning"]


def test_relation_certificate_refuses_a_planted_relation() -> None:
    """True negative: y = 3 + 2*pi - 5*pi^pi satisfies a relation with coefficients up to 5."""
    enc = probe.pi_tower_dual()
    pi_e, w2_e = enc["pi"], enc["w2"]
    planted = (3 + 2 * pi_e[0] - 5 * w2_e[1], 3 + 2 * pi_e[1] - 5 * w2_e[0])
    cert = probe.relation_exclusion_bound([(Fraction(1), Fraction(1)), pi_e, w2_e, planted], 120)
    assert cert["lattice_is_unchanged"]
    assert cert["certified_bound_M"] < 5


def test_lll_keeps_the_lattice() -> None:
    basis = [[1, 0, 0, 1234567], [0, 1, 0, 7654321], [0, 0, 1, 1357911]]
    reduced = probe.lll_reduce(basis)
    assert abs(int(sp.Matrix([r[:3] for r in reduced]).det())) == 1
    for row in reduced:
        assert row[3] == row[0] * 1234567 + row[1] * 7654321 + row[2] * 1357911


# ---------------------------------------------------------------------------------------------
# 3. Product grids
# ---------------------------------------------------------------------------------------------
def test_the_five_tower_points_are_recognised() -> None:
    for name, expected in (("i*pi", "-1"), ("L", "pi"), ("pi*L", "pi^pi"), ("w2*L", "tet3(pi)"),
                           ("w3*L", "tet4(pi)")):
        point = probe.lattice_point(probe.ATOMS[name])
        assert point is not None and point[1] == expected
    assert probe.lattice_point(probe.ATOMS["pi^2*L"]) is None
    assert probe.lattice_point(probe.mono_mul(probe.ATOMS["i"], probe.ATOMS["i*pi"])) is None  # -pi: e^pi


def test_no_atom_grid_uses_tower_values_only() -> None:
    small = probe.enumerate_atom_grids(2)
    assert small["grids_checked"] == 78 * 78
    assert small["grids_with_only_tower_values"] == 0
    assert small["min_extra_exponentials"] == 1
    full = probe.enumerate_atom_grids(3)
    assert full["grids_checked"] == (78 + 286) ** 2
    assert full["grids_with_only_tower_values"] == 0 and full["min_extra_exponentials"] == 1


def test_a_one_row_grid_uses_tower_values_only() -> None:
    """Control for the enumerator: the 1 x 5 configuration uses tower values only."""
    g = probe.grid_report(("1",), ("i*pi", "L", "pi*L", "w2*L", "w3*L"))
    assert g.extra_count == 0
    assert set(g.tower_values) == {"-1", "pi", "pi^pi", "tet3(pi)", "tet4(pi)"}
    g = probe.grid_report(("1", "pi", "w2", "w3"), ("L",))
    assert g.extra_count == 0


def test_the_grid_proposed_in_the_brief_needs_three_extra_exponentials() -> None:
    g = probe.grid_report(("i*pi", "L", "pi*L"), ("1", "pi", "i*pi/L"))
    assert (g.d, g.ell) == (3, 3)
    assert set(g.extra) == {"e^(i*pi^2)", "pi^(pi^2)", "e^(pi^2/L)"}
    assert set(g.tower_values) == {"-1", "pi", "pi^pi"}
    g = probe.grid_report(("1", "i"), ("i*pi", "L", "pi*L"))
    assert "e^pi" in g.extra  # this grid is settled by Nesterenko's theorem, not by the tower


def test_nearest_proved_neighbours_all_need_extra_exponentials() -> None:
    rows = probe.neighbour_report()
    assert len(rows) == 6
    assert all(not r["only_tower_values"] for r in rows)
    first = rows[0]
    assert first["shape"] == [2, 3] and probe.small_degree_line3(2, 3)
    assert set(first["extra_exponentials"]) == {"pi^(pi^2)", "pi^(pi^3)"}
    second = rows[1]
    assert probe.small_degree_line2(3, 3)
    assert set(second["extra_exponentials"]) == {"pi^(pi^2)", "pi^(pi^3)", "pi^(pi^4)"}
    assert [r["unconditional"] for r in rows].count(False) == 1


def test_free_lattice_has_no_two_by_two_grid() -> None:
    rep = probe.free_grid_exhaustive_check(random_trials=120)
    assert rep["box_pairs_tested"] == 2400 and rep["random_pairs_tested"] == 120
    assert rep["max_nullity"] == 1


def test_nullity_control_detects_proportional_columns() -> None:
    """If v12 = 2*v11 the columns are dependent and every (u, 2u) solves the equation: nullity 5."""
    assert probe.second_row_nullity((1, 0, 0, 0, 0), (2, 0, 0, 0, 0)) == 5
    assert probe.second_row_nullity((0, 1, 0, 0, 0), (0, 0, 1, 0, 0)) == 1
    v = [Fraction(x) for x in (2, 1, 0, 3, 0)]
    w = [Fraction(x) for x in (0, 0, 1, 0, 5)]
    assert probe.free_product(v, w) == probe.free_product(w, v)


# ---------------------------------------------------------------------------------------------
# 4. Exponent count
# ---------------------------------------------------------------------------------------------
def test_exponent_count_reproduces_published_thresholds() -> None:
    table = probe.benchmark_table()
    failed = [name for name, ok in table["checks"].items() if not ok]
    assert not failed, failed
    assert len(table["checks"]) == 14


def test_lp_agrees_with_closed_forms_on_a_grid_of_shapes() -> None:
    for d0, d1, ell, method in ((0, 2, 3, "schneider"), (0, 3, 6, "schneider"), (0, 4, 2, "gelfond"),
                                (1, 3, 2, "gelfond"), (1, 1, 3, "schneider"), (1, 1, 4, "gelfond")):
        closed = (probe.schneider_exponent if method == "schneider" else probe.gelfond_exponent)(d0, d1, ell)
        assert closed >= 1
        assert probe.aux_function_exponent_lp(d0, d1, ell, method) == closed, (d0, d1, ell, method)


def test_lp_gives_nothing_when_the_hypothesis_fails() -> None:
    """True negative for the count: a single exponential on G_m with any number of points."""
    for ell in (1, 2, 5):
        assert probe.aux_function_exponent_lp(0, 1, ell, "schneider") <= 1
        assert probe.trdeg_strict(probe.schneider_exponent(0, 1, ell)) == 0


def test_redundant_variables_increase_the_exponent_to_the_closed_form() -> None:
    values = [probe.aux_function_exponent_lp(0, 3, 3, "schneider", redundant_k=k) for k in (1, 2, 8)]
    assert values[0] == Fraction(15, 12)  # (d*l + l + d) / (2(l + d)), the direct count of the source
    assert values[0] < values[1] < values[2] < probe.schneider_exponent(0, 3, 3) == Fraction(3, 2)


def test_four_exponentials_is_not_claimed() -> None:
    assert probe.schneider_exponent(0, 2, 2) == 1
    assert probe.trdeg_strict(probe.schneider_exponent(0, 2, 2)) == 0
    assert not probe.six_exponentials(2, 2) and probe.six_exponentials(2, 3)


def test_brownawell_waldschmidt_is_the_boundary_case() -> None:
    assert probe.gelfond_exponent(1, 2, 2) == 2
    assert not probe.small_degree_line3(2, 2)
    assert probe.small_degree_line3(2, 3) and probe.small_degree_line3(3, 2)


def test_tower_exponents_stay_below_two_for_every_rank() -> None:
    table = probe.tower_shape_table()
    assert table["largest_trdeg_bound"] == 1
    assert Fraction(table["largest_exponent"]) == Fraction(11, 6)
    for r in (1, 2, 5, 50, 10**6):
        s, g = probe.schneider_exponent(1, 1, r), probe.gelfond_exponent(1, 1, r)
        assert s == Fraction(2 * r, r + 1) < 2
        assert g == Fraction(2 * r + 1, r + 1) < 2
        assert probe.trdeg_strict(g) == 1
    for m in (1, 2, 3, 4, 100):
        assert probe.gelfond_exponent(1, m, 1) < 2 and probe.schneider_exponent(1, m, 1) == 1


def test_an_eight_by_eight_grid_would_be_needed() -> None:
    """H is refuted by transcendence degree 5 on five points.  A square grid reaches that at 8 x 8."""
    need = probe.smallest_refuting_square_grid()
    assert need["d"] == 8 and "count" in need["bound"]
    assert probe.gelfond_exponent(1, 8, 8) == 5 and probe.gelfond_exponent(1, 7, 7) == Fraction(9, 2)
    assert probe.trdeg_strict(probe.gelfond_exponent(1, 7, 7)) == 4


def test_laurent_determinant_exponent_is_below_four_thirds() -> None:
    for r in range(1, 9):
        plain = probe.determinant_exponent(r)
        mult = probe.determinant_exponent(r, multiplicities=True)
        assert plain == probe.determinant_exponent_lp(r)
        assert mult == probe.determinant_exponent_lp(r, multiplicities=True)
        assert plain <= mult < Fraction(4, 3)
    assert probe.determinant_exponent(5) == Fraction(5, 4)
    assert probe.determinant_table()["critical_trdeg"] == 1


# ---------------------------------------------------------------------------------------------
# 5. Holomorphy and the decoys
# ---------------------------------------------------------------------------------------------
def test_unit_cell_identities_are_exact() -> None:
    ids = probe.unit_cell_identities()
    booleans = {key: value for key, value in ids.items() if isinstance(value, bool)}
    assert len(booleans) == 7
    for key, value in booleans.items():
        assert value, key
    # independent of how sympy prints: substitute numbers into the exact coefficients
    sym = probe.unit_cell_symbolic()
    lam, tau, b = sym["symbols"]
    at = {lam: sp.Rational(3, 2), tau: sp.Rational(7, 3), b: sp.Rational(5, 4)}
    assert sym["four_point_coefficients"][4].subs(at) == sp.Rational(9, 4) * sp.Rational(49, 9) * (1 - sp.Rational(25, 16))
    assert sp.simplify(sym["three_point_coefficients"][2].subs(at) - sp.I * sp.Rational(7, 2) * sp.Rational(1, 4)) == 0


def test_exact_orders_of_vanishing() -> None:
    for a_deg, k_deg, cell in ((2, 2, probe.box_cell(2, 2)), (3, 2, probe.box_cell(3, 2)),
                               (2, 3, probe.box_cell(3, 2))):
        assert probe.vanishing_order(cell, a_deg, k_deg, 1, 1) == probe.holomorphic_order(a_deg, k_deg)
        for num, den in ((5, 7), (9, 8), (3, 1)):
            assert probe.vanishing_order(cell, a_deg, k_deg, num, den) == probe.anisotropic_order(a_deg, k_deg)
    assert probe.holomorphic_order(2, 2) == 6 and probe.anisotropic_order(2, 2) == 4
    assert probe.holomorphic_order(3, 2) == 15 and probe.anisotropic_order(3, 2) == 9


def test_anisotropy_is_invisible_on_real_or_imaginary_points_alone() -> None:
    """Control: E_b = exp on the real axis, and E_b(z) = exp(b z) on the imaginary axis."""
    real_points = [(0, 0), (2, 0), (4, 0), (6, 0)]
    imaginary_points = [(0, 0), (0, 3), (0, 6), (0, 9)]
    for num, den in ((1, 1), (5, 7), (9, 8)):
        assert probe.vanishing_order(real_points, 2, 2, num, den) == 6
        assert probe.vanishing_order(imaginary_points, 2, 2, num, den) == 6


def test_holomorphic_order_holds_on_irregular_points() -> None:
    points = [(0, 0), (1, 2), (3, -1), (-2, 5), (4, 4), (7, 1)]
    assert probe.vanishing_order(points, 3, 2, 1, 1) == 15
    assert probe.vanishing_order(points, 3, 2, 2, 3) == 9


def test_schwarz_inequality_holds_at_pi() -> None:
    rep = probe.cr_defect_at_pi()
    assert rep["all_hold"] and len(rep["rows"]) == 3
    assert rep["c6"].startswith("12.0494373869")
    lo, hi = rep["rows"][-1]["re_psi_over_c6_s6"]
    assert abs(lo - 1) < 1e-12 and abs(hi - 1) < 1e-12


def test_anisotropic_model_takes_the_value_minus_one_at_i_t() -> None:
    """The model E_b, b = pi/t, satisfies E_b(i t) = -1 at the base t (cf. the Lean barrier theorem)."""
    old = iv.dps
    iv.dps = 60
    try:
        t = iv.mpf("3.5")
        rows = probe._cell_rows(iv.mpf(1), iv.log(t), t, iv.pi, probe.UNIT_CELL)
        e_at_it = rows[2][2]
        lo_sq, hi_sq = probe._abs_sq_bounds(e_at_it + 1)
        assert lo_sq == 0 and hi_sq < Fraction(1, 10**100)
        zeta = rows[2][1]
        assert probe._ends(zeta.imag)[0] == Fraction(7, 2)
    finally:
        iv.dps = old


def test_all_decoys_violate_the_schwarz_inequality() -> None:
    rep = probe.decoy_cr_report()
    assert rep["decoys"] == 23
    assert rep["anisotropic_model_violates_schwarz"] == 23
    assert rep["anisotropic_c4_nonzero"] == 23
    assert rep["real_grid_control_violations"] == 0 and rep["real_grid_control_holds"] == 23
    assert rep["fourth_super_roots"] == 12 and rep["fourth_super_roots_broken_by_both_tests"] == 12
    assert rep["true_exp_loses_euler_identity"] == 20  # all but the three odd multiples of pi
    assert rep["true_exp_decoys_broken"] == 23
    odd = [r for r in rep["rows"] if r["family"] == "odd_multiple_pi"]
    assert len(odd) == 3 and not any(r["true_exp_euler_residual_nonzero"] or r["in_order_window_3_4"] for r in odd)
    ultra = [r for r in rep["rows"] if r["family"] == "ultra_near_pi_fourth_super_root"]
    assert len(ultra) == 2
    for r in ultra:
        assert r["anisotropic_model"]["log10_abs_b_minus_1"] < -150
        assert r["anisotropic_model"]["schwarz_order_6_violated"]


def test_decoy_test_does_not_fire_at_pi_itself() -> None:
    """Negative control: an interval around pi must not be reported as a violation."""
    with mp.workdps(720):
        eps = mp.mpf(10) ** -600
        lo, hi = mp.pi - eps, mp.pi + eps
    rep = probe.cr_defect_at_base(lo, hi)
    assert not rep["c4_nonzero_certified"]
    assert not rep["schwarz_order_6_violated"]
    assert not rep["real_grid_control_violated"]


def test_laurent_bound_holds_and_gain_grows() -> None:
    table = probe.laurent_bound_table()
    assert table["all_hold"]
    gains = [r["schwarz_gain_log10"] for r in table["rows"]]
    assert gains[:2] == [0.0, 0.0]  # the points do not fit inside |z| < A yet
    assert 0 < gains[2] < gains[3] < gains[4]
    assert all(r["det_nonzero_certified"] for r in table["rows"])
    assert [r["L"] for r in table["rows"]] == [4, 6, 12, 20, 28]


def test_interval_elimination_matches_expansion() -> None:
    old = iv.dps
    iv.dps = 80
    try:
        rows = probe._cell_rows(iv.mpf(1), iv.log(iv.pi), iv.pi, iv.pi, probe.UNIT_CELL)
        a = probe._iv_det(rows)
        b = probe._iv_gauss_det(rows)
        assert probe._abs_sq_bounds(a - b)[0] == 0
        assert probe._abs_sq_bounds(a - b)[1] < Fraction(1, 10**120)
    finally:
        iv.dps = old


def test_resolution_scale_matches_round_4_numbers() -> None:
    rep = probe.resolution_law()
    assert rep["ln_N_under_H"].startswith("1534125992232322191.6")
    assert rep["omega4_log_derivative_of_tet4_at_pi"].startswith("1.555663687562783e+20")
    assert rep["rows_times_ln_E_needed"].startswith("1.53413e+18")


# ---------------------------------------------------------------------------------------------
# 6. Arithmetic side
# ---------------------------------------------------------------------------------------------
def test_formal_unit_cell_determinant_is_an_explicit_polynomial() -> None:
    points, a_deg, k_deg = probe.FORMAL_GRIDS["unit cell {0, L, i*pi, L + i*pi}"]
    data = probe.formal_determinant(points, a_deg, k_deg)
    p, lam = data["symbols"]["p"], data["symbols"]["l"]
    assert sp.expand(data["expr"] - p * (4 * lam**2 - p * (p - 1) ** 2)) == 0
    assert data["generators_used"] == ["p", "l"] and data["total_degree"] == 4


def test_formal_determinants_two_evaluations_agree() -> None:
    rep = probe.formal_determinant_report()
    cell = rep["unit cell {0, L, i*pi, L + i*pi}"]["evaluation"]
    assert cell["nonzero_certified"] and cell["two_methods_overlap"]
    assert cell["real_part"].startswith("-28.7990881948001118792")
    for name in ("3 x 2 cell {m1*L + m0*i*pi}", "tower points {0, L, pi*L, w2*L}"):
        assert rep[name]["evaluation"]["two_methods_overlap"], name
        assert rep[name]["evaluation"]["nonzero_certified"], name


def test_hypothesis_removes_exactly_one_generator() -> None:
    rep = probe.formal_determinant_report()
    top = rep["top of the tower {0, i*pi, w2*L, w3*L}"]
    assert top["generators_used"] == ["p", "l", "w2", "w3", "w4"]
    assert top["generators_used_under_H"] == ["p", "l", "w2", "w3"]
    assert isinstance(top["evaluation"], str) and "not computable" in top["evaluation"]
    count = probe.generator_count_under_h()
    assert count["trdeg_upper_bound_under_H"] == 4 and count["trdeg_upper_bound_without_H"] == 5
    assert count["predimension_under_H"] == count["trdeg_upper_bound_under_H"] - count["points"] == -1
    assert count["proved_lower_bound"] == 1


# ---------------------------------------------------------------------------------------------
# 7. Theorem audit and Stage B gate
# ---------------------------------------------------------------------------------------------
def test_no_grid_theorem_accepts_a_one_by_five_configuration() -> None:
    rows = probe.theorem_audit_report()
    grid_rows = [r for r in rows if r["shape_hypothesis_met_by_1x5"] is not None]
    assert len(grid_rows) == 6
    assert not any(r["shape_hypothesis_met_by_1x5"] for r in grid_rows)
    assert sum(r["needs_technical_hypothesis"] for r in rows) == 1
    assert len(rows) == 10


def test_base_free_statements_are_recorded() -> None:
    """O3 for the transcendence-degree statements: none of them depends on the base beyond its type."""
    rows = probe.BASE_FREE_STATEMENTS
    assert len(rows) == 4
    assert all(r["holds_for_every_base"] for r in rows)
    assert sum(r["holds_for_every_base"] is True for r in rows) == 2


def test_stage_b_gate_gives_no_positive_reward() -> None:
    gate = probe.stage_b_gate()
    assert len(gate) == 5
    assert [m.reward for m in gate] == [float("-inf"), float("-inf"), 0.0, 0.0, 0.0]
    assert not gate[0].sound and all(m.sound for m in gate[1:])
    mixed = gate[2]
    assert mixed.separates_pi_from_anisotropic_model and mixed.separates_pi_from_true_exp_at_super_root
    assert all(m.trdeg_proved < m.trdeg_needed == 5 for m in gate)
    # every mechanism that a decoy satisfies, or that holds in the barrier model, has no power
    assert all(m.reward <= 0 for m in gate if m.holds_in_ordered_barrier_model)


# ---------------------------------------------------------------------------------------------
# 8. Snapshot and budget
# ---------------------------------------------------------------------------------------------
def test_snapshot_file_matches_a_fresh_run() -> None:
    assert probe.SNAPSHOT_PATH.exists(), "run: python -m prm_search.double_lock_laurent_probe --write-snapshot"
    stored = json.loads(probe.SNAPSHOT_PATH.read_text(encoding="utf-8"))
    assert stored["verdict"].startswith("OBSTRUCTION")
    assert stored["stage_b_reward_of_the_route"] == 0.0
    assert stored["exponent_count"]["benchmarks"]["all_pass"] is True
    assert stored["exponent_count"]["tower_shapes"]["largest_trdeg_bound"] == 1
    assert stored["holomorphy"]["decoys"]["anisotropic_model_violates_schwarz"] == 23
    assert stored["product_grids"]["atom_enumeration"]["grids_with_only_tower_values"] == 0
    assert "equivalent to t != pi" in stored["holomorphy"]["decoys"]["meaning"]
    fresh = probe.bounded_relation_exclusion()
    assert stored["rank_audit"]["bounded_relation_exclusion"]["certified_bound_M"] == fresh["certified_bound_M"]
    assert stored["tower_constants"]["w3"]["value"] == probe.tower_constants_report()["w3"]["value"]
    assert [m["reward"] for m in stored["stage_b_gate"]] == ["-inf", "-inf", 0.0, 0.0, 0.0]


def test_quick_snapshot_runs_within_budget() -> None:
    t0 = time.perf_counter()
    snap = probe.build_snapshot(quick=True)
    elapsed = time.perf_counter() - t0
    assert elapsed < 20.0, f"probe exceeded its budget: {elapsed:.1f} s"
    assert snap["model"] == "claude-fable-5-2" and snap["round"] == 4
    json.loads(probe.compact_json(snap))  # the snapshot is valid JSON
