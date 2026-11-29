"""Tests for prm_search.wave3_holonomy_hankel_blueprint (PiTower Round 5, deliverable R5.W3).

Run from the repository root:
    pitower/.venv/bin/pytest pitower/prm_search/test_wave3_holonomy_hankel.py pitower/contracts/ -q
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest
from gmpy2 import mpq
from mpmath import iv

from prm_search import wave3_holonomy_hankel_blueprint as w

NOTE_PATH = Path(__file__).resolve().parents[1] / "curriculum_memory" / "WAVE3_HANKEL_AND_ITERATED_EXP_AUDIT.md"
NOVELTY_TAGS = ("new mathematics", "first formalization", "re-formalization (prior:", "routine",
                "restatement (conditional)", "numerical")
EVIDENCE_CLASSES = ("Lean kernel", "certified computation", "LLM-audited (unrefereed)")


@pytest.fixture(scope="module")
def report() -> dict:
    return w.build_report()


@pytest.fixture(scope="module")
def hankel(report: dict) -> dict:
    return report["hankel_blueprint"]


# ---------------------------------------------------------------------------------------------
# Part 1.  The a = i system and the linear forms J_k
# ---------------------------------------------------------------------------------------------
def test_exact_fields_arithmetic() -> None:
    zeta = w.z8_zeta_pow(1)
    assert w.z8_zeta_pow(8) == w.Z8_ONE and w.z8_zeta_pow(4) == w.z8_scale(w.Z8_ONE, mpq(-1))
    root2 = w.z8_sub(zeta, w.z8_zeta_pow(3))
    assert w.z8_mul(root2, root2) == w.z8_scale(w.Z8_ONE, mpq(2))
    assert w.z8_from_q2(w.q2(0, 1)) == root2
    x = (mpq(3), mpq(-1, 2), mpq(5, 7), mpq(2))
    assert w.z8_mul(x, w.z8_inverse(x)) == w.Z8_ONE
    assert w.z8_real(w.z8_mul(x, w.z8_conj(x)))[0] > 0 and w.z8_imag(w.z8_mul(x, w.z8_conj(x))) == w.q2()
    assert w.q2_mul(w.q2(1, 1), w.q2(1, -1)) == w.q2(-1)
    assert w.GQ(1, 1) * w.GQ(1, -1) == w.GQ(2) and (w.GQ(3, 4) / w.GQ(3, 4)) == w.GQ(1)


def test_a_three_constructions_agree_and_are_gaussian_integers() -> None:
    sys_ = w.cdt_system()
    assert sys_["a_three_constructions_agree"] and sys_["a_integral"]
    a = sys_["a"]
    assert a[:6] == [w.GQ(1), w.GQ(1, 1), w.GQ(0, 4), w.GQ(-8, 8), w.GQ(-34), w.GQ(-74, -74)]
    assert len(a) == w.K_MAX + 1


def test_a_squared_times_delta_is_one() -> None:
    """A^2 * Delta = 1 as power series, checked on the closed form a_k = sum_j C(k,j)^2 i^j."""
    a = w.cdt_a_binomial(40)
    d0, d1, d2 = w.CDT_DELTA
    assert (d0, d1, d2) == (w.GQ(1), w.GQ(-2, -2), w.GQ(0, -2))
    sq = [w.GQ(0)] * 40
    for i in range(40):
        for j in range(40 - i):
            sq[i + j] = sq[i + j] + a[i] * a[j]
    for n in range(40):
        v = sq[n] * d0
        if n >= 1:
            v = v + sq[n - 1] * d1
        if n >= 2:
            v = v + sq[n - 2] * d2
        assert v == (w.GQ(1) if n == 0 else w.GQ(0))


def test_b_recurrence_values_and_denominators() -> None:
    sys_ = w.cdt_system()
    b = sys_["b"]
    assert b[:4] == [w.GQ(0), w.GQ(-2, 2), w.GQ(-6), w.GQ(mpq(-38, 3), mpq(-38, 3))]
    assert sys_["b_satisfies_recurrence"]
    assert sys_["lcm_times_b_integral"] and sys_["den_b_divides_lcm"]
    # an observation, exact for k <= 60: the denominators of b_k are odd
    assert sys_["den_b_all_odd"]
    assert w.lcm_table(10)[10] == 2520


def test_first_linear_forms_in_closed_form() -> None:
    js = w.j_exact_partial_fractions()
    quarter = mpq(1, 4)
    assert js[0][:2] == (w.q2(), w.q2(0, quarter))  # J_0 = pi sqrt(2)/4
    assert js[1][:2] == (w.q2(1), w.q2(-quarter))  # J_1 = 1 - pi/4
    assert js[2][:2] == (w.q2(0, mpq(-3, 4)), w.q2(0, quarter))  # J_2 = sqrt(2)(pi - 3)/4
    assert js[3][:2] == (w.q2(mpq(19, 12)), w.q2(mpq(-1, 2)))  # J_3 = 19/12 - pi/2


def test_antiderivative_has_no_logarithm_and_bridge_is_exact() -> None:
    bridge = w.bridge_identity_exact()
    assert bridge["k_max"] == 60
    assert bridge["all_log_coefficients_zero"]
    assert bridge["all_c_r_equal_b"] and bridge["all_c_s_equal_minus_i_a_over_2"]
    assert w.j_recurrence_exact()


def test_c_k_modulus_and_value() -> None:
    with mp.workdps(30):
        zeta = mp.exp(1j * mp.pi / 4)
        for k in (0, 1, 2, 5, 9):
            c = w.cdt_c(k)
            num = sum(mp.mpf(int(c[t].numerator)) / int(c[t].denominator) * zeta ** t for t in range(4))
            ref = mp.mpc(0, -mp.sqrt(2)) * mp.mpc(-mp.sqrt(2), -mp.sqrt(2)) ** k
            assert abs(num - ref) < mp.mpf(10) ** -25
            assert abs(abs(num) - mp.sqrt(2) * 2 ** k) < mp.mpf(10) ** -25


def test_three_enclosures_overlap_and_are_tight(hankel: dict) -> None:
    cert = hankel["interval_certificates"]
    assert cert["k_max"] == 60 and cert["report_digits"] == 110
    assert cert["all_three_overlap"] and cert["all_positive"] and cert["all_imaginary_parts_contain_zero"]
    assert cert["worst_rel_width_log10"] < -110
    assert all(r["gaussian_imaginary_part_log10_bound"] < -150 for r in cert["rows"])


def test_reported_enclosures_are_outward_and_contain_the_closed_form(hankel: dict) -> None:
    rows = hankel["interval_certificates"]["rows"]
    with w.working_precision(400):
        for k in (0, 1, 7, 30, 60):
            lo, hi = (Fraction(s) for s in rows[k]["J_iv"])
            assert lo < hi and (hi - lo) / lo < Fraction(1, 10 ** 108)
            x = w.j_closed_form_iv(k)
            x_lo, x_hi = (w._raw_to_fraction(e) for e in x._mpi_)
            assert lo <= x_lo and x_hi <= hi


def test_quadrature_sanity_of_the_original_integral(hankel: dict) -> None:
    """Non-rigorous cross-check of the t-integral itself (guards the hand algebra, certifies nothing)."""
    rows = hankel["interval_certificates"]["rows"]
    with mp.workdps(40):
        for k in (0, 1, 2, 5, 11, 23):
            q = 2 * mp.quad(lambda t, kk=k: t ** kk / (t * t + mp.sqrt(2) * t + 1) ** (kk + 1), [0, 0.5, 1])
            assert abs(q - mp.mpf(rows[k]["J_iv"][0])) < abs(q) * mp.mpf(10) ** -28


def test_generating_function_of_the_linear_forms() -> None:
    """sum_k (b_k - (i pi/2) a_k) y^k = -2 i sqrt(2) int_0^1 dt/(t^2 + (sqrt 2 - lambda y) t + 1)."""
    sys_ = w.cdt_system()
    with mp.workdps(40):
        y = mp.mpc("0.1", "0.05")
        lam = mp.mpc(-mp.sqrt(2), -mp.sqrt(2))
        series = mp.mpc(0)
        for k in range(61):
            a, b = sys_["a"][k], sys_["b"][k]
            h = mp.mpc(mp.mpf(int(b.re.numerator)) / int(b.re.denominator), mp.mpf(int(b.im.numerator)) / int(b.im.denominator)) \
                - 1j * mp.pi / 2 * mp.mpc(int(a.re), int(a.im))
            series += h * y ** k
        integral = -2j * mp.sqrt(2) * mp.quad(lambda t: 1 / (t * t + (mp.sqrt(2) - lam * y) * t + 1), [0, 0.5, 1])
        assert abs(series - integral) < mp.mpf(10) ** -25


# ---------------------------------------------------------------------------------------------
# Part 1.  Hankel determinants and the closure inequality
# ---------------------------------------------------------------------------------------------
def test_hankel_pivots_positive_by_two_algorithms(hankel: dict) -> None:
    h = hankel["hankel"]
    assert h["n_max"] == 30 and len(h["rows"]) == 31
    assert h["all_pivots_positive"] and h["two_algorithms_overlap_everywhere"]
    assert h["worst_pivot_rel_width_log10"] < -110
    assert all(r["two_algorithms_overlap"] and r["pivot_positive"] for r in h["rows"])
    assert all(c["det_H_matches_unit_times_scale_times_det_J"] for c in h["complex_determinant_checks"])


def test_ldl_and_chebyshev_algorithm_on_a_known_measure() -> None:
    """Lebesgue measure on [0,1]: moments 1/(k+1), pivots h_n = n!^4 / ((2n)! (2n+1)!)."""
    with w.working_precision(60):
        moments = [iv.mpf(1) / (k + 1) for k in range(13)]
        ldl = w.ldl_pivots(moments, 6)
        che, alphas, betas = w.chebyshev_algorithm(moments, 6)
        for n in range(7):
            exact = Fraction(math.factorial(n) ** 4, math.factorial(2 * n) * math.factorial(2 * n + 1))
            ref = w.iv_rat(exact)
            assert w.iv_overlap(ldl[n], ref) and w.iv_overlap(che[n], ref)
        assert w.iv_overlap(alphas[0], iv.mpf(1) / 2) and w.iv_overlap(betas[1], iv.mpf(1) / 12)


def test_hankel_det1_is_an_explicit_polynomial_in_pi(hankel: dict) -> None:
    d1 = hankel["hankel"]["det1_exact"]
    assert d1["equals_(pi^2+2pi-16)/16"]
    assert (math.pi ** 2 + 2 * math.pi - 16) / 16 > 0 and math.sqrt(17) - 1 < math.pi
    with mp.workdps(30):
        lo = mp.mpf(hankel["hankel"]["rows"][1]["log_det_J_iv"][0])
        assert abs(mp.exp(lo) - (mp.pi ** 2 + 2 * mp.pi - 16) / 16) < mp.mpf(10) ** -20


def test_gram_chebyshev_bound_holds_for_every_computed_n(hankel: dict) -> None:
    h = hankel["hankel"]
    assert h["chebyshev_pivot_bound_holds_everywhere"]
    log_j0 = math.log(math.pi * math.sqrt(2) / 4)
    rate = math.log(4 * (2 + math.sqrt(2)))
    for row in h["rows"]:
        n = row["n"]
        upper = (n + 1) * log_j0 + n * math.log(4) - n * (n + 1) * rate
        assert float(row["log_det_J_iv"][1]) <= upper + 1e-9
    assert all(r["pivot_over_cap_pow_2n"] < 4 * math.pi * math.sqrt(2) / 4 for r in h["rows"][1:])


def test_rates_and_the_value_printed_in_the_brief(hankel: dict) -> None:
    rates = hankel["hankel"]["rates"]
    assert rates["log_(4+2sqrt2)_normalised_H_rate_iv"][0].startswith("1.92109435785946098935")
    assert rates["log_4(2+sqrt2)_raw_J_rate_iv"][0].startswith("2.61424153841940629877")
    assert rates["brief_printed_value"] == "1.92181205567"
    assert not rates["brief_value_matches_either_rate_to_6_digits"]
    assert 7.1e-4 < rates["brief_value_minus_log_(4+2sqrt2)"] < 7.2e-4
    rows = hankel["hankel"]["rows"]
    j_rates = [r["minus_log_det_J_over_n(n+1)"] for r in rows[1:]]
    h_rates = [r["minus_log_abs_det_H_over_n(n+1)"] for r in rows[1:]]
    assert j_rates == sorted(j_rates) and h_rates == sorted(h_rates)  # increasing towards the limit
    assert 2.596 < j_rates[-1] < math.log(4 * (2 + math.sqrt(2)))
    assert 1.891 < h_rates[-1] < math.log(4 + 2 * math.sqrt(2))


def test_szego_constant_and_jacobi_limits(hankel: dict) -> None:
    h = hankel["hankel"]
    predicted = float(h["szego"]["predicted_limit_of_pivot_over_cap_pow_2n_iv"][0])
    ell = 1 - 1 / math.sqrt(2)
    closed = 2 * math.pi * math.sqrt(ell) / math.sqrt(1.5 + 1 / (2 * math.sqrt(2)) + math.sqrt(2 + math.sqrt(2)))
    assert abs(predicted - closed) < 1e-12
    assert abs(h["szego"]["richardson_extrapolation_from_last_two"] - predicted) < 2e-4
    assert h["szego"]["observed_at_n_max"] < predicted
    jac = h["jacobi_limits"]
    assert abs(jac["alpha_last"] - ell / 2) < 2e-5 and abs(jac["beta_last"] - (ell / 4) ** 2) < 2e-6


def test_closure_thresholds_per_route_and_base(hankel: dict) -> None:
    table = hankel["closure"]["thresholds_n0(q)"]
    n0 = lambda route, base: {int(q): v["n0"] for q, v in table[route][base].items()}  # noqa: E731
    assert n0("determinant", "exact_lcm") == {1: 1, 7: 5, 113: 12, 33102: 26, 10 ** 6: None, 10 ** 12: None, 10 ** 24: None}
    assert n0("determinant", "3") == {1: 6, 7: 13, 113: 24, 33102: None, 10 ** 6: None, 10 ** 12: None, 10 ** 24: None}
    assert n0("chebyshev_gram", "3") == {1: 9, 7: 17, 113: 27, 33102: 48, 10 ** 6: 60, 10 ** 12: 111, 10 ** 24: 212}
    assert n0("chebyshev_gram", "303/100") == {1: 10, 7: 18, 113: 28, 33102: 50, 10 ** 6: 64, 10 ** 12: 117, 10 ** 24: 224}
    assert n0("chebyshev_entry_hadamard", "3") == {1: 14, 7: 22, 113: 33, 33102: 55, 10 ** 6: 68, 10 ** 12: 120, 10 ** 24: 222}
    # the bound that is in the Lean kernel: lcm(1..k) <= 2^12 3^7 (149/50)^k
    assert w.LEAN_LCM_CONST == 8957952 and w.LCM_BASES[w.LEAN_BASE] == (Fraction(149, 50), 8957952)
    assert n0("chebyshev_gram", w.LEAN_BASE) == {1: 66, 7: 73, 113: 83, 33102: 103, 10 ** 6: 115, 10 ** 12: 163, 10 ** 24: 261}
    assert all(v is None for v in n0("determinant", w.LEAN_BASE).values())  # the constant costs more than n <= 30 gives
    for route in ("chebyshev_gram", "chebyshev_entry_hadamard"):
        for base in ("exact_lcm", "3", "303/100", w.LEAN_BASE):
            vals = [v for v in table[route][base].values()]
            assert all(v["n0"] is not None and v["stays_below_one_up_to"] is not None for v in vals)
            assert [v["n0"] for v in vals] == sorted(v["n0"] for v in vals)  # n_0 grows with q
    # the weaker route never needs a smaller n
    for base in ("exact_lcm", "3", "303/100", w.LEAN_BASE):
        for q in table["chebyshev_gram"][base]:
            assert table["chebyshev_gram"][base][q]["n0"] <= table["chebyshev_entry_hadamard"][base][q]["n0"]


def test_base_four_and_raw_hadamard_never_close(hankel: dict) -> None:
    closure = hankel["closure"]
    table = closure["thresholds_n0(q)"]
    for route in w.ROUTES:
        assert all(v["n0"] is None for v in table[route]["4"].values())
    for base in w.LCM_BASES:
        assert all(v["n0"] is None for v in table["raw_hadamard"][base].values())
        assert all(v["n0"] is None for v in table["chebyshev_row_hadamard"][base].values())
    row_rate = float(closure["rates"]["chebyshev_row_hadamard_rate_(1/2)log(4/l)-log2"][0])
    assert abs(row_rate - (0.5 * math.log(4 * (2 + math.sqrt(2))) - math.log(2))) < 1e-12 and row_rate < 0.614 < 1.5
    assert closure["rates"]["row_hadamard_rate_below_three_halves"]
    assert closure["base_4_never_closes_for_n_le"] == 30
    assert closure["raw_hadamard_on_actual_matrix"]["never_below_one_for_n_le"] == 30
    assert closure["rates"]["raw_hadamard_rate_below_three_halves"]
    kappa = closure["kappa_per_base"]
    assert kappa["3"]["positive"] and kappa["303/100"]["positive"] and kappa[w.LEAN_BASE]["positive"] and kappa["4"]["negative"]
    crit = float(closure["critical_lcm_base_(4+2sqrt2)^(2/3)_iv"][0])
    assert abs(crit - (4 + 2 * math.sqrt(2)) ** (2 / 3)) < 1e-12 and 3.5992 < crit < 3.5993
    assert 3 ** 1.5 < 4 + 2 * math.sqrt(2) < 4 ** 1.5


def test_closed_form_threshold_is_sufficient(hankel: dict) -> None:
    for base in ("3", "303/100", w.LEAN_BASE):
        for q, row in hankel["closure"]["closed_form_n0"][base].items():
            assert row["closed_form_is_sufficient"]
            assert row["ceil_log(4 pi q C)/kappa"] - row["least_n_of_the_route"] in (0, 1)
    kappa3 = math.log(4 + 2 * math.sqrt(2)) - 1.5 * math.log(3)
    assert hankel["closure"]["closed_form_n0"]["3"]["113"]["ceil_log(4 pi q C)/kappa"] == math.ceil(math.log(4 * math.pi * 113) / kappa3)
    kappa_lean = math.log(4 + 2 * math.sqrt(2)) - 1.5 * math.log(2.98)
    assert hankel["closure"]["closed_form_n0"][w.LEAN_BASE]["1"]["ceil_log(4 pi q C)/kappa"] == math.ceil(
        math.log(4 * math.pi * 2 ** 12 * 3 ** 7) / kappa_lean) == 66
    at_200 = [float(x) for x in hankel["closure"]["lean_bound_149/50_gram_route_log_value_at_n_200_q_1_iv"]]
    by_hand = 201 * (math.log(2) + math.log(2 ** 12 * 3 ** 7) + math.log(math.pi / 2)) + 200 * math.log(4) \
        - kappa_lean * 200 * 201
    assert at_200[0] <= by_hand <= at_200[1] + 1e-6 and -7661 < at_200[0] < -7660


def test_moment_measure_is_singular_at_the_endpoint(hankel: dict) -> None:
    m = hankel["closure"]["moment_measure"]
    assert m["density_unbounded_at_l"] and all(r["certified"] for r in m["rows"])
    assert m["pullback_integrand_identity_sampled"] and m["phi_prime_at_1_is_zero"]
    ell = 1 - 1 / math.sqrt(2)
    assert abs(1 - 2 * math.sqrt(2) * ell - 2 * ell * ell) < 1e-15  # the weight blows up exactly at s = l


def test_a_single_n_excludes_only_bounded_denominators(hankel: dict) -> None:
    single = hankel["closure"]["largest_q_excluded_by_a_single_n"]
    assert single["12"] == {"determinant_exact_lcm": 126, "determinant_base_3": 5, "chebyshev_gram_base_3": 2}
    assert single["15"] == {"determinant_exact_lcm": 523, "determinant_base_3": 12, "chebyshev_gram_base_3": 5}
    assert single["30"]["determinant_exact_lcm"] == 255244
    model = w.closure_model()
    assert model.phi(12, 126, "determinant", "exact_lcm").b < 0
    assert model.phi(12, 127, "determinant", "exact_lcm").a > 0  # n = 12 says nothing about q = 127
    assert model.phi(15, 523, "determinant", "exact_lcm").b < 0 and model.phi(15, 524, "determinant", "exact_lcm").a > 0
    assert model.phi(12, 33102, "determinant", "exact_lcm").a > 0


def test_clearing_factor_makes_decoy_determinants_gaussian_integers() -> None:
    assert w.decoy_cleared_determinant((0, 22), 14, 0) == (0, -22)  # Z_0 = -eta_num
    z1 = w.decoy_cleared_determinant((0, 22), 14, 1)
    # by hand: rows scaled by 14*d_1 = 14 and 14*d_2 = 28, entries 14 d b - 22 i d a
    sys_ = w.cdt_system()
    a, b = sys_["a"], sys_["b"]
    m = [[b[i + j] * (14 * d) - w.GQ(0, 22) * a[i + j] * d for j in range(2)] for i, d in ((0, 1), (1, 2))]
    det = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    assert (int(det.re), int(det.im)) == z1 and det.is_integral()
    assert w.gaussian_integer_det([[(2, 1), (0, 1)], [(1, 0), (3, -1)]]) == (7, 0)
    assert w.gaussian_integer_det([[(0, 0), (1, 0)], [(1, 0), (0, 0)]]) == (-1, 0)


def test_rational_decoys_are_rejected_by_exact_determinants(hankel: dict) -> None:
    decoys = hankel["o3_decoys"]
    assert decoys["all_decoys_rejected"] and len(decoys["decoys"]) == 4
    names = [d["name"] for d in decoys["decoys"]]
    assert any("22/7" in n for n in names) and any("355/113" in n for n in names) and any("imaginary axis" in n for n in names)
    for d in decoys["decoys"]:
        assert not d["certificate_0_lt_absZ_lt_1_found"] and d["all_Z_nonzero_gaussian_integers"]
        if d["n0_for_true_pi_at_this_q"] is not None:
            last = d["rows"][-1]
            assert last["n"] == d["n0_for_true_pi_at_this_q"]
            assert last["true_pi_certified_below_one"] and last["norm_ge_1"]  # same n: pi closes, the decoy cannot
            assert d["linear_form_identity_residual"]["identity_fails_at_k0"]
    by_name = {d["name"]: d for d in decoys["decoys"]}
    assert [d["n0_for_true_pi_at_this_q"] for d in decoys["decoys"]] == [1, 5, 12, None]
    assert abs(by_name["pi = 22/7  (same decoy as eta = 11i/7)"]["rows"][0]["log10_abs_Z"] - math.log10(22)) < 1e-12


# ---------------------------------------------------------------------------------------------
# Part 2.  Hanson and the closed tuples
# ---------------------------------------------------------------------------------------------
def test_sylvester_sequence_identities(report: dict) -> None:
    assert w.sylvester(6) == [2, 3, 7, 43, 1807, 3263443]
    syl = report["lcm_audit"]["sylvester"]
    assert syl["a_{k+1}_equals_1_plus_product"] and syl["sum_of_reciprocals_equals_1_minus_1/(a_{k+1}-1)"]
    assert [w.closed_tuple(k) for k in (1, 2, 3, 4)] == [(2, 2), (2, 3, 6), (2, 3, 7, 42), (2, 3, 7, 43, 1806)]


def test_hanson_lemmas_exact_range(report: dict) -> None:
    h = report["lcm_audit"]["hanson"]
    assert h["n_max"] == 5000
    assert h["C(n)_is_an_integer"] and h["lemma_1_floor_inequality"] and h["lemma_2_lcm_divides_C(n)"]
    assert h["C(n)_lt_3^n"] and h["lcm_lt_3^n"]
    assert h["tight_spot"] == {"n": 125, "C(n)^(1/n)_between": [2.98677, 2.98678], "every_C(n)^(1/n)_below_upper_end": True}
    assert h["largest_lcm^(1/n)"]["n"] == 113 and abs(h["largest_lcm^(1/n)"]["value"] - 2.82588) < 1e-5
    assert h["explicit_upper_bound"]["holds_for_2_le_n_le_n_max"]
    assert h["explicit_upper_bound"]["last_n_where_the_bound_is_not_below_3^n"] == 1057 < 1300
    assert report["lcm_audit"]["lcm_lt_3^n_exact_range"] == {"n_max": 20000, "lcm_lt_3^n": True}


def test_hanson_by_brute_force_factorials() -> None:
    """Independent of the incremental recursion: C(n) from factorials for n <= 220."""
    syl = w.sylvester(6)
    lcm_cur = 1
    best = (0.0, 0)
    for n in range(1, 221):
        den = math.prod(math.factorial(n // a) for a in syl)
        assert math.factorial(n) % den == 0
        c = math.factorial(n) // den
        lcm_cur = math.lcm(lcm_cur, n)
        assert c % lcm_cur == 0 and c < 3 ** n
        assert sum(n // a for a in syl) <= n - 1
        if math.log(c) / n > best[0]:
            best = (math.log(c) / n, n)
    assert best[1] == 125 and 2.98677 < math.exp(best[0]) < 2.98678
    assert [math.factorial(n) // math.prod(math.factorial(n // a) for a in syl) for n in (1, 2, 6, 7)] == [1, 2, 60, 420]


def test_closed_tuples_periodicity_divisibility_and_multinomial(report: dict) -> None:
    tuples = report["lcm_audit"]["closed_tuples"]
    expect = {"1": ([2, 2], 2, 1, 4), "2": ([2, 3, 6], 6, 2, 12), "3": ([2, 3, 7, 42], 42, 3, 126), "4": ([2, 3, 7, 43, 1806], 1806, 4, None)}
    for k, (tup, period, chi_max, first_fail) in expect.items():
        row = tuples[k]
        assert row["tuple"] == tup and row["period"] == period and row["chi_max"] == chi_max
        assert row["chi_zero_at_0_and_ge_1_on_1..P-1"] and row["M(n)_is_an_integer"]
        assert row["lcm(n)_divides_lcm(n//P)*M(n)"]
        assert row["weighted_multinomial_M(n)_le_n^chi(n)*prod_a^floor(n/a)"]
        assert row["first_n_where_lcm(n)_does_not_divide_M(n)"] == first_fail
    assert all(w.chi((2, 3, 7, 42), m + 42) == w.chi((2, 3, 7, 42), m) for m in range(200))
    assert w.chi((2, 3, 7, 42), 41) == 3 and w.chi((2, 3, 7, 42), 42) == 0


def test_closed_tuple_2_3_7_42_by_brute_force() -> None:
    tup = (2, 3, 7, 42)
    lcms = [1]
    for n in range(1, 301):
        lcms.append(math.lcm(lcms[-1], n))
    for n in range(1, 301):
        m = math.factorial(n) // math.prod(math.factorial(n // a) for a in tup)
        assert (lcms[n // 42] * m) % lcms[n] == 0
        assert m <= n ** w.chi(tup, n) * math.prod(a ** (n // a) for a in tup)
    m126 = math.factorial(126) // math.prod(math.factorial(126 // a) for a in tup)
    assert m126 % lcms[126] != 0  # the multinomial alone does not carry the lcm


def test_lcm_constants_and_the_value_printed_in_the_brief(report: dict) -> None:
    consts = report["lcm_audit"]["constants"]
    assert consts["2^(1/2)*3^(1/3)*7^(1/7)*42^(1/42)_iv"][0].startswith("2.943964035006947")
    assert consts["brief_printed_value"] == "2.90585" and not consts["brief_value_matches_to_3_digits"]
    assert consts["(2^14*3^9*5^5)^6_lt_(303/100)^150"]
    assert consts["hanson_constant_prod_a_i^(1/a_i)_first_9_terms_lower"].startswith("2.9517240495")
    tuples = report["lcm_audit"]["closed_tuples"]
    rates = [tuples[k]["rate_c_k^(P/(P-1))"] for k in ("1", "2", "3", "4")]
    assert abs(rates[0] - 4.0) < 1e-9 and abs(rates[1] - 3.3658654) < 1e-6 and abs(rates[2] - 3.0225248) < 1e-6 and abs(rates[3] - 2.9534869) < 1e-6
    assert rates[2] > 3 > rates[3]  # (2,3,7,42) does not reach 3; (2,3,7,43,1806) does
    assert tuples["3"]["c_k^P_exact"] == str(2 ** 21 * 3 ** 14 * 7 ** 6 * 42)
    assert 2 ** 21 * 3 ** 14 * 7 ** 6 * 42 * 100 ** 41 < 303 ** 41 and 2 ** 21 * 3 ** 14 * 7 ** 6 * 42 > 3 ** 41


def test_absorption_thresholds(report: dict) -> None:
    tuples = report["lcm_audit"]["closed_tuples"]
    got = {k: {t["target"]: t.get("n_star") for t in tuples[k]["targets"] if t["rate_below_target_exact"]} for k in tuples}
    assert got["1"] == {}
    assert got["2"] == {"7/2": 362}
    assert got["3"] == {"303/100": 11649, "16/5": 309, "33/10": 183, "7/2": 96}
    assert got["4"] == {"3": 1939, "303/100": 1096, "16/5": 282, "33/10": 190, "7/2": 112}
    assert all(t["n_star_certified"] for k in tuples for t in tuples[k]["targets"] if t["rate_below_target_exact"])
    assert max(v for row in got.values() for v in row.values()) < report["lcm_audit"]["lcm_lt_3^n_exact_range"]["n_max"]


def test_absorption_threshold_in_exact_integers() -> None:
    """n^(chi_max P) K^n den^((P-1)n) <= num^((P-1)n) holds at n* and fails at n* - 1."""
    def holds(tup: tuple[int, ...], chi_max: int, num: int, den: int, n: int) -> bool:
        big_p = tup[-1]
        big_k = math.prod(a ** (big_p // a) for a in tup)
        return n ** (chi_max * big_p) * big_k ** n * den ** ((big_p - 1) * n) <= num ** ((big_p - 1) * n)

    assert holds((2, 3, 7, 42), 3, 16, 5, 309) and not holds((2, 3, 7, 42), 3, 16, 5, 308)
    assert holds((2, 3, 6), 2, 7, 2, 362) and not holds((2, 3, 6), 2, 7, 2, 361)
    assert holds((2, 3, 7, 42), 3, 7, 2, 96) and not holds((2, 3, 7, 42), 3, 7, 2, 95)


# ---------------------------------------------------------------------------------------------
# Part 3.  Tower functions
# ---------------------------------------------------------------------------------------------
def test_chain_formulas_and_degrees(report: dict) -> None:
    audit = report["iterated_exponential_audit"]
    assert audit["chain_numeric_check"]["agrees"]
    count = audit["tower_count"]
    assert count["u_chart"]["derivative_degrees"] == [1, 3, 5, 7, 2] and count["u_chart"]["alpha"] == 7
    assert count["u_chart"]["chain_order"] == 5 and count["u_chart"]["multiplicity_exponent_in_D"] == 6
    assert count["z_chart"]["derivative_degrees"] == [2, 1, 2, 4, 6, 1] and count["z_chart"]["alpha"] == 6
    assert count["z_chart"]["multiplicity_exponent_in_D"] == 7
    assert count["independent_functions"] == count["parameter_exponent_in_D"] == 6
    assert count["algebraic_independence"].startswith("assumed")
    assert count["multiplicity_is_the_wall"] is False


def test_gabrielov_bound_benchmarks(report: dict) -> None:
    bench = report["iterated_exponential_audit"]["gabrielov_benchmarks"]
    assert bench["order_0_is_bezout_one_variable"] and bench["order_0_is_bezout_two_variables"]
    assert bench["bound_ge_exact_for_exponential_polynomials"] and bench["bound_sharp_at_degree_1"]
    assert [(r["exact_max_multiplicity"], r["gabrielov_bound"]) for r in bench["exponential_polynomials"]] == [(2, 2), (5, 6), (9, 12), (14, 20)]
    assert w.gabrielov_khovanskii_bound(1, 1, 1, [7]) == 7 * 8
    assert w.gabrielov_khovanskii_bound(1, 5, 7, [10]) == 2 ** 10 * 10 * 17 ** 5
    assert w.gabrielov_khovanskii_bound(2, 3, 2, [4, 5]) == 2 ** 3 * 20 * (2 * 2 + 9 - 2 + 1) ** 3


def test_tower_multiplicity_bound_against_parameter_count(report: dict) -> None:
    count = report["iterated_exponential_audit"]["tower_count"]
    ratios = [r["ratio_u_bound_to_monomials"] for r in count["rows"]]
    assert ratios == sorted(ratios, reverse=True) and ratios[-1] > count["limit_ratio_u_bound_to_monomials"] == 737280
    for r in count["rows"]:
        d = r["degree"]
        assert r["monomials"] == math.comb(d + 6, 6) and r["gabrielov_bound_u_chart"] == 1024 * d * (d + 7) ** 5
        assert r["forced_multiplicity"] < r["gabrielov_bound_u_chart"] < r["gabrielov_bound_z_chart"]
    d1 = report["iterated_exponential_audit"]["degree_1_exact_multiplicity"]
    assert d1["jet_matrix_nonsingular_certified"] and d1["exact_max_multiplicity"] == 6 and d1["gabrielov_bound_u_chart"] == 2 ** 25


def test_true_negative_at_the_period_points(report: dict) -> None:
    tn = report["iterated_exponential_audit"]["true_negative_period_points"]
    assert tn["all_coefficients_are_integers"] and tn["numeric_check_values_equal_1"] and tn["functions"] == 5
    jets = tn["jets_as_integer_polynomials_in_u_k"]
    assert jets["z^z"][:4] == [[1], [1, 1], [3, 3, 1], [10, 13, 6, 1]]
    assert jets["^3z"][:3] == [[1], [1, 1, 1], [3, 7, 6, 3, 1]]
    assert jets["z = e^u"] == [[1]] * 5
    with mp.workdps(40):
        u1 = 2j * mp.pi
        for name, idx in (("z^z", 2), ("^3z", 3), ("^4z", 4)):
            for s in (1, 2, 3):
                num = mp.diff(lambda t, i=idx: w._tower_values_u(t)[i], u1, s)
                ref = sum(c * u1 ** k for k, c in enumerate(jets[name][s]))
                assert abs(num - ref) < mp.mpf(10) ** -12 * (1 + abs(ref))


def test_super_root_decoy_invariance(report: dict) -> None:
    inv = report["iterated_exponential_audit"]["super_root_decoy_invariance"]
    assert inv["enclosure_of_tet4_contains_target"] and inv["target_integer"] == 10
    assert inv["jets_without_e^(iz)_do_not_involve_e^(iz)"] and inv["counts_identical"]
    assert inv["degree_1_exact_multiplicity_at_pi"] == inv["degree_1_exact_multiplicity_at_super_root"] == 5
    assert inv["cos(t)+1_certified_positive_so_e^(it)_is_not_-1"]


def test_finite_point_model_is_benchmark_gated(report: dict) -> None:
    bench = report["iterated_exponential_audit"]["schneider_lang_benchmarks"]
    assert bench["all_pass"] and len(bench["checks"]) == 7
    assert w.finite_point_radius_exponent([Fraction(1), Fraction(2)]) == Fraction(1, 3)
    assert w.finite_point_radius_exponent([Fraction(0), Fraction(1), None]) == 0
    count = report["iterated_exponential_audit"]["tower_count"]
    assert count["radius_exponent_lp"] == "0"
    assert count["best_exponents_of_the_linear_shapes"] == {"schneider_(1,1,5)": "5/3", "gelfond_(1,1,5)": "11/6"}


def test_cauchy_bound_never_drops_below_one_for_z_to_the_z(report: dict) -> None:
    count = report["iterated_exponential_audit"]["tower_count"]
    assert all(r["log_cauchy_bound_positive"] and r["schwarz_gain_over_T_log_T"] < 0.2 for r in count["single_point_cauchy_balance"]["rows"])
    big_l = math.log(math.pi)
    for t in (1, 2, 5, 40, 1000, 10 ** 6):
        for r in (0.05, 0.5, 1.0, 3.0, 8.0, 15.0, t / math.e, t, 2.0 * t):
            log_bound = math.lgamma(t + 1) - t * math.log(r) + (big_l + r) * math.pi * math.exp(min(r, 700.0))
            assert log_bound > 0
    assert count["z_chart"]["first_T_with_T!_gt_(4pi)^T"] == 32
    assert math.factorial(31) < (4 * math.pi) ** 31 and math.factorial(32) > (4 * math.pi) ** 32


def test_stage_b_gate_has_no_positive_reward(report: dict) -> None:
    gate = report["iterated_exponential_audit"]["stage_b_gate"]
    assert len(gate) == 5 and all(not g["reward"].startswith("+") and g["reward"][0] in "0-" for g in gate)
    assert sum(1 for g in gate if g["reward"].startswith("-inf")) == 2


# ---------------------------------------------------------------------------------------------
# Contract, ledger and note
# ---------------------------------------------------------------------------------------------
def test_report_flags_and_ledger(report: dict) -> None:
    assert report["breakthrough_claimed"] is False and report["new_mathematics_claimed"] is False
    assert report["report_id"] == "r5_wave3_hankel_blueprint" and report["round"] == 5
    assert report["precision"]["reported_digits"] == 110
    ledger = report["o5_claims_ledger"]
    assert len(ledger) == 10 and len({row["id"] for row in ledger}) == 10
    for row in ledger:
        assert sum(row["novelty_tag"].startswith(tag) for tag in NOVELTY_TAGS) == 1
        assert row["novelty_tag"] != "new mathematics"
        assert row["evidence_class"] in EVIDENCE_CLASSES and row["evidence_class"] != "Lean kernel"
        assert row["external_human_gate"] is False and row["literature_check"] == "2026-11-28"
    assert len(report["corrections_to_the_brief"]) == 6 and len(report["sources"]) == 6


def _same_up_to_float_rounding(a: object, b: object, path: str = "") -> list[str]:
    """Exact comparison, except that floats may differ by 1e-6 relative (libm differs between platforms)."""
    if isinstance(a, bool) or isinstance(b, bool) or a is None or b is None:
        return [] if a is b else [path]
    if isinstance(a, float) and isinstance(b, float):
        return [] if math.isclose(a, b, rel_tol=1e-6, abs_tol=1e-9) else [path]
    if type(a) is not type(b):
        return [path]
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return [path + " (keys)"]
        return [p for k in a for p in _same_up_to_float_rounding(a[k], b[k], f"{path}/{k}")]
    if isinstance(a, list):
        if len(a) != len(b):
            return [path + " (length)"]
        return [p for i, (x, y) in enumerate(zip(a, b)) for p in _same_up_to_float_rounding(x, y, f"{path}/{i}")]
    return [] if a == b else [path]


def test_committed_contract_matches_recomputation(report: dict) -> None:
    committed = json.loads(w.CONTRACT_PATH.read_text(encoding="utf-8"))
    assert committed["breakthrough_claimed"] is False
    fresh = json.loads(json.dumps(w.stable_view(report), sort_keys=True))
    assert _same_up_to_float_rounding(w.stable_view(committed), fresh) == []
    # the comparator itself: it must see a changed integer, string, key or a float off by more than rounding
    assert _same_up_to_float_rounding({"a": [1, 2.0, "x"]}, {"a": [1, 2.0 + 1e-9, "x"]}) == []
    assert _same_up_to_float_rounding({"a": [1, 2.0, "x"]}, {"a": [2, 2.1, "y"]}) == ["/a/0", "/a/1", "/a/2"]
    assert _same_up_to_float_rounding({"a": 1}, {"b": 1}) == [" (keys)"] and _same_up_to_float_rounding(True, 1) == [""]


def test_write_contract_only_touches_the_given_path(tmp_path: Path) -> None:
    target = tmp_path / "contract.json"
    out = w.write_contract(target)
    assert out == target and [p.name for p in tmp_path.iterdir()] == ["contract.json"]
    data = json.loads(target.read_text(encoding="utf-8"))
    assert data["deliverable_id"] == "R5.W3-hankel-lcm-iterated-exp"
    assert not any(key.startswith("_") for key in data["hankel_blueprint"]["hankel"])  # interval objects stay internal


def test_module_restores_global_precision(report: dict) -> None:
    before = (mp.mp.dps, iv.dps)
    w.linear_form_certificates()
    w.closure_model().phi(3, 7, "determinant", "exact_lcm")
    w.tower_d1_exact_multiplicity()
    assert (mp.mp.dps, iv.dps) == before
    with w.working_precision(77):
        assert (mp.mp.dps, iv.dps) == (97, 77)
    assert (mp.mp.dps, iv.dps) == before


def test_note_quotes_the_certified_numbers(report: dict) -> None:
    text = NOTE_PATH.read_text(encoding="utf-8")
    for needle in ("1.9210943578", "2.6142415384", "1.92181205567", "2.9439640350", "2.90585", "3.5992",
                   "126", "523", "2.98677", "1939", "309", "737280", "LLM-audited (unrefereed)",
                   "certified computation", "breakthrough_claimed: false"):
        assert needle in text, needle
    for row in report["o5_claims_ledger"]:
        assert row["id"] in text
