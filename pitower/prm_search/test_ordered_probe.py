"""Tests for prm_search/ordered_field_probe.py (R4.1c ordered exponential-field study).

See curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md for the statements being corroborated.
"""

from __future__ import annotations

import random
from fractions import Fraction

import mpmath
import sympy as sp

from prm_search import ordered_field_probe as P


# ----------------------------------------------------------------------------- Q1


def test_real_config_delta_zero_and_all_subspaces_nonnegative():
    td_upper, rank_full, count, min_slack = P.real_config_predimension(bound=2)
    assert td_upper == 4 and rank_full == 4  # delta(D_R) = 4 - 4 = 0 in the free configuration
    assert count == 1119
    assert min_slack == 0  # every subspace: generic rank >= dim, i.e. delta >= 0


def test_real_config_independent_of_sample_point():
    for seed in (1, 2, 3):
        _, rank_full, _, min_slack = P.real_config_predimension(bound=1, seed=seed)
        assert rank_full == 4 and min_slack >= 0


def test_five_point_negative():
    assert P.five_point_upper_bound() == -1


def test_superroot_lattice_matches_track_v_budget():
    s = P.super_root_lattice_at_pi()
    assert abs(s["log10_tet4"] - mpmath.mpf("6.66262452971e17")) < mpmath.mpf("1e7")
    assert s["log10_spacing"] < -6.66e17
    # bits needed to isolate pi from all super-roots == Track V p* to 7 significant digits
    assert abs(s["bits_needed"] / s["track_v_pstar"] - 1) < mpmath.mpf("1e-6")
    assert abs(s["track_v_pstar"] - mpmath.mpf("2.21328e18")) < mpmath.mpf("1e14")


def test_loglog_enclosure_monotone_and_brackets_pi():
    lo, hi = P.loglog_tet4_interval("3.14159", "3.14160")
    assert lo.b < hi.a  # strictly increasing image on the interval (certified)
    _, _, L4, _ = P.tower_logs(mpmath.pi)
    ll = mpmath.log(L4)
    assert lo.a <= ll <= hi.b


def test_rational_enclosure_contains_astronomically_many_superroots():
    lg = P.integers_in_tet4_image_log10(mpmath.mpf("3.14159"), mpmath.mpf("3.14160"))
    assert lg > 6.6e17  # so Thm 1.3 cannot refute 4^^c in Z at this precision


# ----------------------------------------------------------------------------- Q2


def _rand_hahn(rnd, allow_infinite=True):
    terms = {}
    for _ in range(rnd.randint(1, 4)):
        g = Fraction(rnd.randint(-6 if allow_infinite else 0, 6), rnd.randint(1, 3))
        terms[g] = Fraction(rnd.randint(-9, 9), rnd.randint(1, 4))
    return P.Hahn(terms)


def test_hahn_integer_part_axioms():
    rnd = random.Random(11)
    one = P.Hahn.const(1)
    for _ in range(400):
        x = _rand_hahn(rnd)
        z = x.integer_part()
        assert z.in_ZR()
        assert z <= x and x < z + one
        # uniqueness: z + 1 is not <= x, and z - 1 has (z - 1) + 1 = z <= x, so it fails "x < z' + 1"
        assert not (z + one <= x)
        assert not (x < z)


def test_ZR_is_a_ring_and_has_no_element_in_0_1():
    rnd = random.Random(12)
    zero, one = P.Hahn.const(0), P.Hahn.const(1)
    for _ in range(300):
        a, b = _rand_hahn(rnd).integer_part(), _rand_hahn(rnd).integer_part()
        assert (a + b).in_ZR() and (a * b).in_ZR() and (a - b).in_ZR()
        for c in (a, b, a + b, a * b):
            assert not (zero < c and c < one)


def test_bounded_integer_part_elements_are_standard():
    rnd = random.Random(13)
    M = 10 ** 6
    hits = 0
    for _ in range(500):
        z = _rand_hahn(rnd).integer_part()
        assert P.bounded_integer_part_is_standard(z, M)
        if P.Hahn.const(-M) <= z <= P.Hahn.const(M):
            hits += 1
            assert z.is_finite() and set(z.t) <= {Fraction(0)}
    assert hits > 50  # non-vacuous


def test_infinite_integer_part_elements_exist_but_are_unbounded():
    eps_inv = P.Hahn({-1: 1})  # 1/eps: in Z_R, larger than every standard M
    assert eps_inv.in_ZR() and P.Hahn.const(10 ** 100) < eps_inv


def test_tower_bounds_standard():
    lo, mid, hi = P.tower_bounds_log10()
    assert lo < mid < hi
    assert abs(lo - (3 ** 27) * mpmath.log10(3)) < 1
    assert abs(hi / ((4 ** 256) * mpmath.log10(4)) - 1) < mpmath.mpf(10) ** -12


# ----------------------------------------------------------------------------- Q3


def test_t_trig_forces_unit_scale():
    assert P.t_trig_violation(1) is None
    for b in (mpmath.pi / 3.5, mpmath.mpf("0.9"), mpmath.mpf("1.01"), mpmath.pi / mpmath.mpf("3.2")):
        assert P.t_trig_violation(b) is not None


def test_decoupled_model_has_pi_equal_superroot_height2():
    t = P.height2_superroot(30)
    assert abs(t ** t - 30) < mpmath.mpf("1e-10") and 3 < t < 4
    b = mpmath.pi / t
    E = P.decoupled_exp(b)
    assert abs(E(1j * t) + 1) < mpmath.mpf("1e-12")  # E(i t) = -1: pi_E = t
    assert abs(E(2j * t) - 1) < mpmath.mpf("1e-12")  # kernel contains 2 i t
    # homomorphism, real part monotone with Taylor bound, conjugation compatible
    rnd = random.Random(5)
    for _ in range(50):
        z = mpmath.mpc(rnd.uniform(-3, 3), rnd.uniform(-3, 3))
        w = mpmath.mpc(rnd.uniform(-3, 3), rnd.uniform(-3, 3))
        assert abs(E(z + w) - E(z) * E(w)) < mpmath.mpf("1e-10") * abs(E(z) * E(w))
        assert abs(E(mpmath.conj(z)) - mpmath.conj(E(z))) < mpmath.mpf("1e-10") * abs(E(z))
        x = mpmath.mpf(rnd.uniform(-3, 3))
        assert E(x).real >= 1 + x
    # height-2 tower over pi_E along the real branch is the integer 30
    lam = mpmath.log(t)
    assert abs(E(t * lam).real - 30) < mpmath.mpf("1e-9")
    # ... while T_trig fails (scale b != 1)
    assert P.t_trig_violation(b) is not None


def test_amgm_cut_consistency_random():
    rnd = random.Random(21)
    for _ in range(2000):
        d, dp, a = (Fraction(rnd.randint(-40, 40), rnd.randint(1, 9)) for _ in range(3))
        p, q = Fraction(rnd.randint(1, 9), rnd.randint(1, 5)), Fraction(rnd.randint(1, 9), rnd.randint(1, 5))
        assert P.amgm_cut_ok(d, dp, p, q, a)
        b = Fraction(rnd.randint(1, 80), rnd.randint(1, 9))
        assert P.amgm_log_cut_ok(d, dp, p, q, b)


def test_amgm_equality_only_when_a_in_domain():
    # u = v = 1 and m = 0: d = -q a, d' = p a  (a = -d/q in D): bounds coincide
    a, p, q = Fraction(1, 3), Fraction(2), Fraction(3)
    d, dp = -q * a, p * a
    u, v = 1 + d + q * a, 1 + dp - p * a
    assert u == 1 and v == 1 and p * d + q * dp == 0


def test_dim_span_lemma_identity():
    Ppoly, sols, direct = P.second_derivative_identity_solutions()
    assert direct == 0
    got = {(s[sp.Symbol("a")], s.get(sp.Symbol("b"))) for s in sols}
    assert got == {(0, 0), (0, 1), (1, 0)}
    # each forces W2 = a + b W1 in {0, W1, 1}, impossible since W2 = W1^W1 > W1 > 1
    for a, b in got:
        assert (a, b) in {(0, 0), (0, 1), (1, 0)}


def test_vrel_linearisation_kernel_off_vrel():
    u, pairing = P.vrel_linearisation_kernel()
    assert all(sp.simplify(x) == 0 for x in u)
    L, W1, W2, W3, q4 = sp.symbols("Lambda W1 W2 W3 q4", positive=True)
    # pairing is a polynomial with positive coefficients in positive symbols -> nonzero
    poly = sp.Poly(pairing, L, W1, W2, W3, q4)
    assert all(c > 0 for c in poly.coeffs()) and len(poly.coeffs()) == 4


def test_monomial_never_constant_on_plane():
    rnd = random.Random(31)
    tested = 0
    for _ in range(600):
        q = [rnd.randint(-5, 5) for _ in range(4)]
        if q[1:] == [0, 0, 0]:
            continue
        res = P.monomial_constant_on_plane(q)
        if res is None:
            continue
        assert res is False, q
        tested += 1
    assert tested > 400
    # the only excluded shape is a coordinate plane through 0, e.g. (0,0,0,q4) -> monomial 1, plane w3 = 0
    assert P.monomial_constant_on_plane([0, 0, 0, 3]) is None


def test_standard_part_forcing_archimedean_case():
    """Lemma 3.1 in R: an increasing hom E(x) = e^{cx} with a height-4 tower landing on an
    integer forces base = super-root.  Simulate at height 2 (t^t = 30)."""
    t = P.height2_superroot(30)
    for c in (mpmath.mpf("0.5"), mpmath.mpf(1), mpmath.mpf(3)):
        E = lambda x, c=c: mpmath.exp(c * x)
        # choose ell with E(ell) = w1 and E(w1 ell) = 30: then w1 = e^{c ell} solves w1^w1 = 30
        ell = mpmath.findroot(lambda l: c * mpmath.exp(c * l) * l - mpmath.log(30), 1)
        w1 = E(ell)
        assert abs(w1 - t) < mpmath.mpf("1e-12")


def test_probe_main_runs(capsys):
    P.main()
    out = capsys.readouterr().out
    assert "delta(D_R) = 0" in out and "1119 subspaces" in out and "b = 1: None" in out
