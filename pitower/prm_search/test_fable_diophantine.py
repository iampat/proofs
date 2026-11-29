"""Tests for the Diophantine probe of tet4(p/q) (prm_search/fable_tower_diophantine.py).

Every test is deterministic and the whole file runs in a few seconds.  The tests are grouped
by what they would catch:

  A. arithmetic of the harness (enclosures, Lehmer certification, convergent identities);
  B. the lemmas of TOWER_DIOPHANTINE_FRONTIER_FABLE.md, attacked numerically
     (integer-gap lemma on a grid, cylinder lemma on random reals, decoy distance);
  C. the verdict (no cap breaks on tet3(22/7); the route also misses the KNOWN non-integer
     tet4(5/2); every sound cap holds on true negatives; an unsound cap is rejected).
"""

from __future__ import annotations

import json
import math
import random
from fractions import Fraction
from pathlib import Path

import gmpy2
import mpmath as mp
import pytest
from gmpy2 import mpq, mpz

from prm_search import fable_tower_diophantine as M

U_22_7_FLOOR = 1523279919323185776
CF_22_7 = [U_22_7_FLOOR, 1, 3, 1, 4, 8, 8, 4, 2, 4, 1, 5, 2, 3, 51, 2, 1, 13, 12, 11]
CF_5_2 = [8560, 3, 7, 1, 66, 5, 7, 2, 1, 2, 1, 2, 4, 1, 1, 1, 2, 1, 1, 2]
# Round 3 ladder (compute_frontier/t5_1_ladder_report.json), rung 5/2, an independent computation.
ROUND3_FRAC_5_2 = "0.26501519114847444270991570349"
ROUND3_DIGITS_5_2 = 3407


@pytest.fixture(scope="module")
def cf_22_7() -> M.CertifiedCF:
    return M.tower3_cf(22, 7, 1500)


@pytest.fixture(scope="module")
def cf_5_2() -> M.CertifiedCF:
    return M.tower3_cf(5, 2, 1500)


@pytest.fixture(scope="module")
def calibration():
    return M.decoy_coincidence(5, 2, 26000)


# ------------------------------------------------------------------------------------------ A
def test_module_under_test_is_the_one_in_this_checkout() -> None:
    assert Path(M.__file__).resolve().parent == Path(__file__).resolve().parent


def test_two_enclosure_methods_overlap_and_are_tight() -> None:
    for p, q in ((5, 2), (22, 7), (3, 2), (27, 10)):
        e_iv = M.tower_enclosure_iv(p, q, 3, 800)
        e_mp = M.tower_enclosure_mpfr(p, q, 3, 800)
        both = e_iv.intersect(e_mp)  # raises if disjoint
        assert both.lo <= both.hi
        assert e_iv.width_bits > 700 and e_mp.width_bits > 700
    enc = M.tower_enclosure_mpfr(22, 7, 3, 800)
    assert enc.lo // enc.den == U_22_7_FLOOR


def test_enclosure_contains_an_independent_plain_evaluation() -> None:
    """Third computation, not interval-based: mpmath at 400 digits must fall inside both."""
    old = mp.mp.dps
    mp.mp.dps = 400
    try:
        for p, q in ((5, 2), (22, 7)):
            r = mp.mpf(p) / q
            u = r ** (r**r)
            for enc in (M.tower_enclosure_iv(p, q, 3, 900), M.tower_enclosure_mpfr(p, q, 3, 900)):
                assert mp.mpf(int(enc.lo)) / mp.mpf(int(enc.den)) <= u <= mp.mpf(int(enc.hi)) / mp.mpf(int(enc.den))
    finally:
        mp.mp.dps = old


def test_lehmer_certification_on_exact_inputs() -> None:
    # A point enclosure of 415/93 = [4; 2, 6, 7]: the last quotient is not emitted (lower end integral).
    assert M.certified_cf(M.Enclosure(mpz(415), mpz(415), mpz(93))) == [4, 2, 6]
    # A bracket of sqrt(2): every certified quotient after the first is 2, and certification stops.
    lo, hi = mpz(14142135623730950488), mpz(14142135623730950489)
    cf = M.certified_cf(M.Enclosure(lo, hi, mpz(10) ** 19))
    assert cf[0] == 1 and set(cf[1:]) == {2} and 20 <= len(cf) <= 27
    # A bracket that straddles an integer certifies nothing.
    assert M.certified_cf(M.Enclosure(mpz(19), mpz(21), mpz(10))) == []


def test_certified_cf_matches_known_expansions(cf_22_7, cf_5_2) -> None:
    assert cf_22_7.cf[:20] == CF_22_7
    assert cf_5_2.cf[:20] == CF_5_2
    assert cf_22_7.n_iv == cf_22_7.n_mpfr == cf_22_7.n >= 400
    assert cf_5_2.n >= 400


def test_convergent_identities_and_two_sided_error(cf_22_7, cf_5_2) -> None:
    for cf in (cf_22_7, cf_5_2):
        enc = cf.enclosure
        for k in range(1, cf.n - 2):
            assert cf.a[k] * cf.b[k - 1] - cf.a[k - 1] * cf.b[k] == (-1) ** (k - 1)
            # 1/(b_k + b_{k+1}) < |b_k x - a_k| < 1/b_{k+1} for every x in the enclosure,
            # with sign (-1)^k: exact rational check at both ends.
            for end in (enc.lo, enc.hi):
                d = mpq(cf.b[k] * end - cf.a[k] * enc.den, enc.den)
                assert (d > 0) == (k % 2 == 0)
                assert mpq(1, cf.b[k] + cf.b[k + 1]) < abs(d) < mpq(1, cf.b[k + 1])


# ------------------------------------------------------------------------------------------ B
@pytest.mark.parametrize("p,q,n", [(3, 2, 2), (3, 2, 10), (5, 2, 7), (22, 7, 10), (22, 7, 2**20), (6, 5, 12)])
def test_integer_gap_lemma_on_a_grid(p: int, q: int, n: int) -> None:
    """If r^x = n is an integer then |b x - a| ln r >= ln(1 + 1/min(p^a, q^a n^b)) >= 1/(p^a + 1)
    for ALL integers a >= 0, b >= 1 (not only convergents)."""
    old = mp.mp.dps
    mp.mp.dps = 80
    try:
        ln_r = mp.log(mp.mpf(p) / q)
        theta = mp.log(n) / ln_r
        for b in range(1, 41):
            for a in range(0, 61):
                lhs = abs(b * theta - a) * ln_r
                small = min(mpz(p) ** a, mpz(q) ** a * mpz(n) ** b)
                assert lhs >= mp.log1p(mp.mpf(1) / int(small)) * (1 - mp.mpf(10) ** -60)
                assert lhs > mp.mpf(1) / (int(mpz(p) ** a) + 1)
    finally:
        mp.mp.dps = old


def _cf_of_fraction(x: Fraction, terms: int) -> list[int]:
    out = []
    for _ in range(terms):
        a = x.numerator // x.denominator
        out.append(a)
        x -= a
        if x == 0:
            break
        x = 1 / x
    return out


def test_cylinder_lemma_on_random_reals() -> None:
    """If |x - y| <= 1/(4 b_{k+1} b_{k+2}) then y has the partial quotients c_0..c_k of x.
    Checked exactly, at the extreme allowed distance on both sides, for 400 random x."""
    rng = random.Random(20261128)
    for _ in range(400):
        x = Fraction(rng.randrange(1, 10**60), rng.randrange(1, 10**60)) + rng.randrange(0, 50)
        cf = _cf_of_fraction(x, 40)
        if len(cf) < 12:
            continue
        _, bs = M.convergents(cf)
        for k in range(0, 9):
            delta = Fraction(1, int(4 * bs[k + 1] * bs[k + 2]))
            for y in (x + delta, x - delta):
                assert _cf_of_fraction(y, k + 1) == cf[: k + 1]


def test_cylinder_lemma_is_sharp_up_to_a_constant() -> None:
    """Conversely the bound cannot be relaxed by a large factor: some y at distance
    2/(b_k b_{k+1}) already lose c_k.  (Guards against quoting a lemma that is vacuous.)"""
    rng = random.Random(7)
    lost = 0
    for _ in range(200):
        x = Fraction(rng.randrange(1, 10**40), rng.randrange(1, 10**40))
        cf = _cf_of_fraction(x, 30)
        if len(cf) < 12:
            continue
        _, bs = M.convergents(cf)
        k = 6
        delta = Fraction(2, int(bs[k] * bs[k + 1]))
        lost += any(_cf_of_fraction(y, k + 1) != cf[: k + 1] for y in (x + delta, x - delta))
    assert lost > 50


def test_decoy_is_within_the_proved_distance(calibration) -> None:
    """|u - log_r(N0)| <= 1/((2 N0 - 1) ln r) for N0 the integer nearest to tet4(5/2); exact
    rational arithmetic on the certified enclosures."""
    co, cert, cf_u, cf_lo, cf_hi = calibration
    n0 = cert.floor if co.nearest_is_floor else cert.floor + 1
    cf_near = cf_lo if co.nearest_is_floor else cf_hi
    eu, et = cf_u.enclosure, cf_near.enclosure
    diff = max(abs(mpq(eu.hi, eu.den) - mpq(et.lo, et.den)), abs(mpq(et.hi, et.den) - mpq(eu.lo, eu.den)))
    with gmpy2.context(gmpy2.get_context(), precision=200, round=gmpy2.RoundUp):
        ln_r_up = mpq(*gmpy2.log(gmpy2.div(gmpy2.mpfr(5), gmpy2.mpfr(2))).as_integer_ratio())
    assert diff * (2 * n0 - 1) * ln_r_up <= 1
    # and the distance is not absurdly smaller: the tower is a genuine non-integer
    assert diff * n0 * ln_r_up > mpq(1, 10)


# ------------------------------------------------------------------------------------------ C
def test_caps_have_the_stated_shape(cf_22_7) -> None:
    """Directions and orders of magnitude: every cap is an UPPER bound on -ln|Lambda_k| that
    dwarfs the actual value; the abc cap never drops below ln N; crossovers are where the
    closed forms say."""
    old = mp.mp.dps
    mp.mp.dps = 50
    try:
        ln_r = mp.log(mp.mpf(22) / 7)
        u = mp.mpf(int(cf_22_7.enclosure.lo)) / mp.mpf(int(cf_22_7.enclosure.den))
        ln_n = u * ln_r
        assert mp.mpf("1.744357e18") < ln_n < mp.mpf("1.744358e18")
        caps = dict(M.SOUND_CAPS)
        caps.update(M.CONDITIONAL_CAPS)
        rows = M.convergent_rows(22, 7, cf_22_7, ln_n, caps)
        assert len(rows) == cf_22_7.n - 1
        for row in rows:
            assert row.actual_lo < row.actual_hi
            for name, value in row.caps.items():
                assert value > row.actual_hi, (row.k, name)
                if name.startswith("abc_"):
                    assert value > ln_n  # the rad(N) term alone
            eps = M.ABC_FORMS["baker_explicit_7_4"][0]
            favourable = M.cap_abc(22, 7, cf_22_7.a[row.k], cf_22_7.b[row.k], ln_n, eps=eps, big_k=mp.mpf(1),
                                   ln_rad_n=mp.mpf(0))
            # even if every prime of N divided pq, the cap would keep its (3/7) a_k ln p term
            assert favourable >= mp.mpf(3) / 7 * int(cf_22_7.a[row.k]) * mp.log(22) * (1 - mp.mpf(10) ** -40)
        gap = [row.caps["integer_gap"] for row in rows]
        assert all(x <= y for x, y in zip(gap, gap[1:]))
        # Two-logarithm bounds are flat in k up to logarithms; they overtake the gap cap once
        # a_k ln p exceeds them.
        first_lmn = next(row.k for row in rows if row.caps["lmn_two_logs"] < row.caps["integer_gap"])
        first_mat = next(row.k for row in rows if row.caps["matveev"] < row.caps["integer_gap"])
        assert (first_lmn, first_mat) == (8, 18)
        assert mp.mpf("5.78e22") < rows[0].caps["lmn_two_logs"] < mp.mpf("5.79e22")
        assert abs(M.MATVEEV_CONSTANT_N2_REAL - mp.mpf("1.4") * 30**5 * mp.sqrt(2) * 16) < mp.mpf("1e-20")
    finally:
        mp.mp.dps = old


def test_no_cap_breaks_on_tet3_22_7(cf_22_7) -> None:
    rep = M.under_h_report(22, 7, 300, table_rows=6)
    assert rep["violations_found"] == []
    assert rep["rows_certified_clean_by_interval_arithmetic"] == rep["certified_partial_quotients"] - 1
    assert float(rep["largest_actual_over_best_cap"]) < 1e-17
    # the next partial quotient would need more than 10^18 decimal digits
    assert float(rep["table"][0]["decimal_digits_of_next_quotient_needed_to_break"]) > 1e18
    assert rep["first_partial_quotients"][:20] == CF_22_7
    assert M.certify_no_violation(22, 7, cf_22_7) == cf_22_7.n - 1


def test_certifier_refuses_a_fabricated_violation() -> None:
    """Positive control for `certify_no_violation`: a made-up expansion [2; 10^40, 1] for base 3/2
    has b_1 = 10^40, far beyond every cap, and must not be certified."""
    cf = [2, 10**40, 1]
    a, b = M.convergents(cf)
    fake = M.CertifiedCF("fabricated", 64, cf, a, b, 3, 3, M.Enclosure(mpz(2), mpz(2), mpz(1)))
    with pytest.raises(ArithmeticError):
        M.certify_no_violation(3, 2, fake)
    # the same data are flagged by the detector as a contradiction with the integer-gap cap
    rows = M.convergent_rows(3, 2, fake, mp.mpf(2) * mp.log(mp.mpf(3) / 2), dict(M.SOUND_CAPS))
    assert (0, "integer_gap") in M.detect_contradiction(rows)


def test_route_misses_a_known_non_integer_tower(calibration) -> None:
    """tet4(5/2) is certified NOT an integer (brute force, 3407 digits).  The convergent route
    still finds no contradiction, at more than twice the depth where brute force succeeds."""
    co, cert, cf_u, _, _ = calibration
    assert cert.is_non_integer and cert.decimal_digits == ROUND3_DIGITS_5_2
    assert mp.nstr(co.frac, 29) == ROUND3_FRAC_5_2
    old = mp.mp.dps
    mp.mp.dps = 50
    try:
        ln_n = mp.mpf(int(cf_u.enclosure.lo)) / mp.mpf(int(cf_u.enclosure.den)) * mp.log(mp.mpf(5) / 2)
        caps = dict(M.SOUND_CAPS)
        caps.update(M.CONDITIONAL_CAPS)
        rows = M.convergent_rows(5, 2, cf_u, ln_n, caps)
        assert len(rows) > 2 * co.shared_with_floor > 6000
        assert M.detect_contradiction(rows) == []
        assert max(row.actual_hi / row.best_cap for row in rows) < mp.mpf("1e-3")
    finally:
        mp.mp.dps = old


def test_decoy_coincidence_for_5_2(calibration) -> None:
    co, cert, cf_u, cf_lo, cf_hi = calibration
    assert co.nearest_is_floor
    assert (co.shared_with_floor, co.shared_with_ceil, co.shared_floor_ceil) == (3338, 3337, 3337)
    # the proved guarantee is below the observed coincidence, and nearly sharp
    assert co.guaranteed_shared <= co.shared_with_floor
    assert co.shared_with_floor - co.guaranteed_shared <= 3
    # the split happens where b_k ~ sqrt(N), i.e. after about ln N / (2 * Levy) partial quotients
    assert abs(co.log10_b_at_split - float(mp.log10(int(cert.floor))) / 2) < 1.0
    assert abs(co.shared_with_floor - co.predicted_split_levy) / co.predicted_split_levy < 0.02
    # every cap holds on the true negative, at every shared convergent
    caps = dict(M.SOUND_CAPS)
    caps.update(M.CONDITIONAL_CAPS)
    with mp.workdps(60):
        ln_n0 = mp.log(int(cert.floor))
    rows = M.convergent_rows(5, 2, cf_lo, ln_n0, caps, k_max=co.shared_with_floor)
    assert len(rows) >= co.shared_with_floor
    assert M.detect_contradiction(rows) == []


def test_exact_integers_on_the_big_decoy(calibration) -> None:
    """For theta = log_{5/2}(floor tet4(5/2)) the integers 5^a and 2^a N^b are built exactly."""
    co, cert, _, cf_lo, _ = calibration
    rows = M.exact_decoy_rows(5, 2, int(cert.floor), cf_lo, max_bits=600_000)
    assert [(r.a, r.b) for r in rows] == [(8560, 1), (25681, 3), (188327, 22), (214008, 25)]
    for r in rows:
        assert all(r.caps_ok.values()), (r.k, r.caps_ok)
        assert r.sign == (-1) ** (r.k + 1)
        assert r.neg_ln_lambda < r.gap_cap_exact


def test_small_true_negatives_exact() -> None:
    for p, q, n, cf in M.true_negative_library(700):
        rows = M.exact_decoy_rows(p, q, n, cf, max_bits=40_000)
        assert len(rows) >= 4
        for r in rows:
            assert all(r.caps_ok.values()), (p, q, n, r.k, r.caps_ok)
            assert r.sign == (-1) ** (r.k + 1)
            if r.quality_exact is not None:
                assert r.quality_lower - r.quality_exact <= mp.mpf("1e-30")
                assert r.quality_exact < mp.mpf("1.75")  # Baker's explicit abc via Laishram-Shorey


def test_classical_commas_are_recovered() -> None:
    """ln 2 / ln(3/2) has convergents 5/3 and 12/7:  3^5 + 13 = 2^8  and  3^12 = 2^19 + 7153."""
    cf = M.log_ratio_cf(2, 3, 2, 600)
    rows = {(r.a, r.b): r for r in M.exact_decoy_rows(3, 2, 2, cf, max_bits=2000)}
    assert (5, 3) in rows and (12, 7) in rows
    with mp.workdps(60):
        assert abs(rows[(5, 3)].quality_exact - mp.log(256) / mp.log(2 * 3 * 13)) < mp.mpf("1e-40")
        assert abs(rows[(12, 7)].quality_exact - mp.log(531441) / mp.log(2 * 3 * 23 * 311)) < mp.mpf("1e-40")


def test_gcd_is_divided_out_and_the_abc_cap_survives() -> None:
    """gcd(p, N) > 1 is allowed.  (6/5)^theta = 12 and (22/7)^theta = 2^20 have g > 1."""
    for p, q, n in ((6, 5, 12), (22, 7, 2**20), (10, 3, 20)):
        cf = M.log_ratio_cf(n, p, q, 700)
        rows = M.exact_decoy_rows(p, q, n, cf, max_bits=40_000)
        assert any(r.gcd_bits > 1 for r in rows)
        assert all(all(r.caps_ok.values()) for r in rows)


def test_stage_b_gate() -> None:
    negatives = M.true_negative_library(700)
    for name, fn in {**M.SOUND_CAPS, **M.CONDITIONAL_CAPS}.items():
        res = M.stage_b_gate(name, fn, 0, negatives)
        assert res.reward == 0.0, name
    bad = M.stage_b_gate("control", M.cap_unsound_bounded_quotients, 0, negatives)
    assert bad.reward == -math.inf and "true negative" in bad.reason
    # an unsound cap is rejected even if it 'breaks on the target'
    assert M.stage_b_gate("control", M.cap_unsound_bounded_quotients, 5, negatives).reward == -math.inf
    # reward 1 is reachable in principle: sound on negatives and breaking on the target
    assert M.stage_b_gate("integer_gap", M.cap_integer_gap, 1, negatives).reward == 1.0


def test_gate_report_computes_the_target_counts() -> None:
    report = {g["cap"]: g for g in M.gate_report(target_rows=150)}
    for name in list(M.SOUND_CAPS) + list(M.CONDITIONAL_CAPS):
        assert report[name]["rows_broken_on_target"] == 0
        assert report[name]["reward"] == 0.0
    control = report["NEGATIVE_CONTROL_bounded_quotients"]
    # the false cap 'refutes' the hypothesis on the target many times and is still rejected
    assert control["rows_broken_on_target"] > 10
    assert control["reward"] == "-inf"


def test_positive_control_near_rational_exponent() -> None:
    """The integer-gap cap does certify non-integrality when the exponent is absurdly close to a
    rational; it cannot when the exponent is merely close."""
    assert M.near_rational_exclusion(3, 2, 7, 2, 200) is True
    assert M.near_rational_exclusion(3, 2, 7, 2, 5) is False
    assert M.near_rational_exclusion(22, 7, 4, 1, 40) is True


def test_snapshot_file_is_consistent_with_the_verdict() -> None:
    if not M.SNAPSHOT_PATH.exists():
        pytest.skip("snapshot not generated in this checkout")
    data = json.loads(M.SNAPSHOT_PATH.read_text(encoding="utf-8"))
    if "tower_22_7_under_H" not in data:
        pytest.skip("hand-written checkpoint snapshot")
    assert data["round"] == 4
    assert data["tower_22_7_under_H"]["violations_found"] == []
    assert data["tower_5_2_under_H"]["violations_found"] == []
    assert data["calibration_5_2"]["tet4_is_non_integer_certified"] is True
    assert data["calibration_5_2"]["decoy_rows_with_any_cap_broken"] == []
