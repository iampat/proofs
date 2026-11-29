"""Tests for the blind O4 audit of T3.1 (Hata 1993, Salikhov 2008, Zeilberger-Zudilin 2020).

The numbers printed in the three papers appear only here, as assertions.  They are never
inputs of ``verify_t3_1_blind``.

* Hata, Acta Arith. 63 (1993): Theorem 1.1 (``mu = 7.016045...`` for ``1, pi, log 2``, hence
  the exponent ``8.0161`` for pi), ``kappa = 2.35472...``, the cubic ``9w^3 - 4968w^2 + 862w - 36``.
* Salikhov, Russian Math. Surveys 63:3 (2008): ``7.60630852...``, the saddle equation
  ``t^3 - 76.2 t^2 - 305 t - 375 = 0``, ``t_3 = 80.067767...``.
* Zeilberger-Zudilin, arXiv:1912.06345v2: ``7.10320533413700172750577342281...``, the saddle
  polynomial ``2y^3 - 125y^2 - 500y - 625`` and the indicial polynomial
  ``108 N^3 - 2359989 N^2 + 138304 N - 2048``.
"""
from __future__ import annotations

import ast
import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath
import pytest

from irrationality_lab.blind_audit import verify_t3_1_blind as V

# ------------------------------------------------------------------ published reference values
HATA_PUBLISHED_MU_LIN = Fraction("7.016045")          # Theorem 1.1, "numerically mu = 7.016045..."
HATA_PUBLISHED_KAPPA = Fraction("2.35472")            # Lemma 2.2, "kappa = 2.35472..."
HATA_PUBLISHED_CUBIC_W = (-36, 862, -4968, 9)         # low degree first, in w = (9/4)(i-1) F(zeta)
SALIKHOV_PUBLISHED = Fraction("7.60630852")           # "= 7.60630852..."
SALIKHOV_PUBLISHED_SADDLE = (Fraction(-375), Fraction(-305), Fraction("-76.2"), Fraction(1))
SALIKHOV_PUBLISHED_T3 = Fraction("80.067767")
ZZ_PUBLISHED = Fraction("7.10320533413700172750577342281")
ZZ_PUBLISHED_SADDLE = (-625, -500, -125, 2)
ZZ_PUBLISHED_INDICIAL = [-2048, 138304, -2359989, 108]
ZZ_PUBLISHED_LOG_FORM = Fraction("-1.90291648559998")  # limsup (1/n) log |I'_n|
ZZ_PUBLISHED_LOG_LEAD = Fraction("11.613890045331")     # lim (1/n) log b'_n

NAMES = V.BENCHMARK_NAMES


def _q(x: Fraction):
    return mpmath.mpf(x.numerator) / x.denominator


def _proportional(a, b) -> bool:
    """Are two coefficient vectors rational multiples of each other?"""
    a, b = [Fraction(x) for x in a], [Fraction(x) for x in b]
    k = next(i for i, x in enumerate(b) if x != 0)
    return all(a[i] * b[k] == b[i] * a[k] for i in range(len(a)))


# ------------------------------------------------------------------------------- blindness
def test_module_imports_nothing_from_the_builder_engine():
    src = Path(V.__file__).read_text(encoding="utf-8")
    allowed_roots = {"__future__", "argparse", "json", "math", "re", "sys", "fractions", "functools", "pathlib", "typing", "mpmath", "gmpy2"}
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Import):
            mods = [a.name for a in node.names]
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0, "relative imports are not used"
            mods = [node.module or ""]
        else:
            continue
        for m in mods:
            assert m.split(".")[0] in allowed_roots, f"unexpected import {m}"


# ------------------------------------------------------------------- exact forms vs quadrature
def _szz_quad(A: int, B: int):
    def f(s):
        return (s * (s**4 + 6 * s**2 + 25)) ** A / (25 - s * s) ** (B + 1)

    return mpmath.quad(lambda t: f(mpmath.mpc(-1, t)) * 1j, [-2, 0, 2]) / 1j


@pytest.mark.parametrize("A,B", [(2, 3), (4, 6), (6, 10), (12, 20), (3, 5), (1, 0), (9, 15)])
def test_szz_exact_integral_matches_quadrature(A, B):
    with mpmath.workdps(40):
        const, rat, coeff = V.szz_integral(A, B)
        assert const == ("pi" if A % 2 == 0 else "atan(1/7)")
        c = mpmath.pi if const == "pi" else mpmath.atan(mpmath.mpf(1) / 7)
        exact = _q(rat) + _q(coeff) * c
        num = _szz_quad(A, B)
        assert abs(num.imag) < mpmath.mpf(10) ** -25 * max(1, abs(num.real))
        assert abs(exact - num.real) < mpmath.mpf(10) ** -25 * max(1, abs(_q(coeff)))


def test_zz_and_salikhov_normalisations():
    # Zeilberger-Zudilin, integral (1): I_n = 5i int_{4-2i}^{4+2i} (...)^{2n}/(x^{3n+1}(x-10)^{3n+1}) dx
    with mpmath.workdps(40):
        n = 1

        def integrand(x):
            num = ((x - 5) * (x - 4 + 2j) * (x - 4 - 2j) * (x - 6 + 2j) * (x - 6 - 2j)) ** (2 * n)
            return num / (x ** (3 * n + 1) * (x - 10) ** (3 * n + 1))

        val = 5j * mpmath.quad(lambda t: integrand(mpmath.mpc(4, t)) * 1j, [-2, 0, 2])
        a, b = V.zz_form(n)
        assert abs(val - (_q(a) + _q(b) * mpmath.pi)) < mpmath.mpf(10) ** -25
        assert V.zz_form(1) == (Fraction(-11272, 3), Fraction(1196))
        # Salikhov, integral (2) with n = 2: J / i = r + c pi
        n = 2

        def sal(x):
            num = ((x - 5) * (x - 4 + 2j) * (x - 4 - 2j) * (x - 6 + 2j) * (x - 6 - 2j)) ** (3 * n)
            return num / (x ** (5 * n + 1) * (10 - x) ** (5 * n + 1))

        J = mpmath.quad(lambda t: sal(mpmath.mpc(4, t)) * 1j, [-2, 0, 2])
        r, c = V.salikhov_form(n)
        assert abs(J / 1j - (_q(r) + _q(c) * mpmath.pi)) < mpmath.mpf(10) ** -20 * abs(_q(c))


def test_hata_exact_forms_match_quadrature():
    with mpmath.workdps(40):
        for n in (1, 2, 3):
            def F(z):
                return (z - 1) ** 2 * (z - 2) ** 2 * (z - mpmath.mpc(1, 1)) ** 2 / z**3

            I12 = mpmath.quad(lambda x: F(mpmath.mpc(x)) ** n / x, [1, 1.5, 2])
            I1i = mpmath.quad(lambda t: F(mpmath.mpc(1, t)) ** n / mpmath.mpc(1, t) * 1j, [0, 0.5, 1])
            f = V.hata_form(n)
            v = mpmath.mpc(_q(f["v"][0]), _q(f["v"][1]))
            P = mpmath.mpc(_q(f["P"][0]), _q(f["P"][1]))
            u12 = mpmath.mpc(_q(f["u12"][0]), _q(f["u12"][1]))
            tol = mpmath.mpf(10) ** -25 * (1 + abs(v))
            assert abs(I12 - (v * mpmath.log(2) + u12)) < tol
            assert abs(2j * (I12 - 2 * I1i) - (v * mpmath.pi - P)) < tol
    assert V.hata_form(1)["v"] == (Fraction(-38), Fraction(-38))


# ------------------------------------------------------------------ degenerate-form rejection
def test_salikhov_odd_index_is_rejected_as_a_form_in_arctan():
    assert V.szz_integral(3, 5)[0] == "atan(1/7)"
    with pytest.raises(V.DegenerateFormError):
        V.salikhov_form(3)
    with pytest.raises(V.DegenerateFormError):
        V.salikhov_multiplier(3)


def test_hata_three_term_form_is_detected():
    for n in (1, 2, 5):
        single = V.hata_single_path_coefficients(n)
        assert V.classify_form(single) == ("log2", "one", "pi")
        v = V.hata_form(n)["v"]
        # I(Gamma_{1,2}) - 2 I(Gamma_{1,1+i}): the coefficient of log 2 is v - 2 (v/2) = 0 exactly
        log2_coeff = (v[0] - 2 * single["log2"][0], v[1] - 2 * single["log2"][1])
        assert V.classify_form({"log2": log2_coeff, "pi": single["pi"], "one": single["one"]}) == ("one", "pi")


# ---------------------------------------------------------------------- denominators (p-adic)
@pytest.mark.parametrize(
    "name,indices",
    [
        ("hata_1993", range(1, 31)),
        ("salikhov_2008", range(2, 31, 2)),
        ("zeilberger_zudilin_2020", range(1, 41)),
    ],
)
def test_paper_multiplier_clears_denominators(name, indices):
    for n in indices:
        audit = V.padic_audit(name, n)
        assert audit["integral"], (name, n)
        assert audit["worst_violation"] <= 0, (name, n)
        assert audit["claimed_subset_of_observed"], (name, n)


def test_hata_literal_multiplier_also_clears_denominators():
    for n in range(1, 25):
        D = V.hata_multiplier(n, literal=True)
        assert D.denominator == 1
        assert all((c * D).denominator == 1 for c in V.form_coefficients("hata_1993", n))
        assert D % V.hata_multiplier(n) == 0


@pytest.mark.parametrize("name", NAMES)
def test_audit_detects_a_multiplier_that_is_too_small(name):
    """True negative: dropping one prime that the paper does not save breaks integrality."""
    spec = V.BENCHMARKS[name]
    n = 12
    mult = V.multiplier(name, n)
    lo, hi = spec["saved_interval"]
    coeffs = [c for c in V.form_coefficients(name, n) if c != 0]
    unsaved = [
        p
        for p in V.primes_upto(spec["lcm_scale"] * n)
        if p * p > spec["lcm_scale"] * n and p not in (2, 5) and not V.frac_part_in(n, p, lo, hi)
    ]
    broken = [p for p in unsaved if not all((c * mult / p).denominator == 1 for c in coeffs)]
    assert broken, "no unsaved prime is actually needed: the audit would be vacuous"


@pytest.mark.parametrize("name", NAMES)
def test_saved_interval_cannot_be_enlarged_downwards(name):
    """True negative for the prime set: primes with {n/p} just below the interval are needed."""
    spec = V.BENCHMARKS[name]
    lo, _ = spec["saved_interval"]
    C, step = spec["lcm_scale"], spec["index_step"]
    needed = 0
    for t in range(6, 26):
        n = step * t
        coeffs = [c for c in V.form_coefficients(name, n) if c != 0]
        for p in V.primes_upto(C * n):
            if p * p > C * n and p not in (2, 5) and V.frac_part_in(n, p, lo - Fraction(1, 12), lo):
                if -min(V.p_adic_valuation(c, p) for c in coeffs) >= 1:
                    needed += 1
    assert needed > 0


def test_saved_prime_density_constant():
    with V.interval_precision(40):
        for lo, hi in ((Fraction(1, 2), Fraction(2, 3)), (Fraction(1, 3), Fraction(2, 5))):
            series = V.density_constant(lo, hi, 20000)
            closed = V.density_constant_digamma(lo, hi)
            a, b = V._iv_bounds(series)
            c, d = V._iv_bounds(closed)
            assert b - a < Fraction(1, 10**12)
            assert a <= c and d <= b, "closed form must lie inside the elementary enclosure"
            with mpmath.workdps(30):
                ref = mpmath.digamma(_q(hi)) - mpmath.digamma(_q(lo))
                assert abs(ref - _q((c + d) / 2)) < mpmath.mpf(10) ** -25
    # prime number theorem at finite n: the sampled density is close to the constant
    sample = V.saved_prime_log_density(30000, 4, Fraction(1, 2), Fraction(2, 3))
    assert abs(sample - 0.6452756) < 0.02


def test_hata_kappa_matches_the_paper():
    with V.interval_precision(40):
        lo, hi = V._iv_bounds(V.arithmetic_exponent("hata_1993"))
    assert HATA_PUBLISHED_KAPPA <= lo and hi <= HATA_PUBLISHED_KAPPA + Fraction(1, 10**5)


# --------------------------------------------------------------------------- saddle polynomials
def test_saddle_polynomials_match_the_papers():
    zz = [c[0] for c in V.saddle_polynomial("zeilberger_zudilin_2020")]
    assert _proportional(zz, ZZ_PUBLISHED_SADDLE)
    sal = [c[0] for c in V.saddle_polynomial("salikhov_2008")]
    assert _proportional(sal, SALIKHOV_PUBLISHED_SADDLE)
    with V.interval_precision(40):
        roots = V.enclose_roots(V.saddle_polynomial("salikhov_2008"))
        reals = [V._iv_bounds(z[0]) for z in roots if V._iv_bounds(z[1])[0] <= 0 <= V._iv_bounds(z[1])[1]]
        assert len(reals) == 1
        assert SALIKHOV_PUBLISHED_T3 <= reals[0][0] and reals[0][1] <= SALIKHOV_PUBLISHED_T3 + Fraction(1, 10**6)


def test_enclose_roots_on_a_polynomial_with_known_roots():
    with V.interval_precision(40):
        # (z - 1)(z - 2i)(z + 3) = z^3 + (2 - 2i) z^2 + (-3 - 4i) z + 6i
        coeffs = [(Fraction(0), Fraction(6)), (Fraction(-3), Fraction(-4)), (Fraction(2), Fraction(-2)), (Fraction(1), Fraction(0))]
        boxes = V.enclose_roots(coeffs)
        expected = {(1, 0), (0, 2), (-3, 0)}
        found = set()
        for re, im in boxes:
            (a, b), (c, d) = V._iv_bounds(re), V._iv_bounds(im)
            assert b - a < Fraction(1, 10**30) and d - c < Fraction(1, 10**30)
            hit = [e for e in expected if a <= e[0] <= b and c <= e[1] <= d]
            assert len(hit) == 1
            found.add(hit[0])
        assert found == expected
        with pytest.raises(ArithmeticError):
            V.enclose_roots([1, -2, 1])  # double root: enclosures cannot be separated


# ------------------------------------------------------------------- recurrence (method two)
def test_recurrence_fit_recovers_the_zz_indicial_polynomial():
    fit = V.fit_recurrence("zeilberger_zudilin_2020")
    assert fit["order"] == 3 and fit["degree"] == 9
    assert fit["verified_instances"] >= 60
    assert V.integer_characteristic_polynomial(fit) == ZZ_PUBLISHED_INDICIAL


def test_recurrence_degree_search_agrees_with_the_hint():
    assert V.fit_recurrence("zeilberger_zudilin_2020", search=True)["degree"] == 9
    assert V.fit_recurrence("hata_1993", search=True)["degree"] == 7


def test_recurrence_fit_recovers_hata_cubic():
    fit = V.fit_recurrence("hata_1993")
    assert fit["order"] == 3 and fit["degree"] == 7
    # roots are F(zeta_k); the paper's cubic is in w = c F with c = (9/4)(i - 1)
    def gmul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    c = (Fraction(-9, 4), Fraction(9, 4))
    powers = [(Fraction(1), Fraction(0))]
    for _ in range(3):
        powers.append(gmul(powers[-1], c))
    expected = [(HATA_PUBLISHED_CUBIC_W[k] * powers[k][0], HATA_PUBLISHED_CUBIC_W[k] * powers[k][1]) for k in range(4)]
    lead = expected[3]
    norm = lead[0] ** 2 + lead[1] ** 2
    inv = (lead[0] / norm, -lead[1] / norm)
    assert [gmul(e, inv) for e in expected] == fit["characteristic_monic"]


def test_recurrence_fit_salikhov_matches_an_independent_resultant():
    sympy = pytest.importorskip("sympy")
    fit = V.fit_recurrence("salikhov_2008")
    assert fit["order"] == 3 and fit["degree"] == 26 and fit["index_step"] == 2
    t, L = sympy.symbols("t L")
    # per step n -> n + 2 the integrand is multiplied by G(t) = t^3 (t^2+6t+25)^6 / (25-t)^10
    num, den = t**3 * (t**2 + 6 * t + 25) ** 6, (25 - t) ** 10
    saddle = sympy.Poly(5 * t**3 - 381 * t**2 - 1525 * t - 1875, t)
    res = sympy.Poly(sympy.resultant(sympy.Poly(num - L * den, t), saddle, t), L)
    assert res.degree() == 3
    assert _proportional(list(reversed(res.all_coeffs())), V.integer_characteristic_polynomial(fit))


# --------------------------------------------------------------------------------- the bounds
@pytest.mark.parametrize("name", NAMES)
def test_two_methods_agree_and_roles_are_confirmed(name):
    b = V.blind_bound(name)
    assert b["methods_agree"] is True
    assert b["density_methods_agree"] is True
    assert b["recurrence"]["independent_of_saddle_method"] is True
    assert b["empirical_role_check"]["consistent"] is True
    lo, hi = V.bound_interval(name)
    assert 0 < hi - lo < Fraction(1, 10**12)
    rlo, rhi = (Fraction(x) for x in b["mu_upper_bound_refined"])
    assert lo <= rlo <= rhi <= hi and rhi - rlo < Fraction(1, 10**35)


def test_hata_bound():
    lo, hi = V.bound_interval("hata_1993")
    # Theorem 1.1: linear-independence exponent 7.016045..., hence 8.016045... (< 8.0161) for pi
    assert 1 + HATA_PUBLISHED_MU_LIN <= lo and hi <= 1 + HATA_PUBLISHED_MU_LIN + Fraction(1, 10**6)
    assert hi < Fraction("8.0161")


def test_salikhov_bound():
    lo, hi = V.bound_interval("salikhov_2008")
    assert SALIKHOV_PUBLISHED <= lo and hi <= SALIKHOV_PUBLISHED + Fraction(1, 10**8)


def test_zeilberger_zudilin_bound():
    lo, hi = V.bound_interval("zeilberger_zudilin_2020")
    assert lo <= ZZ_PUBLISHED <= hi + Fraction(1, 10**29)
    assert hi - lo < Fraction(1, 10**13)
    rlo, rhi = (Fraction(x) for x in V.blind_bound("zeilberger_zudilin_2020")["mu_upper_bound_refined"])
    assert ZZ_PUBLISHED <= rlo and rhi <= ZZ_PUBLISHED + Fraction(1, 10**29)


def test_zz_intermediate_exponents_match_the_paper():
    with V.interval_precision(40):
        arith = V.arithmetic_exponent("zeilberger_zudilin_2020")
        logs = V.saddle_rates("zeilberger_zudilin_2020")["log_abs_values"]
        form = V._iv_bounds(arith + logs[0])
        lead = V._iv_bounds(arith + logs[2])
    assert ZZ_PUBLISHED_LOG_FORM - Fraction(1, 10**14) <= form[0] and form[1] <= ZZ_PUBLISHED_LOG_FORM + Fraction(1, 10**12)
    assert ZZ_PUBLISHED_LOG_LEAD <= lead[0] and lead[1] <= ZZ_PUBLISHED_LOG_LEAD + Fraction(1, 10**11)


def test_saddle_only_mode_is_flagged_as_not_independent():
    b = V.blind_bound("zeilberger_zudilin_2020", with_recurrence=False)
    assert b["recurrence"]["independent_of_saddle_method"] is False
    assert b["methods_agree"] is None


def test_blind_report_is_strict_json():
    report = V.blind_report()
    text = json.dumps(report, allow_nan=False)
    assert set(json.loads(text)["benchmarks"]) == set(NAMES)
    for entry in report["benchmarks"].values():
        assert all(a["integral"] for a in entry["denominator_audits"])


# ---------------------------------------------------------------------------- cross-check
def _good_report() -> dict:
    return {
        "benchmarks": [
            {"id": "hata_1993", "mu_upper_bound": "8.016046"},
            {"id": "salikhov_2008", "mu_upper_bound": 7.606308},
            {"id": "zeilberger_zudilin_2020", "mu_upper_bound": "7.103205334137...",
             "exact_forms": [{"n": 1, "a": "-11272/3", "b": "1196"}]},
        ]
    }


def _run(tmp_path: Path, doc, raw: str | None = None) -> dict:
    path = tmp_path / "t3_1_benchmarks.json"
    path.write_text(raw if raw is not None else json.dumps(doc), encoding="utf-8")
    return V.cross_check_report(path)


def test_cross_check_accepts_a_correct_report(tmp_path):
    res = _run(tmp_path, _good_report())
    assert res["verdict"] == "PASS", res["reasons"]
    assert all(v["status"] == "MATCH" for v in res["benchmarks"].values())
    assert [c["status"] for c in res["optional_checks"]] == ["MATCH"]
    json.dumps(res, allow_nan=False)


def test_cross_check_accepts_its_own_blind_report_and_other_layouts(tmp_path):
    assert _run(tmp_path, V.blind_report())["verdict"] == "PASS"
    keyed = {
        "Hata (1993)": {"result": {"mu_upper": [8.0160453, 8.0160455]}},
        "Salikhov 2008": {"bound": {"lo": "7.60630852", "hi": "7.60630853"}},
        "ZZ": {"irrationality_measure": 7.103205334137},
    }
    assert _run(tmp_path, keyed)["verdict"] == "PASS"


def test_cross_check_fails_closed(tmp_path):
    assert V.cross_check_report(tmp_path / "does_not_exist.json")["verdict"] == "FAIL"
    assert _run(tmp_path, None, raw="{not json")["verdict"] == "FAIL"

    doc = _good_report()
    doc["benchmarks"][1]["mu_upper_bound"] = 7.6064  # wrong in the fourth decimal
    res = _run(tmp_path, doc)
    assert res["verdict"] == "FAIL" and res["benchmarks"]["salikhov_2008"]["status"] == "MISMATCH"

    doc = _good_report()
    doc["benchmarks"][0]["mu_upper_bound"] = "7.016045"  # Hata's exponent for (1, pi, log 2), not for pi
    assert _run(tmp_path, doc)["benchmarks"]["hata_1993"]["status"] == "MISMATCH"

    doc = _good_report()
    del doc["benchmarks"][2]
    res = _run(tmp_path, doc)
    assert res["verdict"] == "FAIL" and res["benchmarks"]["zeilberger_zudilin_2020"]["status"] == "MISSING"

    doc = _good_report()
    doc["benchmarks"][0]["mu_upper_bound"] = "about eight"
    assert _run(tmp_path, doc)["benchmarks"]["hata_1993"]["status"] == "UNPARSEABLE"

    doc = _good_report()
    del doc["benchmarks"][0]["mu_upper_bound"]
    assert _run(tmp_path, doc)["benchmarks"]["hata_1993"]["status"] == "UNPARSEABLE"

    doc = _good_report()
    doc["benchmarks"].append({"id": "hata_1993_again", "mu_upper_bound": "8.016046"})
    assert _run(tmp_path, doc)["benchmarks"]["hata_1993"]["status"] == "AMBIGUOUS"

    doc = _good_report()
    doc["benchmarks"][2]["exact_forms"] = [{"n": 1, "a": "-11272/3", "b": "1197"}]
    res = _run(tmp_path, doc)
    assert res["verdict"] == "FAIL" and res["optional_checks"][0]["status"] == "MISMATCH"

    doc = _good_report()
    doc["benchmarks"][0]["mu_upper_bound"] = True
    assert _run(tmp_path, doc)["verdict"] == "FAIL"


@pytest.mark.parametrize("token", ["NaN", "Infinity", "-Infinity"])
def test_cross_check_rejects_non_finite_numbers(tmp_path, token):
    raw = '{"benchmarks": [{"id": "hata_1993", "mu_upper_bound": %s}]}' % token
    res = _run(tmp_path, None, raw=raw)
    assert res["verdict"] == "FAIL"
    assert res["reasons"] and "cannot read report" in res["reasons"][0]


def test_cross_check_normalisation_free_form_comparison(tmp_path):
    doc = _good_report()
    # a different overall normalisation of the same linear form must still match
    doc["benchmarks"][2]["exact_forms"] = [{"n": 2, "a_n": str(7 * V.zz_form(2)[0]), "b_n": str(7 * V.zz_form(2)[1])}]
    doc["benchmarks"][1]["exact_forms"] = [{"n": 2, "a": str(V.salikhov_form(2)[0]), "b": str(V.salikhov_form(2)[1])}]
    assert _run(tmp_path, doc)["verdict"] == "PASS"
    doc["benchmarks"][1]["exact_forms"] = [{"n": 3, "a": "1", "b": "1"}]  # odd n: not a form in 1, pi
    assert _run(tmp_path, doc)["verdict"] == "FAIL"


def test_command_line(capsys, tmp_path):
    assert V.main([]) == 0
    out = capsys.readouterr().out
    assert all(name in out for name in NAMES)
    path = tmp_path / "r.json"
    path.write_text(json.dumps(_good_report()), encoding="utf-8")
    assert V.main(["--cross-check", str(path)]) == 0
    path.write_text("{}", encoding="utf-8")
    assert V.main(["--cross-check", str(path)]) == 1


def test_audit_range_and_pure_python_fallback():
    summary = V.audit_range("zeilberger_zudilin_2020", 12)
    assert summary["all_integral"] and summary["indices_checked"] == 12 and summary["worst_violation"] <= 0
    # the module must give identical exact results without gmpy2
    import importlib.util
    import sys

    saved = sys.modules.get("gmpy2")
    sys.modules["gmpy2"] = None  # makes "import gmpy2" raise ImportError
    try:
        spec = importlib.util.spec_from_file_location("blind_audit_no_gmpy2", V.__file__)
        W = importlib.util.module_from_spec(spec)
        sys.modules["blind_audit_no_gmpy2"] = W
        spec.loader.exec_module(W)
    finally:
        sys.modules.pop("blind_audit_no_gmpy2", None)
        if saved is None:
            sys.modules.pop("gmpy2", None)
        else:
            sys.modules["gmpy2"] = saved
    assert W._HAVE_GMPY2 is False
    assert W.zz_form(3) == V.zz_form(3)
    assert W.salikhov_form(2) == V.salikhov_form(2)
    assert W.hata_terms(3) == V.hata_terms(3)
    assert W.szz_integral(3, 5) == V.szz_integral(3, 5)


def test_helpers():
    assert V.lcm_upto(10) == 2520
    assert V.p_adic_valuation(Fraction(48, 125), 2) == 4 and V.p_adic_valuation(Fraction(48, 125), 5) == -3
    assert V._decimal(Fraction(1, 3), 4, up=False) == "0.3333" and V._decimal(Fraction(1, 3), 4, up=True) == "0.3334"
    assert V._decimal(Fraction(-1, 3), 4, up=False) == "-0.3334"
    a = [3, -1, 4, 1, -5, 9]
    b = [-2, 7, 1, -8]
    expect = [0] * 9
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            expect[i + j] += x * y
    assert [int(c) for c in V._poly_mul(a, b)] == expect
    assert V._rational_reconstruction(pow(7, -1, 10007) * 3 % 10007, 10007) == Fraction(3, 7)
    assert math.prod(V.primes_upto(12)) == 2 * 3 * 5 * 7 * 11
