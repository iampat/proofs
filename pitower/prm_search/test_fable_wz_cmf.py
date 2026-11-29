"""Tests for the clean-room WZ-certificate / conservative-matrix-field explorer (R4.2a/b).

Everything here is deterministic, exact (``gmpy2.mpq``) or interval-certified
(``mpmath.iv``), reads but never writes tracked files, and re-verifies the stored report
instead of re-running any scan.  True negatives are included for every gate.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest
from gmpy2 import mpq

from prm_search import fable_wz_cmf_search as W

REPORT_PATH = Path(__file__).resolve().parents[1] / "contracts" / "irrationality" / "r4_fable_wz_cmf.json"


def _digest(ray: W.Ray, ns) -> str:
    h = hashlib.sha256()
    for n in ns:
        q, p = W.two_term_form(ray, n)
        h.update(f"{n}:{q.numerator}/{q.denominator}:{p.numerator}/{p.denominator};".encode())
    return h.hexdigest()


def _load_report() -> dict:
    return json.loads(REPORT_PATH.read_text(encoding="utf-8"))


def _candidate(report: dict, ray_name: str) -> dict:
    return next(c for c in report["candidates"] if c["ray"] == ray_name)


def _mid(pair: list[str]) -> float:
    return (float(pair[0]) + float(pair[1])) / 2


# ----------------------------------------------------------------------------------------
# periods and rigorous constants
# ----------------------------------------------------------------------------------------

def test_named_period_table_is_numerically_exact() -> None:
    with mp.workdps(60):
        ref = {
            "zeta2": mp.zeta(2),
            "zeta3": mp.zeta(3),
            "zeta4": mp.zeta(4),
            "zeta5": mp.zeta(5),
            "G": mp.catalan,
            "L3": (mp.zeta(2, mp.mpf(1) / 3) - mp.zeta(2, mp.mpf(2) / 3)) / 9,
            "gamma": mp.euler,
            "log2": mp.log(2),
            "log3": mp.log(3),
            "pi": mp.pi,
            "pi_sqrt3": mp.pi / mp.sqrt(3),
        }
        for (kind, j, a0), row in W.NAMED_CONSTANT_TABLE.items():
            a = mp.mpf(int(a0.numerator)) / int(a0.denominator)
            if kind == "zeta":
                val = mp.zeta(j, a)
            elif kind == "psi":
                val = mp.digamma(a)
            elif j == 1:
                val = (mp.digamma((a + 1) / 2) - mp.digamma(a / 2)) / 2
            else:
                val = (mp.zeta(j, a / 2) - mp.zeta(j, (a + 1) / 2)) / mp.mpf(2) ** j
            rhs = sum(mp.mpf(int(c.numerator)) / int(c.denominator) * ref[name] for name, c in row.items())
            assert abs(val - rhs) < mp.mpf(10) ** (-45), (kind, j, a0)


def test_rigorous_constant_enclosures_contain_independent_values() -> None:
    for name in ("zeta2", "zeta3", "G", "L3"):
        enc = W.iv_constant(name, 150)
        with mp.workdps(170):
            ref = {
                "zeta2": mp.zeta(2),
                "zeta3": mp.zeta(3),
                "G": mp.catalan,
                "L3": (mp.zeta(2, mp.mpf(1) / 3) - mp.zeta(2, mp.mpf(2) / 3)) / 9,
            }[name]
            assert enc.a <= ref <= enc.b
            assert mp.mpf(enc.b) - mp.mpf(enc.a) < mp.mpf(10) ** (-140)


# ----------------------------------------------------------------------------------------
# exact linear forms from kernels alone (O4 anchors)
# ----------------------------------------------------------------------------------------

def test_apery_forms_from_kernel_alone() -> None:
    z2 = W.ray_zeta2_beukers(1, 1, 1, 1, 1)
    apery2 = [3, 19, 147, 1251, 11253]
    assert [abs(W.two_term_form(z2, n)[0]) for n in range(1, 6)] == apery2
    assert W.two_term_form(z2, 1) == (mpq(-3), mpq(-5))  # -(3 zeta(2) - 5)
    assert W.two_term_form(z2, 2) == (mpq(19), mpq(125, 4))
    z3 = W.ray_zeta3_deriv_general(1, 1, 1, 0, 1)
    apery3 = [5, 73, 1445, 33001]
    assert [W.two_term_form(z3, n)[0] for n in range(1, 5)] == [2 * a for a in apery3]
    assert W.two_term_form(z3, 1) == (mpq(10), mpq(12))  # 2 (5 zeta(3) - 6)
    assert W.two_term_form(z3, 2) == (mpq(146), mpq(351, 2))
    # Ball's well-poised positive series gives the very same forms
    ball = W.ray_zeta3_ball(1)
    assert all(W.two_term_form(ball, n) == W.two_term_form(z3, n) for n in range(1, 13))


def test_exact_forms_agree_with_direct_numerical_summation() -> None:
    """Independent check of the partial-fraction engine against brute-force summation."""
    cases = [
        (W.ray_zeta2_beukers(2, 3, 3, 4, 2), 2),
        (W.ray_L3_cubic(1, 1, 0, 1, 0, 1), 2),
        (W.ray_G_symmetric(2, 0, 0, half_pairs=[(-2, 2)]), 1),
    ]
    with mp.workdps(30):
        for ray, n in cases:
            kern, spec = ray.kernel(n), ray.spec(n)

            def term(m: mp.mpf, kern=kern, spec=spec) -> mp.mpf:
                tot = mp.mpf(0)
                for cos in spec.cosets:
                    val = kern.eval(cos.shift + int(m))
                    tot += (cos.sigma ** int(m)) * mp.mpf(int((cos.weight * val).numerator)) / int((cos.weight * val).denominator)
                return tot

            direct = mp.nsum(term, [0, mp.inf])
            assert abs(direct - ray.form(n).numeric(30)) < mp.mpf(10) ** (-12), ray.name


# ----------------------------------------------------------------------------------------
# WZ certificates and conservative matrix fields
# ----------------------------------------------------------------------------------------

def test_wz_certificate_proves_recurrence_and_perturbation_fails() -> None:
    ray = W.ray_zeta2_beukers(1, 1, 1, 1, 1)
    kernels = [ray.kernel(5 + j) for j in range(3)]
    cert = W.find_wz_relation(kernels)
    assert [int(c) for c in cert.coeffs] == [-36, 465, 49]  # Apery's recurrence at n = 6
    assert W.verify_wz_certificate(kernels, cert)
    # true negative: a perturbed certificate is rejected by the independent verifier
    bad = W.WZCertificate(
        coeffs=(cert.coeffs[0] + 1,) + cert.coeffs[1:],
        w=cert.w,
        s_exps=cert.s_exps,
        a_roots=cert.a_roots,
        b_roots=cert.b_roots,
        u_exps=cert.u_exps,
        sigma=cert.sigma,
    )
    assert not W.verify_wz_certificate(kernels, bad)
    bad_w = W.WZCertificate(cert.coeffs, tuple(v + 1 for v in cert.w), cert.s_exps, cert.a_roots, cert.b_roots, cert.u_exps, cert.sigma)
    assert not W.verify_wz_certificate(kernels, bad_w)
    # no first-order relation exists (the field has rank 2)
    with pytest.raises(W.TelescopingError):
        W.find_wz_relation(kernels[:2])


def test_wz_certificates_for_twisted_kernels() -> None:
    for ray, order in (
        (W.ray_L3_cubic(1, 1, 0, 1, 0, 1), 3),
        (W.ray_L3_dual(1, 1, 2), 2),
        (W.ray_G_symmetric(2, 0, 0, extra_b=(0,), half_pairs=[(-2, 2)], odd_factor=True), 2),
        (W.ray_zeta3_deriv_general(1, 1, 1, 0, 1), 3),
    ):
        assert W.ray_recurrence_order(ray, n=7) == order, ray.name
        kernels = [ray.kernel(7 + j) for j in range(order + 1)]
        cert = W.find_wz_relation(kernels, sigma=ray.sigma)
        assert W.verify_wz_certificate(kernels, cert), ray.name


def test_cmf_flatness_on_all_fields() -> None:
    c5 = W.cmf_zeta2_beukers()
    for x in [(3, 3, 3, 3, 3), (4, 3, 5, 4, 3)]:
        for i in range(5):
            for j in range(i + 1, 5):
                assert c5.is_flat(x, i, j), (x, i, j)
    assert all(W.cmf_zeta2_2d().is_flat((n, m), 0, 1) for n in range(1, 4) for m in range(n + 1, 5))
    assert all(W.cmf_zeta3_2d().is_flat((n, m), 0, 1) for n in range(1, 4) for m in range(n + 1, 5))
    assert all(W.cmf_L3_cubic().is_flat(x, 0, 1) for x in [(1, 2), (2, 3), (1, 3), (3, 4)])
    assert all(W.cmf_G_symmetric().is_flat(x, 0, 1) for x in [(1, 1), (2, 2), (1, 2), (3, 2)])
    # the cubic L(2, chi_-3) field is genuinely of rank 3: no 2x2 field exists
    with pytest.raises(W.TelescopingError):
        W.cmf_L3_cubic(rank=2).matrix((1, 2), 0)


def test_perturbed_matrix_breaks_flatness() -> None:
    cmf = W.cmf_zeta2_2d()
    x = (2, 3)
    assert cmf.is_flat(x, 0, 1)
    m = [list(r) for r in cmf.matrix(x, 0)]
    m[2][1] += mpq(1, 1000)
    cmf._mat_cache[(x, 0)] = m  # plant a non-conservative matrix
    assert not cmf.is_flat(x, 0, 1)


def test_cocycle_walk_reproduces_direct_forms() -> None:
    cmf = W.cmf_zeta2_2d()
    path = cmf.walk((1, 1), (1, 1), 12, order=(1, 0))  # Apery diagonal
    assert all(st == cmf.state(x) for x, st in path)
    assert abs(path[-1][1]["zeta2"][0]) == sum(
        mp.binomial(13, k) ** 2 * mp.binomial(13 + k, k) for k in range(14)
    )
    oblique = cmf.walk((3, 2), (3, 2), 4, order=(1, 0))
    assert all(st == cmf.state(x) for x, st in oblique)
    c5 = W.cmf_zeta2_beukers()
    p5 = c5.walk((5, 7, 6, 7, 7), (5, 7, 6, 7, 7), 1)
    assert all(st == c5.state(x) for x, st in p5)
    c3 = W.cmf_zeta3_2d()
    p3 = c3.walk((1, 2), (1, 1), 5, order=(1, 0))
    assert all(st == c3.state(x) for x, st in p3)
    cl = W.cmf_L3_cubic()
    assert all(st == cl.state(x) for x, st in cl.walk((1, 2), (1, 1), 4, order=(1, 0)))
    cg = W.cmf_G_symmetric()
    assert all(st == cg.state(x) for x, st in cg.walk((1, 1), (1, 1), 3, order=(1, 0)))


# ----------------------------------------------------------------------------------------
# hard gates: third periods, degenerate forms, wrong constants (true negatives)
# ----------------------------------------------------------------------------------------

def test_third_period_gate() -> None:
    # Catalan kernel with the wrong reflection parity: odd n gives pure pi-forms
    g = W.ray_G_wellpoised(1, 1)
    with pytest.raises(W.ContaminationError):
        W.two_term_form(g, 1)
    assert g.form(1).periods() == {"pi"}
    assert g.form(2).periods() == {"G"}
    # triple poles without the antisymmetric factor: pi and beta(3) survive
    bad = W.ray_G_symmetric(2, 0, 0, extra_b=(0,), half_pairs=[(-2, 2)])
    with pytest.raises(W.ContaminationError):
        W.two_term_form(bad, 1)
    # dual L(2, chi_-3) kernel with cubic poles picks up zeta(3, 1/3) + zeta(3, 2/3)
    with pytest.raises(W.ContaminationError):
        W.two_term_form(W.ray_L3_dual(1, 1, 3), 1)
    # the zeta(3) field picks up zeta(2) off its 2-term region n <= m
    assert W.cmf_zeta3_2d().form((3, 2)).periods() == {"zeta2", "zeta3"}
    assert W.cmf_zeta3_2d().form((2, 3)).periods() == {"zeta3"}
    # a planted third term trips the gate
    planted = W.ray_zeta2_beukers(1, 1, 1, 1, 1)
    lf = planted.form(3)
    lf.prim[("eta", 1, mpq(1))] = mpq(1, 7)  # + log(2)/7
    named, _ = lf.named()
    assert set(named) - {"1", "zeta2"} == {"log2"}
    score = W.score_ray(W.ray_G_wellpoised(1, 1), fit_ns=(3, 5, 7))
    assert score.gate.startswith("-inf") and score.mu_hat is None


def test_degenerate_and_misdeclared_forms_are_gated() -> None:
    # outside the classical cone the zeta(2)-coefficient vanishes identically
    x = (2, 5, 3, 2, 1)
    assert W.beukers_series_valid(x) and min(W.beukers_ten(x)) < 0
    with pytest.raises(W.ContaminationError, match="degenerate"):
        W.two_term_form(W.ray_zeta2_beukers(*x), 1)
    # mis-declared target (a zeta(2) kernel scored as a zeta(3) form)
    base = W.ray_zeta2_beukers(1, 1, 1, 1, 1)
    wrong = W.Ray(base.name, "zeta3", base.bricks, base.kind, base.start, base.scale)
    with pytest.raises(W.ContaminationError):
        W.two_term_form(wrong, 2)
    # a kernel with simple poles only sums to a rational number: decoy, no period at all
    decoy = W.Ray("decoy", "zeta2", (W.num_brick(1, 0, 0, 1), W.den_brick(1, 1, 0, 2)), "plain")
    with pytest.raises(W.ContaminationError, match="degenerate"):
        W.two_term_form(decoy, 2)


def test_wrong_constant_fails_the_linear_form_check() -> None:
    ray = W.ray_L3_cubic(1, 1, 0, 1, 0, 1)
    q, p = W.two_term_form(ray, 12)
    good, dps = W.remainder_iv(q, p, "L3")
    assert dps >= 100
    assert float(W.iv_log_abs(good).b) / 12 < -3.0  # exponentially small against L(2, chi_-3)
    for wrong in ("G", "zeta2", "zeta3"):
        val, _ = W.remainder_iv(q, p, wrong)
        assert float(W.iv_log_abs(val).a) > 0  # not small against any other period
    # a tiny perturbation of the rational part is also detected
    val, _ = W.remainder_iv(q, p + mpq(1, 10 ** 12), "L3")
    assert float(W.iv_log_abs(val).a) > float(W.iv_log_abs(good).b) + 5


# ----------------------------------------------------------------------------------------
# p-adic prime-window laws
# ----------------------------------------------------------------------------------------

def test_window_bound_never_exceeds_exact_valuations() -> None:
    rays = [
        W.ray_zeta2_beukers(1, 1, 1, 1, 1),
        W.ray_zeta2_beukers(2, 3, 3, 4, 2),
        W.ray_zeta3_deriv_general(1, 1, 1, 0, 1),
        W.ray_zeta3_ball(1),
        W.ray_L3_cubic(1, 1, 0, 1, 0, 1),
        W.ray_L3_dual(1, 1, 2),
        W.ray_G_symmetric(2, 0, 0, half_pairs=[(-2, 2)]),
        W.ray_G_symmetric(2, 0, 0, extra_b=(0,), half_pairs=[(-2, 2)], odd_factor=True),
    ]
    total = 0
    for ray in rays:
        res = W.validate_window_bound(ray, range(1, 9))
        assert res["violations"] == 0 and res["ramified_violations"] == 0, ray.name
        assert res["attained"] >= 0.75 * res["checked"], ray.name  # the bound is nearly sharp
        total += res["checked"]
    assert total > 800


def test_window_law_detects_a_wrong_denominator_claim() -> None:
    """True negative: claiming one power of d_n for zeta(2) contradicts the exact forms."""
    ray = W.ray_zeta2_beukers(1, 1, 1, 1, 1)
    n = 30
    q, p = W.two_term_form(ray, n)
    nu = W.window_valuations(W.window_data(ray, n), W.primes_upto(n))
    act = W.actual_valuations(q, p, nu.keys())
    assert min(act.values()) == -2 and min(nu.values()) == -2  # d_n^2 is needed and proved
    assert any(a < -1 for a in act.values())  # "d_n suffices" is false


def test_transformation_orbit_identities_and_orbit_bound() -> None:
    def form(x: tuple[int, ...]) -> tuple[mpq, mpq]:
        return W.two_term_form(W.ray_zeta2_beukers(*x), 1)

    import gmpy2

    def fact(x: tuple[int, ...]) -> mpq:
        out = mpq(1)
        for v in x:
            out *= gmpy2.fac(v)
        return out

    gens = W.beukers_generators()
    for x in [(3, 4, 5, 4, 3), (2, 3, 3, 4, 2), (5, 4, 6, 5, 4)]:
        q, p = form(x)
        assert form(gens["tau"](x)) == (q, p)
        assert form(gens["sigma"](x)) == (q, p)
        y = gens["phi"](x)
        r = fact(x) / fact(y)
        q2, p2 = form(y)
        assert (q, p) == (r * q2, r * p2)
        assert form(y) != (q, p)  # phi is a genuine (non-trivial) transformation
        # every representation in the orbit (3F2 and Whipple 6F5(-1)) has the same value;
        # the alternating Whipple sum is started inside its zero block, which can flip the
        # overall sign (valuations do not see it)
        for rep in W.beukers_representations(x):
            c = rep.constant(1)
            q3, p3 = W.two_term_form(rep.ray, 1)
            assert (q, p) in ((c * q3, c * p3), (-c * q3, -c * p3)), rep.label
    assert len(W.beukers_orbit((12, 12, 14, 14, 13))) == 120
    # chi was discovered by exact search: it is NOT in the subgroup generated by tau, sigma, phi
    x = (6, 9, 13, 11, 8)
    assert len(set(W.beukers_ten(x))) == 10
    sub = {x}
    frontier = [x]
    while frontier:
        nxt = []
        for y in frontier:
            for name in ("tau", "sigma", "phi"):
                z = gens[name](y)
                if z not in sub:
                    sub.add(z)
                    nxt.append(z)
        frontier = nxt
    y = gens["chi"](x)
    assert len(sub) == 60 and y not in sub and len(W.beukers_orbit(x)) == 120
    r = fact(x) / fact(y)
    q, p = form(x)
    q2, p2 = form(y)
    assert (q, p) == (r * q2, r * p2)
    # the orbit bound holds against exact valuations and beats the single kernel
    x = (5, 6, 6, 7, 7)
    reps = W.beukers_representations(x, with_whipple=False)
    improved = 0
    for n in (1, 2, 3):
        q, p = W.two_term_form(W.ray_zeta2_beukers(*x), n)
        ext = max(max(W.window_data(r.ray, n).extent, r.max_argument(n)) for r in reps)
        primes = [pr for pr in W.primes_upto(ext) if pr * pr > ext]
        act = W.actual_valuations(q, p, primes)
        single = W.window_valuations(W.window_data(W.ray_zeta2_beukers(*x), n), primes)
        for pr in primes:
            bound = W.orbit_bound(reps, n, pr)
            assert act[pr] >= bound >= single[pr]
            improved += bound > single[pr]
    assert improved > 0


# ----------------------------------------------------------------------------------------
# certified anchors (dual method: Laplace saddle vs WZ-recurrence roots vs exact forms)
# ----------------------------------------------------------------------------------------

def test_anchor_apery_zeta2_certified_interval() -> None:
    ray = W.ray_zeta2_beukers(1, 1, 1, 1, 1)
    c0 = W.certified_laplace_exponent(ray, 110)
    c1 = W.certified_growth_bound(ray, 110)
    c2 = W.certified_window_exponent(ray, dps=110)["c2"]
    mu = W.mu_interval(c0, c1, c2)
    with mp.workdps(120):
        phi = (1 + mp.sqrt(5)) / 2
        expected = 1 + (5 * mp.log(phi) + 2) / (5 * mp.log(phi) - 2)  # Apery / Beukers closed form
        assert mu.a <= expected <= mu.b  # reference accurate to 1e-118, enclosure ~1e-75 wide
        assert mp.mpf(mu.b) - mp.mpf(mu.a) < mp.mpf(10) ** (-60)
    assert abs(float(mp.mpf(mu.a)) - 11.850782191052343) < 1e-12
    # second, independent method: characteristic roots of the WZ recurrence
    roots = W.characteristic_roots(ray, 2, base=24, levels=6)
    assert abs(float(mp.log(abs(roots[0]))) + float(mp.mpf(c0.a))) < 1e-9
    assert abs(float(mp.log(abs(roots[1]))) - float(mp.mpf(c1.a))) < 1e-9
    # third: the exact forms themselves, with certified non-zero remainders
    q, p = W.two_term_form(ray, 40)
    val, dps = W.remainder_iv(q, p, "zeta2")
    assert dps > 100 and not (val.a <= 0 <= val.b)
    assert abs(float(W.iv_log_abs(val).b) / 40 + 2.406) < 0.12


def test_anchor_apery_zeta3_certified_interval() -> None:
    der = W.ray_zeta3_deriv_general(1, 1, 1, 0, 1)
    c0 = W.certified_laplace_exponent(W.ray_zeta3_ball(1), 110)
    c1 = W.certified_growth_bound(der, 110)
    c2 = W.certified_window_exponent(der, dps=110)["c2"]
    mu = W.mu_interval(c0, c1, c2)
    with mp.workdps(120):
        c = 4 * mp.log(1 + mp.sqrt(2))
        expected = 1 + (c + 3) / (c - 3)  # Apery's closed form
        assert mu.a <= expected <= mu.b  # reference accurate to 1e-118, enclosure ~1e-75 wide
        assert mp.mpf(mu.b) - mp.mpf(mu.a) < mp.mpf(10) ** (-60)
    assert abs(float(mp.mpf(mu.a)) - 13.417820233353) < 1e-9
    roots = W.characteristic_roots(der, 3, base=24, levels=6)
    logs = sorted(float(mp.log(abs(r))) for r in roots)
    assert abs(logs[0] + float(mp.mpf(c0.a))) < 1e-8 and abs(logs[2] - float(mp.mpf(c1.a))) < 1e-8
    assert abs(logs[1]) < 1e-8  # the third root of the 3x3 field is 1


def test_scorer_never_reports_a_bound_without_convergence() -> None:
    for ray in (
        W.ray_L3_cubic(1, 1, 0, 1, 0, 1),
        W.ray_G_symmetric(2, 0, 0, extra_b=(0,), half_pairs=[(-2, 2)], odd_factor=True),
    ):
        sc = W.score_ray(ray, fit_ns=(6, 9, 12), window_samples=24, order_probe=8, root_levels=(16, 5))
        assert sc.gate == "ok" and sc.tau < 0 and sc.mu_hat is None and sc.efficiency < 1
    g = W.score_ray(
        W.ray_G_symmetric(2, 0, 0, extra_b=(0,), half_pairs=[(-2, 2)], odd_factor=True),
        fit_ns=(6, 9, 12),
        window_samples=24,
        order_probe=8,
        root_levels=(24, 6),
    )
    # clean-room re-derivation of the Apery-like Catalan recurrence: roots -+phi^(-+5) per N = 2n
    with mp.workdps(30):
        ten_log_phi = float(10 * mp.log((1 + mp.sqrt(5)) / 2))
    assert g.order == 2 and abs(g.c0_sharp - ten_log_phi) < 1e-6 and abs(g.c1_sharp - ten_log_phi) < 1e-6


# ----------------------------------------------------------------------------------------
# stored report: consistency and spot re-verification (no scan is re-run)
# ----------------------------------------------------------------------------------------

def test_report_structure_and_honesty_flags() -> None:
    rep = _load_report()
    assert rep["report_id"] == "r4_fable_wz_cmf" and rep["round"] == 4
    assert rep["breakthrough_claimed"] is False
    assert rep["precision_dps"] >= 100
    targets = {c["target"] for c in rep["candidates"]}
    assert targets == {"zeta2", "zeta3", "G", "L3"}
    base = {"zeta2": 4.62675, "zeta3": 5.4197, "G": 270.0, "L3": 13.6839}
    assert float(rep["baselines"]["zeta(2)"]["bound"]) == base["zeta2"]
    for c in rep["candidates"]:
        if c["mu_interval"] is None:
            assert c["target"] in ("G", "L3") and c["efficiency_c0_over_c2"] < 1 and c["tau_c0_minus_c2"] < 0
            continue
        lo = float(c["mu_interval"][0])
        # nothing in this report beats a Round 4 baseline; every finite bound is a re-derivation
        assert lo > base[c["target"]]
        assert c["exponents_enclosed"] and c["remainder_rate_proved"] and c["denominator_law_proved"]
    for row in rep["o5_claims_ledger"]:
        assert row["novelty_tag"] != "new mathematics"
        assert row["evidence_class"] in ("certified computation", "LLM-audited (unrefereed)")
        assert row["external_human_gate"] == "no"


def test_report_exact_form_digests_are_reproducible() -> None:
    rep = _load_report()
    cheap = {
        "zeta2-beukers(1,1,1,1,1)": W.ray_zeta2_beukers(1, 1, 1, 1, 1),
        "zeta3-deriv(1,1;1;0,1)": W.ray_zeta3_deriv_general(1, 1, 1, 0, 1),
        "L3-cubic(1,1;0,1;0,1)": W.ray_L3_cubic(1, 1, 0, 1, 0, 1),
        "L3-dual(M=1,N=1,d=2)": W.ray_L3_dual(1, 1, 2),
    }
    for name, ray in cheap.items():
        tab = _candidate(rep, name)["exact_forms"]
        assert tab["n_values"] == list(range(1, 41))  # exact forms up to n = 40
        assert _digest(ray, tab["n_values"]) == tab["sha256"], name
        assert all(r["dps"] >= 100 for r in tab["rows"])
    # heavier candidates: re-verify the stored n <= 3 prefix digest
    heavy = {
        "zeta2-beukers(12,12,14,14,13)": W.ray_zeta2_beukers(12, 12, 14, 14, 13),
        "zeta2-beukers(5,7,6,7,7)": W.ray_zeta2_beukers(5, 7, 6, 7, 7),
        "zeta2-beukers(5,7,7,8,8)": W.ray_zeta2_beukers(5, 7, 7, 8, 8),
    }
    for name, ray in heavy.items():
        cand = _candidate(rep, name)
        assert cand["exact_forms"]["n_values"][-1] == 40
        assert _digest(ray, [1, 2, 3]) == cand["sha256_prefix_n_le_3"], name
    for cand in (c for c in rep["candidates"] if "kernel_slopes" in c):
        ks = cand["kernel_slopes"]
        ray = W.zeta3_kernel_bricks((tuple(ks["L"]), ks["R"], tuple(ks["D"])))[0]
        assert cand["exact_forms"]["n_values"][-1] == 40
        assert _digest(ray, [1, 2, 3]) == cand["sha256_prefix_n_le_3"]


def test_report_rhin_viola_bound_is_reverifiable_from_stored_cells() -> None:
    rep = _load_report()
    cand = _candidate(rep, "zeta2-beukers(12,12,14,14,13)")
    enc = cand["orbit_cells_encoding"]
    breaks = [Fraction(s) for s in enc["breaks"]]
    cells = list(zip(breaks[:-1], breaks[1:], enc["values"]))
    assert len(cells) == cand["orbit_cells"] > 1000
    # 1. the stored step function integrates (in interval arithmetic) to the stored c2
    c2 = W.certified_step_integral(cells, enc["x_max"], 110)
    assert abs(float(mp.mpf(c2.a)) - _mid(cand["c2_orbit_interval"])) < 1e-12
    # 2. exponents are recomputed from the kernel alone and give the classical value
    ray = W.ray_zeta2_beukers(12, 12, 14, 14, 13)
    c0 = W.certified_laplace_exponent(ray, 110)
    c1 = W.certified_growth_bound(ray, 110)
    mu = W.mu_interval(c0, c1, c2)
    assert abs(float(mp.mpf(mu.a)) - 5.441242507451) < 1e-10
    assert abs(float(mp.mpf(mu.a)) - _mid(cand["mu_interval"])) < 1e-12
    # 3. spot re-derivation of stored cell values from the orbit of kernels (exact)
    reps = W.beukers_representations((12, 12, 14, 14, 13), with_whipple=False)
    assert len(reps) == cand["orbit_representations"] == 60
    for idx in (37, 411, 903, 1290):
        lo, hi, v = cells[idx]
        p = int(W.gmpy2.next_prime(max(2003, int(8 / (hi - lo)) + 1)))
        assert W._reps_cell_worker((tuple(reps), lo, hi, p))[2] == v
    # 4. the orbit is essential: the single-kernel law is strictly weaker
    assert _mid(cand["c2_single_representation_interval"]) > _mid(cand["c2_orbit_interval"]) + 3


def test_report_scan_verdicts() -> None:
    rep = _load_report()
    scans = rep["scans"]
    # Catalan / L(2,chi_-3): every gate-ok ray is scored with the EXACT window law (no proxy)
    cat, l3 = scans["catalan_G"], scans["L3"]
    assert "EXACT" in cat["method"] and "EXACT" in l3["method"]
    assert cat["rows"] == cat["scored"] == 222 == len(W.scan_specs_catalan()) and cat["convergent"] == 0
    assert l3["rows"] == 412 == len(W.scan_specs_L3()) and l3["scored"] == 392 and l3["convergent"] == 0
    assert cat["max_efficiency"] < 0.31 and l3["max_efficiency"] < 0.60
    assert max(r["efficiency"] for r in cat["top"]) == cat["max_efficiency"]
    assert all(r.get("mu_hat") is None for r in cat["top"] + l3["top"])
    assert "odd=1" in cat["top"][0]["name"]  # the best Catalan kernel is a triple-pole one
    # spot re-derivation of the best row of each table from the module's enumerators
    for table, tol in ((cat, 1e-6), (l3, 1e-6)):
        row = table["top"][0]
        again = W.exact_scan_score(eval(row["spec"]))  # noqa: S307 - spec is a literal tuple stored by us
        assert again["gate"] == "ok" and abs(again["efficiency"] - row["efficiency"]) < tol
        assert again["mu_hat"] is None and again["tau"] < 0
    box = scans["zeta2_box_entries_le_7"]["top"]
    assert box[0]["direction"] == [5, 7, 6, 7, 7] and abs(box[0]["mu_orbit"] - 7.275063) < 1e-5
    rv = scans["zeta2_rv_neighbourhood"]["top"]
    assert abs(rv[0]["mu_orbit"] - 5.441242507) < 1e-8
    assert all(r["mu_orbit"] > 5.4412 for r in rv)  # no neighbour beats the RV direction
    # the same two scans with the full order-120 group
    box8 = scans["zeta2_box_entries_le_8_full_group"]
    assert box8["rows"] == 554 and box8["top"][0]["direction"] == [5, 7, 7, 8, 8]
    assert abs(box8["top"][0]["mu_orbit"] - 5.981230791) < 1e-8 and box8["top"][0]["representations"] == 60
    rvf = scans["zeta2_rv_neighbourhood_full_group"]["top"]
    assert len(rvf) == 39 and abs(rvf[0]["mu_orbit"] - 5.441242507451) < 1e-10
    assert all(r["mu_orbit"] > 6.0 for r in rvf[1:])  # every other +-1 neighbour is strictly worse
    # zeta(3): the orbit law is what makes oblique directions win; nothing reaches the baseline
    z3 = scans["zeta3_barnes_orbit"]
    assert z3["complete"] and z3["rows"] > 6000
    assert z3["top"][0]["kernel"] == [[5, 6, 6, 7], 5, [14, 15]] and abs(z3["top"][0]["mu_orbit"] - 6.687834) < 1e-5
    assert all(r["mu_orbit"] > 5.52 for r in z3["top"])
    assert min(r["mu_single"] for r in scans["zeta3_barnes_single_kernel"]["top"]) > z3["top"][0]["mu_orbit"] + 1


def test_rank_one_wz_fields_are_accelerations_not_certificates() -> None:
    """Pure-pole kernels satisfy first-order WZ relations (Markov-WZ accelerations)."""
    for target in ("zeta2", "zeta3", "L3", "G"):
        rep = W.acceleration_report(target, n_max=18)
        assert rep["recurrence_order"] == 1
        assert rep["log_abs_error_over_n"] < -0.6  # p_n/q_n converges geometrically ...
        assert rep["remainder_decay_per_step"] < 0.25  # ... but q_n xi - p_n does not decay
        assert rep["log_true_denominator_over_n"] > 1.0  # while true denominators grow
    ray = W.ray_acceleration("L3")
    q, p = W.two_term_form(ray, 2)
    assert (q, p) == (mpq(54), mpq(15561, 400))  # 54 L(2,chi_-3) - 15561/400, q_n = 9 binom(2n,n)
    assert W.laplace_decay_exponent(W.ray_acceleration("zeta2")) == 0  # no exponential decay


def test_zeta3_derivative_family_has_genuine_hidden_transformations() -> None:
    """Two different kernels with proportional forms along a whole ray (factorial cocycle)."""
    import gmpy2

    a = W.ray_zeta3_deriv6(1, 2, 1, 1, 1, 2)
    b = W.ray_zeta3_deriv6(1, 3, 0, 2, 0, 2)
    assert a.kernel(2).factors != b.kernel(2).factors  # genuinely different rational kernels
    for n in range(1, 6):
        qa, pa = W.two_term_form(a, n)
        qb, pb = W.two_term_form(b, n)
        c = mpq((-1) ** n * gmpy2.comb(2 * n, n), gmpy2.comb(3 * n, n))
        assert (qa, pa) == (c * qb, c * pb)
    # true negative: a collision at n = 1 that is NOT a transformation (fails at n = 2)
    u = W.ray_zeta3_deriv6(2, 3, 2, 4, 4, 2)
    v = W.ray_zeta3_deriv6(2, 4, 1, 3, 1, 5)
    q1, p1 = W.two_term_form(u, 1)
    q2, p2 = W.two_term_form(v, 1)
    assert q1 * p2 == q2 * p1
    q1, p1 = W.two_term_form(u, 2)
    q2, p2 = W.two_term_form(v, 2)
    assert q1 * p2 != q2 * p1


def test_zeta3_barnes_orbit_and_positive_series() -> None:
    """Bailey / S5 transformations of zeta(3) kernels: exact identities, audit, rigorous decay."""
    # the Barnes bracketing reproduces the derivative-family forms exactly
    k = W.zeta3_kernel_from_deriv6(1, 2, 1, 1, 1, 2)
    assert k == ((1, 1, 2, 2), 1, (3, 4))
    ray = W.zeta3_kernel_bricks(k)[0]
    assert all(W.two_term_form(ray, n) == W.two_term_form(W.ray_zeta3_deriv6(1, 2, 1, 1, 1, 2), n) for n in (1, 2, 3))
    # a generic kernel: 8 kernels in its orbit, each identity verified exactly for n = 1, 2, 3
    k = ((3, 4, 5, 6), 1, (9, 10))
    reps = W.zeta3_orbit(k, verify_ns=(1, 2, 3))
    assert len(reps) == 8 and len({r.ray.kernel(1).factors for r in reps}) == 8
    base = W.zeta3_kernel_bricks(k)[0]
    for n in (1, 2):
        q, p = W.two_term_form(base, n)
        ext = max(max(W.window_data(r.ray, n).extent, r.max_argument(n)) for r in reps)
        primes = [pr for pr in W.primes_upto(ext) if pr * pr > ext]
        act = W.actual_valuations(q, p, primes)
        assert all(act[pr] >= W.orbit_bound(reps, n, pr) for pr in primes)
    # true negative: a corrupted factorial cocycle is rejected by the exact check
    good = reps[1]
    bad = W.Representation(good.ray, good.fact_num + ((1, 0),), good.fact_den, "corrupted")
    q0, p0 = W.two_term_form(base, 2)
    qb, pb = W.two_term_form(bad.ray, 2)
    c = bad.constant(2)
    assert (q0, p0) not in ((c * qb, c * pb), (-c * qb, -c * pb))
    # the positive very-well-poised 7F6 series gives the decay rigorously (Laplace)
    vwp = W.zeta3_vwp_representation(k, verify_ns=(1, 2))
    assert vwp is not None and vwp.ray.kind == "plain"
    c0 = W.certified_zeta3_decay(k, 60)
    roots = W.characteristic_roots(base, 3, base=12, levels=5)
    assert abs(float(mp.mpf(c0.a)) + min(float(mp.log(abs(r))) for r in roots)) < 1e-4  # two methods agree
    apery = W.certified_zeta3_decay(((1, 1, 1, 1), 0, (2, 2)), 60)
    with mp.workdps(40):
        assert abs(mp.mpf(apery.a) - 4 * mp.log(1 + mp.sqrt(2))) < mp.mpf(10) ** (-30)


def test_report_zeta3_oblique_candidates_are_reverifiable() -> None:
    """Stored zeta(3) orbit candidates: orbit, cells, interval integral and exponents recomputed."""
    rep = _load_report()
    cands = [c for c in rep["candidates"] if "kernel_slopes" in c]
    assert len(cands) == 3
    best = min(cands, key=lambda c: float(c["mu_interval"][0]))
    assert best["kernel_slopes"] == {"L": [7, 8, 9, 10], "R": 7, "D": [20, 21]}
    for cand in cands:
        ks = cand["kernel_slopes"]
        kernel = (tuple(ks["L"]), ks["R"], tuple(ks["D"]))
        assert sum(ks["D"]) == sum(ks["L"]) + ks["R"]  # balanced: a genuine Barnes integral
        reps = W.zeta3_orbit(kernel, verify_ns=(1, 2))  # every identity re-verified exactly
        assert len(reps) == cand["orbit_representations"]
        enc = cand["orbit_cells_encoding"]
        breaks = [Fraction(v) for v in enc["breaks"]]
        cells = list(zip(breaks[:-1], breaks[1:], enc["values"]))
        c2 = W.certified_step_integral(cells, enc["x_max"], 110)
        assert abs(float(mp.mpf(c2.a)) - _mid(cand["c2_orbit_interval"])) < 1e-12
        base = W.zeta3_kernel_bricks(kernel)[0]
        c0 = W.certified_zeta3_decay(kernel, 110)  # positive 7F6 series (Laplace), rigorous
        c1 = W.certified_growth_bound(base, 110)
        mu = W.mu_interval(c0, c1, c2)
        assert abs(float(mp.mpf(mu.a)) - _mid(cand["mu_interval"])) < 1e-12
        assert cand["remainder_rate_proved"] and cand["denominator_law_proved"] and cand["exponents_enclosed"]
        assert cand["orbit_bound_finite_n_audit"]["violations"] == 0
        # spot re-derivation of stored cells from the orbit of kernels
        for idx in (len(cells) // 5, len(cells) // 2, (4 * len(cells)) // 5):
            lo, hi, v = cells[idx]
            p = int(W.gmpy2.next_prime(max(2003, int(8 / (hi - lo)) + 1)))
            assert W._reps_cell_worker((tuple(reps), lo, hi, p))[2] == v
        # the orbit matters and the result stays above the classical record and the baseline
        assert _mid(cand["c2_single_representation_interval"]) > _mid(cand["c2_orbit_interval"]) + 1
        assert float(cand["mu_interval"][0]) > 5.513891 > float(rep["baselines"]["zeta(3)"]["bound"])
    by_kernel = {(tuple(c["kernel_slopes"]["L"]), c["kernel_slopes"]["R"]): float(c["mu_interval"][0]) for c in cands}
    assert abs(by_kernel[((7, 8, 9, 10), 7)] - 5.716019840724028) < 1e-12  # best certified here
    assert abs(by_kernel[((5, 6, 6, 7), 5)] - 6.68783422981975) < 1e-12  # best with l <= 8
    # the symmetric kernel ((6,6,7,7),2,(14,14)) lands on the value 7.377956... (cf. Hata 2000)
    assert abs(by_kernel[((6, 6, 7, 7), 2)] - 7.377956378108955) < 1e-12
    # honest placement: nothing here beats the classical record, let alone the Round 4 baseline
    assert min(by_kernel.values()) > 5.513891
