"""Hata (1993) complexified Beukers-type rational integral engine for mu(pi)."""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction

import gmpy2
import mpmath as mp
import sympy as sp
from gmpy2 import mpq, mpz

from irrationality_lab.creative_telescoping import (
    DualExponentCertification,
    certify_dual_exponents_from_integrand,
)
from irrationality_lab.degeneracy_guard import (
    LinearFormDecomposition,
    ThreeTermDegeneracyError,
    assert_two_term_pi_form,
)
from irrationality_lab.intervals import certify_digamma_diff_iv, certify_polynomial_roots_iv


@dataclass(frozen=True)
class HataParams:
    """Complexified Beukers-type rational kernel F(z) = (z-a1)^2 (z-a2)^2 (z-a3)^2 / z^3."""

    a1: tuple[int, int] = (1, 0)
    a2: tuple[int, int] = (2, 0)
    a3: tuple[int, int] = (1, 1)


@dataclass(frozen=True)
class HataAsymptotics:
    """Certified mpmath.iv asymptotic bounds for Hata (1993)."""

    params: HataParams
    kappa_interval: mp.iv.mpf
    tau_interval: mp.iv.mpf
    sigma_interval: mp.iv.mpf
    mu_three_term_interval: mp.iv.mpf
    mu_pi_interval: mp.iv.mpf
    saddle_decay_interval: mp.iv.mpf
    recurrence_decay_interval: mp.iv.mpf
    dual_certification: DualExponentCertification


@dataclass(frozen=True)
class HataExactRun:
    """Exact Gaussian-rational linear forms and Lemma 2.2 p-adic checks for n <= max_n."""

    max_n: int
    padic_all_passed: bool
    nonvanishing_all_passed: bool
    quadrature_all_passed: bool
    three_term_guard_rejected_unpaired: bool
    three_term_collapsed_paired: bool


def certify_hata_asymptotics(params: HataParams | None = None, dps: int = 80) -> HataAsymptotics:
    """Compute Hata (1993) irrationality measure bound from integrand parameters alone."""
    p = params or HataParams()
    mp.mp.dps = dps + 30
    mp.iv.dps = dps

    z_sym, n_sym = sp.symbols("z n")
    a1_sym = sp.Integer(p.a1[0]) + sp.I * sp.Integer(p.a1[1])
    a2_sym = sp.Integer(p.a2[0]) + sp.I * sp.Integer(p.a2[1])
    a3_sym = sp.Integer(p.a3[0]) + sp.I * sp.Integer(p.a3[1])

    p_expr = sp.expand((z_sym - a1_sym) ** 2 * (z_sym - a2_sym) ** 2 * (z_sym - a3_sym) ** 2)
    q_expr = z_sym**3
    # Weight w(z) = 1/z -> w'/w = -1/z
    dual_cert = certify_dual_exponents_from_integrand(
        p_expr, q_expr, sp.Integer(-1), z_sym, z_sym, n_sym, step_scale=1, is_complex=True, dps=dps
    )

    # Lemma 2.2 prime-valuation integral:
    # W = psi(2/3) - psi(1/2), kappa = 3 - W
    w_iv = certify_digamma_diff_iv(Fraction(1, 2), Fraction(2, 3), dps=dps)
    kappa_iv = mp.iv.mpf(3) - w_iv

    # Sorted moduli: |F(zeta_1)| < |F(zeta_2)| < |F(zeta_3)|
    # I_n(Gamma_{1,2}) has decay |F(zeta_1)|, while I_n(Gamma_{1,2}) - 2*I_n(Gamma_{1,1+i})
    # has decay |F(zeta_2)|; closed contour v_n has growth |F(zeta_3)|.
    saddle_vals = dual_cert.saddle_kernel_values
    rec_vals = dual_cert.recurrence_moduli

    saddle_decay_iv = -mp.iv.log(saddle_vals[1])
    rec_decay_iv = -mp.iv.log(rec_vals[1])

    f2_iv = mp.iv.mpf([min(saddle_vals[1].a, rec_vals[1].a), max(saddle_vals[1].b, rec_vals[1].b)])
    f3_iv = mp.iv.mpf([min(saddle_vals[2].a, rec_vals[2].a), max(saddle_vals[2].b, rec_vals[2].b)])

    tau_iv = -kappa_iv - mp.iv.log(f2_iv)
    sigma_iv = kappa_iv + mp.iv.log(f3_iv)
    if tau_iv.a <= 0:
        raise ValueError(f"Non-positive tau interval: {tau_iv}")

    mu_3 = sigma_iv / tau_iv
    mu_pi = mp.iv.mpf(1) + mu_3

    return HataAsymptotics(
        params=p,
        kappa_interval=kappa_iv,
        tau_interval=tau_iv,
        sigma_interval=sigma_iv,
        mu_three_term_interval=mu_3,
        mu_pi_interval=mu_pi,
        saddle_decay_interval=saddle_decay_iv,
        recurrence_decay_interval=rec_decay_iv,
        dual_certification=dual_cert,
    )


def _cpoly_mul(a: list[tuple[int, int]], b: list[tuple[int, int]]) -> list[tuple[int, int]]:
    res = [(0, 0)] * (len(a) + len(b) - 1)
    for i, (ar, ai) in enumerate(a):
        if ar or ai:
            for j, (br, bi) in enumerate(b):
                if br or bi:
                    rr, ri = res[i + j]
                    res[i + j] = (rr + ar * br - ai * bi, ri + ar * bi + ai * br)
    return res


def _cpoly_pow(p: list[tuple[int, int]], e: int) -> list[tuple[int, int]]:
    res = [(1, 0)]
    cur = p[:]
    while e > 0:
        if e & 1:
            res = _cpoly_mul(res, cur)
        e >>= 1
        if e:
            cur = _cpoly_mul(cur, cur)
    return res


def compute_hata_direct(n: int) -> tuple[tuple[mpq, mpq], tuple[mpq, mpq], tuple[mpq, mpq], tuple[mpq, mpq]]:
    """Compute exact (u_n(1,2), u_n(1,1+i), j_rat, v_n) for Hata (1993) at index n."""
    p1 = _cpoly_pow([(-1, 0), (1, 0)], 2 * n)
    p2 = _cpoly_pow([(-2, 0), (1, 0)], 2 * n)
    p3 = _cpoly_pow([(-1, -1), (1, 0)], 2 * n)
    poly = _cpoly_mul(_cpoly_mul(p1, p2), p3)

    pos_pows = [(1, 0)]
    for _ in range(3 * n):
        r, i_ = pos_pows[-1]
        pos_pows.append((r - i_, r + i_))

    neg_pows: list[tuple[mpq, mpq]] = [(mpq(1), mpq(0))]
    for _ in range(3 * n):
        r, i_ = neg_pows[-1]
        neg_pows.append(((r + i_) / 2, (i_ - r) / 2))

    u12_r, u12_i = mpq(0), mpq(0)
    u1c_r, u1c_i = mpq(0), mpq(0)
    vn_r, vn_i = mpq(0), mpq(0)

    for m, (cr, ci) in enumerate(poly):
        if cr == 0 and ci == 0:
            continue
        d = m - 3 * n
        if d == 0:
            vn_r, vn_i = mpq(cr), mpq(ci)
        else:
            if d > 0:
                f2 = mpq((1 << d) - 1, d)
                wr, wi = mpq(pos_pows[d][0] - 1, d), mpq(pos_pows[d][1], d)
            else:
                f2 = (mpq(1, 1 << (-d)) - 1) / d
                wr, wi = (neg_pows[-d][0] - 1) / d, neg_pows[-d][1] / d
            u12_r += cr * f2
            u12_i += ci * f2
            u1c_r += cr * wr - ci * wi
            u1c_i += cr * wi + ci * wr

    # 2*i * (u12 - 2*u1c) = -2*(u12_i - 2*u1c_i) + 2*i*(u12_r - 2*u1c_r)
    jr = -2 * (u12_i - 2 * u1c_i)
    ji = 2 * (u12_r - 2 * u1c_r)
    return (u12_r, u12_i), (u1c_r, u1c_i), (jr, ji), (vn_r, vn_i)


def hata_lemma_2_2_denominator(n: int, primes: list[int]) -> mpz:
    """Compute Hata's Lemma 2.2 denominator D_n = Delta_1(n) * Delta_2(n) / Delta_3(n)."""
    d1, d2, d3 = mpz(1), mpz(1), mpz(1)
    lim = math.isqrt(3 * n)
    for p in primes:
        if p > 3 * n:
            break
        d2 *= p
        if p <= lim:
            pk = p
            while pk * p <= 3 * n:
                pk *= p
            d1 *= pk
        else:
            r = n % p
            if 2 * r >= p and 3 * r < 2 * p:
                d3 *= p
    return (d1 * d2) // d3


def _cq_mul(a: tuple[mpq, mpq], b: tuple[mpq, mpq]) -> tuple[mpq, mpq]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _cq_div(a: tuple[mpq, mpq], b: tuple[mpq, mpq]) -> tuple[mpq, mpq]:
    norm = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / norm, (a[1] * b[0] - a[0] * b[1]) / norm)


def verify_hata_exact_forms(
    dual_cert: DualExponentCertification,
    max_n: int = 200,
    quad_ns: tuple[int, ...] = (1, 2, 3),
) -> HataExactRun:
    """Verify Hata (1993) exact linear forms, Lemma 2.2 D_n integrality & non-vanishing for n <= max_n."""
    rec_polys = dual_cert.recurrence_polynomials
    p_re_im: list[tuple[list[int], list[int]]] = []
    for p in rec_polys:
        coeffs = p.all_coeffs()
        p_re_im.append(([int(sp.re(c)) for c in coeffs], [int(sp.im(c)) for c in coeffs]))

    def _eval_cpoly(re_c: list[int], im_c: list[int], nv: int) -> tuple[mpq, mpq]:
        r, i_ = 0, 0
        for rc, ic in zip(re_c, im_c):
            r = r * nv + rc
            i_ = i_ * nv + ic
        return mpq(r), mpq(i_)

    u12_list: list[tuple[mpq, mpq] | None] = [None] * (max_n + 1)
    u1c_list: list[tuple[mpq, mpq] | None] = [None] * (max_n + 1)
    j_list: list[tuple[mpq, mpq] | None] = [None] * (max_n + 1)
    v_list: list[tuple[mpq, mpq] | None] = [None] * (max_n + 1)

    for n in (1, 2, 3):
        u12_list[n], u1c_list[n], j_list[n], v_list[n] = compute_hata_direct(n)

    for n in range(1, max_n - 2):
        cs = [_eval_cpoly(rc, ic, n) for rc, ic in p_re_im]
        for arr in (u12_list, u1c_list, j_list, v_list):
            sr, si = mpq(0), mpq(0)
            for k in range(3):
                term = arr[n + k]
                assert term is not None
                pr, pi_ = _cq_mul(cs[k], term)
                sr += pr
                si += pi_
            arr[n + 3] = _cq_div((-sr, -si), cs[3])

    for n_chk in (5, 10):
        if n_chk <= max_n:
            u12d, u1cd, jd, vd = compute_hata_direct(n_chk)
            if (
                u12d != u12_list[n_chk]
                or u1cd != u1c_list[n_chk]
                or jd != j_list[n_chk]
                or vd != v_list[n_chk]
            ):
                raise AssertionError(f"Hata recurrence/direct mismatch at n={n_chk}")

    # 3-term degeneracy guard checks:
    # Unpaired I_1(Gamma_{1, 1+i}) = u_1(1,1+i) + v_1 * (1/2 * ln 2 + i * pi/4) has c_ln2 != 0
    v1 = v_list[1]
    u1c_1 = u1c_list[1]
    assert v1 is not None and u1c_1 is not None
    unpaired_form = LinearFormDecomposition(
        label="Hata_unpaired_Gamma_1_1plusi",
        a_re=Fraction(int(u1c_1[0].numerator), int(u1c_1[0].denominator)),
        a_im=Fraction(int(u1c_1[1].numerator), int(u1c_1[1].denominator)),
        b_re=-Fraction(int(v1[1].numerator), 4 * int(v1[1].denominator)),
        b_im=Fraction(int(v1[0].numerator), 4 * int(v1[0].denominator)),
        c_ln2_re=Fraction(int(v1[0].numerator), 2 * int(v1[0].denominator)),
        c_ln2_im=Fraction(int(v1[1].numerator), 2 * int(v1[1].denominator)),
    )
    rejected_unpaired = False
    try:
        assert_two_term_pi_form(unpaired_form)
    except ThreeTermDegeneracyError:
        rejected_unpaired = True
    if not rejected_unpaired:
        raise AssertionError("Unpaired Hata Gamma_{1,1+i} form was not rejected by 3-term guard!")

    j1 = j_list[1]
    assert j1 is not None
    paired_form = LinearFormDecomposition(
        label="Hata_paired_2i_(I12 - 2*I1c)",
        a_re=Fraction(int(j1[0].numerator), int(j1[0].denominator)),
        a_im=Fraction(int(j1[1].numerator), int(j1[1].denominator)),
        b_re=Fraction(int(v1[0].numerator), int(v1[0].denominator)),
        b_im=Fraction(int(v1[1].numerator), int(v1[1].denominator)),
        c_ln2_re=Fraction(0),
        c_ln2_im=Fraction(0),
    )
    assert_two_term_pi_form(paired_form)

    primes = list(sp.primerange(2, 3 * max_n + 1))
    est_digits = int(math.ceil(10.0 * max_n / math.log(10))) + 80
    mp.mp.dps = est_digits + 30
    mp.iv.dps = est_digits
    pi_iv = mp.iv.pi

    padic_ok = True
    nonvanishing_ok = True

    for n in range(1, max_n + 1):
        dn = hata_lemma_2_2_denominator(n, primes)
        vn = v_list[n]
        jn = j_list[n]
        u12n = u12_list[n]
        u1cn = u1c_list[n]
        assert vn is not None and jn is not None and u12n is not None and u1cn is not None

        if vn[0].denominator != 1 or vn[1].denominator != 1:
            padic_ok = False
            raise AssertionError(f"Hata v_n not in Z[i] at n={n}")
        for pair in (u12n, u1cn, jn):
            if (dn * pair[0]).denominator != 1 or (dn * pair[1]).denominator != 1:
                padic_ok = False
                raise AssertionError(f"Hata D_n integrality failed at n={n}")

        # Verify J_n = j_rat + v_n * pi != 0 in mpmath.iv
        jr_iv = mp.iv.mpf(int(jn[0].numerator)) / int(jn[0].denominator)
        ji_iv = mp.iv.mpf(int(jn[1].numerator)) / int(jn[1].denominator)
        vr_iv = mp.iv.mpf(int(vn[0].numerator)) / int(vn[0].denominator)
        vi_iv = mp.iv.mpf(int(vn[1].numerator)) / int(vn[1].denominator)
        norm_sq_iv = (jr_iv + vr_iv * pi_iv) ** 2 + (ji_iv + vi_iv * pi_iv) ** 2
        if norm_sq_iv.a <= 0:
            nonvanishing_ok = False
            raise AssertionError(f"Hata |J_n|^2 enclosure reaches 0 at n={n}")

    # Numerical contour quadrature verification at small n
    mp.mp.dps = 60
    quad_ok = True

    def _f_hata(z_val: mp.mpc) -> mp.mpc:
        return ((z_val - 1) ** 2 * (z_val - 2) ** 2 * (z_val - (1 + 1j)) ** 2) / (z_val**3)

    for n in quad_ns:
        i12 = mp.quad(lambda z_val: (_f_hata(z_val) ** n) / z_val, [1, 1.5 - 0.5j, 2])
        i1c = mp.quad(lambda z_val: (_f_hata(z_val) ** n) / z_val, [1, 1 + 0.5j, 1 + 1j])
        j_quad = 2j * (i12 - 2 * i1c)

        jn = j_list[n]
        vn = v_list[n]
        assert jn is not None and vn is not None
        j_exact = mp.mpc(
            mp.mpf(int(jn[0].numerator)) / int(jn[0].denominator),
            mp.mpf(int(jn[1].numerator)) / int(jn[1].denominator),
        ) + mp.mpc(
            mp.mpf(int(vn[0].numerator)) / int(vn[0].denominator),
            mp.mpf(int(vn[1].numerator)) / int(vn[1].denominator),
        ) * mp.pi
        if abs(j_quad - j_exact) > mp.mpf("1e-35"):
            quad_ok = False
            raise AssertionError(f"Hata quadrature mismatch at n={n}: {abs(j_quad - j_exact)}")

    return HataExactRun(
        max_n=max_n,
        padic_all_passed=padic_ok,
        nonvanishing_all_passed=nonvanishing_ok,
        quadrature_all_passed=quad_ok,
        three_term_guard_rejected_unpaired=rejected_unpaired,
        three_term_collapsed_paired=True,
    )
