"""Symbolic creative telescoping and Poincaré-Perron / saddle-point dual certification."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import mpmath as mp
import sympy as sp
from gmpy2 import mpq
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

from irrationality_lab.intervals import (
    CertifiedComplexRoot,
    certify_polynomial_roots_iv,
    intervals_overlap,
    iv_eval_poly,
    iv_mpf_from_fraction,
)


@dataclass(frozen=True)
class DualExponentCertification:
    """Dual independent mpmath.iv certification of kernel critical values and recurrence roots."""

    saddle_roots: list[CertifiedComplexRoot]
    recurrence_roots: list[CertifiedComplexRoot]
    saddle_kernel_values: list[mp.iv.mpf]
    recurrence_moduli: list[mp.iv.mpf]
    recurrence_polynomials: list[sp.Poly]
    all_intervals_agree: bool


def _sympy_complex_to_frac_pair(expr: sp.Expr) -> tuple[Fraction, Fraction]:
    re_expr, im_expr = sp.re(sp.expand(expr)), sp.im(sp.expand(expr))
    re_rat = sp.Rational(re_expr)
    im_rat = sp.Rational(im_expr)
    return Fraction(int(re_rat.p), int(re_rat.q)), Fraction(int(im_rat.p), int(im_rat.q))


def derive_third_order_recurrence(
    p_expr: sp.Expr,
    q_expr: sp.Expr,
    w_num: sp.Expr,
    w_den: sp.Expr,
    var: sp.Symbol,
    n_sym: sp.Symbol,
    is_complex: bool = False,
) -> list[sp.Poly]:
    """Derive exact 3rd-order D-finite recurrence sum_{k=0}^3 p_k(n) I_{n+k} = 0.

    Constructed directly from integrand F(z)^n w(z) where F(z) = P(z)/Q(z) and w'/w = w_num/w_den
    via creative telescoping over QQ[n] or QQ(I)[n].
    """
    order = 3
    dp = sp.diff(p_expr, var)
    dq = sp.diff(q_expr, var)
    sqf_p = sp.cancel(p_expr / sp.gcd(p_expr, dp))
    sqf_q = sp.cancel(q_expr / sp.gcd(q_expr, dq))
    g_w = sp.gcd(w_den, sqf_p * sqf_q)
    extra_w = sp.cancel(w_den / g_w)
    m_poly = sqf_p * extra_w
    d_u = sp.cancel((q_expr**order) / sqf_q)
    d_u_log = sp.cancel(sqf_q * sp.diff(d_u, var) / d_u)
    a_p = sp.cancel(m_poly * dp / p_expr)
    a_q = sp.cancel(sqf_q * dq / q_expr)
    a_w = sp.cancel(m_poly * sqf_q / w_den) * w_num
    dm_poly = sp.diff(m_poly, var)

    lhs_deg = max(
        k * sp.degree(p_expr, var) + (order - k) * sp.degree(q_expr, var)
        for k in range(order + 1)
    )
    coeff_b = sqf_q * dm_poly - m_poly * d_u_log + n_sym * (a_p * sqf_q - m_poly * a_q) + a_w
    step_deg = max(sp.degree(sqf_q * m_poly, var) - 1, sp.degree(coeff_b, var))
    max_deg_b = max(0, lhs_deg - step_deg) + 2

    b_syms = sp.symbols(f"b0:{max_deg_b + 1}")
    c_syms = sp.symbols(f"c0:{order + 1}")
    b_expr = sum(b_syms[i] * (var**i) for i in range(max_deg_b + 1))
    db_expr = sp.diff(b_expr, var)
    lhs = sum(c_syms[k] * (p_expr**k) * (q_expr ** (order - k)) for k in range(order + 1))
    rhs = sqf_q * m_poly * db_expr + b_expr * coeff_b
    diff_poly = sp.Poly(sp.expand(lhs - rhs), var)
    eqs = diff_poly.all_coeffs()
    unknowns = list(c_syms) + list(b_syms)
    mat_sym, _ = sp.linear_eq_to_matrix(eqs, unknowns)

    base_dom = QQ.algebraic_field(sp.I) if is_complex else QQ
    dm = DomainMatrix.from_Matrix(mat_sym, base_dom[n_sym])
    ns = dm.nullspace().to_Matrix()
    if ns.rows == 0:
        raise RuntimeError("Creative telescoping found empty nullspace for order 3.")

    cs = [sp.cancel(ns[0, k]) for k in range(order + 1)]
    lcm_den = sp.Integer(1)
    for ck in cs:
        _, denom = sp.fraction(sp.together(ck))
        lcm_den = sp.lcm(lcm_den, denom)
    cs = [sp.expand(sp.cancel(ck * lcm_den)) for ck in cs]

    g_n = cs[0]
    for ck in cs[1:]:
        g_n = sp.gcd(g_n, ck)
    cs = [sp.expand(sp.cancel(ck / g_n)) for ck in cs]

    dom_out = "QQ<I>" if is_complex else "QQ"
    polys = [sp.Poly(ck, n_sym, domain=dom_out) for ck in cs]

    # Clear integer denominators across all polynomials
    den_list: list[int] = []
    for p in polys:
        for c in p.all_coeffs():
            re_f, im_f = _sympy_complex_to_frac_pair(c)
            den_list.append(re_f.denominator)
            den_list.append(im_f.denominator)
    lcm_int = sp.ilcm(*den_list) if den_list else 1
    return [sp.Poly(sp.expand(p.as_expr() * lcm_int), n_sym, domain=dom_out) for p in polys]


def certify_dual_exponents_from_integrand(
    p_expr: sp.Expr,
    q_expr: sp.Expr,
    w_num: sp.Expr,
    w_den: sp.Expr,
    var: sp.Symbol,
    n_sym: sp.Symbol,
    step_scale: int = 1,
    is_complex: bool = False,
    dps: int = 80,
) -> DualExponentCertification:
    """Certify critical-value moduli via BOTH saddle-point equations and Poincaré-Perron roots.

    Args:
        p_expr, q_expr: Integrand kernel F(var) = P(var)/Q(var).
        w_num, w_den: Logarithmic derivative w'(var)/w(var) = w_num/w_den of weight w(var).
        step_scale: Exponent multiplier k such that F_step(var) = F(var)^step_scale (e.g. 2 when n=2m).
    """
    mp.iv.dps = dps

    # Method 1: Saddle-point / critical-point equation P'(z)*Q(z) - P(z)*Q'(z) = 0
    dp = sp.diff(p_expr, var)
    dq = sp.diff(q_expr, var)
    crit_raw = sp.cancel((dp * q_expr - p_expr * dq) / sp.gcd(p_expr * q_expr, dp * q_expr - p_expr * dq))
    crit_num, _ = sp.fraction(sp.together(crit_raw))
    crit_poly = sp.Poly(crit_num, var)
    crit_coeffs = [_sympy_complex_to_frac_pair(c) for c in crit_poly.all_coeffs()]
    saddle_roots = certify_polynomial_roots_iv(crit_coeffs, dps=dps)

    p_poly = sp.Poly(p_expr, var)
    q_poly = sp.Poly(q_expr, var)
    p_coeffs_iv = [
        mp.iv.mpc(
            iv_mpf_from_fraction(r, dps),
            iv_mpf_from_fraction(i, dps),
        )
        for r, i in (_sympy_complex_to_frac_pair(c) for c in p_poly.all_coeffs())
    ]
    q_coeffs_iv = [
        mp.iv.mpc(
            iv_mpf_from_fraction(r, dps),
            iv_mpf_from_fraction(i, dps),
        )
        for r, i in (_sympy_complex_to_frac_pair(c) for c in q_poly.all_coeffs())
    ]

    saddle_vals: list[mp.iv.mpf] = []
    for sr in saddle_roots:
        pv = mp.iv.mpc(0)
        for c in p_coeffs_iv:
            pv = pv * sr.box + c
        qv = mp.iv.mpc(0)
        for c in q_coeffs_iv:
            qv = qv * sr.box + c
        f_val = pv / qv
        abs_f = abs(f_val)
        if step_scale != 1:
            abs_f = abs_f ** (mp.iv.mpf(1) / step_scale)
        saddle_vals.append(abs_f)
    saddle_vals.sort(key=lambda iv_v: iv_v.a)

    # Method 2: Creative telescoping D-finite recurrence -> Poincaré-Perron characteristic polynomial
    rec_polys = derive_third_order_recurrence(
        p_expr, q_expr, w_num, w_den, var, n_sym, is_complex=is_complex
    )
    max_deg = max(p.degree() for p in rec_polys)
    # Leading coefficients in n from p_3(n) down to p_0(n):
    char_coeffs: list[tuple[Fraction, Fraction]] = []
    for k in range(3, -1, -1):
        pk = rec_polys[k]
        lc_expr = pk.LC() if pk.degree() == max_deg else sp.Integer(0)
        char_coeffs.append(_sympy_complex_to_frac_pair(lc_expr))

    rec_roots = certify_polynomial_roots_iv(char_coeffs, dps=dps)
    rec_moduli: list[mp.iv.mpf] = []
    for rr in rec_roots:
        mod_iv = rr.abs_interval
        if step_scale != 1:
            mod_iv = mod_iv ** (mp.iv.mpf(1) / step_scale)
        rec_moduli.append(mod_iv)
    rec_moduli.sort(key=lambda iv_v: iv_v.a)

    agree = len(saddle_vals) == len(rec_moduli) and all(
        intervals_overlap(sv, rv) for sv, rv in zip(saddle_vals, rec_moduli)
    )
    if not agree:
        raise AssertionError(
            f"Dual exponent certification mismatch: saddle={saddle_vals}, poincare_perron={rec_moduli}"
        )

    return DualExponentCertification(
        saddle_roots=saddle_roots,
        recurrence_roots=rec_roots,
        saddle_kernel_values=saddle_vals,
        recurrence_moduli=rec_moduli,
        recurrence_polynomials=rec_polys,
        all_intervals_agree=agree,
    )


def _trim_mpq_poly(p: list[mpq]) -> list[mpq]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def _mul_mpq_poly(a: list[mpq], b: list[mpq]) -> list[mpq]:
    if not a or not b:
        return []
    res = [mpq(0)] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if av:
            for j, bv in enumerate(b):
                if bv:
                    res[i + j] += av * bv
    return _trim_mpq_poly(res)


def _sub_mpq_poly(a: list[mpq], b: list[mpq]) -> list[mpq]:
    n = max(len(a), len(b))
    return _trim_mpq_poly(
        [(a[i] if i < len(a) else mpq(0)) - (b[i] if i < len(b) else mpq(0)) for i in range(n)]
    )


def _divmod_mpq_poly(a: list[mpq], b: list[mpq]) -> tuple[list[mpq], list[mpq]]:
    a_cur = _trim_mpq_poly(a)
    b_cur = _trim_mpq_poly(b)
    if not b_cur:
        raise ZeroDivisionError("Division by zero polynomial")
    q = [mpq(0)] * max(0, len(a_cur) - len(b_cur) + 1)
    while len(a_cur) >= len(b_cur):
        shift = len(a_cur) - len(b_cur)
        fac = a_cur[-1] / b_cur[-1]
        q[shift] = fac
        for i in range(len(b_cur)):
            a_cur[shift + i] -= fac * b_cur[i]
        a_cur = _trim_mpq_poly(a_cur)
    return _trim_mpq_poly(q), a_cur


def certify_poincare_perron_modular_szzb(
    a0: int,
    a1: int,
    b: int,
    d_geom: int,
    n2_geom: int,
    p2: int,
    step_scale: int,
    dps: int = 120,
) -> tuple[list[mp.iv.mpf], list[mpq]]:
    """Derive exact Poincaré-Perron characteristic cubic in Q[y]/(C(y)) for arbitrary (a0,a1,b).

    Asymptotically (n -> inf), the creative telescoping equation reduces to linear dependence
    of {1, F(y), F(y)^2, F(y)^3} modulo the critical-point polynomial C(y), computed via
    modular binary exponentiation in gmpy2.mpq in < 0.5s even for degree > 10^4 (e.g. Bai).
    """
    y = sp.Symbol("y")
    c_expr = sp.expand(
        sp.Integer(a0) * (y**2 - 2 * d_geom * y + n2_geom) * (p2 - y)
        + 2 * a1 * y * (2 * y - 2 * d_geom) * (p2 - y)
        + 2 * b * y * (y**2 - 2 * d_geom * y + n2_geom)
    )
    c_poly = sp.Poly(c_expr, y)
    c_coeffs = [mpq(int(c)) for c in reversed(c_poly.all_coeffs())]

    def _mod_c(poly: list[mpq]) -> list[mpq]:
        p = list(poly)
        while len(p) >= 4:
            if p[-1] != 0:
                deg = len(p) - 1
                fac = p[-1] / c_coeffs[3]
                for i in range(3):
                    p[deg - 3 + i] -= fac * c_coeffs[i]
            p.pop()
        while len(p) < 3:
            p.append(mpq(0))
        return p

    def _mul_mod(a_p: list[mpq], b_p: list[mpq]) -> list[mpq]:
        return _mod_c(_mul_mpq_poly(a_p, b_p))

    def _pow_mod(base: list[mpq], exp: int) -> list[mpq]:
        res = [mpq(1), mpq(0), mpq(0)]
        cur = _mod_c(base)
        e = exp
        while e > 0:
            if e & 1:
                res = _mul_mod(res, cur)
            e >>= 1
            if e:
                cur = _mul_mod(cur, cur)
        return res

    def _inv_mod(a_p: list[mpq]) -> list[mpq]:
        r0, r1 = _trim_mpq_poly(a_p), list(c_coeffs)
        s0, s1 = [mpq(1)], []
        while r1:
            q_p, rem = _divmod_mpq_poly(r0, r1)
            r0, r1 = r1, rem
            s0, s1 = s1, _sub_mpq_poly(s0, _mul_mpq_poly(q_p, s1))
        if len(r0) != 1 or r0[0] == 0:
            raise RuntimeError("Denominator not invertible modulo critical cubic C(y)")
        inv = [x / r0[0] for x in s0]
        return inv + [mpq(0)] * (3 - len(inv))

    e_y = (a0 * step_scale) // 2
    e_q = a1 * step_scale
    e_d = b * step_scale
    p_mod = _mul_mod(_pow_mod([mpq(0), mpq(1)], e_y), _pow_mod([mpq(n2_geom), mpq(-2 * d_geom), mpq(1)], e_q))
    q_mod = _pow_mod([mpq(p2), mpq(-1)], e_d)
    f_mod = _mul_mod(p_mod, _inv_mod(q_mod))

    f2 = _mul_mod(f_mod, f_mod)
    f3 = _mul_mod(f2, f_mod)
    mat = [
        [mpq(1), f_mod[0], f2[0], -f3[0]],
        [mpq(0), f_mod[1], f2[1], -f3[1]],
        [mpq(0), f_mod[2], f2[2], -f3[2]],
    ]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(mat[r][col]))
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        if pv == 0:
            raise RuntimeError("Singular linear system in modular Poincaré-Perron elimination")
        for r in range(col + 1, 3):
            fac = mat[r][col] / pv
            for j in range(col, 4):
                mat[r][j] -= fac * mat[col][j]
    sol = [mpq(0)] * 3
    for r in range(2, -1, -1):
        s_val = mat[r][3] - sum(mat[r][j] * sol[j] for j in range(r + 1, 3))
        sol[r] = s_val / mat[r][r]

    # Characteristic cubic: lambda^3 + c2*lambda^2 + c1*lambda + c0 = 0
    mp.mp.dps = dps + 40
    mp.iv.dps = dps

    def _mpq_to_iv(q: mpq) -> mp.iv.mpf:
        return mp.iv.mpf(int(q.numerator)) / int(q.denominator)

    def _mpq_to_mpf(q: mpq) -> mp.mpf:
        return mp.mpf(int(q.numerator)) / int(q.denominator)

    c0_m, c1_m, c2_m = _mpq_to_mpf(sol[0]), _mpq_to_mpf(sol[1]), _mpq_to_mpf(sol[2])
    coeffs_iv = [
        mp.iv.mpc(1),
        mp.iv.mpc(_mpq_to_iv(sol[2])),
        mp.iv.mpc(_mpq_to_iv(sol[1])),
        mp.iv.mpc(_mpq_to_iv(sol[0])),
    ]
    dcoeffs_iv = [mp.iv.mpc(3), 2 * coeffs_iv[1], coeffs_iv[2]]

    # Scale-aware initial seeds: handles widely separated roots (e.g. 10^8000 vs 10^-2800)
    if abs(c2_m) > mp.mpf("1e20") and abs(c1_m * c2_m) > abs(c0_m):
        r_big = -c2_m
        disc = mp.sqrt(mp.mpc(c1_m * c1_m - 4 * c2_m * c0_m))
        seeds = [(-c1_m + disc) / (2 * c2_m), (-c1_m - disc) / (2 * c2_m), mp.mpc(r_big)]
    else:
        seeds = mp.polyroots([mp.mpc(1), mp.mpc(c2_m), mp.mpc(c1_m), mp.mpc(c0_m)], maxsteps=400, extraprec=dps)

    moduli_iv: list[mp.iv.mpf] = []
    for s0 in seeds:
        m_val = s0
        for _ in range(12):
            pm = ((m_val + c2_m) * m_val + c1_m) * m_val + c0_m
            dpm = (3 * m_val + 2 * c2_m) * m_val + c1_m
            m_val -= pm / dpm
        rad = abs(m_val) * mp.mpf("1e-30") if abs(m_val) > 0 else mp.mpf("1e-35")
        m_iv = mp.iv.mpc(mp.iv.mpf(m_val.real), mp.iv.mpf(m_val.imag))
        y_mp = 1 / ((3 * m_val + 2 * c2_m) * m_val + c1_m)
        y_iv = mp.iv.mpc(mp.iv.mpf(y_mp.real), mp.iv.mpf(y_mp.imag))
        contracted: mp.iv.mpc | None = None
        for _ in range(6):
            x_box = mp.iv.mpc(
                mp.iv.mpf([m_val.real - rad, m_val.real + rad]),
                mp.iv.mpf([m_val.imag - rad, m_val.imag + rad]),
            )
            k_box = m_iv - y_iv * iv_eval_poly(coeffs_iv, m_iv) + (
                mp.iv.mpc(1) - y_iv * iv_eval_poly(dcoeffs_iv, x_box)
            ) * (x_box - m_iv)
            if (
                k_box.real.a > x_box.real.a
                and k_box.real.b < x_box.real.b
                and k_box.imag.a > x_box.imag.a
                and k_box.imag.b < x_box.imag.b
            ):
                contracted = k_box
                break
            rad *= 100
        if contracted is None:
            raise RuntimeError(f"Modular Poincaré-Perron Krawczyk certification failed near {m_val}")
        mod_iv = abs(contracted)
        if step_scale != 1:
            mod_iv = mod_iv ** (mp.iv.mpf(1) / step_scale)
        moduli_iv.append(mod_iv)

    moduli_iv.sort(key=lambda iv_v: iv_v.a)
    return moduli_iv, [sol[0], sol[1], sol[2], mpq(1)]
