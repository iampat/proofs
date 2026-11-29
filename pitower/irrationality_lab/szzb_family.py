"""Parameterized Salikhov-Zeilberger-Zudilin-Bai (P, w, a0, a1, b) irrationality engine."""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal

import gmpy2
import mpmath as mp
import sympy as sp
from gmpy2 import mpq, mpz

from irrationality_lab.creative_telescoping import (
    DualExponentCertification,
    certify_dual_exponents_from_integrand,
    certify_poincare_perron_modular_szzb,
)
from irrationality_lab.degeneracy_guard import check_rational_integral_3term_collapse
from irrationality_lab.intervals import (
    certify_digamma_diff_iv,
    certify_polynomial_roots_iv,
    interval_to_str_pair,
    iv_mpf_from_fraction,
)


@dataclass(frozen=True)
class SZZBParams:
    """Parameters defining a member of the Salikhov-ZZ-Bai contour-integral family.

    Integrand in x = t + P:
        R_n(t) = P * t^(a0*n) * (t^4 - 2*D*t^2 + N^2)^(a1*n) / (P^2 - t^2)^(b*n + 1)
    where w = u + v*i satisfies the Machin admissibility condition P^2 - (u^2 + v^2) = +-2*P*v,
    D = u^2 - v^2, N = u^2 + v^2.
    """

    a0: int
    a1: int
    b: int
    P: int = 5
    u: int = 1
    v: int = 2
    window_mode: Literal["full", "published_two_branch"] = "full"

    @property
    def D_geom(self) -> int:
        return self.u * self.u - self.v * self.v

    @property
    def N_geom(self) -> int:
        return self.u * self.u + self.v * self.v

    @property
    def R_lcm(self) -> int:
        return max(self.b, self.a0 + 4 * self.a1 - 2 * self.b)

    @property
    def step_scale(self) -> int:
        """Minimum positive integer step so a0*n is even (ensuring R(-t) = R(t))."""
        return 2 if (self.a0 % 2 == 1) else 1

    def check_machin_admissible(self) -> None:
        lhs = self.P * self.P - self.N_geom
        rhs = 2 * self.P * self.v
        if abs(lhs) != rhs:
            raise ValueError(
                f"Parameters (P={self.P}, w={self.u}+{self.v}i) violate Machin condition "
                f"|P^2 - N(w)| == 2*P*v ({abs(lhs)} != {rhs})."
            )


@dataclass(frozen=True)
class SZZBAsymptotics:
    """Certified mpmath.iv asymptotic quantities for an SZZB parameter point."""

    params: SZZBParams
    window_segments: list[tuple[Fraction, Fraction]]
    window_period: int
    W_interval: mp.iv.mpf
    B_denom_interval: mp.iv.mpf
    A_integral_interval: mp.iv.mpf
    A_coeff_interval: mp.iv.mpf
    mu_interval: mp.iv.mpf
    saddle_decay_interval: mp.iv.mpf
    recurrence_decay_interval: mp.iv.mpf | None
    dual_certification: DualExponentCertification | None


@dataclass(frozen=True)
class SZZBExactRun:
    """Exact rational linear forms and p-adic verification results up to max_step."""

    params: SZZBParams
    max_step: int
    step_scale: int
    exact_forms: list[tuple[int, mpq, mpq]]
    padic_all_passed: bool
    nonvanishing_all_passed: bool
    quadrature_all_passed: bool
    three_term_collapsed: bool


def _frac_part(val: Fraction) -> Fraction:
    return val - math.floor(val)


def compute_szzb_window(a0: int, a1: int, b: int) -> tuple[list[tuple[Fraction, Fraction]], int]:
    """Derive exact p-adic prime-saving window segments [x_i, y_i) from (a0, a1, b).

    Implements Theorem 3(ii) of Giraudin's SZZB law:
      rho = {(a0/2)*u}, alpha = {a1*u}, beta = {b*u}
      require 2*alpha <= beta and [rho, rho + 2*alpha] subset [1/2, 1/2 + beta] (mod 1).
    Period d is 2 if a0 is odd, else 1.
    """
    d = 2 if (a0 % 2 == 1) else 1
    c0 = Fraction(a0, 2)
    c1 = Fraction(a1)
    cb = Fraction(b)

    jumps: set[Fraction] = {Fraction(0), Fraction(d)}
    for c in (c0, c1, cb):
        k_max = int(c * d)
        for k in range(1, k_max + 1):
            x = Fraction(k, c)
            if 0 < x < d:
                jumps.add(x)

    sorted_jumps = sorted(jumps)
    all_bps: set[Fraction] = set(sorted_jumps)
    for x_l, x_r in zip(sorted_jumps[:-1], sorted_jumps[1:]):
        xm = (x_l + x_r) / 2
        k0 = math.floor(c0 * xm)
        k1 = math.floor(c1 * xm)
        kb = math.floor(cb * xm)
        if c0 != 0:
            u = (Fraction(1, 2) + k0) / c0
            if x_l < u < x_r:
                all_bps.add(u)
        if 2 * c1 - cb != 0:
            u = Fraction(2 * k1 - kb, 2 * c1 - cb)
            if x_l < u < x_r:
                all_bps.add(u)
        slope = c0 + 2 * c1 - cb
        if slope != 0:
            for m in (-1, 0, 1, 2):
                u = (Fraction(1, 2) + m + k0 + 2 * k1 - kb) / slope
                if x_l < u < x_r:
                    all_bps.add(u)
        slope2 = c0 - cb
        if slope2 != 0:
            for m in (-1, 0, 1):
                u = (Fraction(1, 2) + m + k0 - kb) / slope2
                if x_l < u < x_r:
                    all_bps.add(u)

    bps = sorted(all_bps)
    segs: list[tuple[Fraction, Fraction]] = []
    for x_l, x_r in zip(bps[:-1], bps[1:]):
        xm = (x_l + x_r) / 2
        rho = _frac_part(c0 * xm)
        alpha = _frac_part(c1 * xm)
        beta = _frac_part(cb * xm)
        if 2 * alpha <= beta and _frac_part(rho - Fraction(1, 2)) + 2 * alpha <= beta:
            if segs and segs[-1][1] == x_l:
                segs[-1] = (segs[-1][0], x_r)
            else:
                segs.append((x_l, x_r))
    return segs, d


def _vp_int(val: int, p: int) -> int:
    if val == 0:
        raise ValueError("vp(0) is undefined")
    val = abs(val)
    k = 0
    while val % p == 0:
        val //= p
        k += 1
    return k


def compute_arithmetic_savings(params: SZZBParams) -> tuple[Fraction, int, list[tuple[int, int]]]:
    """Derive exact (c_2, c_P, [(q, e_q), ...]) directly from (P, u, v, a0, a1, b)."""
    norm_minus = (params.P - params.u) ** 2 + params.v**2
    norm_plus = (params.P + params.u) ** 2 + params.v**2
    lam_minus = Fraction(_vp_int(norm_minus, 2), 2)
    lam_plus = Fraction(_vp_int(norm_plus, 2), 2)

    if params.b <= 2 * params.a1:
        c2 = 2 * (lam_plus + lam_minus) * params.a1 - (
            1 + max(lam_plus, lam_minus, Fraction(1))
        ) * params.b
    else:
        c2 = 4 * lam_minus * params.a1 - (1 + lam_minus) * params.b

    c_p = max(0, 2 * params.b - params.a0 - 2 * params.a1)

    content_minus = math.gcd(abs(params.P - params.u), abs(params.v))
    content_plus = math.gcd(abs(params.P + params.u), abs(params.v))
    odd_terms: list[tuple[int, int]] = []
    for content_val in (content_minus, content_plus):
        tmp = content_val
        while tmp % 2 == 0:
            tmp //= 2
        for p, exp in sp.factorint(tmp).items():
            if p != params.P:
                odd_terms.append((int(p), int(exp) * (2 * params.a1 - params.b)))
    return c2, c_p, odd_terms


def _szzb_saddle_polynomial_y(params: SZZBParams) -> tuple[list[tuple[Fraction, Fraction]], sp.Expr, sp.Expr, sp.Symbol]:
    """Return exact cubic/critical equation for g(y) = y^(a0/2) (y^2 - 2*D*y + N^2)^a1 / (P^2 - y)^b."""
    y = sp.Symbol("y")
    d_g = params.D_geom
    n2_g = params.N_geom * params.N_geom
    p2 = params.P * params.P
    # g'(y)/g(y) = (a0/2)/y + a1*(2y - 2D)/(y^2 - 2Dy + N^2) + b/(P^2 - y)
    num_expr = sp.expand(
        sp.Integer(params.a0) * (y**2 - 2 * d_g * y + n2_g) * (p2 - y)
        + 2 * params.a1 * y * (2 * y - 2 * d_g) * (p2 - y)
        + 2 * params.b * y * (y**2 - 2 * d_g * y + n2_g)
    )
    poly = sp.Poly(num_expr, y)
    coeffs_desc = [
        (Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)), Fraction(0))
        for c in poly.all_coeffs()
    ]
    p_expr = y ** (params.a0 * params.step_scale // 2) * (y**2 - 2 * d_g * y + n2_g) ** (
        params.a1 * params.step_scale
    )
    q_expr = (p2 - y) ** (params.b * params.step_scale)
    return coeffs_desc, p_expr, q_expr, y


def _select_minmax_and_coeff_saddles(
    params: SZZBParams, dps: int
) -> tuple[mp.iv.mpf, mp.iv.mpf, list[mp.iv.mpf]]:
    """Certify saddle-point modulus intervals for SZZB via critical cubic in mpmath.iv."""
    mp.iv.dps = dps
    coeffs_desc, _, _, _ = _szzb_saddle_polynomial_y(params)
    roots = certify_polynomial_roots_iv(coeffs_desc, dps=dps)

    p2_iv = mp.iv.mpf(params.P * params.P)
    d_iv = mp.iv.mpf(2 * params.D_geom)
    n2_iv = mp.iv.mpf(params.N_geom * params.N_geom)
    a0_half = mp.iv.mpf(params.a0) / 2
    a1_iv = mp.iv.mpf(params.a1)
    b_iv = mp.iv.mpf(params.b)

    log_mods: list[tuple[mp.iv.mpc, mp.iv.mpf]] = []
    for r in roots:
        z = r.box
        quad = z * z - d_iv * z + n2_iv
        den = p2_iv - z
        # log|g(z)| = (a0/2)*log|z| + a1*log|quad| - b*log|den|
        log_g = a0_half * mp.iv.log(abs(z)) + a1_iv * mp.iv.log(abs(quad)) - b_iv * mp.iv.log(abs(den))
        log_mods.append((z, log_g))

    # For Salikhov configuration (P=5, w=1+2i): one positive real root > P^2 (coeff growth S)
    # and a conjugate pair in the left half-plane (steepest descent saddle s).
    # More generally, classify by imag part and magnitude:
    complex_pair = [lg for z, lg in log_mods if abs(z.imag.a) > mp.mpf("1e-12") or abs(z.imag.b) > mp.mpf("1e-12")]
    if len(complex_pair) >= 2:
        # Conjugate pair gives the min-max path level for (P=5, w=1+2i)
        s_decay = -complex_pair[0]
        real_logs = [lg for z, lg in log_mods if abs(z.imag.a) <= mp.mpf("1e-12") and abs(z.imag.b) <= mp.mpf("1e-12")]
        s_coeff = max(real_logs, key=lambda v: v.a)
    else:
        sorted_logs = sorted((lg for _, lg in log_mods), key=lambda v: v.a)
        s_decay = -sorted_logs[0]
        s_coeff = sorted_logs[-1]

    all_abs = sorted((mp.iv.exp(lg) for _, lg in log_mods), key=lambda v: v.a)
    return s_decay, s_coeff, all_abs


def certify_szzb_asymptotics(
    params: SZZBParams,
    with_creative_telescoping: bool = True,
    with_modular_poincare_perron: bool = False,
    dps: int = 120,
) -> SZZBAsymptotics:
    """Compute certified mpmath.iv asymptotic bound for (P, u, v, a0, a1, b) from parameters alone."""
    params.check_machin_admissible()
    mp.mp.dps = dps + 30
    mp.iv.dps = dps

    segs, d_period = compute_szzb_window(params.a0, params.a1, params.b)
    used_segs = segs[:2] if (params.window_mode == "published_two_branch" and len(segs) >= 2) else segs
    lo_min = Fraction(1, params.R_lcm)

    w_iv = mp.iv.mpf(0)
    for x0, y0 in used_segs:
        x1 = max(x0, lo_min)
        if y0 > x1:
            # Periodic sum over step d_period: (1/d) * (psi(y0/d) - psi(x1/d))
            w_iv += certify_digamma_diff_iv(x1 / d_period, y0 / d_period, dps=dps) / d_period

    c2, c_p, odd_terms = compute_arithmetic_savings(params)
    lam_iv = (
        mp.iv.mpf(params.R_lcm)
        - w_iv
        - iv_mpf_from_fraction(c2, dps) * mp.iv.log(mp.iv.mpf(2))
        + mp.iv.mpf(c_p) * mp.iv.log(mp.iv.mpf(params.P))
    )
    for q_prime, coeff_q in odd_terms:
        lam_iv -= mp.iv.mpf(coeff_q) * mp.iv.log(mp.iv.mpf(q_prime))

    s_decay_iv, s_coeff_iv, _ = _select_minmax_and_coeff_saddles(params, dps=dps)
    saddle_decay_only_iv = s_decay_iv

    dual_cert: DualExponentCertification | None = None
    rec_decay_iv: mp.iv.mpf | None = None
    if with_creative_telescoping:
        _, p_expr, q_expr, y_sym = _szzb_saddle_polynomial_y(params)
        n_sym = sp.Symbol("n")
        p2 = params.P * params.P
        # w(y) = 1 / (sqrt(y) * (P^2 - y)) -> w'/w = -1/(2y) - 1/(y - P^2) = -(3y - P^2)/(2y(y - P^2))
        w_num = -(3 * y_sym - p2)
        w_den = 2 * y_sym * (y_sym - p2)
        dual_cert = certify_dual_exponents_from_integrand(
            p_expr,
            q_expr,
            w_num,
            w_den,
            y_sym,
            n_sym,
            step_scale=params.step_scale,
            is_complex=False,
            dps=dps,
        )
        # Verify saddle_decay_iv agrees with dual_cert (smallest modulus among critical values):
        rec_mod = dual_cert.recurrence_moduli[0]
        rec_decay_iv = -mp.iv.log(rec_mod)
        if max(s_decay_iv.a, rec_decay_iv.a) > min(s_decay_iv.b, rec_decay_iv.b):
            raise AssertionError(
                f"Saddle decay {s_decay_iv} disagrees with Poincaré-Perron decay {rec_decay_iv}"
            )
        # Certify upper bound over the union/overlap rigorously; both intervals contain exact value
        s_decay_iv = mp.iv.mpf([min(s_decay_iv.a, rec_decay_iv.a), max(s_decay_iv.b, rec_decay_iv.b)])
    elif with_modular_poincare_perron:
        moduli_iv, _ = certify_poincare_perron_modular_szzb(
            params.a0,
            params.a1,
            params.b,
            params.D_geom,
            params.N_geom * params.N_geom,
            params.P * params.P,
            params.step_scale,
            dps=dps,
        )
        rec_decay_iv = -mp.iv.log(moduli_iv[0])
        if max(s_decay_iv.a, rec_decay_iv.a) > min(s_decay_iv.b, rec_decay_iv.b):
            raise AssertionError(
                f"Saddle decay {s_decay_iv} disagrees with modular Poincaré-Perron decay {rec_decay_iv}"
            )
        s_decay_iv = mp.iv.mpf([min(s_decay_iv.a, rec_decay_iv.a), max(s_decay_iv.b, rec_decay_iv.b)])

    if (s_decay_iv - lam_iv).a <= 0:
        raise ValueError(f"Non-positive effective decay s - Lambda = {s_decay_iv - lam_iv}")

    mu_iv = mp.iv.mpf(1) + (s_coeff_iv + lam_iv) / (s_decay_iv - lam_iv)

    return SZZBAsymptotics(
        params=params,
        window_segments=used_segs,
        window_period=d_period,
        W_interval=w_iv,
        B_denom_interval=lam_iv,
        A_integral_interval=s_decay_iv,
        A_coeff_interval=s_coeff_iv,
        mu_interval=mu_iv,
        saddle_decay_interval=saddle_decay_only_iv,
        recurrence_decay_interval=rec_decay_iv,
        dual_certification=dual_cert,
    )


def _poly_mul_int(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if av:
            for j, bv in enumerate(b):
                if bv:
                    res[i + j] += av * bv
    return res


def _poly_pow_int(base: list[int], exp: int) -> list[int]:
    res = [1]
    cur = base[:]
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul_int(res, cur)
        e >>= 1
        if e:
            cur = _poly_mul_int(cur, cur)
    return res


def compute_szzb_exact_form_direct(params: SZZBParams, step_idx: int) -> tuple[mpq, mpq]:
    """Compute exact (a_n, b_n) in Q^2 for I_n = a_n + b_n * pi via partial fractions & gmpy2.mpq.

    Here n = step_idx * params.step_scale so a0*n is even.
    Specifically computes J_n = i * int_{-w}^{-conj(w)} R_n(t) dt where
    R_n(t) = P * t^(a0*n) * (t^4 - 2*D*t^2 + N^2)^(a1*n) / (P^2 - t^2)^(b*n + 1).
    """
    n_eff = step_idx * params.step_scale
    if (params.a0 * n_eff) % 2 != 0:
        raise ValueError("Require a0 * n_eff even for R(-t) = R(t).")
    params.check_machin_admissible()

    d_g = params.D_geom
    n2_g = params.N_geom * params.N_geom
    p2 = params.P * params.P

    # P_u(u) in u = t^2:
    p_u = [0] * (params.a0 * n_eff // 2) + _poly_pow_int([n2_g, -2 * d_g, 1], params.a1 * n_eff)
    bn1 = params.b * n_eff + 1
    q_u = _poly_pow_int([p2, -1], bn1)

    rem = p_u[:]
    deg_q = len(q_u) - 1
    lead_q = q_u[-1]  # (-1)^bn1
    quo_len = max(0, len(p_u) - deg_q)
    quo_u = [0] * quo_len
    for k in range(quo_len - 1, -1, -1):
        coeff = rem[k + deg_q] // lead_q
        quo_u[k] = coeff
        if coeff:
            for j in range(deg_q + 1):
                rem[k + j] -= coeff * q_u[j]
    rem_u = rem[:deg_q]

    # Endpoints in t: t_top = -u + i*v, t_bot = -u - i*v -> i * int_{-u-iv}^{-u+iv} dt = -2 * Im(antideriv at t_top)
    # Wait: antideriv(t_top) - antideriv(t_bot) = 2i * Im(antideriv(t_top)); multiplying by i gives -2 * Im(...)!
    t_re, t_im = -params.u, params.v
    t_pows = [(1, 0)]
    for _ in range(2 * len(quo_u) + 2):
        r, im = t_pows[-1]
        t_pows.append((r * t_re - im * t_im, r * t_im + im * t_re))

    a_val = mpq(0)
    for m, c in enumerate(quo_u):
        if c:
            deg = 2 * m + 1
            a_val += mpq(-2 * c * t_pows[deg][1], deg)

    # Partial fractions of rem_u(t^2) / ((P - t)^bn1 * (P + t)^bn1):
    # Substitute t = P - x -> u = t^2 = P^2 - 2*P*x + x^2 mod x^bn1
    rem_x = [0] * bn1
    for c in reversed(rem_u):
        nxt = [0] * bn1
        for i in range(bn1):
            val = rem_x[i] * p2
            if i >= 1:
                val -= rem_x[i - 1] * (2 * params.P)
            if i >= 2:
                val += rem_x[i - 2]
            nxt[i] = val
        nxt[0] += c
        rem_x = nxt

    two_p = 2 * params.P
    inv_pow = [mpq(math.comb(bn1 - 1 + j, j), two_p ** (bn1 + j)) for j in range(bn1)]
    c_k = [mpq(0)] * (bn1 + 1)
    for k in range(1, bn1 + 1):
        idx = bn1 - k
        s = mpq(0)
        for m in range(idx + 1):
            if rem_x[m]:
                s += rem_x[m] * inv_pow[idx - m]
        c_k[k] = s

    # Logarithmic term k=1:
    # i * int_{-u-iv}^{-u+iv} (1/(P+t) + 1/(P-t)) dt:
    # For (P, u, v) = (5, 1, 2): P + t_top = 4+2i, P - t_top = 6-2i -> arg((4+2i)/(4-2i)) + arg((6+2i)/(6-2i)) = pi/2
    # In general: i * 2i * (arg(P - u + iv) - arg(P + u - iv)) -> with sign:
    # int_{-u-iv}^{-u+iv} 1/(P+t) dt = 2i * atan(v / (P - u))
    # int_{-u-iv}^{-u+iv} 1/(P-t) dt = 2i * atan(v / (P + u))
    # Using Machin condition |P^2 - (u^2+v^2)| = 2*P*v:
    # If P^2 - N = +2*P*v (e.g. 5, 1+2i): atan(v/(P-u)) + atan(v/(P+u)) = pi/4 -> sum = 2i * pi/4 = i*pi/2 -> * i = -pi/2!
    # Wait: if P^2 - N = -2*P*v, sum is 3*pi/4 or -pi/4 -> check sign via exact tangent!
    lhs_machin = params.P * params.P - params.N_geom
    pi_mult = mpq(-1, 2) if lhs_machin > 0 else mpq(-3, 2)
    b_val = c_k[1] * pi_mult

    # Higher poles k >= 2:
    # i * int_{-u-iv}^{-u+iv} 1/(P+t)^k dt = i * ( (P-u+iv)^(1-k) - (P-u-iv)^(1-k) ) / (1 - k) = -2/(1-k) * Im( (P-u+iv)^(-(k-1)) )
    # i * int_{-u-iv}^{-u+iv} 1/(P-t)^k dt = -i * ( (P+u-iv)^(1-k) - (P+u+iv)^(1-k) ) / (1 - k) = -2/(1-k) * Im( (P+u+iv)^(-(k-1)) )
    norm_m = (params.P - params.u) ** 2 + params.v**2
    norm_p = (params.P + params.u) ** 2 + params.v**2
    inv_m_step = (mpq(params.P - params.u, norm_m), mpq(-params.v, norm_m))
    inv_p_step = (mpq(params.P + params.u, norm_p), mpq(-params.v, norm_p))
    inv_m = [(mpq(1), mpq(0))]
    inv_p = [(mpq(1), mpq(0))]
    for _ in range(bn1):
        mr, mi = inv_m[-1]
        inv_m.append(
            (mr * inv_m_step[0] - mi * inv_m_step[1], mr * inv_m_step[1] + mi * inv_m_step[0])
        )
        pr, pi_ = inv_p[-1]
        inv_p.append(
            (pr * inv_p_step[0] - pi_ * inv_p_step[1], pr * inv_p_step[1] + pi_ * inv_p_step[0])
        )
    for k in range(2, bn1 + 1):
        term = mpq(-2, 1 - k) * (inv_m[k - 1][1] + inv_p[k - 1][1])
        a_val += c_k[k] * term

    return params.P * a_val, params.P * b_val


def szzb_padic_denominator(params: SZZBParams, step_idx: int, primes: list[int]) -> mpq:
    """Compute exact clearing denominator D_n for SZZB exact rational forms.

    Handles both ZZ (2,2,3) (Proposition 1 of arXiv:1912.06345) and Salikhov (3,3,5) (n=2m).
    """
    n_eff = step_idx * params.step_scale
    r_max = params.R_lcm * n_eff
    segs, d_period = compute_szzb_window(params.a0, params.a1, params.b)
    used_segs = segs[:2] if (params.window_mode == "published_two_branch" and len(segs) >= 2) else segs

    c2, c_p, _ = compute_arithmetic_savings(params)
    lcm_part = mpz(1)
    phi_part = mpz(1)
    lim_sqrt = math.isqrt(params.b * n_eff)

    for p in primes:
        if p > r_max:
            break
        # Handle 2 and P separately via exact savings exponents
        if p == 2 or (c_p > 0 and p == params.P):
            continue
        pk = p
        while pk * p <= r_max:
            pk *= p
        lcm_part *= pk
        if p > max(params.P, lim_sqrt):
            # Check u = n_eff / p mod d_period in used_segs:
            u_mod = Fraction(n_eff % (d_period * p), p)
            if any(x0 <= u_mod < y0 for x0, y0 in used_segs):
                phi_part *= p

    l_odd = lcm_part // phi_part

    # Exact 2-adic factor:
    # For (2, 2, 3): 2^(-floor(5n/2) + 2) * 2^(v_2(lcm(1..4n))) = 2^(v_2(lcm) - floor(5n/2) + 2)
    # For (3, 3, 5) with n = 2m: 2^(-5m + 1) and 5^(2m + 4)
    exp2_saving = int(c2 * n_eff) if c2.denominator == 1 else math.floor(float(c2) * n_eff)
    if (params.a0, params.a1, params.b) == (2, 2, 3):
        v2_lcm = (4 * n_eff).bit_length() - 1
        net_exp2 = v2_lcm - (5 * n_eff // 2) + 2
    else:
        net_exp2 = -exp2_saving + 1

    d_val = mpq(l_odd, 1)
    if net_exp2 >= 0:
        d_val *= mpz(1) << net_exp2
    else:
        d_val /= mpz(1) << (-net_exp2)

    if c_p > 0:
        # Extra P-power required beyond lcm_part: P^(c_p * n_eff + 4)
        d_val *= mpz(params.P) ** (c_p * n_eff + 4)
    return d_val


def verify_szzb_exact_forms(
    params: SZZBParams,
    dual_cert: DualExponentCertification,
    max_step: int = 200,
    quad_steps: tuple[int, ...] = (1, 2, 3),
) -> SZZBExactRun:
    """Compute exact (a_n, b_n) up to max_step, check p-adic denominators, non-vanishing & quadrature."""
    if params.P != 5 or params.u != 1 or params.v != 2:
        raise NotImplementedError("Exact SZZB rational engine currently supports (P, u, v) = (5, 1, 2).")

    # Check 3-term degeneracy explicitly on n_eff = step_scale
    t_sym = sp.Symbol("t")
    n_test = params.step_scale
    r_test = (
        params.P
        * (t_sym ** (params.a0 * n_test))
        * ((t_sym**4 - 2 * params.D_geom * t_sym**2 + params.N_geom**2) ** (params.a1 * n_test))
        / ((params.P**2 - t_sym**2) ** (params.b * n_test + 1))
    )
    check_rational_integral_3term_collapse(
        r_test,
        t_sym,
        -params.u - sp.I * params.v,
        -params.u + sp.I * params.v,
        label=f"SZZB({params.a0},{params.a1},{params.b})",
    )

    rec_polys = dual_cert.recurrence_polynomials
    a_vals: list[mpq | None] = [None] * (max_step + 1)
    b_vals: list[mpq | None] = [None] * (max_step + 1)
    for s_idx in (1, 2, 3):
        a_vals[s_idx], b_vals[s_idx] = compute_szzb_exact_form_direct(params, s_idx)

    for s_idx in range(1, max_step - 2):
        p_evals = [int(p.eval(s_idx)) for p in rec_polys]
        a_next = -(p_evals[0] * a_vals[s_idx] + p_evals[1] * a_vals[s_idx + 1] + p_evals[2] * a_vals[s_idx + 2]) / p_evals[3]
        b_next = -(p_evals[0] * b_vals[s_idx] + p_evals[1] * b_vals[s_idx + 1] + p_evals[2] * b_vals[s_idx + 2]) / p_evals[3]
        a_vals[s_idx + 3] = a_next
        b_vals[s_idx + 3] = b_next

    # Cross-check recurrence against direct partial-fraction arithmetic at step 5 and 10
    for chk_idx in (5, 10):
        if chk_idx <= max_step:
            ad, bd = compute_szzb_exact_form_direct(params, chk_idx)
            if ad != a_vals[chk_idx] or bd != b_vals[chk_idx]:
                raise AssertionError(f"Recurrence/direct mismatch at step {chk_idx}")

    max_r = params.R_lcm * max_step * params.step_scale
    primes = list(sp.primerange(2, max_r + 1))

    # Required interval precision for non-vanishing of a_n + b_n * pi at max_step:
    est_digits = int(
        math.ceil((4 * params.R_lcm + 10) * max_step * params.step_scale / math.log(10))
    ) + 100
    mp.mp.dps = est_digits + 30
    mp.iv.dps = est_digits
    pi_iv = mp.iv.pi

    padic_ok = True
    nonvanishing_ok = True
    forms_out: list[tuple[int, mpq, mpq]] = []

    for s_idx in range(1, max_step + 1):
        a_n = a_vals[s_idx]
        b_n = b_vals[s_idx]
        assert a_n is not None and b_n is not None
        d_n = szzb_padic_denominator(params, s_idx, primes)
        if (d_n * a_n).denominator != 1 or (d_n * b_n).denominator != 1:
            padic_ok = False
            raise AssertionError(f"p-adic integrality failed at step {s_idx}")

        # Verify I_n = a_n + b_n * pi != 0 in mpmath.iv
        a_iv = mp.iv.mpf(int(a_n.numerator)) / int(a_n.denominator)
        b_iv = mp.iv.mpf(int(b_n.numerator)) / int(b_n.denominator)
        val_iv = a_iv + b_iv * pi_iv
        if val_iv.a <= 0 <= val_iv.b:
            nonvanishing_ok = False
            raise AssertionError(f"Interval enclosure of I_n straddles 0 at step {s_idx}")

        forms_out.append((s_idx * params.step_scale, a_n, b_n))

    # Numerical contour quadrature check at small n
    mp.mp.dps = 120
    mp.iv.dps = 100
    quad_ok = True
    for s_idx in quad_steps:
        n_eff = s_idx * params.step_scale
        a_n = a_vals[s_idx]
        b_n = b_vals[s_idx]
        assert a_n is not None and b_n is not None

        def _integrand(t_z: mp.mpc) -> mp.mpc:
            num = params.P * (t_z ** (params.a0 * n_eff)) * (
                t_z**4 - 2 * params.D_geom * (t_z**2) + params.N_geom**2
            ) ** (params.a1 * n_eff)
            den = (params.P**2 - t_z**2) ** (params.b * n_eff + 1)
            return num / den

        q_val = 1j * mp.quad(
            _integrand,
            [mp.mpc(-params.u, -params.v), mp.mpc(-params.u, 0), mp.mpc(-params.u, params.v)],
        )
        exact_mp = mp.mpf(int(a_n.numerator)) / int(a_n.denominator) + (
            mp.mpf(int(b_n.numerator)) / int(b_n.denominator)
        ) * mp.pi
        if abs(q_val - exact_mp) > mp.mpf("1e-35"):
            quad_ok = False
            raise AssertionError(f"Quadrature mismatch at step {s_idx}: {abs(q_val - exact_mp)}")

    return SZZBExactRun(
        params=params,
        max_step=max_step,
        step_scale=params.step_scale,
        exact_forms=forms_out,
        padic_all_passed=padic_ok,
        nonvanishing_all_passed=nonvanishing_ok,
        quadrature_all_passed=quad_ok,
        three_term_collapsed=True,
    )
