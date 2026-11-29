"""Wave-3 certified blueprints for PiTower Round 5 (deliverable R5.W3).

Three audits, each a certified computation plus a statement of what is and is not proved.

Part 1.  Rank-2 Hankel route to "pi is irrational" over Z[i].
    J_k = 2 * int_0^1 t^k / (t^2 + sqrt(2) t + 1)^(k+1) dt  satisfies, for every k >= 0,

        c_k * J_k = b_k - (i*pi/2) * a_k,      c_k = -i*sqrt(2) * (-sqrt(2)*(1+i))^k,

    where a_k, b_k are the Taylor coefficients of the a = i system of Calegari-Dimitrov-Tang
    (arXiv:2510.04156, Lemma 3.2):  A = Delta^(-1/2),  B = -2x A int A,  x = 1 - i,
    Delta = 1 - 4y + 2xy + x^2 y^2.  Here a_k = sum_j C(k,j)^2 i^j is a Gaussian integer and
    lcm(1..k) * b_k is a Gaussian integer.  The identity is checked exactly in Q(zeta_8) for
    k <= 60 (exact partial-fraction antiderivative against exact power series) and by two
    independent interval enclosures of the integral.
    The Hankel determinants det(J_{i+j})_{0<=i,j<=n} are certified positive for n <= 30 by two
    algorithms on independently computed moments.  The closure inequality
        1 <= (2q)^(n+1) * prod_{i=0..n} lcm(1..n+i) * |det(H_{i+j})|       (H_k = c_k J_k)
    under pi = p/q is tabulated per route and per lcm bound.  It needs n to grow like log q:
    no single n works for every q.

Part 2.  Hanson (1972) lcm(1..n) < 3^n: the Sylvester-sequence divisibility and the closed
    tuples (2,2), (2,3,6), (2,3,7,42), (2,3,7,43,1806), in exact integer arithmetic.

Part 3.  Auxiliary polynomials in the tower functions z, exp(iz), log z, z^z, ^3z, ^4z.
    Exact Pfaffian chain data, Gabrielov's multiplicity bound against the parameter count, a
    true negative (the points u in 2*pi*i*Z), and a benchmark-gated model of the
    finite-point Schneider-Lang count.  The model is a model of a method, not a theorem
    about all proofs.

Evidence classes.  Numbers are `certified computation` (exact gmpy2 arithmetic or mpmath
interval arithmetic with outward rounding).  The "for all n" statements of Part 1 (Gram
positivity, the Chebyshev bound), the "for all n" part of Hanson's theorem and every
statement of Part 3 about what a method can prove are `LLM-audited (unrefereed)`.
Nothing here is new mathematics.  breakthrough_claimed = False.

Run:  python -m prm_search.wave3_holonomy_hankel_blueprint [--write-contract]
"""

from __future__ import annotations

import argparse
import json
import math
import time
from contextlib import contextmanager
from datetime import datetime, timezone
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any, Sequence

import gmpy2
import mpmath as mp
from gmpy2 import mpq, mpz
from mpmath import iv

from prm_search.double_lock_laurent_probe import gelfond_exponent, schneider_exponent, solve_lp_max
from redteam_filter.decoy_bases import get_decoy_suite

CONTRACT_PATH = (Path(__file__).resolve().parents[1] / "contracts" / "irrationality"
                 / "r5_wave3_hankel_blueprint.json")

K_MAX = 60  # linear forms J_0 .. J_60
N_HANKEL = 30  # Hankel determinants of size (n+1) x (n+1), n <= 30, use J_0 .. J_60
REPORT_DPS = 110  # precision of the reported enclosures
WORK_DPS = 260  # working precision for the linear forms (cancellation is about 5.83^k)
DET_DPS = 260  # working precision for the Hankel pivots (about 100 digits are lost by n = 30)
LCM_RANGE = 5000  # exact range of the lcm audit
BRIEF_RATE_CLAIM = "1.92181205567"  # value printed in the task brief for "-log(4(2+sqrt 2))"
BRIEF_MULTINOMIAL_CLAIM = "2.90585"  # value printed in the brief for 2^(1/2) 3^(1/3) 7^(1/7) 42^(1/42)


# =============================================================================================
# 0. Exact arithmetic: Q(i), Q(sqrt 2) and Q(zeta_8)
# =============================================================================================
class GQ:
    """A Gaussian rational re + im*i with gmpy2.mpq components."""

    __slots__ = ("re", "im")

    def __init__(self, re: Any = 0, im: Any = 0) -> None:
        self.re = mpq(re)
        self.im = mpq(im)

    @staticmethod
    def _coerce(o: Any) -> "GQ":
        return o if isinstance(o, GQ) else GQ(o)

    def __add__(self, o: Any) -> "GQ":
        o = GQ._coerce(o)
        return GQ(self.re + o.re, self.im + o.im)

    def __sub__(self, o: Any) -> "GQ":
        o = GQ._coerce(o)
        return GQ(self.re - o.re, self.im - o.im)

    def __neg__(self) -> "GQ":
        return GQ(-self.re, -self.im)

    def __mul__(self, o: Any) -> "GQ":
        o = GQ._coerce(o)
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __radd__ = __add__
    __rmul__ = __mul__

    def __truediv__(self, o: Any) -> "GQ":
        o = GQ._coerce(o)
        n = o.re * o.re + o.im * o.im
        return GQ((self.re * o.re + self.im * o.im) / n, (self.im * o.re - self.re * o.im) / n)

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, (GQ, int)):
            return NotImplemented
        o = GQ._coerce(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self) -> int:
        return hash((self.re, self.im))

    def __repr__(self) -> str:
        return f"({self.re}) + ({self.im})i"

    def is_integral(self) -> bool:
        return self.re.denominator == 1 and self.im.denominator == 1

    def denominator(self) -> int:
        """Least positive integer d with d * self in Z[i]."""
        return int(math.lcm(int(self.re.denominator), int(self.im.denominator)))


I_UNIT = GQ(0, 1)

# Q(sqrt 2): a pair (p, q) of mpq stands for p + q*sqrt(2).
Q2 = tuple[Any, Any]


def q2(p: Any = 0, q: Any = 0) -> Q2:
    return (mpq(p), mpq(q))


def q2_add(a: Q2, b: Q2) -> Q2:
    return (a[0] + b[0], a[1] + b[1])


def q2_sub(a: Q2, b: Q2) -> Q2:
    return (a[0] - b[0], a[1] - b[1])


def q2_mul(a: Q2, b: Q2) -> Q2:
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def q2_scale(a: Q2, c: Any) -> Q2:
    return (a[0] * c, a[1] * c)


def q2_str(a: Q2) -> str:
    return f"{a[0]} + ({a[1]})*sqrt(2)"


# Q(zeta_8), zeta = exp(i*pi/4), zeta^4 = -1: a 4-tuple (x0, x1, x2, x3) stands for
# x0 + x1*zeta + x2*zeta^2 + x3*zeta^3.  i = zeta^2 and sqrt(2) = zeta - zeta^3.
Z8 = tuple[Any, Any, Any, Any]
Z8_ONE: Z8 = (mpq(1), mpq(0), mpq(0), mpq(0))


def z8_sub(a: Z8, b: Z8) -> Z8:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def z8_scale(a: Z8, c: Any) -> Z8:
    return (a[0] * c, a[1] * c, a[2] * c, a[3] * c)


def z8_mul(a: Z8, b: Z8) -> Z8:
    c = [mpq(0)] * 7
    for i in range(4):
        if a[i] == 0:
            continue
        for j in range(4):
            c[i + j] = c[i + j] + a[i] * b[j]
    return (c[0] - c[4], c[1] - c[5], c[2] - c[6], c[3])


def z8_zeta_pow(e: int) -> Z8:
    """zeta^e for any integer e."""
    e %= 8
    sign = mpq(-1) if e >= 4 else mpq(1)
    out = [mpq(0)] * 4
    out[e % 4] = sign
    return (out[0], out[1], out[2], out[3])


def z8_conj(a: Z8) -> Z8:
    """Complex conjugation: zeta -> zeta^-1 = -zeta^3."""
    return (a[0], -a[3], -a[2], -a[1])


def z8_real(a: Z8) -> Q2:
    """Real part, an element of Q(sqrt 2)."""
    return (a[0], (a[1] - a[3]) / 2)


def z8_imag(a: Z8) -> Q2:
    """Imaginary part, an element of Q(sqrt 2)."""
    return (a[2], (a[1] + a[3]) / 2)


def z8_from_q2(a: Q2) -> Z8:
    return (a[0], a[1], mpq(0), -a[1])


def z8_from_gq(a: GQ) -> Z8:
    return (a.re, mpq(0), a.im, mpq(0))


def z8_inverse(a: Z8) -> Z8:
    """1/a = conj(a) / (a * conj(a)), and a * conj(a) lies in Q(sqrt 2)."""
    n = z8_real(z8_mul(a, z8_conj(a)))
    d = n[0] * n[0] - 2 * n[1] * n[1]
    if d == 0:
        raise ZeroDivisionError("zero in Q(zeta_8)")
    n_inv = (n[0] / d, -n[1] / d)
    return z8_mul(z8_conj(a), z8_from_q2(n_inv))


# =============================================================================================
# 1. The a = i system of Calegari-Dimitrov-Tang: three exact constructions of a_k, one of b_k
# =============================================================================================
CDT_X = GQ(1, -1)  # x = 1 - a at a = i
CDT_DELTA: tuple[GQ, GQ, GQ] = (GQ(1), GQ(-4) + CDT_X * 2, CDT_X * CDT_X)  # 1 - 2(1+i)y - 2i y^2


def cdt_a_binomial(n_terms: int) -> list[GQ]:
    """a_k = sum_j C(k,j)^2 i^j: the coefficient of y^k in (1 - 2(1+a)y + (1-a)^2 y^2)^(-1/2) at a = i.

    The closed form shows a_k in Z[i] for every k.
    """
    out = []
    for k in range(n_terms):
        re = 0
        im = 0
        for j in range(k + 1):
            c = math.comb(k, j) ** 2
            r = j % 4
            if r == 0:
                re += c
            elif r == 1:
                im += c
            elif r == 2:
                re -= c
            else:
                im -= c
        out.append(GQ(re, im))
    return out


def cdt_a_recurrence(n_terms: int) -> list[GQ]:
    """(k+1) a_{k+1} = (1+i)(2k+1) a_k + 2i k a_{k-1}, from Delta*A' = -(Delta'/2)*A."""
    a = [GQ(1), GQ(1, 1)]
    for k in range(1, n_terms - 1):
        a.append((GQ(1, 1) * (2 * k + 1) * a[k] + I_UNIT * (2 * k) * a[k - 1]) / (k + 1))
    return a[:n_terms]


def cdt_a_from_definition(n_terms: int) -> list[GQ]:
    """A = Delta^(-1/2) straight from the definition: S = 1/Delta, then the series square root of S."""
    d0, d1, d2 = CDT_DELTA
    assert d0 == GQ(1)
    s = [GQ(1)]
    for n in range(1, n_terms):
        v = -(d1 * s[n - 1])
        if n >= 2:
            v = v - d2 * s[n - 2]
        s.append(v)
    a = [GQ(1)]
    for n in range(1, n_terms):
        acc = s[n]
        for j in range(1, n):
            acc = acc - a[j] * a[n - j]
        a.append(acc / 2)
    return a


def cdt_b_from_definition(a: Sequence[GQ]) -> list[GQ]:
    """B = -2x * A * int_0^y A, so b_k = -2x * sum_{j=0}^{k-1} a_{k-1-j} a_j / (j+1)."""
    n_terms = len(a)
    out = [GQ(0)]
    for k in range(1, n_terms):
        acc = GQ(0)
        for j in range(k):
            acc = acc + a[k - 1 - j] * a[j] / (j + 1)
        out.append(CDT_X * (-2) * acc)
    return out


@lru_cache(maxsize=None)
def lcm_table(n_max: int) -> tuple[int, ...]:
    """(lcm(1..n))_{0 <= n <= n_max} as Python integers."""
    out = [1]
    cur = mpz(1)
    for n in range(1, n_max + 1):
        cur = cur * n // math.gcd(int(cur), n)
        out.append(int(cur))
    return tuple(out)


@lru_cache(maxsize=None)
def cdt_system(k_max: int = K_MAX) -> dict[str, Any]:
    """The exact a_k, b_k for k <= k_max with every cross-check between the constructions."""
    n_terms = k_max + 1
    a_bin = cdt_a_binomial(n_terms)
    a_rec = cdt_a_recurrence(n_terms)
    a_def = cdt_a_from_definition(n_terms)
    b = cdt_b_from_definition(a_bin)
    d = lcm_table(k_max)
    b_rec_ok = b[0] == GQ(0) and b[1] == CDT_X * (-2) and all(
        b[k + 1] * (k + 1) == GQ(1, 1) * (2 * k + 1) * b[k] + I_UNIT * (2 * k) * b[k - 1]
        for k in range(1, n_terms - 1))
    den_b = [x.denominator() for x in b]
    return {
        "a": a_bin,
        "b": b,
        "a_three_constructions_agree": a_bin == a_rec == a_def,
        "b_satisfies_recurrence": b_rec_ok,
        "a_integral": all(x.is_integral() for x in a_bin),
        "lcm_times_b_integral": all((b[k] * d[k]).is_integral() for k in range(n_terms)),
        "den_b": den_b,
        "den_b_all_odd": all(v % 2 == 1 for v in den_b),
        "lcm_over_den_b": [d[k] // den_b[k] for k in range(n_terms)],
        "den_b_divides_lcm": all(d[k] % den_b[k] == 0 for k in range(n_terms)),
    }


# =============================================================================================
# 2. The integral J_k: exact antiderivative in Q(zeta_8), and a positive series with a tail bound
# =============================================================================================
@lru_cache(maxsize=None)
def j_exact_partial_fractions(k_max: int = K_MAX) -> tuple[tuple[Q2, Q2, Q2], ...]:
    """J_k = r_k + s_k*pi + l_k*log(2 + sqrt 2) with r_k, s_k, l_k in Q(sqrt 2), exactly.

    f_k(t) = t^k / ((t - w)(t - conj w))^(k+1) with w = exp(3*pi*i/4) = zeta^3, and
    t^2 + sqrt(2) t + 1 = (t - w)(t - conj w).  With t = w + h and delta = w - conj(w) = i*sqrt(2),
        f_k = h^-(k+1) * (w + h)^k * (delta + h)^-(k+1),
    so the coefficient A_j of (t - w)^-j is the coefficient g_{k+1-j} of h^(k+1-j) in
    g(h) = (w + h)^k (delta + h)^-(k+1).  The other pole contributes the complex conjugate.
    On [0, 1] the point t - w stays in the lower half plane, so
        int_0^1 dt/(t - w) = log(1 - w) - log(-w) = (1/2) log(2 + sqrt 2) + i*pi/8.
    Hence  J_k = 2 Re(A_1) log(2 + sqrt 2) - (pi/2) Im(A_1)
                 + 4 sum_{j=2}^{k+1} Re( A_j * ((1-w)^(1-j) - (-w)^(1-j)) / (1-j) ).
    The function returns (r_k, s_k, l_k); l_k = 0 is checked by the caller.
    """
    half = mpq(1, 2)
    delta_inv: Z8 = (mpq(0), -half, mpq(0), -half)  # 1/(i sqrt 2) = -(zeta + zeta^3)/2
    one_minus_w = z8_sub(Z8_ONE, z8_zeta_pow(3))
    inv1 = z8_inverse(one_minus_w)
    inv1_pows = [Z8_ONE]
    for _ in range(k_max + 1):
        inv1_pows.append(z8_mul(inv1_pows[-1], inv1))
    out = []
    for k in range(k_max + 1):
        g: list[Z8] = []
        for m in range(k + 1):
            acc = [mpq(0)] * 4
            for p in range(min(k, m) + 1):
                coef = math.comb(k, p) * math.comb(k + m - p, m - p)
                if (m - p) % 2:
                    coef = -coef
                n_delta = k + 1 + m - p  # delta^-n = (-1/2)^(n//2) * (delta^-1 if n odd)
                scal = mpq(coef) * mpq(-1, 2) ** (n_delta // 2)
                e = 3 * (k - p)
                if n_delta % 2 == 0:
                    u = z8_zeta_pow(e)
                    for t in range(4):
                        acc[t] = acc[t] + scal * u[t]
                else:
                    u = z8_mul(z8_zeta_pow(e), delta_inv)
                    for t in range(4):
                        acc[t] = acc[t] + scal * u[t]
            g.append((acc[0], acc[1], acc[2], acc[3]))
        a1 = g[k]
        r = q2()
        for j in range(2, k + 2):
            # (-w)^-1 = zeta, so (-w)^(1-j) = zeta^(j-1)
            e_j = z8_scale(z8_sub(inv1_pows[j - 1], z8_zeta_pow(j - 1)), mpq(1, 1 - j))
            r = q2_add(r, z8_real(z8_mul(g[k + 1 - j], e_j)))
        r = q2_scale(r, 4)
        s = q2_scale(z8_imag(a1), mpq(-1, 2))
        log_coef = q2_scale(z8_real(a1), 2)
        out.append((r, s, log_coef))
    return tuple(out)


def cdt_c(k: int) -> Z8:
    """c_k = -i*sqrt(2) * (-sqrt(2)(1+i))^k = -(zeta + zeta^3) * (-2 zeta)^k in Q(zeta_8)."""
    unit = z8_zeta_pow(k)
    scal = mpq(-2) ** k
    minus_delta: Z8 = (mpq(0), mpq(-1), mpq(0), mpq(-1))
    return z8_scale(z8_mul(minus_delta, unit), scal)


@lru_cache(maxsize=None)
def bridge_identity_exact(k_max: int = K_MAX) -> dict[str, Any]:
    """Exact check of  c_k * r_k = b_k  and  c_k * s_k = -(i/2) * a_k  in Q(zeta_8), k <= k_max.

    Together with J_k = r_k + s_k*pi (exact antiderivative, log coefficient zero) these two
    identities are  c_k * J_k = b_k - (i*pi/2) * a_k.
    """
    sys_ = cdt_system(k_max)
    js = j_exact_partial_fractions(k_max)
    zero = q2()
    rows = []
    for k in range(k_max + 1):
        r, s, log_coef = js[k]
        c = cdt_c(k)
        ok_b = z8_mul(c, z8_from_q2(r)) == z8_from_gq(sys_["b"][k])
        ok_a = z8_mul(c, z8_from_q2(s)) == z8_from_gq(sys_["a"][k] * GQ(0, mpq(-1, 2)))
        rows.append({"k": k, "log_coefficient_zero": log_coef == zero, "c_r_equals_b": ok_b,
                     "c_s_equals_minus_i_a_over_2": ok_a})
    return {
        "k_max": k_max,
        "all_log_coefficients_zero": all(r["log_coefficient_zero"] for r in rows),
        "all_c_r_equal_b": all(r["c_r_equals_b"] for r in rows),
        "all_c_s_equal_minus_i_a_over_2": all(r["c_s_equals_minus_i_a_over_2"] for r in rows),
        "rows": rows,
    }


def j_recurrence_exact(k_max: int = K_MAX) -> bool:
    """2(k+1) J_{k+1} + sqrt(2)(2k+1) J_k - k J_{k-1} = 0 for 1 <= k < k_max, exactly, and J_1 = 1 - pi/4."""
    js = j_exact_partial_fractions(k_max)
    root2: Q2 = q2(0, 1)
    for part in (0, 1):
        for k in range(1, k_max):
            lhs = q2_add(q2_scale(js[k + 1][part], 2 * (k + 1)),
                         q2_sub(q2_scale(q2_mul(root2, js[k][part]), 2 * k + 1), q2_scale(js[k - 1][part], k)))
            if lhs != q2():
                return False
    return (js[0][0] == q2() and js[0][1] == q2(0, mpq(1, 4)) and js[1][0] == q2(1) and js[1][1] == q2(mpq(-1, 4)))


# ---- interval arithmetic helpers -------------------------------------------------------------
@contextmanager
def working_precision(dps: int) -> Any:
    """Set the interval precision (and a slightly larger mp precision) and restore both on exit."""
    old_mp, old_iv = mp.mp.dps, iv.dps
    mp.mp.dps = dps + 20
    iv.dps = dps
    try:
        yield
    finally:
        mp.mp.dps = old_mp
        iv.dps = old_iv


def iv_rat(x: Any) -> Any:
    """Outward-rounded enclosure of a rational (mpq, Fraction or int)."""
    x = mpq(x)
    return iv.mpf(int(x.numerator)) / iv.mpf(int(x.denominator))


def iv_q2(a: Q2) -> Any:
    return iv_rat(a[0]) + iv_rat(a[1]) * iv.sqrt(2)


def iv_ends(x: Any) -> tuple[Any, Any]:
    """Endpoints of an interval as mp.mpf (exact when mp.prec >= iv.prec)."""
    return mp.mpf(x.a), mp.mpf(x.b)


def iv_overlap(x: Any, y: Any) -> bool:
    return bool(x.a <= y.b and y.a <= x.b)


def _raw_to_fraction(raw: tuple[Any, Any, Any, Any]) -> Fraction:
    sign, man, exp, _ = raw
    v = Fraction(int(man)) * (Fraction(2) ** int(exp))
    return -v if sign else v


def _decimal_round(x: Fraction, digits: int, up: bool) -> str:
    """x rounded down (or up) to `digits` significant decimal digits, in scientific notation."""
    if x == 0:
        return "0"
    neg = x < 0
    ax = -x if neg else x
    e = len(str(ax.numerator)) - len(str(ax.denominator))
    while ax >= Fraction(10) ** (e + 1):
        e += 1
    while ax < Fraction(10) ** e:
        e -= 1
    scaled = ax * Fraction(10) ** (digits - 1 - e)
    n = scaled.numerator // scaled.denominator
    if (up != neg) and n * scaled.denominator != scaled.numerator:
        n += 1
    ds = str(n)
    if len(ds) > digits:  # rounding up produced a carry
        ds = ds[:digits]
        e += 1
    body = ds[0] + ("." + ds[1:] if digits > 1 else "")
    return ("-" if neg else "") + body + "e" + str(e)


def iv_str(x: Any, digits: int = 30) -> list[str]:
    """[lower, upper] as decimal strings, rounded outward to `digits` significant digits."""
    lo, hi = x._mpi_
    return [_decimal_round(_raw_to_fraction(lo), digits, up=False),
            _decimal_round(_raw_to_fraction(hi), digits, up=True)]


def rel_width_log10(x: Any) -> float:
    """log10 of (width / |midpoint|) of a positive interval; -inf for a point."""
    lo, hi = iv_ends(x)
    if hi == lo:
        return float("-inf")
    return float(mp.log10((hi - lo) / abs((hi + lo) / 2)))


def j_closed_form_iv(k: int) -> Any:
    """Enclosure of r_k + s_k*pi at the current iv precision (method P: exact antiderivative)."""
    r, s, _ = j_exact_partial_fractions(K_MAX)[k]
    return iv_q2(r) + iv_q2(s) * iv.pi


def j_series_iv(k: int) -> Any:
    """Enclosure of J_k by a positive series with a geometric tail bound (method S).

    Substituting s = t/(t^2 + sqrt(2) t + 1) and then s = l*(1 - v^2), l = 1 - 1/sqrt(2):
        J_k = 2 int_0^l s^k ds / sqrt(1 - 2 sqrt(2) s - 2 s^2)
            = 2 l^(k+1/2) int_0^1 (1 - v^2)^k (1 - l v^2/2)^(-1/2) dv
            = 2 l^(k+1/2) sum_{m>=0} T_m,
        T_0 = 4^k k!^2/(2k+1)!,   T_m/T_{m-1} = (l/4)(2m-1)^2 / (m (2m+2k+1)) < l/2.
    All terms are positive, so the sum lies in [S_M, S_M + T_M/(1 - l/2)].
    """
    ell = 1 - 1 / iv.sqrt(2)
    term = iv_rat(mpq(mpz(4) ** k * mpz(math.factorial(k)) ** 2, mpz(math.factorial(2 * k + 1))))
    total = iv.mpf(0)
    n_terms = int(iv.dps / 0.83) + 12
    for m in range(n_terms):
        total = total + term
        term = term * ell * ((2 * m + 1) ** 2) / (4 * (m + 1) * (2 * m + 2 * k + 3))
    tail = term / (1 - ell / 2)
    lo, _ = iv_ends(total)
    _, hi = iv_ends(total + tail)
    return 2 * ell ** k * iv.sqrt(ell) * iv.mpf([lo, hi])


def j_gaussian_iv(k: int) -> Any:
    """Enclosure of (b_k - (i*pi/2) a_k) / c_k as a complex interval (method G: the arithmetic side)."""
    sys_ = cdt_system(K_MAX)
    a, b = sys_["a"][k], sys_["b"][k]
    half_pi = iv.pi / 2
    # b - (i pi/2) a = (b.re + (pi/2) a.im) + i (b.im - (pi/2) a.re)
    num = iv.mpc(iv_rat(b.re) + half_pi * iv_rat(a.im), iv_rat(b.im) - half_pi * iv_rat(a.re))
    root2 = iv.sqrt(2)
    lam = iv.mpc(-root2, -root2)  # -sqrt(2)(1+i)
    c = iv.mpc(0, -root2) * lam ** k
    return num / c


@lru_cache(maxsize=None)
def linear_form_certificates(k_max: int = K_MAX) -> dict[str, Any]:
    """Three enclosures of J_k for every k <= k_max, pairwise overlap, widths and positivity."""
    with working_precision(WORK_DPS):
        return _linear_form_certificates(k_max)


def _linear_form_certificates(k_max: int) -> dict[str, Any]:
    rows = []
    for k in range(k_max + 1):
        p = j_closed_form_iv(k)
        s = j_series_iv(k)
        g = j_gaussian_iv(k)
        g_re, g_im = g.real, g.imag
        im_lo, im_hi = iv_ends(g_im)
        p_lo, _ = iv_ends(p)
        rows.append({
            "k": k,
            "J_iv": iv_str(s, REPORT_DPS),
            "overlap_antiderivative_series": iv_overlap(p, s),
            "overlap_series_gaussian": iv_overlap(s, g_re),
            "overlap_antiderivative_gaussian": iv_overlap(p, g_re),
            "gaussian_imaginary_part_contains_zero": bool(im_lo <= 0 <= im_hi),
            "gaussian_imaginary_part_log10_bound": float(mp.log10(max(abs(im_lo), abs(im_hi)) + mp.mpf(10) ** -400)),
            "positive": bool(p_lo > 0),
            "rel_width_log10": {"antiderivative": rel_width_log10(p), "series": rel_width_log10(s),
                                "gaussian": rel_width_log10(g_re)},
        })
    worst = max(max(r["rel_width_log10"].values()) for r in rows)
    return {
        "k_max": k_max,
        "report_digits": REPORT_DPS,
        "working_digits": WORK_DPS,
        "all_three_overlap": all(r["overlap_antiderivative_series"] and r["overlap_series_gaussian"]
                                 and r["overlap_antiderivative_gaussian"] for r in rows),
        "all_positive": all(r["positive"] for r in rows),
        "all_imaginary_parts_contain_zero": all(r["gaussian_imaginary_part_contains_zero"] for r in rows),
        "worst_rel_width_log10": worst,
        "rows": rows,
    }


# =============================================================================================
# 3. Hankel determinants: positivity by two algorithms, rates, and the explicit upper bounds
# =============================================================================================
def ldl_pivots(entries: Sequence[Any], n_max: int) -> list[Any]:
    """Pivots h_0..h_n of Gaussian elimination without pivoting on the Hankel matrix (entries[i+j]).

    det(entries[i+j])_{0<=i,j<=n} = h_0 * ... * h_n, and all pivots positive is positive definiteness.
    """
    size = n_max + 1
    m = [[entries[i + j] for j in range(size)] for i in range(size)]
    pivots = []
    for c in range(size):
        p = m[c][c]
        pivots.append(p)
        for r in range(c + 1, size):
            f = m[c][r] / p
            row_c = m[c]
            row_r = m[r]
            for cc in range(r, size):
                row_r[cc] = row_r[cc] - f * row_c[cc]
    return pivots


def chebyshev_algorithm(moments: Sequence[Any], n_max: int) -> tuple[list[Any], list[Any], list[Any]]:
    """Squared norms h_k of the monic orthogonal polynomials and their Jacobi coefficients, from moments.

    sigma_{k,l} = int p_k(s) s^l dmu,  p_{k+1} = (s - alpha_k) p_k - beta_k p_{k-1}:
        sigma_{k+1,l} = sigma_{k,l+1} - alpha_k sigma_{k,l} - beta_k sigma_{k-1,l},
        h_k = sigma_{k,k},  alpha_k = sigma_{k,k+1}/sigma_{k,k} - sigma_{k-1,k}/sigma_{k-1,k-1},
        beta_k = sigma_{k,k}/sigma_{k-1,k-1}.
    An O(n^2) recursion on the moment sequence, independent of the O(n^3) elimination above.
    """
    prev2: list[Any] | None = None
    prev1: list[Any] = list(moments[: 2 * n_max + 1])
    hs = [prev1[0]]
    alpha = prev1[1] / prev1[0] if n_max >= 1 else None
    beta = prev1[0]
    alphas = [alpha]
    betas = [beta]
    for k in range(1, n_max + 1):
        cur: list[Any] = [None] * (2 * n_max + 1)
        for ell in range(k, 2 * n_max - k + 1):
            v = prev1[ell + 1] - alpha * prev1[ell]
            if prev2 is not None:
                v = v - beta * prev2[ell]
            cur[ell] = v
        hs.append(cur[k])
        beta = cur[k] / prev1[k - 1]
        alpha = cur[k + 1] / cur[k] - prev1[k] / prev1[k - 1] if k < n_max else None
        alphas.append(alpha)
        betas.append(beta)
        prev2, prev1 = prev1, cur
    return hs, alphas, betas


def iv_complex_det(rows: list[list[Any]]) -> Any:
    """Determinant of a complex interval matrix by elimination without pivoting."""
    m = [r[:] for r in rows]
    n = len(m)
    det = iv.mpc(1, 0)
    for c in range(n):
        p = m[c][c]
        det = det * p
        for r in range(c + 1, n):
            f = m[r][c] / p
            for cc in range(c + 1, n):
                m[r][cc] = m[r][cc] - f * m[c][cc]
    return det


def hankel_det1_exact_polynomial() -> dict[str, Any]:
    """det(J_{i+j})_{i,j<=1} = J_0 J_2 - J_1^2 = (pi^2 + 2 pi - 16)/16, exactly, from J_k = r_k + s_k pi."""
    (r0, s0, _), (r1, s1, _), (r2, s2, _) = j_exact_partial_fractions(K_MAX)[:3]
    c2 = q2_sub(q2_mul(s0, s2), q2_mul(s1, s1))
    c1 = q2_sub(q2_add(q2_mul(r0, s2), q2_mul(r2, s0)), q2_scale(q2_mul(r1, s1), 2))
    c0 = q2_sub(q2_mul(r0, r2), q2_mul(r1, r1))
    return {
        "coefficients_of_1_pi_pi2": [q2_str(c0), q2_str(c1), q2_str(c2)],
        "equals_(pi^2+2pi-16)/16": (c0, c1, c2) == (q2(-1), q2(mpq(1, 8)), q2(mpq(1, 16))),
        "positivity_is_equivalent_to": "pi > sqrt(17) - 1 = 3.1231...",
    }


@lru_cache(maxsize=None)
def hankel_certificates(n_max: int = N_HANKEL) -> dict[str, Any]:
    """Certified pivots, determinants and rates of the Hankel matrices (J_{i+j}) for n <= n_max."""
    with working_precision(DET_DPS):
        return _hankel_certificates(n_max)


def _hankel_certificates(n_max: int) -> dict[str, Any]:
    closed = [j_closed_form_iv(k) for k in range(2 * n_max + 1)]
    series = [j_series_iv(k) for k in range(2 * n_max + 1)]
    piv_ldl = ldl_pivots(closed, n_max)
    piv_che, alphas, betas = chebyshev_algorithm(series, n_max)
    root2 = iv.sqrt(2)
    ell = 1 - 1 / root2
    cap = ell / 4
    j0 = iv.pi * root2 / 4
    log_rate_j = iv.log(4 * (2 + root2))
    log_rate_h = iv.log(4 + 2 * root2)
    # Szego limit of h_n / (l/4)^(2n): 2 pi sqrt(l) / sqrt(3/2 + 1/(2 sqrt 2) + sqrt(2 + sqrt 2)).
    szego = 2 * iv.pi * iv.sqrt(ell) / iv.sqrt(iv.mpf(3) / 2 + 1 / (2 * root2) + iv.sqrt(2 + root2))
    rows = []
    log_det_j = iv.mpf(0)
    log_det_h_list = []
    all_overlap = True
    all_positive = True
    cheb_bound_ok = True
    for n in range(n_max + 1):
        h1, h2 = piv_ldl[n], piv_che[n]
        overlap = iv_overlap(h1, h2)
        positive = bool(h1.a > 0 and h2.a > 0)
        all_overlap &= overlap
        all_positive &= positive
        log_det_j = log_det_j + iv.log(h1)
        log_det_h = log_det_j + (n + 1) * iv.log(root2) + n * (n + 1) * iv.log(2)
        log_det_h_list.append(log_det_h)
        # pivot bound from the monic Chebyshev polynomial: h_0 = J_0, h_k <= 4 J_0 (l/4)^(2k)
        bound = j0 if n == 0 else 4 * j0 * cap ** (2 * n)
        ok = bool(h1.b <= bound.b) if n == 0 else bool(h1.b < bound.a)
        cheb_bound_ok &= ok
        ratio = h1 / (cap ** (2 * n))
        row = {
            "n": n,
            "pivot_iv": iv_str(h1, 30),
            "two_algorithms_overlap": overlap,
            "pivot_positive": positive,
            "pivot_rel_width_log10": max(rel_width_log10(h1), rel_width_log10(h2)),
            "log_det_J_iv": iv_str(log_det_j, 25),
            "log_abs_det_H_iv": iv_str(log_det_h, 25),
            "pivot_over_cap_pow_2n": float(mp.mpf(ratio.a)),
            "chebyshev_pivot_bound_holds": ok,
        }
        if n >= 1:
            row["minus_log_det_J_over_n(n+1)"] = float(mp.mpf((-log_det_j / (n * (n + 1))).a))
            row["minus_log_abs_det_H_over_n(n+1)"] = float(mp.mpf((-log_det_h / (n * (n + 1))).a))
        rows.append(row)
    # complex check: det(H_{i+j}) from the Gaussian side against the unit * scale * det(J_{i+j})
    complex_rows = []
    for n in range(0, 7):
        h = [j_gaussian_iv(k) * iv.mpc(0, -root2) * iv.mpc(-root2, -root2) ** k for k in range(2 * n + 1)]
        det_h = iv_complex_det([[h[i + j] for j in range(n + 1)] for i in range(n + 1)])
        det_j = iv.mpf(1)
        for k in range(n + 1):
            det_j = det_j * piv_ldl[k]
        pred = iv.mpc(0, -root2) ** (n + 1) * iv.mpc(-root2, -root2) ** (n * (n + 1)) * det_j
        complex_rows.append({"n": n, "det_H_matches_unit_times_scale_times_det_J":
                             iv_overlap(det_h.real, pred.real) and iv_overlap(det_h.imag, pred.imag)})
    last = n_max
    ratio_last = piv_ldl[last] / cap ** (2 * last)
    ratio_prev = piv_ldl[last - 1] / cap ** (2 * (last - 1))
    richardson = last * ratio_last - (last - 1) * ratio_prev
    brief = mp.mpf(BRIEF_RATE_CLAIM)
    return {
        "n_max": n_max,
        "working_digits": DET_DPS,
        "all_pivots_positive": all_positive,
        "two_algorithms_overlap_everywhere": all_overlap,
        "worst_pivot_rel_width_log10": max(r["pivot_rel_width_log10"] for r in rows),
        "chebyshev_pivot_bound_holds_everywhere": cheb_bound_ok,
        "complex_determinant_checks": complex_rows,
        "det1_exact": hankel_det1_exact_polynomial(),
        "jacobi_limits": {
            "alpha_last": float(mp.mpf(alphas[n_max - 1].a)), "alpha_limit_l_over_2": float(mp.mpf((ell / 2).a)),
            "beta_last": float(mp.mpf(betas[n_max].a)), "beta_limit_(l/4)^2": float(mp.mpf((cap * cap).a)),
        },
        "rates": {
            "log_4(2+sqrt2)_raw_J_rate_iv": iv_str(log_rate_j, 40),
            "log_(4+2sqrt2)_normalised_H_rate_iv": iv_str(log_rate_h, 40),
            "brief_printed_value": BRIEF_RATE_CLAIM,
            "brief_value_minus_log_(4+2sqrt2)": float(brief - mp.mpf(log_rate_h.a)),
            "brief_value_matches_either_rate_to_6_digits": bool(
                abs(brief - mp.mpf(log_rate_h.a)) < mp.mpf(10) ** -6 or abs(brief - mp.mpf(log_rate_j.a)) < mp.mpf(10) ** -6),
            "observed_J_rate_at_n_max": rows[n_max]["minus_log_det_J_over_n(n+1)"],
            "observed_H_rate_at_n_max": rows[n_max]["minus_log_abs_det_H_over_n(n+1)"],
        },
        "szego": {
            "predicted_limit_of_pivot_over_cap_pow_2n_iv": iv_str(szego, 20),
            "observed_at_n_max": float(mp.mpf(ratio_last.a)),
            "richardson_extrapolation_from_last_two": float(mp.mpf(richardson.a)),
            "status": "classical asymptotic (Szego); quoted, not certified here",
        },
        "rows": rows,
        "_log_abs_det_H": log_det_h_list,  # interval objects for the closure analysis (not serialised)
    }


# =============================================================================================
# 4. The closure inequality under pi = p/q, per route and per lcm bound
# =============================================================================================
ROUTES = ("determinant", "chebyshev_gram", "chebyshev_entry_hadamard", "chebyshev_row_hadamard", "raw_hadamard")
LEAN_LCM_CONST = 2 ** 12 * 3 ** 7  # chebSubThreeConst of PiTower.Verified.ChebyshevSubThreeLcm
LEAN_BASE = "149/50 x 2^12*3^7"
# name -> (B, C): the bound lcm(1..k) <= C * B^k.  B = None is the exact lcm.
LCM_BASES: dict[str, tuple[Fraction | None, int]] = {
    "exact_lcm": (None, 1),
    "3": (Fraction(3), 1),  # Hanson 1972
    "303/100": (Fraction(303, 100), 1),
    LEAN_BASE: (Fraction(149, 50), LEAN_LCM_CONST),  # lcmUpto_mul_50_pow_le (Lean kernel, round-5 branch)
    "4": (Fraction(4), 1),  # lcmUpto_le_four_pow (Lean kernel)
}
CLOSURE_Q = (1, 7, 113, 33102, 10 ** 6, 10 ** 12, 10 ** 24)
CLOSED_FORM_CAP = 400  # largest n examined for the closed-form routes


CLOSURE_DPS = 50


class ClosureModel:
    """log of (2q)^(n+1) * Den_n * Bound_n for each route and each bound on lcm(1..k).

    Den_n = prod_{i=0}^{n} d_{n+i} clears the Hankel determinant of H_k = b_k - (i p/(2q)) a_k
    row by row (2 q d_k H_k is a Gaussian integer and d_j divides d_k for j <= k).
    With d_k <= C * B^k, Den_n <= C^(n+1) * B^(3n(n+1)/2).
    Routes (upper bounds for |det(H_{i+j})_{0<=i,j<=n}|, H-normalisation; S_0 = 1, S_i = 2 (l/4)^i are the
    sup norms on [0, l] of the monic Chebyshev polynomials, l = 1 - 1/sqrt 2):
      determinant               the certified determinant itself (n <= N_HANKEL)
      chebyshev_gram            (pi/2)^(n+1) 4^n (4+2 sqrt 2)^(-n(n+1))
                                [det of a Gram matrix <= product of its diagonal, monic Chebyshev basis]
      chebyshev_entry_hadamard  the same times (n+1)^((n+1)/2)
                                [entry bound + Hadamard after two-sided scaling of the Chebyshev-basis matrix]
      chebyshev_row_hadamard    (sqrt 2 J_0)^(n+1) 2^(n(n+1)) prod_i S_i (sum_j S_j^2)^((n+1)/2)
                                [row-norm Hadamard on the unscaled Chebyshev-basis matrix with |G_ij| <= J_0 S_i S_j:
                                 the shape of hankel_det_le_hadamard_monic; it keeps half of the exponent]
      raw_hadamard              (n+1)^((n+1)/2) (pi/2)^(n+1) (1 + 1/sqrt 2)^(-n(n+1))
                                [entry bound |H_k| <= (pi/2) |beta|^-k + Hadamard, no change of basis]
    Every stored quantity is an interval; a threshold is reported only when the upper end is negative.
    """

    def __init__(self) -> None:
        cert = hankel_certificates(N_HANKEL)
        with working_precision(CLOSURE_DPS):
            root2 = iv.sqrt(2)
            self.log_rate_h = iv.log(4 + 2 * root2)
            self.log_beta = iv.log(1 + 1 / root2)
            log_half_pi = iv.log(iv.pi / 2)
            log4 = iv.log(4)
            log2 = iv.log(2)
            cap = (1 - 1 / root2) / 4
            self.log_row_rate = -iv.log(cap) / 2 - log2  # rate of the row-norm Hadamard route per n(n+1)
            log_s = [iv.mpf(0)] + [log2 + i * iv.log(cap) for i in range(1, CLOSED_FORM_CAP + 1)]
            s_sq = [iv.mpf(1)]
            for i in range(1, CLOSED_FORM_CAP + 1):
                s_sq.append(s_sq[-1] + 4 * cap ** (2 * i))
            log_s_prefix = [iv.mpf(0)]
            for i in range(1, CLOSED_FORM_CAP + 1):
                log_s_prefix.append(log_s_prefix[-1] + log_s[i])
            d = lcm_table(2 * CLOSED_FORM_CAP)
            prefix = [iv.mpf(0)]
            for k in range(1, 2 * CLOSED_FORM_CAP + 1):
                prefix.append(prefix[-1] + iv.log(iv.mpf(d[k])))
            log_det_h = [+x for x in cert["_log_abs_det_H"]]  # unary plus re-rounds outward
            # c[(route, base)][n] = log(Den_n) + log(Bound_n)
            self._c: dict[tuple[str, str], list[Any]] = {}
            for name, (base, const) in LCM_BASES.items():
                log_base = None if base is None else iv.log(iv_rat(base))
                log_const = iv.log(iv.mpf(const))
                for route in ROUTES:
                    n_cap = N_HANKEL if route == "determinant" else CLOSED_FORM_CAP
                    vals = []
                    for n in range(n_cap + 1):
                        if base is None:
                            log_den = prefix[2 * n] - (prefix[n - 1] if n >= 1 else iv.mpf(0))
                        else:
                            log_den = (n + 1) * log_const + iv.mpf(3 * n * (n + 1)) / 2 * log_base
                        gram = (n + 1) * log_half_pi + n * log4 - n * (n + 1) * self.log_rate_h
                        hadamard = iv.mpf(n + 1) / 2 * iv.log(iv.mpf(n + 1))
                        if route == "determinant":
                            bound = log_det_h[n]
                        elif route == "chebyshev_gram":
                            bound = gram
                        elif route == "chebyshev_entry_hadamard":
                            bound = gram + hadamard
                        elif route == "chebyshev_row_hadamard":
                            bound = ((n + 1) * log_half_pi + n * (n + 1) * log2 + log_s_prefix[n]
                                     + iv.mpf(n + 1) / 2 * iv.log(s_sq[n]))
                        else:
                            bound = hadamard + (n + 1) * log_half_pi - n * (n + 1) * self.log_beta
                        vals.append(log_den + bound)
                    self._c[(route, name)] = vals

    def cap(self, route: str) -> int:
        return N_HANKEL if route == "determinant" else CLOSED_FORM_CAP

    def phi(self, n: int, q: int, route: str, base_name: str) -> Any:
        """Enclosure of log( (2q)^(n+1) * Den_n * Bound_n )."""
        with working_precision(CLOSURE_DPS):
            return (n + 1) * iv.log(iv.mpf(2 * q)) + self._c[(route, base_name)][n]

    def threshold(self, q: int, route: str, base_name: str) -> dict[str, Any]:
        """Least n with a certified  (2q)^(n+1) Den_n Bound_n < 1, and whether it persists up to the cap."""
        cap = self.cap(route)
        with working_precision(CLOSURE_DPS):
            log2q = iv.log(iv.mpf(2 * q))
            c = self._c[(route, base_name)]
            below = [bool(((n + 1) * log2q + c[n]).b < 0) for n in range(cap + 1)]
        first = next((n for n in range(cap + 1) if below[n]), None)
        if first is None:
            return {"n0": None, "examined_up_to": cap}
        last = min(cap, first + 200)
        return {"n0": first, "examined_up_to": cap,
                "stays_below_one_up_to": last if all(below[first:last + 1]) else None}

    def q_max(self, n: int, route: str, base_name: str) -> int | None:
        """Largest q with a certified (2q)^(n+1) Den_n Bound_n < 1 at this single n (None if ambiguous)."""
        with working_precision(CLOSURE_DPS):
            x = iv.exp(-self._c[(route, base_name)][n] / (n + 1)) / 2
            lo, hi = iv_ends(x)
            f_lo, f_hi = int(mp.floor(lo)), int(mp.floor(hi))
            if f_lo != f_hi or lo == f_lo:
                return None
            return f_lo


@lru_cache(maxsize=None)
def closure_model() -> ClosureModel:
    return ClosureModel()


@lru_cache(maxsize=None)
def closure_analysis() -> dict[str, Any]:
    model = closure_model()
    table: dict[str, Any] = {}
    for route in ROUTES:
        table[route] = {}
        for name in LCM_BASES:
            table[route][name] = {str(q): model.threshold(q, route, name) for q in CLOSURE_Q}
    single_n = {}
    for n in (5, 12, 15, 30):
        single_n[str(n)] = {
            "determinant_exact_lcm": model.q_max(n, "determinant", "exact_lcm"),
            "determinant_base_3": model.q_max(n, "determinant", "3"),
            "chebyshev_gram_base_3": model.q_max(n, "chebyshev_gram", "3"),
        }
    with working_precision(CLOSURE_DPS):
        crit = iv.exp(iv.mpf(2) / 3 * model.log_rate_h)  # (4 + 2 sqrt 2)^(2/3)
        kappa = {}
        closed_form = {}
        for name, (base, const) in LCM_BASES.items():
            if base is None:
                continue
            k = model.log_rate_h - iv.mpf(3) / 2 * iv.log(iv_rat(base))
            kappa[name] = {"kappa_iv": iv_str(k, 15), "positive": bool(k.a > 0), "negative": bool(k.b < 0)}
            if not k.a > 0:
                continue
            # closed form  n >= log(4 pi q C)/kappa  for the Gram route with d_k <= C B^k
            rows = {}
            for q in CLOSURE_Q:
                n_cf = int(mp.ceil(mp.mpf((iv.log(4 * iv.pi * q * const) / k).b)))
                least = table["chebyshev_gram"][name][str(q)]["n0"]
                rows[str(q)] = {"ceil_log(4 pi q C)/kappa": n_cf, "least_n_of_the_route": least,
                                "closed_form_is_sufficient": least is not None and n_cf >= least}
            closed_form[name] = rows
        rates = {
            "log_(4+2sqrt2)": iv_str(model.log_rate_h, 20),
            "log_(1+1/sqrt2)_raw_hadamard": iv_str(model.log_beta, 20),
            "three_halves_log_3": iv_str(iv.mpf(3) / 2 * iv.log(3), 20),
            "three_halves": "1.5 (prime number theorem rate of the clearing factor)",
            "raw_hadamard_rate_below_three_halves": bool(model.log_beta.b < 1.5),
            "chebyshev_row_hadamard_rate_(1/2)log(4/l)-log2": iv_str(model.log_row_rate, 20),
            "row_hadamard_rate_below_three_halves": bool(model.log_row_rate.b < 1.5),
        }
        crit_str = iv_str(crit, 20)
        at_200 = model._c[("chebyshev_gram", LEAN_BASE)][200] + 201 * iv.log(2)
        lean_at_200 = iv_str(at_200, 12)
    # raw Hadamard on the actual matrix: product of the Euclidean row norms of (H_{i+j}), exact lcm, q = 1
    with working_precision(WORK_DPS):
        abs_h = [iv.sqrt(2) * iv.mpf(2) ** k * j_closed_form_iv(k) for k in range(2 * N_HANKEL + 1)]
        d = lcm_table(2 * N_HANKEL)
        raw_never = True
        raw_min = None
        for n in range(N_HANKEL + 1):
            log_rows = iv.mpf(0)
            log_den = iv.mpf(0)
            for i in range(n + 1):
                acc = iv.mpf(0)
                for j in range(n + 1):
                    acc = acc + abs_h[i + j] * abs_h[i + j]
                log_rows = log_rows + iv.log(acc) / 2
                log_den = log_den + iv.log(iv.mpf(d[n + i]))
            val = (n + 1) * iv.log(2) + log_den + log_rows
            raw_never &= bool(val.a > 0)
            v = float(mp.mpf(val.a))
            raw_min = v if raw_min is None else min(raw_min, v)
    base4_never = all(model.phi(n, 1, "determinant", "4").a > 0 for n in range(N_HANKEL + 1))
    return {
        "clearing_factor": "prod_{i=0}^{n} lcm(1..n+i), exponent 3n(n+1)/2 for lcm(1..k) <= B^k",
        "critical_lcm_base_(4+2sqrt2)^(2/3)_iv": crit_str,
        "kappa_per_base": kappa,
        "rates": rates,
        "thresholds_n0(q)": table,
        "closed_form_n0": closed_form,
        "largest_q_excluded_by_a_single_n": single_n,
        "no_single_n0": "for fixed n the inequality (2q)^(n+1) Den_n |det H_n| < 1 fails for every q > q_max(n)",
        "raw_hadamard_on_actual_matrix": {"q": 1, "lcm": "exact", "never_below_one_for_n_le": N_HANKEL if raw_never else None,
                                          "min_log_value": raw_min},
        "base_4_never_closes_for_n_le": N_HANKEL if base4_never else None,
        "lean_bound_149/50_gram_route_log_value_at_n_200_q_1_iv": lean_at_200,
        "moment_measure": moment_measure_report(),
    }


def moment_measure_report() -> dict[str, Any]:
    """J_k = int_0^l s^k dmu(s): the density of mu is unbounded at s = l.

    dmu = w(s) ds with w(s) = 2/sqrt(1 - 2 sqrt(2) s - 2 s^2) = 2/sqrt(2 (l - s)(l' + s)), l' = 1 + 1/sqrt 2.
    At s = l - 10^(-2j) the density exceeds 10^j, so w is not continuous on [0, l].  In the variable t of
    the definition, J_k = int_0^1 phi(t)^k omega(t) dt with phi = t/(t^2 + sqrt(2) t + 1) strictly
    increasing and omega = 2/(t^2 + sqrt(2) t + 1) continuous and positive on [0, 1]; phi'(1) = 0 is the
    source of the endpoint singularity.
    """
    with working_precision(60):
        root2 = iv.sqrt(2)
        ell = 1 - 1 / root2
        rows = []
        unbounded = True
        for j in (1, 2, 4, 8):
            s_pt = ell - iv.mpf(10) ** (-2 * j)
            dens = 2 / iv.sqrt(1 - 2 * root2 * s_pt - 2 * s_pt * s_pt)
            ok = bool(dens.a > iv.mpf(10) ** j)
            unbounded &= ok
            rows.append({"l_minus_s": f"1e-{2 * j}", "density_exceeds": f"1e{j}", "certified": ok})
        # phi(t)^k * omega(t) = 2 t^k / (t^2 + sqrt(2) t + 1)^(k+1): exact identity, sampled in intervals
        t = iv.mpf(3) / 7
        qv = t * t + root2 * t + 1
        phi, omega = t / qv, 2 / qv
        pull_ok = all(iv_overlap(phi ** k * omega, 2 * t ** k / qv ** (k + 1)) for k in (0, 3, 10))
        dphi_at_1 = (1 - iv.mpf(1)) / (2 + root2) ** 2
    return {
        "density": "w(s) = 2/sqrt(2 (l - s)(l' + s)),  l = 1 - 1/sqrt 2,  l' = 1 + 1/sqrt 2",
        "density_unbounded_at_l": unbounded,
        "rows": rows,
        "pullback_form": "J_k = int_0^1 phi(t)^k omega(t) dt,  phi = t/(t^2+sqrt(2)t+1),  omega = 2/(t^2+sqrt(2)t+1)",
        "pullback_integrand_identity_sampled": pull_ok,
        "phi_prime_at_1_is_zero": bool(dphi_at_1.a == 0 and dphi_at_1.b == 0),
        "consequence": "a positivity lemma stated for M_ij = int_a^b w(t) t^(i+j) dt with w continuous on [a, b] "
                       "does not apply to (J_{i+j}) in the variable s; the Gram matrix of the functions phi^i "
                       "against the continuous weight omega on [0, 1] is the same matrix",
    }


# =============================================================================================
# 5. O3: rational decoys.  Exact Gaussian-integer determinants by fraction-free elimination
# =============================================================================================
GInt = tuple[int, int]


def _gi_mul(a: GInt, b: GInt) -> GInt:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _gi_sub(a: GInt, b: GInt) -> GInt:
    return (a[0] - b[0], a[1] - b[1])


def _gi_div_exact(a: GInt, b: GInt) -> GInt:
    n = b[0] * b[0] + b[1] * b[1]
    re = a[0] * b[0] + a[1] * b[1]
    im = a[1] * b[0] - a[0] * b[1]
    if re % n or im % n:
        raise ArithmeticError("inexact Gaussian division in fraction-free elimination")
    return (re // n, im // n)


def gaussian_integer_det(rows: list[list[GInt]]) -> GInt:
    """Bareiss determinant over Z[i] (row swaps when a pivot vanishes)."""
    m = [r[:] for r in rows]
    n = len(m)
    sign = 1
    prev: GInt = (1, 0)
    for k in range(n - 1):
        if m[k][k] == (0, 0):
            swap = next((r for r in range(k + 1, n) if m[r][k] != (0, 0)), None)
            if swap is None:
                return (0, 0)
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = _gi_div_exact(_gi_sub(_gi_mul(m[i][j], m[k][k]), _gi_mul(m[i][k], m[k][j])), prev)
        prev = m[k][k]
    out = m[n - 1][n - 1]
    return (sign * out[0], sign * out[1])


def decoy_cleared_determinant(eta_num: GInt, eta_den: int, n: int) -> GInt:
    """Z_n = eta_den^(n+1) * prod_{i<=n} d_{n+i} * det(b_{i+j} - eta * a_{i+j}),  eta = eta_num/eta_den.

    Z_n is a Gaussian integer for every Gaussian rational eta.  For pi = p/q take eta = i p/(2q).
    """
    sys_ = cdt_system(K_MAX)
    d = lcm_table(K_MAX)
    rows = []
    for i in range(n + 1):
        row = []
        scale = d[n + i]
        for j in range(n + 1):
            a, b = sys_["a"][i + j], sys_["b"][i + j]
            # eta_den * d * b - eta_num * d * a
            v = b * (eta_den * scale) - GQ(eta_num[0], eta_num[1]) * a * scale
            assert v.is_integral()
            row.append((int(v.re), int(v.im)))
        rows.append(row)
    return gaussian_integer_det(rows)


DECOYS: tuple[dict[str, Any], ...] = (
    {"name": "pi = 3", "eta_num": (0, 3), "eta_den": 2, "pi_decoy": "3", "q": 1},
    {"name": "pi = 22/7  (same decoy as eta = 11i/7)", "eta_num": (0, 22), "eta_den": 14, "pi_decoy": "22/7", "q": 7},
    {"name": "pi = 355/113", "eta_num": (0, 355), "eta_den": 226, "pi_decoy": "355/113", "q": 113},
    {"name": "eta = 11i/7 + 1/5  (not on the imaginary axis)", "eta_num": (7, 55), "eta_den": 35, "pi_decoy": None, "q": None},
)


@lru_cache(maxsize=None)
def decoy_report() -> dict[str, Any]:
    """Every rational decoy gives an exact nonzero Gaussian integer: no certificate 0 < |Z_n| < 1."""
    model = closure_model()
    out = []
    for dec in DECOYS:
        q = dec["q"]
        n0 = model.threshold(q, "determinant", "exact_lcm")["n0"] if q is not None else None
        n_check = n0 if n0 is not None else 8
        rows = []
        accepted = False
        for n in range(n_check + 1):
            z = decoy_cleared_determinant(dec["eta_num"], dec["eta_den"], n)
            norm = z[0] * z[0] + z[1] * z[1]
            row: dict[str, Any] = {"n": n, "Z_is_zero": norm == 0, "norm_ge_1": norm >= 1,
                                   "log10_abs_Z": (0.5 * math.log10(norm)) if norm else None}
            if q is not None:
                phi = model.phi(n, q, "determinant", "exact_lcm")
                with working_precision(CLOSURE_DPS):
                    row["true_pi_log_value_upper"] = float(mp.mpf(phi.b))
                row["true_pi_certified_below_one"] = bool(phi.b < 0)
            accepted |= (0 < norm < 1)
            rows.append(row)
        residual = None
        if dec["pi_decoy"] is not None:
            with working_precision(CLOSURE_DPS):
                diff = iv.pi - iv_rat(Fraction(dec["pi_decoy"]))
                lo, hi = iv_ends(diff)
                residual = {"abs_pi_minus_decoy_over_2_lower": float(min(abs(lo), abs(hi)) / 2),
                            "identity_fails_at_k0": bool(lo > 0 or hi < 0)}
        out.append({
            "name": dec["name"], "eta": f"({dec['eta_num'][0]} + {dec['eta_num'][1]}i)/{dec['eta_den']}",
            "n0_for_true_pi_at_this_q": n0,
            "certificate_0_lt_absZ_lt_1_found": accepted,
            "all_Z_nonzero_gaussian_integers": all(r["norm_ge_1"] for r in rows),
            "linear_form_identity_residual": residual,
            "rows": rows,
        })
    return {
        "rule": "a candidate constant is certified irrational only by an n with 0 < |Z_n| < 1; "
                "the rate margin does not depend on the constant and is never used to accept or reject",
        "all_decoys_rejected": all(not d["certificate_0_lt_absZ_lt_1_found"] for d in out),
        "decoys": out,
    }


# =============================================================================================
# 6. Hanson (1972): lcm(1..n) < 3^n through the Sylvester sequence, and the closed tuples
# =============================================================================================
def sylvester(count: int) -> list[int]:
    """a_1 = 2, a_{k+1} = a_k^2 - a_k + 1 = 1 + a_1 a_2 ... a_k:  2, 3, 7, 43, 1807, 3263443, ..."""
    out = [2]
    while len(out) < count:
        out.append(out[-1] * out[-1] - out[-1] + 1)
    return out[:count]


def sylvester_identities(count: int = 7) -> dict[str, Any]:
    a = sylvester(count + 1)
    prod_ok = all(a[k] == 1 + math.prod(a[:k]) for k in range(1, count + 1))
    sum_ok = all(sum(Fraction(1, v) for v in a[:k]) == 1 - Fraction(1, a[k] - 1) for k in range(1, count + 1))
    return {"first_terms": a[:6], "a_{k+1}_equals_1_plus_product": prod_ok,
            "sum_of_reciprocals_equals_1_minus_1/(a_{k+1}-1)": sum_ok}


def closed_tuple(k: int) -> tuple[int, ...]:
    """(a_1, ..., a_k, a_{k+1} - 1): reciprocals sum to exactly 1.  k = 3 gives (2, 3, 7, 42)."""
    a = sylvester(k + 1)
    return tuple(a[:k]) + (a[k] - 1,)


def chi(tup: Sequence[int], m: int) -> int:
    """chi(m) = m - sum_a floor(m/a)."""
    return m - sum(m // a for a in tup)


def _iv_root_bracket(value: int, n: int, scale: int = 10 ** 5) -> tuple[int, int]:
    """Integers (m, m+1) with (m/scale)^n <= value < ((m+1)/scale)^n."""
    m = int(gmpy2.iroot(mpz(value) * mpz(scale) ** n, n)[0])
    return m, m + 1


@lru_cache(maxsize=None)
def hanson_audit(n_max: int = LCM_RANGE) -> dict[str, Any]:
    """Exact check of Hanson's lemmas for 1 <= n <= n_max.

    C(n) = n! / prod_i floor(n/a_i)!   (a_i the Sylvester sequence),
    C(n)/C(n-1) = n / prod_{a_i | n} (n/a_i).
    Lemma 1 (floor inequality):  sum_i floor(m/a_i) <= m - 1 for every integer m >= 1.
    Lemma 2:  lcm(1..n) divides C(n).      Theorem:  C(n) < 3^n, hence lcm(1..n) < 3^n.
    """
    a = [v for v in sylvester(8) if v <= n_max]
    c = mpz(1)
    lcm_cur = mpz(1)
    pow3 = mpz(1)
    integer_ok = True
    divides_ok = True
    c_lt_ok = True
    lcm_lt_ok = True
    floor_ok = True
    best_c = (0.0, 0)
    best_l = (0.0, 0)
    c_at: dict[int, int] = {}
    log_c: list[float] = [0.0]
    for n in range(1, n_max + 1):
        den = 1
        for v in a:
            if n % v == 0:
                den *= n // v
        num = c * n
        if num % den:
            integer_ok = False
        c = num // den
        lcm_cur = lcm_cur * n // math.gcd(int(lcm_cur), n)
        pow3 *= 3
        divides_ok &= (c % lcm_cur == 0)
        c_lt_ok &= (c < pow3)
        lcm_lt_ok &= (lcm_cur < pow3)
        floor_ok &= (sum(n // v for v in a) <= n - 1)
        lc = math.log(int(c))  # Python's integer logarithm: independent of any global precision
        log_c.append(lc)
        if lc / n > best_c[0]:
            best_c = (lc / n, n)
            c_at[n] = int(c)
        ll = math.log(int(lcm_cur))
        if ll / n > best_l[0]:
            best_l = (ll / n, n)
    n_star = best_c[1]
    m_lo, m_hi = _iv_root_bracket(c_at[n_star], n_star)
    # every C(n) is below (m_hi / 10^5)^n: exact, with incremental powers
    c2 = mpz(1)
    p_hi = mpz(1)
    p_sc = mpz(1)
    global_ok = True
    for n in range(1, n_max + 1):
        den = 1
        for v in a:
            if n % v == 0:
                den *= n // v
        c2 = c2 * n // den
        p_hi *= m_hi
        p_sc *= 10 ** 5
        global_ok &= (c2 * p_sc < p_hi)
    # Hanson's Lemmas 3-4 in one formula (our reading of the scan), for a_k <= n < a_{k+1}:
    #   C(n) < n^(n/(a_{k+1}-1)) * prod_{i<=k} a_i^(n/a_i) * prod_{i<=k} (e n/a_i)^((a_i-1)/a_i)
    syl = sylvester(8)
    upper_ok = True
    last_fail = 0
    log3 = math.log(3.0)
    for n in range(2, n_max + 1):
        k = sum(1 for v in syl if v <= n)
        log_u = n / (syl[k] - 1) * math.log(n)
        for v in syl[:k]:
            log_u += n * math.log(v) / v + (v - 1) / v * (1 + math.log(n) - math.log(v))
        upper_ok &= (log_c[n] < log_u - 1e-9)
        if log_u >= n * log3:
            last_fail = n
    return {
        "n_max": n_max,
        "C(n)_is_an_integer": integer_ok,
        "lemma_1_floor_inequality": floor_ok,
        "lemma_2_lcm_divides_C(n)": divides_ok,
        "C(n)_lt_3^n": c_lt_ok,
        "lcm_lt_3^n": lcm_lt_ok,
        "tight_spot": {"n": n_star, "C(n)^(1/n)_between": [m_lo / 10 ** 5, m_hi / 10 ** 5],
                       "every_C(n)^(1/n)_below_upper_end": global_ok},
        "largest_lcm^(1/n)": {"n": best_l[1], "value": math.exp(best_l[0])},
        "explicit_upper_bound": {
            "formula": "C(n) < n^(n/(a_{k+1}-1)) prod_{i<=k} a_i^(n/a_i) (e n/a_i)^((a_i-1)/a_i),  a_k <= n < a_{k+1}",
            "holds_for_2_le_n_le_n_max": upper_ok,
            "last_n_where_the_bound_is_not_below_3^n": last_fail,
            "status": "reconstructed from Hanson's Lemmas 3 and 4 (scan); checked in floating point against the exact C(n)",
        },
    }


@lru_cache(maxsize=None)
def lcm_below_three_pow(n_max: int = 20000) -> dict[str, Any]:
    """Exact check of lcm(1..n) < 3^n for every 1 <= n <= n_max."""
    lcm_cur = mpz(1)
    pow3 = mpz(1)
    ok = True
    for n in range(1, n_max + 1):
        lcm_cur = lcm_cur * n // math.gcd(int(lcm_cur), n)
        pow3 *= 3
        ok &= (lcm_cur < pow3)
    return {"n_max": n_max, "lcm_lt_3^n": ok}


LCM_TARGETS: tuple[Fraction, ...] = (Fraction(3), Fraction(303, 100), Fraction(16, 5), Fraction(33, 10), Fraction(7, 2))


@lru_cache(maxsize=None)
def closed_tuple_audit(k: int, n_max: int = LCM_RANGE) -> dict[str, Any]:
    """The closed tuple T_k = (a_1..a_k, P), P = a_1...a_k, and M_k(n) = n!/prod_{a in T_k} floor(n/a)!.

    chi(m) = m - sum_a floor(m/a) has period P, chi(0) = 0 and chi(m) >= 1 for 1 <= m < P, so
    (Legendre)   lcm(1..n) divides lcm(1..floor(n/P)) * M_k(n).
    M_k(n) = n!/(n - chi(n))! times a multinomial coefficient with weights 1/a (sum 1), so
    (multinomial)   M_k(n) <= n^chi(n) * prod_a a^floor(n/a) <= n^chi_max * c_k^n,  c_k = prod_a a^(1/a).
    Iterating gives lcm(1..n) <= n^(O(log n)) * rate^n with rate = c_k^(P/(P-1)).
    """
    tup = closed_tuple(k)
    big_p = tup[-1]
    assert sum(Fraction(1, v) for v in tup) == 1 and all(big_p % v == 0 for v in tup)
    period = [chi(tup, m) for m in range(big_p)]
    chi_max = max(period)
    lcms = lcm_table(n_max)
    m_cur = mpz(1)
    weights = mpz(1)
    integer_ok = True
    recursive_ok = True
    multinomial_ok = True
    first_direct_fail = None
    for n in range(1, n_max + 1):
        den = 1
        w_step = 1
        for v in tup:
            if n % v == 0:
                den *= n // v
                w_step *= v
        num = m_cur * n
        if num % den:
            integer_ok = False
        m_cur = num // den
        weights *= w_step
        if (lcms[n // big_p] * m_cur) % lcms[n]:
            recursive_ok = False
        if first_direct_fail is None and m_cur % lcms[n]:
            first_direct_fail = n
        if m_cur > mpz(n) ** period[n % big_p] * weights:
            multinomial_ok = False
    big_k = math.prod(v ** (big_p // v) for v in tup)  # c_k^P, an integer
    log_c = sum(math.log(v) / v for v in tup)
    rate = math.exp(log_c * big_p / (big_p - 1))
    targets = []
    for rho in LCM_TARGETS:
        below = big_k * rho.denominator ** (big_p - 1) < rho.numerator ** (big_p - 1)  # rate < rho, exact
        row: dict[str, Any] = {"target": str(rho), "rate_below_target_exact": below}
        if below:
            row.update(_absorption_threshold(chi_max, log_c, big_p, rho))
        targets.append(row)
    return {
        "tuple": list(tup), "period": big_p, "reciprocals_sum_to_one": True,
        "chi_zero_at_0_and_ge_1_on_1..P-1": period[0] == 0 and min(period[1:]) >= 1,
        "chi_max": chi_max,
        "n_max": n_max,
        "M(n)_is_an_integer": integer_ok,
        "lcm(n)_divides_lcm(n//P)*M(n)": recursive_ok,
        "first_n_where_lcm(n)_does_not_divide_M(n)": first_direct_fail,
        "weighted_multinomial_M(n)_le_n^chi(n)*prod_a^floor(n/a)": multinomial_ok,
        "c_k": math.exp(log_c),
        "rate_c_k^(P/(P-1))": rate,
        "c_k^P_exact": str(big_k) if big_p <= 42 else f"integer with {len(str(big_k))} digits",
        "targets": targets,
    }


def _absorption_threshold(chi_max: int, log_c: float, big_p: int, rho: Fraction) -> dict[str, Any]:
    """Least n* with  n^chi_max * c^n <= rho^(n(P-1)/P)  for every n >= n*.

    With theta = rho^((P-1)/P)/c > 1 the condition is chi_max*log(n) <= n*log(theta); the left
    side grows slower, so it holds from the larger root on.  If lcm(1..m) <= rho^m for m < n*
    then lcm(1..n) <= lcm(1..floor(n/P)) M(n) <= rho^(n/P) n^chi_max c^n <= rho^n for all n.
    """
    log_theta = math.log(rho) * (big_p - 1) / big_p - log_c
    turning = chi_max / log_theta
    lo, hi = max(2, int(turning)), max(4, int(turning) * 2)
    def ok(n: int) -> bool:
        return chi_max * math.log(n) <= n * log_theta
    while not ok(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid) and mid >= turning:
            hi = mid
        else:
            lo = mid
    n_star = hi
    with working_precision(40):
        lt = iv.log(iv_rat(rho)) * (big_p - 1) / big_p - sum(
            (iv.log(iv.mpf(v)) / v for v in closed_tuple_from_period(big_p)), iv.mpf(0))
        g_at = n_star * lt - chi_max * iv.log(iv.mpf(n_star))
        g_before = (n_star - 1) * lt - chi_max * iv.log(iv.mpf(n_star - 1))
        certified = bool(g_at.a >= 0 and g_before.b < 0 and n_star - 1 >= (chi_max / lt).b)
    return {"theta": math.exp(log_theta), "n_star": n_star, "n_star_certified": certified}


def closed_tuple_from_period(big_p: int) -> tuple[int, ...]:
    for k in range(1, 7):
        t = closed_tuple(k)
        if t[-1] == big_p:
            return t
    raise ValueError(big_p)


@lru_cache(maxsize=None)
def lcm_audit() -> dict[str, Any]:
    cheb_ok = (2 ** 14 * 3 ** 9 * 5 ** 5) ** 6 * 100 ** 150 < 303 ** 150
    c3 = math.exp(sum(math.log(v) / v for v in (2, 3, 7, 42)))
    with working_precision(40):
        c3_iv = iv.exp(sum((iv.log(iv.mpf(v)) / v for v in (2, 3, 7, 42)), iv.mpf(0)))
        hanson_w = iv.exp(sum((iv.log(iv.mpf(v)) / v for v in sylvester(9)), iv.mpf(0)))
        c3_str = iv_str(c3_iv, 20)
        w_lower = iv_str(hanson_w, 12)[0]
    tuples = {str(k): closed_tuple_audit(k) for k in (1, 2, 3, 4)}
    return {
        "sylvester": sylvester_identities(),
        "hanson": hanson_audit(),
        "lcm_lt_3^n_exact_range": lcm_below_three_pow(),
        "closed_tuples": tuples,
        "constants": {
            "2^(1/2)*3^(1/3)*7^(1/7)*42^(1/42)_iv": c3_str,
            "brief_printed_value": BRIEF_MULTINOMIAL_CLAIM,
            "brief_value_matches_to_3_digits": abs(c3 - float(BRIEF_MULTINOMIAL_CLAIM)) < 5e-4,
            "hanson_constant_prod_a_i^(1/a_i)_first_9_terms_lower": w_lower,
            "hanson_printed_bound": "w < 2.952",
            "chebyshev_(2,3,5;30)_rate": math.exp(1.2 * (math.log(2) / 2 + math.log(3) / 3 + math.log(5) / 5 - math.log(30) / 30)),
            "(2^14*3^9*5^5)^6_lt_(303/100)^150": cheb_ok,
        },
        "needed_lcm_bases": {"pi_hankel_route": "(4+2 sqrt 2)^(2/3) = 3.5992...", "zeta(2)": "3.3302 (quoted from the Top-10 note)",
                             "zeta(3)": "3.2387 (quoted from the Top-10 note)"},
    }


# =============================================================================================
# 7. Auxiliary polynomials in the tower functions: exact chain data, multiplicity, true negatives
# =============================================================================================
# Sparse polynomials with Gaussian-integer coefficients: {exponent tuple: (re, im)}.
Poly = dict[tuple[int, ...], tuple[int, int]]


def poly_const(nvars: int, re: int = 1, im: int = 0) -> Poly:
    return {(0,) * nvars: (re, im)} if (re or im) else {}


def poly_var(nvars: int, idx: int) -> Poly:
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): (1, 0)}


def poly_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for e, (re, im) in b.items():
        r0, i0 = out.get(e, (0, 0))
        r1, i1 = r0 + re, i0 + im
        if r1 or i1:
            out[e] = (r1, i1)
        else:
            out.pop(e, None)
    return out


def poly_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for e1, (r1, i1) in a.items():
        for e2, (r2, i2) in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            r0, i0 = out.get(e, (0, 0))
            out[e] = (r0 + r1 * r2 - i1 * i2, i0 + r1 * i2 + i1 * r2)
    return {e: c for e, c in out.items() if c != (0, 0)}


def poly_degree(a: Poly) -> int:
    return max((sum(e) for e in a), default=0)


def poly_derive(a: Poly, dvars: Sequence[Poly]) -> Poly:
    """Derivative of a polynomial in functions whose derivatives are the polynomials dvars."""
    out: Poly = {}
    for e, c in a.items():
        for idx, k in enumerate(e):
            if k == 0:
                continue
            lowered = list(e)
            lowered[idx] -= 1
            term = poly_mul({tuple(lowered): (c[0] * k, c[1] * k)}, dvars[idx])
            out = poly_add(out, term)
    return out


# u-chart: variables (u, g1, g2, g3, g4, g5) with u = log z,
#   g1 = e^u = z,  g2 = z^z = exp(u g1),  g3 = ^3z = exp(u g2),  g4 = ^4z = exp(u g3),  g5 = e^(iz) = exp(i g1).
U_NAMES = ("u", "z = e^u", "z^z", "^3z", "^4z", "e^(iz)")


@lru_cache(maxsize=None)
def tower_chain_u() -> tuple[Poly, ...]:
    """Derivatives d/du of (u, g1, ..., g5) as polynomials in (u, g1, ..., g5)."""
    n = 6
    u, g1, g2, g3, g4, g5 = (poly_var(n, i) for i in range(n))
    d_u = poly_const(n)
    d_g1 = g1
    d_g2 = poly_mul(g2, poly_add(g1, poly_mul(u, d_g1)))  # g2 * (u g1)'
    d_g3 = poly_mul(g3, poly_add(g2, poly_mul(u, d_g2)))
    d_g4 = poly_mul(g4, poly_add(g3, poly_mul(u, d_g3)))
    d_g5 = poly_mul(poly_const(n, 0, 1), poly_mul(g1, g5))
    return (d_u, d_g1, d_g2, d_g3, d_g4, d_g5)


@lru_cache(maxsize=None)
def tower_chain_z() -> tuple[Poly, ...]:
    """Derivatives d/dz of (z, 1/z, log z, z^z, ^3z, ^4z, e^(iz)) as polynomials in these seven."""
    n = 7
    z, f1, f2, f3, f4, f5, f6 = (poly_var(n, i) for i in range(n))
    one = poly_const(n)
    d_f1 = poly_mul(poly_const(n, -1), poly_mul(f1, f1))
    d_f2 = f1
    d_f3 = poly_mul(f3, poly_add(f2, one))  # (z log z)' = log z + 1
    d_f4 = poly_mul(f4, poly_add(poly_mul(d_f3, f2), poly_mul(f3, f1)))
    d_f5 = poly_mul(f5, poly_add(poly_mul(d_f4, f2), poly_mul(f4, f1)))
    d_f6 = poly_mul(poly_const(n, 0, 1), f6)
    return (one, d_f1, d_f2, d_f3, d_f4, d_f5, d_f6)


def _tower_values_u(u: Any) -> list[Any]:
    g1 = mp.exp(u)
    g2 = mp.exp(u * g1)
    g3 = mp.exp(u * g2)
    g4 = mp.exp(u * g3)
    g5 = mp.exp(1j * g1)
    return [u, g1, g2, g3, g4, g5]


def _poly_eval(a: Poly, vals: Sequence[Any]) -> Any:
    total = 0
    for e, (re, im) in a.items():
        term = mp.mpc(re, im)
        for v, k in zip(vals, e):
            if k:
                term = term * v ** k
        total = total + term
    return total


def chain_numeric_check() -> dict[str, Any]:
    """The chain formulas against numerical differentiation at one test point (a sanity check, 25 digits)."""
    old = mp.mp.dps
    mp.mp.dps = 40
    try:
        u0 = mp.mpc("0.3", "0.2")
        vals = _tower_values_u(u0)
        worst = mp.mpf(0)
        for idx, d_poly in enumerate(tower_chain_u()):
            num = mp.diff(lambda t, i=idx: _tower_values_u(t)[i], u0)
            ref = _poly_eval(d_poly, vals)
            worst = max(worst, abs(num - ref) / (1 + abs(ref)))
        return {"test_point": "u = 0.3 + 0.2i", "max_relative_defect": float(worst), "agrees": bool(worst < mp.mpf(10) ** -25)}
    finally:
        mp.mp.dps = old


def gabrielov_khovanskii_bound(n_vars: int, order: int, alpha: int, betas: Sequence[int]) -> int:
    """M(n, r, alpha, beta_1..beta_n) = 2^(r(r-1)/2) beta_1...beta_n (min(n,r) alpha + sum beta_i - n + 1)^r.

    Khovanskii's bound for the number of non-degenerate solutions of n Pfaffian equations in n
    variables (chain of order r and degree alpha, functions of degrees beta_i), and by Gabrielov's
    theorem also a bound for the multiplicity of any solution, over R or C
    (Gabrielov-Vorobjov 2004, Theorems 3.1 and 4.3, formula (3.1)).
    """
    if len(betas) != n_vars:
        raise ValueError("one degree per equation")
    return 2 ** (order * (order - 1) // 2) * math.prod(betas) * (min(n_vars, order) * alpha + sum(betas) - n_vars + 1) ** order


def exp_polynomial_max_multiplicity(beta: int) -> dict[str, Any]:
    """Exact largest order of vanishing at 0 of a nonzero P(x, e^x) with deg P <= beta.

    The N = (beta+1)(beta+2)/2 functions x^a e^(kx), a + k <= beta, have Taylor coefficients
    [x^n] = k^(n-a)/(n-a)!.  The N x N matrix of the first N coefficients is nonsingular (exact
    determinant), so no nonzero combination vanishes to order N and some combination vanishes to
    order N - 1.
    """
    funcs = [(a, k) for k in range(beta + 1) for a in range(beta + 1 - k)]
    size = len(funcs)
    rows = []
    for n in range(size):
        row = []
        for a, k in funcs:
            if n < a:
                row.append(Fraction(0))
            else:
                row.append(Fraction(k ** (n - a) if (k or n == a) else 0, math.factorial(n - a)))
        rows.append(row)
    # exact rank by fraction elimination
    m = [r[:] for r in rows]
    rank = 0
    for col in range(size):
        piv = next((r for r in range(rank, size) if m[r][col] != 0), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        pv = m[rank][col]
        for r in range(rank + 1, size):
            if m[r][col] != 0:
                f = m[r][col] / pv
                m[r] = [x - f * y for x, y in zip(m[r], m[rank])]
        rank += 1
    return {"beta": beta, "functions": size, "taylor_matrix_nonsingular": rank == size,
            "exact_max_multiplicity": size - 1, "gabrielov_bound": gabrielov_khovanskii_bound(1, 1, 1, [beta])}


def tower_jet_polys(max_order: int) -> list[list[Poly]]:
    """jets[j][s] = d^s/du^s of the j-th generator (u, g1, ..., g5) as a polynomial in the generators."""
    chain = tower_chain_u()
    out = []
    for idx in range(6):
        cur = poly_var(6, idx)
        col = [cur]
        for _ in range(max_order):
            cur = poly_derive(cur, chain)
            col.append(cur)
        out.append(col)
    return out


def period_point_jets(max_order: int = 4) -> dict[str, Any]:
    """True negative.  At u_k = 2*pi*i*k:  z = z^z = ^3z = ^4z = 1, so every u-derivative of
    (u, z, z^z, ^3z, ^4z) at u_k is a polynomial in u_k with integer coefficients.

    Five algebraically independent entire functions, with all jets in Z[2 pi i k], a subring of the
    field Q(pi i) of transcendence degree 1, at infinitely many points forming the group 2 pi i Z.
    """
    jets = tower_jet_polys(max_order)
    rows = {}
    all_integer = True
    for idx in range(5):  # u, g1, g2, g3, g4  (g5 = e^(iz) takes the value e^i there and is excluded)
        polys = []
        for s in range(max_order + 1):
            p = jets[idx][s]
            assert all(e[5] == 0 for e in p)
            coeffs: dict[int, int] = {}
            for e, (re, im) in p.items():
                all_integer &= (im == 0)
                coeffs[e[0]] = coeffs.get(e[0], 0) + re  # g1 = g2 = g3 = g4 = 1
            polys.append([coeffs.get(k, 0) for k in range(max(coeffs, default=0) + 1)])
        rows[U_NAMES[idx]] = polys
    old = mp.mp.dps
    mp.mp.dps = 50
    try:
        defect = max(abs(v - 1) for k in (1, -1, 2) for v in _tower_values_u(2j * mp.pi * k)[1:5])
        numeric_ok = bool(defect < mp.mpf(10) ** -40)
    finally:
        mp.mp.dps = old
    return {
        "points": "u_k = 2 pi i k, k in Z (z = 1 on every sheet of the logarithm)",
        "values": "z = z^z = ^3z = ^4z = 1, log z = u_k",
        "jets_as_integer_polynomials_in_u_k": rows,
        "all_coefficients_are_integers": all_integer,
        "numeric_check_values_equal_1": numeric_ok,
        "field": "Q(pi i), transcendence degree 1",
        "functions": 5, "points_available": "infinitely many",
        "algebraic_independence": "assumed (standard growth argument; LLM-audited, not certified here)",
        "consequence": "a count that uses only the number of functions, the number of points and the size of "
                       "the value field would call this configuration impossible; it exists, so growth order "
                       "is a necessary hypothesis",
    }


def _jet_matrix_nonsingular(vals: Sequence[Any], gens: Sequence[int], strip_g4: bool) -> tuple[bool, float | None]:
    """Certified nonvanishing of det( d^s/du^s f_j )_{s, j} for f = (1, generators in `gens`), by complex
    interval elimination.  `vals` are enclosures of (u, g1, ..., g5) at the point.  With strip_g4 the
    common factor g4 of the ^4z column is divided out (needed at pi, where ^4 pi cannot be evaluated)."""
    size = len(gens) + 1
    jets = tower_jet_polys(size - 1)

    def ev(p: Poly, strip: bool) -> Any:
        total = iv.mpc(0, 0)
        for e, (re, im) in p.items():
            if strip:
                assert e[4] == 1
            term = iv.mpc(re, im)
            for idx, k in enumerate(e):
                if k and not (strip and idx == 4):
                    term = term * vals[idx] ** k
            total = total + term
        return total

    rows = []
    for s in range(size):
        row = [iv.mpc(1 if s == 0 else 0, 0)]
        for idx in gens:
            row.append(ev(jets[idx][s], strip_g4 and idx == 4))
        rows.append(row)
    for c in range(size):  # a nonzero column scaling does not change nonvanishing
        scale = max(float(mp.mpf(abs(rows[r][c].real).b)) + float(mp.mpf(abs(rows[r][c].imag).b)) for r in range(size))
        sc = iv.mpf(scale)
        for r in range(size):
            rows[r][c] = rows[r][c] / sc
    log10_abs = 0.0
    for c in range(size):  # elimination, pivoting on the largest certified modulus
        best = None
        best_val = 0.0
        for r in range(c, size):
            lo = float(mp.mpf(abs(rows[r][c]).a))
            if lo > best_val:
                best_val, best = lo, r
        if best is None:
            return False, None
        rows[c], rows[best] = rows[best], rows[c]
        log10_abs += math.log10(best_val)
        for r in range(c + 1, size):
            f = rows[r][c] / rows[c][c]
            for cc in range(c + 1, size):
                rows[r][cc] = rows[r][cc] - f * rows[c][cc]
    return True, log10_abs


def tower_d1_exact_multiplicity() -> dict[str, Any]:
    """At degree 1 the largest order of vanishing at u = log(pi) is exactly 6.

    The 7 x 7 matrix of the jets of order 0..6 of (1, u, z, z^z, ^3z, ^4z, e^(iz)) at u = log pi is
    nonsingular.  ^4 pi cannot be evaluated; it is a common factor of the ^4z column and is divided out.
    """
    with working_precision(120):
        big_l = iv.log(iv.pi)
        w2 = iv.exp(iv.pi * big_l)
        w3 = iv.exp(w2 * big_l)
        vals = [iv.mpc(big_l, 0), iv.mpc(+iv.pi, 0), iv.mpc(w2, 0), iv.mpc(w3, 0), iv.mpc(1, 0), iv.mpc(-1, 0)]
        nonzero, log10_abs = _jet_matrix_nonsingular(vals, (0, 1, 2, 3, 4, 5), strip_g4=True)
    return {
        "degree": 1, "functions": 7, "jet_matrix_nonsingular_certified": nonzero,
        "log10_abs_det_of_column_scaled_matrix_lower": log10_abs,
        "exact_max_multiplicity": 6 if nonzero else None,
        "gabrielov_bound_u_chart": gabrielov_khovanskii_bound(1, 5, 7, [1]),
    }


def super_root_decoy_invariance(decoy_name: str = "fourth_super_root_N10") -> dict[str, Any]:
    """The jets of (u, z, z^z, ^3z, ^4z), without e^(iz), behave at a real fourth super-root t
    (^4 t = N, here N = 10) exactly as at pi: the same integer polynomials, a value field with the same
    four generators, and the same exact multiplicity 5 at degree 1.  At t the statement "^4 t is an
    integer" is true, so no argument built from these jets alone can refute it at pi.
    """
    decoy = next(d for d in get_decoy_suite() if d.name == decoy_name)
    jets = tower_jet_polys(5)
    no_euler = all(e[5] == 0 for idx in range(5) for p in jets[idx] for e in p)
    with working_precision(120):
        with mp.workdps(560):
            v = decoy.value_mpf(530)
            eps = mp.mpf(10) ** -500
            t_lo, t_hi = v - eps, v + eps
        t = iv.mpf([t_lo, t_hi])
        u = iv.log(t)
        g2 = iv.exp(u * t)
        g3 = iv.exp(u * g2)
        g4 = iv.exp(u * g3)
        target = int(decoy.target_integer_N)
        tower_hits_target = bool(g4.a <= target <= g4.b)
        vals_t = [iv.mpc(u, 0), iv.mpc(t, 0), iv.mpc(g2, 0), iv.mpc(g3, 0), iv.mpc(g4, 0), iv.mpc(0, 0)]
        ok_t, _ = _jet_matrix_nonsingular(vals_t, (0, 1, 2, 3, 4), strip_g4=False)
        big_l = iv.log(iv.pi)
        w2 = iv.exp(iv.pi * big_l)
        w3 = iv.exp(w2 * big_l)
        vals_pi = [iv.mpc(big_l, 0), iv.mpc(+iv.pi, 0), iv.mpc(w2, 0), iv.mpc(w3, 0), iv.mpc(1, 0), iv.mpc(0, 0)]
        ok_pi, _ = _jet_matrix_nonsingular(vals_pi, (0, 1, 2, 3, 4), strip_g4=True)
        euler = iv.cos(t) + 1
        euler_broken = bool(euler.a > 0)
    return {
        "decoy": decoy_name, "target_integer": target, "enclosure_of_tet4_contains_target": tower_hits_target,
        "jets_without_e^(iz)_do_not_involve_e^(iz)": no_euler,
        "generators_of_the_value_field": {"at_pi_under_H": ["pi", "log pi", "pi^pi", "^3 pi"],
                                          "at_the_super_root": ["t", "log t", "t^t", "^3 t"]},
        "degree_1_exact_multiplicity_at_pi": 5 if ok_pi else None,
        "degree_1_exact_multiplicity_at_super_root": 5 if ok_t else None,
        "counts_identical": bool(ok_pi and ok_t and no_euler),
        "cos(t)+1_certified_positive_so_e^(it)_is_not_-1": euler_broken,
    }


def finite_point_radius_exponent(orders: Sequence[Fraction | None]) -> Fraction:
    """Largest radius exponent rho* (R = s^rho*) in the finite-point count, by exact linear programming.

    Model.  d functions closed under d/dz; a polynomial of degree D_i = s^delta_i in the i-th one;
    zeros of order s at m points.  Constraints (exponents of s, logarithms dropped):
        sum_i delta_i >= 1           more coefficients than conditions
        delta_i + rho * rho_i <= 1   growth  D_i * R^rho_i  does not exceed  s
        an infinite-order function (rho_i = None) forces rho <= 0
    The Schwarz lemma gains m * rho* * s log s; Cauchy's formula for the s-th derivative costs
    s log s; a value in a number field of degree delta costs delta * s log s in total.
    """
    d = len(orders)
    nv = d + 1  # delta_1..delta_d, rho
    rows: list[list[Fraction | int]] = []
    rhs: list[Fraction | int] = []
    rows.append([-1] * d + [0])
    rhs.append(-1)
    for i, order in enumerate(orders):
        row: list[Fraction | int] = [0] * nv
        row[i] = 1
        if order is None:
            rows.append([0] * d + [1])
            rhs.append(0)
        else:
            row[d] = Fraction(order)
        rows.append(row)
        rhs.append(1)
        neg: list[Fraction | int] = [0] * nv
        neg[i] = -1
        rows.append(neg)
        rhs.append(0)
    rows.append([0] * d + [-1])
    rhs.append(0)
    rows.append([0] * d + [1])  # keep the programme bounded when every order is 0
    rhs.append(10 ** 6)
    best = solve_lp_max([0] * d + [1], rows, rhs)
    if best is None:
        raise ArithmeticError("radius LP infeasible")
    return best


def finite_point_closed_form(orders: Sequence[Fraction | None]) -> Fraction | None:
    """(d - 1)/sum(rho_i) when every order is finite and the sum is positive; 0 with an infinite order."""
    if any(o is None for o in orders):
        return Fraction(0)
    total = sum(Fraction(o) for o in orders)
    return Fraction(len(orders) - 1) / total if total > 0 else None


def schneider_lang_benchmarks() -> dict[str, Any]:
    """O4 gate for the model: it must reproduce  m <= (rho_1 + rho_2)[K:Q]  before it is applied."""
    checks: dict[str, bool] = {}
    grid = [(Fraction(a), Fraction(b)) for a in (0, 1, 2, 3) for b in (1, 2, 3)]
    checks["LP optimum equals 1/(rho_1 + rho_2) for two functions"] = all(
        finite_point_radius_exponent([a, b]) == Fraction(1) / (a + b) for a, b in grid)
    checks["contradiction  <=>  m > (rho_1 + rho_2)[K:Q]  (Schneider-Lang)"] = all(
        (m * finite_point_radius_exponent([a, b]) > deg) == (m > (a + b) * deg)
        for a, b in grid for deg in (1, 2, 3) for m in range(1, 20))
    checks["Hermite-Lindemann: (z, e^z), points k*alpha, any m: contradiction for m > [K:Q]"] = (
        finite_point_radius_exponent([Fraction(0), Fraction(1)]) == 1)
    checks["Gel'fond-Schneider: (e^z, e^(beta z)), contradiction for m > 2[K:Q]"] = (
        finite_point_radius_exponent([Fraction(1), Fraction(1)]) == Fraction(1, 2))
    checks["sharpness: (z, e^f(z)), deg f = rho, the rho roots of f over Q: no contradiction at m = rho"] = all(
        not (rho * finite_point_radius_exponent([Fraction(0), Fraction(rho)]) > 1)
        and ((rho + 1) * finite_point_radius_exponent([Fraction(0), Fraction(rho)]) > 1) for rho in (1, 2, 3, 5))
    checks["true negative: (z, e^z) at the single point 0 over Q is allowed (m = 1 = bound)"] = (
        not (1 * finite_point_radius_exponent([Fraction(0), Fraction(1)]) > 1))
    lp_rows = []
    for orders in ([Fraction(0), Fraction(1)], [Fraction(1), Fraction(1)], [Fraction(0), Fraction(1), Fraction(1)],
                   [Fraction(0), Fraction(1), None], [Fraction(0), Fraction(1), None, None]):
        lp = finite_point_radius_exponent(orders)
        cf = finite_point_closed_form(orders)
        lp_rows.append({"orders": ["inf" if o is None else str(o) for o in orders], "lp": str(lp),
                        "closed_form": str(cf), "agree": lp == cf})
    checks["LP equals the closed form on every listed family"] = all(r["agree"] for r in lp_rows)
    return {"checks": checks, "all_pass": all(checks.values()), "lp_rows": lp_rows}


def tower_count() -> dict[str, Any]:
    """The count for auxiliary polynomials in the tower functions, in both charts."""
    chain_u = tower_chain_u()
    chain_z = tower_chain_z()
    alpha_u = max(poly_degree(p) for p in chain_u[1:])
    alpha_z = max(poly_degree(p) for p in chain_z[1:])
    rows = []
    for deg in (1, 2, 3, 5, 10, 100, 1000):
        monomials = math.comb(deg + 6, 6)
        gk_u = gabrielov_khovanskii_bound(1, 5, alpha_u, [deg])
        gk_z = gabrielov_khovanskii_bound(1, 6, alpha_z, [deg])
        rows.append({"degree": deg, "monomials": monomials, "forced_multiplicity": monomials - 1,
                     "gabrielov_bound_u_chart": gk_u, "gabrielov_bound_z_chart": gk_z,
                     "ratio_u_bound_to_monomials": gk_u / monomials})
    # radius cap in the z-chart: a simply connected domain in C minus {0} containing pi has conformal
    # radius at most 4*pi at pi (Koebe one-quarter theorem); T!/(4 pi)^T > 1 from T_star on.
    with working_precision(60):
        four_pi = 4 * iv.pi
        t_star = None
        log_fact = iv.mpf(0)
        for t in range(1, 200):
            log_fact = log_fact + iv.log(iv.mpf(t))
            v = log_fact - t * iv.log(four_pi)
            if t_star is None and v.a > 0:
                t_star = t
            if t_star is not None and not v.a > 0:
                t_star = None
        big_l = float(mp.mpf(iv.log(iv.pi).a))
    # u-chart: max of |z^z| on |u - log pi| <= R is exp((L+R) e^(L+R)); the Cauchy bound for the
    # T-th derivative, T! * M(R)/R^T, has logarithm log T! - T log R + (L+R) pi e^R.
    gain_rows = []
    for t_exp in (2, 4, 8, 16):
        t_val = 10.0 ** t_exp
        lo, hi = 1e-6, 60.0
        for _ in range(200):  # minimise  -T log R + (L+R) pi e^R  (convex in R)
            mid1 = lo + (hi - lo) / 3
            mid2 = hi - (hi - lo) / 3
            f1 = -t_val * math.log(mid1) + (big_l + mid1) * math.pi * math.exp(mid1)
            f2 = -t_val * math.log(mid2) + (big_l + mid2) * math.pi * math.exp(mid2)
            if f1 < f2:
                hi = mid2
            else:
                lo = mid1
        r_opt = (lo + hi) / 2
        gain = t_val * math.log(r_opt) - (big_l + r_opt) * math.pi * math.exp(r_opt)
        cost = t_val * math.log(t_val) - t_val
        gain_rows.append({"T": f"1e{t_exp}", "best_radius": r_opt, "schwarz_gain_over_T_log_T": gain / (t_val * math.log(t_val)),
                          "log_cauchy_bound_positive": cost - gain > 0})
    # One infinite-order function already forces the radius exponent to 0, so the programme is
    # solved for (u, e^u, z^z, ^3z); the two further generators only add the same constraint.
    orders_u = [Fraction(0), Fraction(1), None, None]
    return {
        "u_chart": {"generators": list(U_NAMES), "chain_order": 5,
                    "derivative_degrees": [poly_degree(p) for p in chain_u[1:]], "alpha": alpha_u,
                    "all_entire": True,
                    "orders": ["0", "1", "inf", "inf", "inf", "inf"],
                    "multiplicity_bound": "2^10 * D * (D + 7)^5", "multiplicity_exponent_in_D": 6},
        "z_chart": {"generators": ["z", "1/z", "log z", "z^z", "^3z", "^4z", "e^(iz)"], "chain_order": 6,
                    "derivative_degrees": [poly_degree(p) for p in chain_z[1:]], "alpha": alpha_z,
                    "multiplicity_bound": "2^15 * D * (D + 6)^6", "multiplicity_exponent_in_D": 7,
                    "branch_point": "z = 0, at distance pi from the point z = pi",
                    "conformal_radius_cap": "4 pi (Koebe)", "first_T_with_T!_gt_(4pi)^T": t_star},
        "independent_functions": 6,
        "algebraic_independence": "assumed (standard growth argument; LLM-audited, not certified here; a sibling Lean target). "
                                  "Certified here: linear independence of the jets at degree 1",
        "parameter_exponent_in_D": 6,
        "multiplicity_is_the_wall": False,
        "limit_ratio_u_bound_to_monomials": 2 ** 10 * 720,
        "rows": rows,
        "single_point_cauchy_balance": {
            "statement": "for R <= T/e, T!/R^T >= 1; for R > T/e, T log R < e R log R < pi (L+R) e^R; "
                         "so T! * max|z^z| / R^T >= 1 for every R > 0 and every T >= 1",
            "rows": gain_rows,
        },
        "radius_exponent_lp": str(finite_point_radius_exponent(orders_u)),
        "schwarz_gain_coefficient_of_s_log_s": "0 for any number of points",
        "exponent_needed_under_H": "more than 5 in Philippon's criterion (value field of transcendence degree 4)",
        "best_exponents_of_the_linear_shapes": {"schneider_(1,1,5)": str(schneider_exponent(1, 1, 5)),
                                                "gelfond_(1,1,5)": str(gelfond_exponent(1, 1, 5))},
    }


def stage_b_gate() -> list[dict[str, Any]]:
    return [
        {"mechanism": "the Pfaffian multiplicity estimate is the missing step", "sound": False, "reward": "0",
         "reason": "Gabrielov's bound in the u-chart is 2^10 D (D+7)^5: exponent 6, the number of functions"},
        {"mechanism": "a count that ignores growth order", "sound": False, "reward": "-inf",
         "reason": "it calls the true negative u in 2 pi i Z impossible"},
        {"mechanism": "jets of z, log z, z^z, ^3z, ^4z at one point, without e^(iz)", "sound": True, "reward": "-inf if it claims a contradiction",
         "reason": "the same polynomials at a real super-root t with ^4 t = N: every step holds and the conclusion is false"},
        {"mechanism": "jets of all six functions at z = pi, growth honoured", "sound": True, "reward": "0",
         "reason": "infinite order in the u-chart, radius at most pi (conformal 4 pi) in the z-chart: "
                   "the Schwarz gain is o(T log T) and Cauchy's T! is not compensated"},
        {"mechanism": "several variables z_1..z_m at the point (pi, ..., pi)", "sound": True, "reward": "0",
         "reason": "the same single point; about T^m conditions buy the same gain T log R"},
    ]


@lru_cache(maxsize=None)
def iterated_exponential_audit() -> dict[str, Any]:
    exp_rows = [exp_polynomial_max_multiplicity(b) for b in (1, 2, 3, 4)]
    gk_benchmarks = {
        "order_0_is_bezout_one_variable": all(gabrielov_khovanskii_bound(1, 0, 1, [b]) == b for b in range(1, 9)),
        "order_0_is_bezout_two_variables": all(gabrielov_khovanskii_bound(2, 0, 1, [a, b]) == a * b for a in (1, 2, 5) for b in (1, 3, 4)),
        "exponential_polynomials": exp_rows,
        "bound_ge_exact_for_exponential_polynomials": all(r["gabrielov_bound"] >= r["exact_max_multiplicity"] and r["taylor_matrix_nonsingular"] for r in exp_rows),
        "bound_sharp_at_degree_1": exp_rows[0]["gabrielov_bound"] == exp_rows[0]["exact_max_multiplicity"],
    }
    return {
        "chain_numeric_check": chain_numeric_check(),
        "gabrielov_benchmarks": gk_benchmarks,
        "tower_count": tower_count(),
        "degree_1_exact_multiplicity": tower_d1_exact_multiplicity(),
        "super_root_decoy_invariance": super_root_decoy_invariance(),
        "true_negative_period_points": period_point_jets(4),
        "schneider_lang_benchmarks": schneider_lang_benchmarks(),
        "stage_b_gate": stage_b_gate(),
        "status": "exact counts and a benchmark-gated model of one method; not a theorem about all proofs",
    }


# =============================================================================================
# 8. Report, contract and command line
# =============================================================================================
O5_CLAIMS_LEDGER: list[dict[str, Any]] = [
    {"id": "W3.H1", "claim": "c_k J_k = b_k - (i pi/2) a_k for k <= 60: exact in Q(zeta_8), and three interval "
                             "enclosures of J_k agree to more than 200 digits",
     "novelty_tag": "numerical", "evidence_class": "certified computation", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.H2", "claim": "a_k = sum_j C(k,j)^2 i^j is a Gaussian integer and lcm(1..k) b_k is a Gaussian integer, "
                             "for every k (closed form and convolution); the identity of W3.H1 for every k "
                             "(common three-term recurrence and two initial values)",
     "novelty_tag": "routine", "evidence_class": "LLM-audited (unrefereed)", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.H3", "claim": "det(J_{i+j})_{0<=i,j<=n} > 0 for n <= 30, by two algorithms on independently computed "
                             "moments; observed rates against log(4(2+sqrt 2)) and log(4+2 sqrt 2)",
     "novelty_tag": "numerical", "evidence_class": "certified computation", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.H4", "claim": "for every n: 0 < det(J_{i+j}) <= J_0^(n+1) 4^n (4(2+sqrt 2))^(-n(n+1)); hence pi = p/q "
                             "is impossible once n >= log(4 pi q)/kappa, kappa = log(4+2 sqrt 2) - (3/2) log B, for any "
                             "bound lcm(1..k) <= B^k with B < (4+2 sqrt 2)^(2/3) = 3.5992...",
     "novelty_tag": "routine", "evidence_class": "LLM-audited (unrefereed)", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.H5", "claim": "threshold tables n_0(q) per route and per lcm bound; a single n excludes only q <= q_max(n) "
                             "(126 at n = 12, 523 at n = 15 with the exact lcm); base 4, the raw Hadamard bound and the row-norm "
                             "Hadamard bound through monic polynomials never close; with lcm <= 2^12 3^7 (149/50)^k the Gram "
                             "route closes from n = 66 (q = 1); rational decoys are rejected by exact Gaussian-integer determinants",
     "novelty_tag": "numerical", "evidence_class": "certified computation", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.L1", "claim": "Hanson's lemmas for n <= 5000 in exact arithmetic (C(n) integer, lcm(1..n) | C(n), C(n) < 3^n, "
                             "largest C(n)^(1/n) in [2.98677, 2.98678) at n = 125); lcm(1..n) < 3^n for n <= 20000",
     "novelty_tag": "numerical", "evidence_class": "certified computation", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.L2", "claim": "closed tuples (2,2), (2,3,6), (2,3,7,42), (2,3,7,43,1806): periodic chi, recursive divisibility "
                             "and the weighted multinomial bound for n <= 5000; exact rate comparisons; absorption thresholds",
     "novelty_tag": "numerical", "evidence_class": "certified computation", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.L3", "claim": "lcm(1..n) <= rho^n for all n from a closed tuple, the two lemmas and base cases n < n*: "
                             "(2,3,7,42) gives rho = 16/5 with n* = 309; (2,3,7,43,1806) gives rho = 3 with n* = 1939",
     "novelty_tag": "routine",  # a paper argument after Hanson 1972; nothing is formalised here
     "evidence_class": "LLM-audited (unrefereed)", "external_human_gate": False, "literature_check": "2026-11-28"},
    {"id": "W3.T1", "claim": "exact Pfaffian chain data of the tower functions in two charts; Gabrielov's multiplicity bound "
                             "2^10 D (D+7)^5 against C(D+6,6) monomials; exact multiplicity 6 at degree 1; jets at 2 pi i Z "
                             "(algebraic independence of the functions is assumed, not certified)",
     "novelty_tag": "numerical", "evidence_class": "certified computation", "external_human_gate": False,
     "literature_check": "2026-11-28"},
    {"id": "W3.T2", "claim": "in the finite-point count the Schwarz gain of any auxiliary polynomial in the tower functions is "
                             "o(T log T) while Cauchy's formula costs T log T: no smallness, hence no bound on the "
                             "transcendence degree, and nothing near the exponent 5 that refuting ^4 pi in Z needs",
     "novelty_tag": "routine", "evidence_class": "LLM-audited (unrefereed)", "external_human_gate": False,
     "literature_check": "2026-11-28"},
]

SOURCES: list[dict[str, str]] = [
    {"key": "CDT25", "ref": "F. Calegari, V. Dimitrov, Y. Tang, Arithmetic holonomy bounds and effective Diophantine "
                            "approximation, arXiv:2510.04156", "read": "not re-read today; the a = i system is taken from "
                            "curriculum_memory/CONFORMAL_HOLONOMY_FABLE.md section 2.1 and rebuilt here from its definition"},
    {"key": "Han72", "ref": "D. Hanson, On the product of the primes, Canad. Math. Bull. 15 (1972), 33-37",
     "read": "read 2026-11-28 (publisher PDF, OCR text layer): Theorem 1, Lemmas 1-5, C(n) < 3^n for n > 1300 from (2.6), "
             "tables for n < 1300; inequality signs in the scan are not reliable"},
    {"key": "GV04", "ref": "A. Gabrielov, N. Vorobjov, Complexity of computations with Pfaffian and Noetherian functions, "
                           "in Normal Forms, Bifurcations and Finiteness Problems in Differential Equations, Kluwer 2004, 211-250",
     "read": "read 2026-11-28 (author's PDF): Definition 2.1, Examples 2.3, Theorem 3.1 with formula (3.1), Theorem 4.3 "
             "(multiplicity, over R or C)"},
    {"key": "Lean", "ref": "PiTower/Verified: ChebyshevSubThreeLcm.lean, HolonomyTaylorAndHankelBridge.lean, "
                           "HadamardDeterminantBound.lean, HolonomyPullbackEngine.lean",
     "read": "statements read 2026-11-29 in the Coordinator checkout at f4e15a9 (round-5 branch); nothing compiled here"},
    {"key": "SL", "ref": "Schneider-Lang theorem: at most (rho_1 + rho_2)[K:Q] points",
     "read": "read 2026-11-28 in the Wikipedia article 'Schneider-Lang theorem' (statement and the examples); "
             "Lang's 1966 book was not opened"},
    {"key": "Sze", "ref": "G. Szego, Orthogonal Polynomials, asymptotics of the leading coefficients",
     "read": "quoted from memory; used only for a consistency check"},
]


def _strip_private(obj: Any) -> Any:
    """Drop keys that start with an underscore (interval objects kept for internal use)."""
    if isinstance(obj, dict):
        return {k: _strip_private(v) for k, v in obj.items() if not str(k).startswith("_")}
    if isinstance(obj, (list, tuple)):
        return [_strip_private(v) for v in obj]
    return obj


def exact_linear_forms(k_show: int = 8) -> list[dict[str, Any]]:
    js = j_exact_partial_fractions(K_MAX)
    sys_ = cdt_system(K_MAX)
    return [{"k": k, "J_k": f"({q2_str(js[k][0])}) + ({q2_str(js[k][1])})*pi",
             "a_k": repr(sys_["a"][k]), "b_k": repr(sys_["b"][k])} for k in range(k_show + 1)]


def build_report() -> dict[str, Any]:
    """Everything the contract and the note quote, as one JSON-serialisable dictionary."""
    t0 = time.perf_counter()
    timings: dict[str, float] = {}

    def timed(name: str, fn: Any) -> Any:
        t = time.perf_counter()
        out = fn()
        timings[name] = round(time.perf_counter() - t, 3)
        return out

    sys_ = timed("cdt_system", cdt_system)
    bridge = timed("bridge_identity_exact", bridge_identity_exact)
    forms = timed("linear_form_certificates", linear_form_certificates)
    hankel = timed("hankel_certificates", hankel_certificates)
    closure = timed("closure_analysis", closure_analysis)
    decoys = timed("decoy_report", decoy_report)
    lcm = timed("lcm_audit", lcm_audit)
    tower = timed("iterated_exponential_audit", iterated_exponential_audit)
    hankel_part = {
        "definition": {
            "J_k": "2 * int_0^1 t^k / (t^2 + sqrt(2) t + 1)^(k+1) dt",
            "identity": "c_k * J_k = b_k - (i pi/2) a_k,  c_k = -i sqrt(2) (-sqrt(2)(1+i))^k,  |c_k| = sqrt(2) 2^k",
            "system": "A = Delta^(-1/2), B = -2x A int A, x = 1 - i, Delta = 1 - 4y + 2xy + x^2 y^2 = 1 - 2(1+i) y - 2i y^2",
            "a_k": "sum_j C(k,j)^2 i^j", "recurrence": "(k+1) c_{k+1} = (1+i)(2k+1) c_k + 2i k c_{k-1} for a_k and (k >= 1) b_k",
            "J_recurrence": "2(k+1) J_{k+1} + sqrt(2)(2k+1) J_k - k J_{k-1} = 0,  J_0 = pi sqrt(2)/4,  J_1 = 1 - pi/4",
            "measure": "J_k = int_0^l s^k dmu(s), dmu = 2 ds / sqrt(1 - 2 sqrt(2) s - 2 s^2) > 0, l = 1 - 1/sqrt(2) = 1/(2 + sqrt 2)",
        },
        "exact_arithmetic": {
            "k_max": K_MAX,
            "a_three_constructions_agree": sys_["a_three_constructions_agree"],
            "b_satisfies_recurrence": sys_["b_satisfies_recurrence"],
            "a_in_Z[i]": sys_["a_integral"],
            "lcm(1..k)*b_k_in_Z[i]": sys_["lcm_times_b_integral"],
            "observation_denominators_of_b_k_are_odd": sys_["den_b_all_odd"],
            "lcm(1..k)/den(b_k)_first_25": sys_["lcm_over_den_b"][:25],
            "antiderivative_log(2+sqrt2)_coefficient_zero": bridge["all_log_coefficients_zero"],
            "c_k*r_k_equals_b_k": bridge["all_c_r_equal_b"],
            "c_k*s_k_equals_-(i/2)a_k": bridge["all_c_s_equal_minus_i_a_over_2"],
            "J_recurrence_exact": j_recurrence_exact(),
            "first_linear_forms": exact_linear_forms(),
        },
        "interval_certificates": forms,
        "hankel": hankel,
        "closure": closure,
        "o3_decoys": decoys,
    }
    corrections = [
        {"brief": "-log(4(2+sqrt 2)) = -1.92181205567...",
         "finding": "log(4(2+sqrt 2)) = 2.6142415384... is the rate of det(J_{i+j}); log(4+2 sqrt 2) = 1.9210943578... is the "
                    "rate of the Z[i]-normalised det(H_{i+j}) that enters the closure; the printed digits match neither"},
        {"brief": "0 < |d_n^(n+1) det| < 1 at a single finite n_0 (12 or 15)",
         "finding": "the clearing factor is prod_{i=0}^{n} d_{n+i} (exponent 3n(n+1)/2, not n(n+1)); the factor (2q)^(n+1) "
                    "makes n grow like log q: n = 12 excludes q <= 126 and n = 15 excludes q <= 523 (exact lcm), 5 and 12 with 3^k"},
        {"brief": "2^(n/2) 3^(n/3) 7^(n/7) 42^(n/42) = (2.90585...)^n",
         "finding": "the base is 2.9439640350...; the (2,3,7,42) recursion gives rate 2.94396^(42/41) = 3.02252..., above 3; "
                    "below 3 needs (2,3,7,43,1806) (2.95349) or the full Sylvester product (2.95172)"},
        {"brief": "Hadamard bound through monic polynomials (hankel_det_le_hadamard_monic, round-5 branch)",
         "finding": "the row-norm form prod_i sum_j (J_0 S_i S_j)^2 keeps half of the exponent: rate (1/2) log(4/l) - log 2 = "
                    "0.61397... per n(n+1) in the Z[i] normalisation, below 3/2, so it never closes; the Gram-diagonal bound "
                    "det G <= prod G_ii (or scaling rows and columns by S_i first) keeps the full rate 1.92109..."},
        {"brief": "hankel_det_pos_of_continuous_pos_weight (round-5 branch) applied to the moments J_k",
         "finding": "J_k = int_0^l s^k w(s) ds has w(s) = 2/sqrt(2(l-s)(l'+s)), unbounded at s = l: the hypothesis "
                    "'w continuous on [a, b]' fails in the variable s; the same matrix is the Gram matrix of phi^i against the "
                    "continuous weight omega on [0, 1] (phi = t/(t^2+sqrt(2)t+1), omega = 2/(t^2+sqrt(2)t+1))"},
        {"brief": "Gabrielov-Khovanskii multiplicity wall for the tower functions",
         "finding": "the bound is 2^10 D (D+7)^5 in the logarithmic chart: exponent 6 equals the number of functions, so the "
                    "multiplicity estimate is available and is not the obstruction; growth order is"},
    ]
    report = {
        "report_id": "r5_wave3_hankel_blueprint",
        "deliverable_id": "R5.W3-hankel-lcm-iterated-exp",
        "round": 5,
        "schema_version": "5.0-r5-wave3",
        "agent": "fable52-r5-wave3-hankel-iterated-exp",
        "model": "claude-fable-5-2",
        "created_at": datetime.now(timezone.utc).isoformat(),
        "generated_by": "python -m prm_search.wave3_holonomy_hankel_blueprint --write-contract",
        "breakthrough_claimed": False,
        "new_mathematics_claimed": False,
        "evidence_class": "certified computation (numbers); LLM-audited (unrefereed) (for-all-n statements and the method model)",
        "precision": {"reported_digits": REPORT_DPS, "working_digits_linear_forms": WORK_DPS,
                      "working_digits_hankel": DET_DPS, "working_digits_closure": CLOSURE_DPS},
        "o5_claims_ledger": O5_CLAIMS_LEDGER,
        "corrections_to_the_brief": corrections,
        "hankel_blueprint": hankel_part,
        "lcm_audit": lcm,
        "iterated_exponential_audit": tower,
        "sources": SOURCES,
        "timings_seconds": timings,
        "runtime_seconds": round(time.perf_counter() - t0, 3),
    }
    return _strip_private(report)


VOLATILE_KEYS = ("created_at", "timings_seconds", "runtime_seconds")


def stable_view(report: dict[str, Any]) -> dict[str, Any]:
    """The report without the fields that change from run to run."""
    return {k: v for k, v in report.items() if k not in VOLATILE_KEYS}


def write_contract(path: Path = CONTRACT_PATH, report: dict[str, Any] | None = None) -> Path:
    if report is None:
        report = build_report()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(report, indent=1, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    return path


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--write-contract", action="store_true", help=f"write {CONTRACT_PATH.name}")
    args = parser.parse_args(argv)
    report = build_report()
    h = report["hankel_blueprint"]
    print("identity exact (k <= %d): %s" % (K_MAX, h["exact_arithmetic"]["c_k*r_k_equals_b_k"]
                                            and h["exact_arithmetic"]["c_k*s_k_equals_-(i/2)a_k"]))
    print("three enclosures overlap: %s, worst relative width 1e%.0f" % (
        h["interval_certificates"]["all_three_overlap"], h["interval_certificates"]["worst_rel_width_log10"]))
    print("Hankel pivots positive (n <= %d): %s" % (N_HANKEL, h["hankel"]["all_pivots_positive"]))
    print("n_0(q), determinant route, exact lcm:", {q: v["n0"] for q, v in h["closure"]["thresholds_n0(q)"]["determinant"]["exact_lcm"].items()})
    print("n_0(q), Chebyshev-Gram route, lcm <= 3^k:", {q: v["n0"] for q, v in h["closure"]["thresholds_n0(q)"]["chebyshev_gram"]["3"].items()})
    print("largest q excluded by a single n:", h["closure"]["largest_q_excluded_by_a_single_n"])
    print("decoys rejected:", h["o3_decoys"]["all_decoys_rejected"])
    print("Hanson C(n) < 3^n (n <= %d): %s, tight spot %s" % (LCM_RANGE, report["lcm_audit"]["hanson"]["C(n)_lt_3^n"],
                                                               report["lcm_audit"]["hanson"]["tight_spot"]))
    print("tower multiplicity is the wall:", report["iterated_exponential_audit"]["tower_count"]["multiplicity_is_the_wall"])
    print("runtime %.2f s" % report["runtime_seconds"])
    if args.write_contract:
        print("wrote", write_contract(report=report))
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
