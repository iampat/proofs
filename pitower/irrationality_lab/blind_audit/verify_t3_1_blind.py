"""Blind O4 reproduction of the three peer-reviewed irrationality-measure benchmarks for pi (T3.1).

Scope
-----
For each of

* Hata (1993), ``mu(pi) <= 8.016045...`` (obtained as ``1 +`` a linear-independence exponent
  ``7.016045...`` for ``1, pi, log 2``),
* Salikhov (2008), ``mu(pi) <= 7.606308...``,
* Zeilberger and Zudilin (2020), ``mu(pi) <= 7.103205334137...``,

this module recomputes, from the integrand parameters and the arithmetic multiplier stated in
the paper and from nothing else,

1. the exact linear forms for small ``n`` (rational, or Gaussian rational for Hata);
2. the exact denominators, prime by prime, against the paper's integer multiplier, and the
   asymptotic exponent of that multiplier from the prime number theorem;
3. the exponential rates of the form and of its leading coefficient by two methods that share
   no computation:

   * method "saddle": critical points of ``log |F|`` for the integrand ``F``, enclosed in
     interval arithmetic (``mpmath.iv``);
   * method "recurrence": a linear recurrence with polynomial coefficients is fitted to the
     exact sequences by linear algebra modulo primes, verified on held-out terms and on the
     companion sequences, and the roots of its characteristic polynomial are enclosed in
     interval arithmetic;

4. the resulting upper bound ``1 + sigma / tau`` as a certified enclosure.

``cross_check_report(path)`` validates a ``t3_1_benchmarks.json`` file against these
enclosures and fails closed.

Independence ("blind") rules
----------------------------
* No import from ``irrationality_lab`` outside ``blind_audit``; only ``mpmath``, ``gmpy2``
  (optional, for speed) and the standard library.
* No code or data from ``RamanujanMachine/new-directions-in-irrationality``,
  ``BigO-Hunter/zeta-measure-certificates`` or the Maple package that accompanies the
  Zeilberger-Zudilin paper was read, copied or used.
* The published decimals and the polynomials printed in the papers are *not* inputs. They
  appear only in ``test_blind_audit.py`` as assertions.

What is certified and what is not
---------------------------------
Certified by exact or interval arithmetic: the exact forms, the denominator checks for the
``n`` that are run, the enclosures of the critical values, of the characteristic roots and of
the constant ``1 + sigma / tau``.

Taken from the literature (as in the papers themselves): that the stated multiplier clears
denominators for *every* ``n`` (checked here only for the ``n`` that are run), the prime number
theorem, the saddle-point / Poincare-Perron statement that the sequences grow at exactly the
rates identified, and the lemma converting rates into an irrationality measure. Which critical
value governs which sequence is confirmed empirically on exact data (``empirical_rates``).

Sources of the integrand parameters (read 2026-11-28)
-----------------------------------------------------
* M. Hata, Rational approximations to pi and some other numbers, Acta Arith. 63 (1993),
  335-349: integral (1.3)-(1.4) with ``a = (1, 2, 1+i)``, Lemma 2.2, Section 3.
  Text read from the Internet Archive copy
  ``web.archive.org/web/20210506202502/http://matwbn.icm.edu.pl/ksiazki/aa/aa63/aa6344.pdf``.
* V. Kh. Salikhov, On the irrationality measure of pi, Russian Math. Surveys 63:3 (2008),
  570-572: integral (2), Lemmas 1 and 2. Text read from ``mathnet.ru/eng/rm9175``.
* D. Zeilberger and W. Zudilin, The irrationality measure of pi is at most 7.103205334137...,
  Moscow J. Comb. Number Theory 9 (2020), 407-419, arXiv:1912.06345v2: integral (1),
  Lemmas 1-6, Proposition 1.

Usage
-----
``python -m irrationality_lab.blind_audit.verify_t3_1_blind [--json] [--cross-check PATH]``
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence

import mpmath
from mpmath import iv

try:  # gmpy2 is a declared dependency of the project; the fallback keeps the module importable.
    import gmpy2
    from gmpy2 import mpq as _Q
    from gmpy2 import mpz as _Z

    _HAVE_GMPY2 = True
except ImportError:  # pragma: no cover - exercised only without gmpy2
    gmpy2 = None  # type: ignore[assignment]
    _Q = Fraction  # type: ignore[assignment,misc]
    _Z = int  # type: ignore[assignment,misc]
    _HAVE_GMPY2 = False

BENCHMARK_NAMES = ("hata_1993", "salikhov_2008", "zeilberger_zudilin_2020")
DEFAULT_IV_DPS = 50
SCHEMA_BLIND = "pitower.blind_audit.t3_1.v1"
SCHEMA_CROSS = "pitower.blind_audit.cross_check.v1"


class DegenerateFormError(ValueError):
    """The requested integral is not a linear form in 1 and pi with rational coefficients."""


# =============================================================================================
# 1. Elementary exact helpers
# =============================================================================================
def _frac(x: Any) -> Fraction:
    """Convert an int, Fraction or gmpy2 number to ``fractions.Fraction``."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    return Fraction(int(x.numerator), int(x.denominator))


@lru_cache(maxsize=None)
def primes_upto(n: int) -> tuple[int, ...]:
    """All primes ``p <= n`` (sieve of Eratosthenes)."""
    if n < 2:
        return ()
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytearray(len(range(p * p, n + 1, p)))
    return tuple(i for i in range(2, n + 1) if sieve[i])


def lcm_upto(n: int) -> int:
    """``lcm(1, 2, ..., n)``."""
    out = 1
    for p in primes_upto(n):
        pk = p
        while pk * p <= n:
            pk *= p
        out *= pk
    return out


def p_adic_valuation(x: Fraction, p: int) -> int:
    """``v_p(x)`` for a nonzero rational ``x``."""
    if x == 0:
        raise ValueError("valuation of zero")
    num, den = x.numerator, x.denominator
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def frac_part_in(n: int, p: int, lo: Fraction, hi: Fraction) -> bool:
    """``lo <= {n / p} < hi`` in exact arithmetic."""
    return lo <= Fraction(n % p, p) < hi


def _poly_mul(a: Sequence[Any], b: Sequence[Any]) -> list[Any]:
    """Exact product of two integer polynomials (coefficient lists, low degree first).

    With gmpy2 the product is one big-integer multiplication (Kronecker substitution with a
    bias that makes every digit non-negative); without it, the schoolbook double loop."""
    if not a or not b:
        return []
    n = len(a) + len(b) - 1
    if not _HAVE_GMPY2:
        out = [0] * n
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        return out
    ma = max(abs(x) for x in a)
    mb = max(abs(x) for x in b)
    if ma == 0 or mb == 0:
        return [_Z(0)] * n
    # |coefficient of the product| <= min(len) * ma * mb < 2^(k-1)
    k = int(ma).bit_length() + int(mb).bit_length() + min(len(a), len(b)).bit_length() + 2

    def pack(lst: Sequence[Any]) -> Any:
        pos = [_Z(x) if x > 0 else _Z(0) for x in lst]
        neg = [_Z(-x) if x < 0 else _Z(0) for x in lst]
        return gmpy2.pack(pos, k) - gmpy2.pack(neg, k)

    half = _Z(1) << (k - 1)
    prod = pack(a) * pack(b) + gmpy2.pack([half] * n, k)
    digits = list(gmpy2.unpack(prod, k))
    digits += [_Z(0)] * (n - len(digits))
    return [d - half for d in digits[:n]]


def _binomial_row(m: int) -> list[Any]:
    row = [_Z(1)]
    for k in range(1, m + 1):
        row.append(row[-1] * (m - k + 1) // k)
    return row


def _linear_power(c: int, m: int) -> list[Any]:
    """Coefficients of ``(z + c)^m``, low degree first."""
    row = _binomial_row(m)
    cp = [_Z(1)]
    for _ in range(m):
        cp.append(cp[-1] * c)
    return [row[k] * cp[m - k] for k in range(m + 1)]


def _quadratic_power(p0: int, p1: int, p2: int, m: int) -> list[Any]:
    """Coefficients of ``(p0 + p1 v + p2 v^2)^m`` (``p0 != 0``), low degree first.

    ``y = p^m`` satisfies ``p y' = m p' y``, which gives the three-term recurrence
    ``p0 (k+1) c_{k+1} = (m - k) p1 c_k + (2m - k + 1) p2 c_{k-1}``."""
    c = [_Z(p0) ** m]
    prev = _Z(0)
    for k in range(2 * m):
        nxt, rem = divmod((m - k) * p1 * c[k] + (2 * m - k + 1) * p2 * prev, p0 * (k + 1))
        if rem:
            raise ArithmeticError("non-exact division in the power recurrence")
        prev = c[k]
        c.append(nxt)
    return c


# =============================================================================================
# 2. The Salikhov / Zeilberger-Zudilin family: exact integrals
# =============================================================================================
# With s = x - 5 the integrand of both papers is
#     R(s) = [ s (s^4 + 6 s^2 + 25) ]^A / (25 - s^2)^(B + 1),
# integrated over the segment from s = -1 - 2i to s = -1 + 2i, because
#     (x-4-2i)(x-4+2i)(x-6-2i)(x-6+2i) = s^4 + 6 s^2 + 25   and   x (10 - x) = 25 - s^2.
# Salikhov: (A, B) = (3n, 5n) with n even.  Zeilberger-Zudilin: (A, B) = (2n, 3n).


@lru_cache(maxsize=None)
def _gauss_powers_28_4(m: int) -> tuple[tuple[Any, Any], ...]:
    """``(28 + 4i)^k`` for ``k = 0..m`` as pairs of integers."""
    out = [(_Z(1), _Z(0))]
    for _ in range(m):
        a, b = out[-1]
        out.append((28 * a - 4 * b, 4 * a + 28 * b))
    return tuple(out)


def szz_integral(A: int, B: int) -> tuple[str, Fraction, Fraction]:
    """Exact value of ``J(A, B) = int_{-1-2i}^{-1+2i} R(s) ds`` for integers ``A, B >= 0``.

    Returns ``(constant, rat, coeff)`` with ``J / i = rat + coeff * constant``, where
    ``constant`` is ``"pi"`` if ``A`` is even and ``"atan(1/7)"`` if ``A`` is odd.

    Even ``A``.  With ``v = 25 - s^2`` the numerator is ``(25 - v)^(A/2) (v^2 - 56 v + 800)^A
    = sum_k c_k v^k``, so ``J = sum_k c_k G_{k-B-1}`` with ``G_m = int (25 - s^2)^m ds``.
    Integration by parts gives, for every integer ``m``,
    ``(2m + 1) G_m = [ s (25 - s^2)^m ] + 50 m G_{m-1}``, and
    ``G_0 = 4i``, ``G_{-1} = (1/10) [log((5+s)/(5-s))] = i pi / 20``
    because ``arctan(1/2) + arctan(1/3) = pi/4``.  At the endpoints ``25 - s^2 = 28 +- 4i``.

    Odd ``A``.  ``R(s) ds = (1/2) h(u) du`` with ``u = s^2``, a rational function of ``u``, and
    the logarithmic term is ``[log(25 - u)] = 2i arctan(1/7)``: no ``pi`` appears."""
    if A < 0 or B < 0:
        raise ValueError("A and B must be non-negative")
    half = A // 2
    lin = [x * (-1) ** i for i, x in enumerate(_binomial_row(half))]
    lin = [x * _Z(25) ** (half - i) for i, x in enumerate(lin)]  # (25 - v)^half
    c = _poly_mul(lin, _quadratic_power(800, -56, 1, A))
    K = len(c) - 1
    span = max(K - B, B + 1) + 1
    gp = _gauss_powers_28_4(span)

    if A % 2 == 1:
        # J / i = -[ sum_{k != B} c_k Im((28+4i)^(k-B)) / (k-B) + c_B atan(1/7) ]
        rat = _Q(0)
        for k, ck in enumerate(c):
            e = k - B
            if e == 0 or ck == 0:
                continue
            if e > 0:
                im = _Q(gp[e][1])
            else:
                im = _Q(-gp[-e][1], _Z(800) ** (-e))
            rat -= ck * im / e
        coeff = -c[B] if B <= K else _Z(0)
        return "atan(1/7)", _frac(rat), _frac(coeff)

    def theta(m: int) -> Any:
        # [ s (25 - s^2)^m ] / i = 2 Im( (-1 + 2i) (28 + 4i)^m )
        if m >= 0:
            a, b = gp[m]
            return _Q(2 * (2 * a - b))
        a, b = gp[-m]
        return _Q(2 * (2 * a + b), _Z(800) ** (-m))

    # g_m = G_m / i = (rational part, coefficient of pi)
    g: dict[int, tuple[Any, Any]] = {0: (_Q(4), _Q(0)), -1: (_Q(0), _Q(1, 20))}
    for m in range(1, K - B):
        r0, p0 = g[m - 1]
        g[m] = ((theta(m) + 50 * m * r0) / (2 * m + 1), (50 * m * p0) / (2 * m + 1))
    for m in range(-1, -(B + 1), -1):
        r0, p0 = g[m]
        g[m - 1] = (((2 * m + 1) * r0 - theta(m)) / (50 * m), ((2 * m + 1) * p0) / (50 * m))
    rat = _Q(0)
    coeff = _Q(0)
    for k, ck in enumerate(c):
        if ck:
            r0, p0 = g[k - B - 1]
            rat += ck * r0
            coeff += ck * p0
    return "pi", _frac(rat), _frac(coeff)


def zz_form(n: int) -> tuple[Fraction, Fraction]:
    """Zeilberger-Zudilin: ``I_n = a_n + b_n pi`` for the integral (1) of the paper,
    ``I_n = 5i int_{4-2i}^{4+2i} (...)^{2n} / (x^{3n+1} (x-10)^{3n+1}) dx``.

    Since ``x^{3n+1} (x-10)^{3n+1} = (-1)^{n+1} (25 - s^2)^{3n+1}``,
    ``I_n = 5 i (-1)^{n+1} J(2n, 3n) = 5 (-1)^n (rat + coeff pi)``."""
    const, rat, coeff = szz_integral(2 * n, 3 * n)
    assert const == "pi"
    sign = -1 if n % 2 else 1
    return 5 * sign * rat, 5 * sign * coeff


def salikhov_form(n: int) -> tuple[Fraction, Fraction]:
    """Salikhov: ``J / i = r + c pi`` for the integral (2) of the paper (``n`` even), i.e.
    ``c = a_0 / 2`` and ``r = r_1 + r_2`` in the notation of formula (4).

    For odd ``n`` the integral is a form in ``1`` and ``arctan(1/7)`` and is rejected."""
    const, rat, coeff = szz_integral(3 * n, 5 * n)
    if const != "pi":
        raise DegenerateFormError(
            f"Salikhov integrand with odd n={n}: the form is in 1 and {const}, not in 1 and pi"
        )
    return rat, coeff


# =============================================================================================
# 3. Hata's integral: exact Gaussian forms
# =============================================================================================
Gauss = tuple[Fraction, Fraction]  # (real part, imaginary part)


def _gmul(x: tuple[Any, Any], y: tuple[Any, Any]) -> tuple[Any, Any]:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


@lru_cache(maxsize=256)
def hata_terms(n: int) -> tuple[Gauss, Gauss, Gauss]:
    """Hata, formula (3.1) with ``a = (1, 2, 1+i)``: returns ``(v_n, u_n(1,2), u_n(1,1+i))``.

    ``F(z)^n / z = sum_m f_m z^(m - 3n - 1)`` with
    ``(z-1)^(2n) (z-2)^(2n) (z-1-i)^(2n) = sum_m f_m z^m``, hence for a path from ``z`` to ``w``
    in ``C - {0}``:  ``I_n = u_n(z, w) + v_n int dz/z`` with ``v_n = f_{3n}`` and
    ``u_n(z, w) = sum_{m != 3n} f_m (w^(m-3n) - z^(m-3n)) / (m - 3n)``."""
    if n < 0:
        raise ValueError("n must be non-negative")
    m = 2 * n
    real_part = _poly_mul(_linear_power(-1, m), _linear_power(-2, m))
    # (z - (1+i))^m = sum_k binom(m, k) (-(1+i))^(m-k) z^k
    row = _binomial_row(m)
    pw = [(_Z(1), _Z(0))]
    for _ in range(m):
        pw.append(_gmul(pw[-1], (_Z(-1), _Z(-1))))
    g_re = [row[k] * pw[m - k][0] for k in range(m + 1)]
    g_im = [row[k] * pw[m - k][1] for k in range(m + 1)]
    f_re = _poly_mul(real_part, g_re)
    f_im = _poly_mul(real_part, g_im)
    top = 3 * n
    pos = [(_Z(1), _Z(0))]  # (1+i)^e
    neg = [(_Z(1), _Z(0))]  # (1-i)^e, and (1+i)^(-e) = (1-i)^e / 2^e
    for _ in range(top):
        pos.append(_gmul(pos[-1], (_Z(1), _Z(1))))
        neg.append(_gmul(neg[-1], (_Z(1), _Z(-1))))
    u12 = [_Q(0), _Q(0)]
    u1i = [_Q(0), _Q(0)]
    for mm in range(len(f_re)):
        e = mm - top
        if e == 0 or (f_re[mm] == 0 and f_im[mm] == 0):
            continue
        if e > 0:
            t2 = _Q(_Z(2) ** e - 1)
            ti = (_Q(pos[e][0] - 1), _Q(pos[e][1]))
        else:
            d = _Z(2) ** (-e)
            t2 = _Q(1, d) - 1
            ti = (_Q(neg[-e][0], d) - 1, _Q(neg[-e][1], d))
        fr, fi = _Q(f_re[mm], e), _Q(f_im[mm], e)
        u12[0] += fr * t2
        u12[1] += fi * t2
        u1i[0] += fr * ti[0] - fi * ti[1]
        u1i[1] += fr * ti[1] + fi * ti[0]
    v = (_frac(f_re[top]), _frac(f_im[top]))
    return v, (_frac(u12[0]), _frac(u12[1])), (_frac(u1i[0]), _frac(u1i[1]))


def hata_form(n: int) -> dict[str, Gauss]:
    """Hata's simultaneous approximations before multiplication by ``D_n`` (Section 3):

    * ``v pi - P = 2i ( I_n(Gamma_{1,2}) - 2 I_n(Gamma_{1,1+i}) )``  with ``P = -2i (u12 - 2 u1i)``
      (this is ``epsilon_n / D_n``; the coefficient of ``log 2`` is ``v - 2 (v/2) = 0`` exactly);
    * ``v log 2 + u12 = I_n(Gamma_{1,2})``                      (this is ``delta_n / D_n``).

    Because ``int_{Gamma_{1,2}} dz/z = log 2`` and ``int_{Gamma_{1,1+i}} dz/z = (log 2)/2 + i pi/4``."""
    v, u12, u1i = hata_terms(n)
    d = (u12[0] - 2 * u1i[0], u12[1] - 2 * u1i[1])  # u12 - 2 u1i
    P = (2 * d[1], -2 * d[0])  # -2i * d
    return {"v": v, "P": P, "u12": u12, "u1i": u1i}


def hata_single_path_coefficients(n: int) -> dict[str, Gauss]:
    """Coefficients of ``I_n(Gamma_{1,1+i}) = c_1 + c_log2 log 2 + c_pi pi``: a genuine
    three-term form in ``(1, pi, log 2)``, used as a negative control."""
    v, _, u1i = hata_terms(n)
    return {
        "one": u1i,
        "log2": (v[0] / 2, v[1] / 2),
        "pi": (-v[1] / 4, v[0] / 4),  # (i/4) * v
    }


def classify_form(coefficients: dict[str, Gauss | Fraction]) -> tuple[str, ...]:
    """Names of the constants that occur with a nonzero coefficient, in sorted order."""

    def nonzero(c: Gauss | Fraction) -> bool:
        return (c[0] != 0 or c[1] != 0) if isinstance(c, tuple) else c != 0

    return tuple(sorted(k for k, c in coefficients.items() if nonzero(c)))


# =============================================================================================
# 4. Benchmark specifications (integrand parameters and the papers' multipliers only)
# =============================================================================================
def _prime_product(n: int, upto: int, lo: Fraction, hi: Fraction, pred: Callable[[int], bool]) -> int:
    out = 1
    for p in primes_upto(upto):
        if pred(p) and frac_part_in(n, p, lo, hi):
            out *= p
    return out


def hata_multiplier(n: int, literal: bool = False) -> Fraction:
    """``D_n`` of Hata's Lemma 2.2.

    ``literal=False``: ``lcm(1..3n) / prod{ p > sqrt(3n) : 1/2 <= {n/p} < 2/3 }``.
    ``literal=True``: the paper's ``Delta_1 Delta_2 / Delta_3`` with ``Delta_2`` over all
    ``p <= 3n`` and ``Delta_3`` over all primes of the set, which carries an extra factor
    ``prod{ p <= sqrt(3n) : {n/p} outside [1/2, 2/3) }`` of size ``exp(O(sqrt n))``."""
    lo, hi = Fraction(1, 2), Fraction(2, 3)
    big = _prime_product(n, 3 * n, lo, hi, lambda p: p * p > 3 * n)
    tight = Fraction(lcm_upto(3 * n), big)
    if not literal:
        return tight
    extra = 1
    for p in primes_upto(math.isqrt(3 * n)):
        if not frac_part_in(n, p, lo, hi):
            extra *= p
    return tight * extra


def salikhov_multiplier(n: int) -> Fraction:
    """``Q_n = 5^(n+1) 2^(-5n/2 + 3) Delta_n`` of Salikhov's Lemma 2 (``n`` even), with
    ``Delta_n = lcm(1..5n) / prod{ p > sqrt(5n) : 1/3 <= {n/p} < 2/5 }``."""
    if n % 2:
        raise DegenerateFormError("Salikhov's construction requires even n")
    saved = _prime_product(n, 5 * n, Fraction(1, 3), Fraction(2, 5), lambda p: p * p > 5 * n)
    return Fraction(5 ** (n + 1) * lcm_upto(5 * n), saved) * Fraction(2) ** (3 - 5 * n // 2)


def zz_multiplier(n: int) -> Fraction:
    """``2^(-floor(5n/2) + 2) L_n`` of Zeilberger-Zudilin's Proposition 1, with
    ``L_n = lcm(1..4n) / prod{ p > max(5, sqrt(3n)) : 1/2 <= {n/p} < 2/3 }``."""
    saved = _prime_product(
        n, 4 * n, Fraction(1, 2), Fraction(2, 3), lambda p: p > 5 and p * p > 3 * n
    )
    return Fraction(lcm_upto(4 * n), saved) * Fraction(2) ** (2 - (5 * n) // 2)


BENCHMARKS: dict[str, dict[str, Any]] = {
    "hata_1993": {
        "family": "hata",
        "citation": "M. Hata, Acta Arith. 63 (1993), 335-349",
        "points": ((Fraction(1), Fraction(0)), (Fraction(2), Fraction(0)), (Fraction(1), Fraction(1))),
        "lcm_scale": 3,
        "saved_interval": (Fraction(1, 2), Fraction(2, 3)),
        "extra_log": {},
        "index_step": 1,
        # sequence <-> critical value, by modulus rank among the three (0 = smallest)
        "roles": {"form": 1, "leading": 2},
        "recurrence_degree_hint": 7,
    },
    "salikhov_2008": {
        "family": "szz",
        "citation": "V. Kh. Salikhov, Russian Math. Surveys 63:3 (2008), 570-572",
        "exponents": (3, 5),
        "lcm_scale": 5,
        "saved_interval": (Fraction(1, 3), Fraction(2, 5)),
        "extra_log": {5: Fraction(1), 2: Fraction(-5, 2)},
        "index_step": 2,  # only even n give forms in 1 and pi
        "roles": {"form": 0, "leading": 2},
        "recurrence_degree_hint": 26,
    },
    "zeilberger_zudilin_2020": {
        "family": "szz",
        "citation": "D. Zeilberger and W. Zudilin, Moscow J. Comb. Number Theory 9 (2020), 407-419",
        "exponents": (2, 3),
        "lcm_scale": 4,
        "saved_interval": (Fraction(1, 2), Fraction(2, 3)),
        "extra_log": {2: Fraction(-5, 2)},
        "index_step": 1,
        "roles": {"form": 0, "leading": 2},
        "recurrence_degree_hint": 9,
    },
}


def _check_name(name: str) -> dict[str, Any]:
    if name not in BENCHMARKS:
        raise KeyError(f"unknown benchmark {name!r}; expected one of {BENCHMARK_NAMES}")
    return BENCHMARKS[name]


def multiplier(name: str, n: int) -> Fraction:
    """The paper's multiplier for index ``n`` (Hata: ``D_n``; Salikhov: ``Q_n``; ZZ: Prop. 1)."""
    _check_name(name)
    if name == "hata_1993":
        return hata_multiplier(n)
    if name == "salikhov_2008":
        return salikhov_multiplier(n)
    return zz_multiplier(n)


def form_coefficients(name: str, n: int) -> list[Fraction]:
    """All rational numbers that the multiplier must make integral, for index ``n``.

    Hata: real and imaginary parts of ``v_n``, ``u_n(1,2)`` and ``u_n(1,1+i)``.
    Salikhov: ``r_1 + r_2`` and ``a_0 / 2``.  Zeilberger-Zudilin: ``a_n`` and ``b_n``."""
    _check_name(name)
    if name == "hata_1993":
        v, u12, u1i = hata_terms(n)
        return [v[0], v[1], u12[0], u12[1], u1i[0], u1i[1]]
    if name == "salikhov_2008":
        return list(salikhov_form(n))
    return list(zz_form(n))


# =============================================================================================
# 5. p-adic audit of the denominators
# =============================================================================================
def padic_audit(name: str, n: int) -> dict[str, Any]:
    """Compare, prime by prime, the denominators of the exact forms with the paper's multiplier.

    For each prime ``p`` let ``need_p = -min v_p(coefficient)`` (negative when every coefficient
    is divisible by ``p``) and ``have_p = v_p(multiplier)``.  The paper's claim for this ``n``
    is ``need_p <= have_p`` for all ``p``, equivalently that the multiplied coefficients are
    integers.  ``worst_violation = max_p (need_p - have_p)`` is therefore ``<= 0`` exactly when
    the claim holds.

    The audit also reports the primes ``sqrt(C n) < p <= C n`` (``p`` not 2 or 5) that the data
    show to be unnecessary (``need_p <= 0``) and checks that the paper's saved set is among them."""
    spec = _check_name(name)
    coeffs = [c for c in form_coefficients(name, n) if c != 0]
    mult = multiplier(name, n)
    C = spec["lcm_scale"]
    lo, hi = spec["saved_interval"]
    integral = all((c * mult).denominator == 1 for c in coeffs)
    worst_violation: int | None = None
    observed_saved: list[int] = []
    claimed_saved: list[int] = []
    slack_total = Fraction(0)
    for p in primes_upto(C * n):
        need = -min(p_adic_valuation(c, p) for c in coeffs)
        have = p_adic_valuation(mult, p)
        worst_violation = need - have if worst_violation is None else max(worst_violation, need - have)
        slack_total += (have - need) * Fraction(math.log(p)).limit_denominator(10**9)
        if p in (2, 5) or p * p <= C * n:
            continue
        if need <= 0:
            observed_saved.append(p)
        if frac_part_in(n, p, lo, hi):
            claimed_saved.append(p)
    multiplied = [c * mult for c in coeffs]
    content = 0
    if integral:
        for c in multiplied:
            content = math.gcd(content, abs(c.numerator))
    return {
        "benchmark": name,
        "n": n,
        "integral": integral,
        "worst_violation": worst_violation,
        "claimed_saved_primes": claimed_saved,
        "observed_saved_primes": observed_saved,
        "claimed_subset_of_observed": set(claimed_saved) <= set(observed_saved),
        "common_content": content,
        "log_multiplier_per_n": math.log(mult.numerator) / n - math.log(mult.denominator) / n,
        "unused_log_slack_per_n": float(slack_total) / n,
    }


def audit_range(name: str, upto: int) -> dict[str, Any]:
    """Run :func:`padic_audit` for every admissible index ``n <= upto`` and summarise."""
    spec = _check_name(name)
    step = spec["index_step"]
    indices = list(range(step, upto + 1, step))
    failures: list[int] = []
    not_subset: list[int] = []
    worst: int | None = None
    for n in indices:
        a = padic_audit(name, n)
        if not a["integral"]:
            failures.append(n)
        if not a["claimed_subset_of_observed"]:
            not_subset.append(n)
        worst = a["worst_violation"] if worst is None else max(worst, a["worst_violation"])
    return {
        "benchmark": name,
        "indices_checked": len(indices),
        "max_index": indices[-1] if indices else None,
        "all_integral": not failures,
        "non_integral_indices": failures,
        "worst_violation": worst,
        "saved_set_violations": not_subset,
    }


def saved_prime_log_density(n: int, scale: int, lo: Fraction, hi: Fraction) -> float:
    """``(1/n) sum log p`` over primes ``sqrt(scale n) < p <= scale n`` with ``lo <= {n/p} < hi``
    (a finite-``n`` sample of the constant enclosed by :func:`density_constant`)."""
    total = 0.0
    for p in primes_upto(scale * n):
        if p * p > scale * n and frac_part_in(n, p, lo, hi):
            total += math.log(p)
    return total / n


# =============================================================================================
# 6. Interval arithmetic
# =============================================================================================
class interval_precision:
    """Set ``iv.dps`` (and ``mp.dps``) inside a ``with`` block and restore them afterwards.

    The interval routines below (``enclose_roots``, ``density_constant``, ``saddle_rates``,
    ``recurrence_rates``, ...) work at the ambient ``mpmath.iv`` precision; ``blind_bound``
    sets it itself."""

    def __init__(self, dps: int):
        self.dps = dps

    def __enter__(self) -> "interval_precision":
        self._iv, self._mp = iv.prec, mpmath.mp.prec
        iv.dps = self.dps
        mpmath.mp.dps = self.dps + 15
        return self

    def __exit__(self, *exc: Any) -> None:
        iv.prec, mpmath.mp.prec = self._iv, self._mp


def _ivq(x: Fraction | int) -> Any:
    """Interval enclosing the rational ``x``."""
    x = Fraction(x)
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def _raw_to_fraction(raw: tuple[Any, Any, Any, Any]) -> Fraction:
    sign, man, exp, _ = raw
    if man == 0 and exp != 0:
        raise ArithmeticError("non-finite interval endpoint")
    val = Fraction(int(man)) * (Fraction(2) ** int(exp))
    return -val if sign else val


def _mpf_to_fraction(x: Any) -> Fraction:
    """Exact rational value of an ``mpmath`` binary float."""
    return _raw_to_fraction(x._mpf_)


def _iv_bounds(x: Any) -> tuple[Fraction, Fraction]:
    """Exact rational endpoints of an ``mpmath.iv`` interval."""
    lo, hi = x._mpi_
    return _raw_to_fraction(lo), _raw_to_fraction(hi)


def _iv_hull(x: Any, y: Any) -> Any:
    """An interval containing every point between a point of ``x`` and a point of ``y``."""
    return x + (y - x) * iv.mpf([0, 1])


def _iv_meet(x: Any, y: Any) -> bool:
    (a, b), (c, d) = _iv_bounds(x), _iv_bounds(y)
    return a <= d and c <= b


def _decimal(x: Fraction, digits: int, up: bool) -> str:
    """Decimal string of ``x`` with ``digits`` decimals, rounded down (``up=False``) or up."""
    scale = 10**digits
    q = x * scale
    k = math.floor(q)
    if up and q != k:
        k += 1
    sign = "-" if k < 0 else ""
    k = abs(k)
    return f"{sign}{k // scale}.{k % scale:0{digits}d}"


def _enclosure_strings(x: Any, digits: int = 40) -> list[str]:
    lo, hi = _iv_bounds(x)
    return [_decimal(lo, digits, up=False), _decimal(hi, digits, up=True)]


CInt = tuple[Any, Any]  # complex interval: (real interval, imaginary interval)


def _c_add(x: CInt, y: CInt) -> CInt:
    return (x[0] + y[0], x[1] + y[1])


def _c_mul(x: CInt, y: CInt) -> CInt:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _c_abs(x: CInt) -> Any:
    return iv.sqrt(abs(x[0]) ** 2 + abs(x[1]) ** 2)


def _c_const(z: Gauss | Fraction | int) -> CInt:
    if isinstance(z, tuple):
        return (_ivq(z[0]), _ivq(z[1]))
    return (_ivq(z), iv.mpf(0))


def _c_poly(coeffs: Sequence[Gauss], z: CInt) -> CInt:
    """Horner evaluation; ``coeffs`` low degree first."""
    acc: CInt = (iv.mpf(0), iv.mpf(0))
    for c in reversed(coeffs):
        acc = _c_add(_c_mul(acc, z), _c_const(c))
    return acc


def _derivative(coeffs: Sequence[Gauss]) -> list[Gauss]:
    return [(k * c[0], k * c[1]) for k, c in enumerate(coeffs)][1:]


def enclose_roots(coeffs: Sequence[Gauss | Fraction | int]) -> list[CInt]:
    """Rigorous enclosures of all roots of a polynomial with Gaussian-rational coefficients
    (low degree first), provided the roots are simple and well separated.

    Justification.  If ``f`` has degree ``d`` and roots ``z_1..z_d`` then
    ``f'(w)/f(w) = sum_k 1/(w - z_k)``, so ``min_k |w - z_k| <= d |f(w)| / |f'(w)|`` for every
    ``w`` with ``f'(w) != 0``: the closed disc of that radius about ``w`` contains a root.
    Applied to ``d`` approximate roots, ``d`` pairwise disjoint discs contain ``d`` distinct
    roots, hence all of them, one per disc.  ``|f(w)|`` and ``|f'(w)|`` are evaluated in
    interval arithmetic at a rational point ``w``; disjointness is checked in interval
    arithmetic.  Each root is returned as the square circumscribing its disc."""
    cs: list[Gauss] = [c if isinstance(c, tuple) else (Fraction(c), Fraction(0)) for c in coeffs]
    while cs and cs[-1] == (0, 0):
        cs.pop()
    d = len(cs) - 1
    if d < 1:
        raise ValueError("constant polynomial")
    approx = mpmath.polyroots(
        [mpmath.mpc(mpmath.mpf(c[0].numerator) / c[0].denominator, mpmath.mpf(c[1].numerator) / c[1].denominator) for c in reversed(cs)],
        maxsteps=500,
        extraprec=4 * mpmath.mp.prec,
    )
    dcs = _derivative(cs)
    centers: list[tuple[Fraction, Fraction]] = []
    radii: list[Any] = []
    for z in approx:
        w = (_mpf_to_fraction(mpmath.re(z)), _mpf_to_fraction(mpmath.im(z)))
        wi = _c_const(w)
        fa = _c_abs(_c_poly(cs, wi))
        dfa = _c_abs(_c_poly(dcs, wi))
        if not _iv_bounds(dfa)[0] > 0:
            raise ArithmeticError("derivative not bounded away from zero at an approximate root")
        centers.append(w)
        radii.append(_iv_bounds(d * fa / dfa)[1])  # rational upper bound of the radius
    for i in range(d):
        for j in range(i + 1, d):
            dist = _c_abs((_ivq(centers[i][0] - centers[j][0]), _ivq(centers[i][1] - centers[j][1])))
            if not _iv_bounds(dist)[0] > radii[i] + radii[j]:
                raise ArithmeticError("root enclosures are not disjoint; raise the precision")
    out = []
    for w, r in zip(centers, radii):
        pm = _ivq(r) * iv.mpf([-1, 1])
        out.append((_ivq(w[0]) + pm, _ivq(w[1]) + pm))
    return out


def density_constant(lo: Fraction, hi: Fraction, terms: int = 20000) -> Any:
    """Enclosure of ``lim (1/n) sum log p`` over the primes ``p`` with ``lo <= {n/p} < hi``.

    By the prime number theorem the limit is the total length of the intervals
    ``1/(k+hi) < p/n <= 1/(k+lo)``, ``k = 0, 1, 2, ...``, that is
    ``sum_k f(k)`` with ``f(x) = 1/(x+lo) - 1/(x+hi)`` (this number equals
    ``psi(hi) - psi(lo)`` for the digamma function, which is not used here).

    ``f`` is positive, decreasing and convex on ``x >= 0``, so for ``K >= 1``
    ``int_K^oo f + f(K)/2  <=  sum_{k >= K} f(k)  <=  int_{K-1/2}^oo f``
    (trapezoid and midpoint rules), with ``int_X^oo f = log((X+hi)/(X+lo))``."""
    if not (0 < lo < hi <= 1):
        raise ValueError("need 0 < lo < hi <= 1")
    a, b = _ivq(lo), _ivq(hi)
    head = iv.mpf(0)
    for k in range(terms):
        head += 1 / (k + a) - 1 / (k + b)
    K = iv.mpf(terms)
    tail_lo = iv.log((K + b) / (K + a)) + (1 / (K + a) - 1 / (K + b)) / 2
    tail_hi = iv.log((K - iv.mpf(1) / 2 + b) / (K - iv.mpf(1) / 2 + a))
    return head + _iv_hull(tail_lo, tail_hi)


def density_constant_digamma(lo: Fraction, hi: Fraction) -> Any:
    """The same constant as ``psi(hi) - psi(lo)`` via Gauss's digamma theorem,
    ``psi(p/q) = -gamma - log(2q) - (pi/2) cot(pi p/q) + 2 sum_{0<k<q/2} cos(2 pi k p/q) log sin(pi k/q)``
    for ``0 < p < q``.  Used only as an independent high-precision cross-check."""

    def psi_plus_gamma(x: Fraction) -> Any:
        p, q = x.numerator, x.denominator
        if not 0 < p < q:
            raise ValueError("argument must lie strictly between 0 and 1")
        ang = iv.pi * p / q
        val = -iv.log(2 * q) - (iv.pi / 2) * (iv.cos(ang) / iv.sin(ang))
        k = 1
        while 2 * k < q:
            val += 2 * iv.cos(2 * iv.pi * k * p / q) * iv.log(iv.sin(iv.pi * k / q))
            k += 1
        return val

    return psi_plus_gamma(hi) - psi_plus_gamma(lo)


def arithmetic_exponent(name: str, terms: int = 20000, density: Any = None) -> Any:
    """Enclosure of ``lim (1/n) log(multiplier)``:
    ``lcm_scale - density_constant(saved_interval) + sum_q c_q log q``.

    ``lim (1/n) log lcm(1..Cn) = C`` is the prime number theorem.  ``density`` may be supplied
    to reuse an enclosure of the saved-prime constant."""
    spec = _check_name(name)
    lo, hi = spec["saved_interval"]
    if density is None:
        density = density_constant(lo, hi, terms)
    out = iv.mpf(spec["lcm_scale"]) - density
    for q, c in spec["extra_log"].items():
        out += _ivq(c) * iv.log(q)
    return out


# =============================================================================================
# 7. Method "saddle": critical values of log |F| in interval arithmetic
# =============================================================================================
def saddle_polynomial(name: str) -> list[Gauss]:
    """The cubic whose roots are the critical points, with exact coefficients (low degree first).

    Hata: ``F = prod (z - a_j)^2 / z^3``, ``F'/F = 0`` iff ``3 z^3 - e_1 z^2 - e_2 z + 3 e_3 = 0``.
    Salikhov / ZZ in the variable ``u = (x-5)^2``: per unit of ``n``,
    ``F = u^(a/2) (u^2+6u+25)^a / (25-u)^b`` and ``F'/F = 0`` iff
    ``(a/2)(u^2+6u+25)(25-u) + a (2u+6) u (25-u) + b u (u^2+6u+25) = 0``."""
    spec = _check_name(name)
    if spec["family"] == "hata":
        a1, a2, a3 = spec["points"]

        def add(x: Gauss, y: Gauss) -> Gauss:
            return (x[0] + y[0], x[1] + y[1])

        e1 = add(add(a1, a2), a3)
        e2 = add(add(_gmul(a1, a2), _gmul(a2, a3)), _gmul(a3, a1))
        e3 = _gmul(_gmul(a1, a2), a3)
        return [(3 * e3[0], 3 * e3[1]), (-e2[0], -e2[1]), (-e1[0], -e1[1]), (Fraction(3), Fraction(0))]
    a, b = (Fraction(x) for x in spec["exponents"])
    c3 = -a / 2 - 2 * a + b
    c2 = Fraction(19) * a / 2 + 44 * a + 6 * b
    c1 = Fraction(125) * a / 2 + 150 * a + 25 * b
    c0 = Fraction(625) * a / 2
    return [(c, Fraction(0)) for c in (c0, c1, c2, c3)]


def _log_abs_integrand(name: str, z: CInt) -> Any:
    """``log |F(z)|`` per unit of ``n`` at the complex interval ``z``."""
    spec = BENCHMARKS[name]
    if spec["family"] == "hata":
        out = -3 * iv.log(_c_abs(z))
        for aj in spec["points"]:
            out += 2 * iv.log(_c_abs((z[0] - _ivq(aj[0]), z[1] - _ivq(aj[1]))))
        return out
    a, b = spec["exponents"]
    quad = _c_add(_c_add(_c_mul(z, z), _c_mul(_c_const(6), z)), _c_const(25))
    return (
        _ivq(Fraction(a, 2)) * iv.log(_c_abs(z))
        + a * iv.log(_c_abs(quad))
        - b * iv.log(_c_abs((25 - z[0], -z[1])))
    )


def _sorted_by_mid(values: Sequence[Any]) -> list[Any]:
    return sorted(values, key=lambda x: sum(_iv_bounds(x)))


def saddle_rates(name: str) -> dict[str, Any]:
    """Enclosures of ``log |F(zeta)|`` at the three critical points, sorted increasingly."""
    roots = enclose_roots(saddle_polynomial(name))
    logs = _sorted_by_mid([_log_abs_integrand(name, z) for z in roots])
    return {"critical_points": roots, "log_abs_values": logs}


# =============================================================================================
# 8. Method "recurrence": fit from exact data, then characteristic roots
# =============================================================================================
@lru_cache(maxsize=None)
def _fit_primes(count: int) -> tuple[tuple[int, int], ...]:
    """``count`` primes ``p = 1 mod 4`` just above ``2^61`` with a square root of ``-1`` each."""
    out: list[tuple[int, int]] = []
    p = (1 << 61) + 1
    while len(out) < count:
        if p % 4 == 1 and _is_probable_prime(p):
            for g in range(2, 200):
                r = pow(g, (p - 1) // 4, p)
                if r * r % p == p - 1:
                    out.append((p, r))
                    break
        p += 2
    return tuple(out)


def _is_probable_prime(p: int) -> bool:
    if _HAVE_GMPY2:
        return bool(gmpy2.is_prime(p, 40))
    # deterministic Miller-Rabin for p < 3.3e24 with the first 13 primes as bases
    if p < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for q in small:
        if p % q == 0:
            return p == q
    d, s = p - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, p)
        if x in (1, p - 1):
            continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


def _residue(x: Fraction, p: int) -> int:
    return x.numerator % p * pow(x.denominator % p, -1, p) % p


def _gauss_residue(z: Gauss, p: int, iota: int) -> int:
    return (_residue(z[0], p) + iota * _residue(z[1], p)) % p


def _nullspace_mod(rows: list[list[int]], p: int) -> list[list[int]]:
    """Basis of the right null space of an integer matrix modulo the prime ``p``."""
    m = [r[:] for r in rows]
    ncols = len(m[0])
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(m)) if m[i][c]), None)
        if pr is None:
            continue
        m[r], m[pr] = m[pr], m[r]
        inv = pow(m[r][c], -1, p)
        m[r] = [x * inv % p for x in m[r]]
        mr = m[r]
        for i in range(len(m)):
            f = m[i][c]
            if i != r and f:
                m[i] = [(x - f * y) % p for x, y in zip(m[i], mr)]
        pivots.append(c)
        r += 1
        if r == len(m):
            break
    basis = []
    for fc in (c for c in range(ncols) if c not in pivots):
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pivots):
            v[pc] = (-m[i][fc]) % p
        basis.append(v)
    return basis


def _recurrence_system(seq: Sequence[int], order: int, degree: int, nrows: int, p: int) -> list[list[int]]:
    rows = []
    for t in range(nrows):
        row = []
        for j in range(order + 1):
            u = seq[t + j]
            pw = 1
            for _ in range(degree + 1):
                row.append(pw * u % p)
                pw = pw * t % p
        rows.append(row)
    return rows


def _recurrence_residual(seq: Sequence[int], vec: Sequence[int], order: int, degree: int, t: int, p: int) -> int:
    total = 0
    for j in range(order + 1):
        acc = 0
        for k in range(degree, -1, -1):
            acc = (acc * t + vec[j * (degree + 1) + k]) % p
        total = (total + acc * seq[t + j]) % p
    return total


def _rational_reconstruction(a: int, m: int) -> Fraction | None:
    """The fraction ``x/y`` with ``|x|, |y| <= sqrt(m/2)`` and ``x = a y (mod m)``, if any."""
    a %= m
    bound = math.isqrt(m // 2)
    r0, r1, s0, s1 = m, a, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound or math.gcd(r1, abs(s1)) != 1:
        return None
    return Fraction(r1, s1)


def _crt(residues: Sequence[int], moduli: Sequence[int]) -> tuple[int, int]:
    x, m = 0, 1
    for r, p in zip(residues, moduli):
        x += m * ((r - x) * pow(m, -1, p) % p)
        m *= p
    return x % m, m


def exact_sequences(name: str, count: int) -> dict[str, list[Any]]:
    """The first ``count`` terms (index ``t = 0, 1, ...``) of the exact sequences of a benchmark.

    Salikhov is indexed by ``t = n / 2``.  Keys: ``leading`` (the coefficient of ``pi``),
    plus ``companion*`` sequences that must satisfy the same recurrence."""
    spec = _check_name(name)
    if spec["family"] == "hata":
        terms = [hata_terms(t) for t in range(count)]
        return {
            "leading": [x[0] for x in terms],
            "companion_u12": [x[1] for x in terms],
            "companion_u1i": [x[2] for x in terms],
        }
    step = spec["index_step"]
    getter = salikhov_form if name == "salikhov_2008" else zz_form
    terms = [getter(step * t) for t in range(count)]
    return {"leading": [x[1] for x in terms], "companion_rational": [x[0] for x in terms]}


def fit_recurrence(name: str, order: int = 3, degree: int | None = None, margin: int = 8, holdout: int = 6, max_primes: int = 12, search: bool = False) -> dict[str, Any]:
    """Fit ``sum_{j=0}^{order} P_j(t) u(t + j) = 0`` with ``deg P_j <= degree`` to exact data.

    The fit uses only the leading-coefficient sequence, on ``(order+1)(degree+1) + margin``
    consecutive indices.  It is then *verified* (modulo every prime used) on ``holdout``
    further indices and on every companion sequence at all available indices.  The degree is
    the least one admitting a solution: ``degree - 1`` is checked to admit none.  With
    ``search=True`` the least degree is found by increasing search instead of the stored hint.

    The characteristic polynomial ``sum_j lc(P_j) X^j`` (``lc`` = coefficient of ``t^degree``),
    normalised to be monic, is reconstructed exactly by the Chinese remainder theorem and
    rational reconstruction, and the reconstruction is required to be stable when one more
    prime is added."""
    spec = _check_name(name)
    gaussian = spec["family"] == "hata"
    if degree is None:
        degree = 1 if search else spec["recurrence_degree_hint"]

    def needed(deg: int) -> int:
        return (order + 1) * (deg + 1) + margin + order + holdout

    count = needed(degree)
    seqs = exact_sequences(name, count)
    primes = _fit_primes(max_primes)

    def reduce(seq: Sequence[Any], p: int, iota: int) -> list[int]:
        if gaussian:
            return [_gauss_residue(z, p, iota) for z in seq]
        return [_residue(x, p) for x in seq]

    def solve(deg: int, p: int, iota: int, lead: Sequence[int]) -> list[list[int]]:
        nrows = (order + 1) * (deg + 1) + margin
        return _nullspace_mod(_recurrence_system(lead, order, deg, nrows, p), p)

    p0, i0 = primes[0]
    lead0 = reduce(seqs["leading"], p0, i0)
    if search:
        while True:
            if count < needed(degree):
                count = needed(degree)
                seqs = exact_sequences(name, count)
                lead0 = reduce(seqs["leading"], p0, i0)
            if solve(degree, p0, i0, lead0):
                break
            degree += 1
            if degree > 40:
                raise ArithmeticError("no recurrence of degree <= 40")
    elif degree > 0 and solve(degree - 1, p0, i0, lead0):
        raise ArithmeticError("a recurrence of smaller degree exists; the degree hint is not minimal")

    ncoef = order + 1
    verified = 0
    per_prime: list[tuple[int, list[int], list[int]]] = []  # (p, ratios at iota, ratios at -iota)
    stable: list[Any] | None = None
    previous: list[Any] | None = None
    used = 0
    for p, iota in primes:
        signs = (iota, p - iota) if gaussian else (0,)
        ratio_sets = []
        for io in signs:
            lead = reduce(seqs["leading"], p, io)
            ns = solve(degree, p, io, lead)
            if len(ns) != 1:
                raise ArithmeticError(f"null space of dimension {len(ns)} (expected 1) modulo {p}")
            vec = ns[0]
            nrows = (order + 1) * (degree + 1) + margin
            for key, seq in seqs.items():
                red = lead if key == "leading" else reduce(seq, p, io)
                start = nrows if key == "leading" else 0
                for t in range(start, count - order):
                    if _recurrence_residual(red, vec, order, degree, t, p):
                        raise ArithmeticError(f"recurrence fails on {key} at index {t} modulo {p}")
                    verified += 1
            lc = [vec[j * (degree + 1) + degree] for j in range(ncoef)]
            if lc[order] == 0:
                raise ArithmeticError("leading coefficient of P_order has lower degree")
            inv = pow(lc[order], -1, p)
            ratio_sets.append([x * inv % p for x in lc])
        per_prime.append((p, ratio_sets[0], ratio_sets[-1]))
        used += 1
        moduli = [q for q, _, _ in per_prime]
        coeffs: list[Any] = []
        ok = True
        for j in range(ncoef):
            if gaussian:
                re_res, im_res = [], []
                for (q, plus, minus), (_, io) in zip(per_prime, primes):
                    inv2 = pow(2, -1, q)
                    re_res.append((plus[j] + minus[j]) * inv2 % q)
                    im_res.append((plus[j] - minus[j]) * inv2 % q * pow(io, -1, q) % q)
                parts = []
                for res in (re_res, im_res):
                    x, m = _crt(res, moduli)
                    parts.append(_rational_reconstruction(x, m))
                if None in parts:
                    ok = False
                    break
                coeffs.append((parts[0], parts[1]))
            else:
                x, m = _crt([plus[j] for _, plus, _ in per_prime], moduli)
                fr = _rational_reconstruction(x, m)
                if fr is None:
                    ok = False
                    break
                coeffs.append((fr, Fraction(0)))
        if ok and coeffs == previous:
            stable = coeffs
            break
        previous = coeffs if ok else None
    if stable is None:
        raise ArithmeticError("characteristic polynomial not reconstructed; raise max_primes")
    return {
        "benchmark": name,
        "order": order,
        "degree": degree,
        "index_step": spec["index_step"],
        "terms_used": count,
        "primes_used": used,
        "verified_instances": verified,
        "characteristic_monic": stable,  # coefficients of X^0..X^order, each a Gauss pair
    }


def integer_characteristic_polynomial(fit: dict[str, Any]) -> list[int] | None:
    """Primitive integer characteristic polynomial (low degree first) when it is rational."""
    coeffs = fit["characteristic_monic"]
    if any(c[1] != 0 for c in coeffs):
        return None
    den = 1
    for c in coeffs:
        den = den * c[0].denominator // math.gcd(den, c[0].denominator)
    ints = [int(c[0] * den) for c in coeffs]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    ints = [x // g for x in ints]
    return ints if ints[-1] > 0 else [-x for x in ints]


def recurrence_rates(name: str, fit: dict[str, Any] | None = None) -> dict[str, Any]:
    """Enclosures of ``log |root|`` per unit of ``n`` for the fitted characteristic polynomial."""
    fit = fit or fit_recurrence(name)
    roots = enclose_roots(fit["characteristic_monic"])
    step = fit["index_step"]
    logs = _sorted_by_mid([iv.log(_c_abs(z)) / step for z in roots])
    return {"fit": fit, "characteristic_roots": roots, "log_abs_values": logs}


# =============================================================================================
# 9. Empirical identification of the rates on exact data
# =============================================================================================
def empirical_rates(name: str, n_lo: int | None = None, n_hi: int | None = None) -> dict[str, float]:
    """Slopes ``(log |X_{n_hi}| - log |X_{n_lo}|) / (n_hi - n_lo)`` of the exact sequences
    (per unit of ``n``): ``leading`` (coefficient of ``pi``) and ``form`` (the linear form in
    ``1`` and ``pi``); for Hata also ``form_log2`` (the companion form ``v log 2 + u12``).

    Finite-``n`` corrections are ``O(1 / n)``; the slopes are used only to decide *which*
    certified rate belongs to which sequence."""
    spec = _check_name(name)
    step = spec["index_step"]
    n_lo = n_lo if n_lo is not None else 20 * step
    n_hi = n_hi if n_hi is not None else 40 * step
    out: dict[str, float] = {}
    with mpmath.workdps(60 + 8 * n_hi):
        pi, log2 = mpmath.pi, mpmath.log(2)

        def q(x: Fraction) -> Any:
            return mpmath.mpf(x.numerator) / x.denominator

        def sizes(n: int) -> dict[str, Any]:
            if spec["family"] == "hata":
                f = hata_form(n)
                v = mpmath.mpc(q(f["v"][0]), q(f["v"][1]))
                P = mpmath.mpc(q(f["P"][0]), q(f["P"][1]))
                u = mpmath.mpc(q(f["u12"][0]), q(f["u12"][1]))
                return {"leading": abs(v), "form": abs(v * pi - P), "form_log2": abs(v * log2 + u)}
            rat, coeff = (salikhov_form if name == "salikhov_2008" else zz_form)(n)
            return {"leading": abs(q(coeff)), "form": abs(q(rat) + q(coeff) * pi)}

        s_lo, s_hi = sizes(n_lo), sizes(n_hi)
        for key in s_lo:
            out[key] = float((mpmath.log(s_hi[key]) - mpmath.log(s_lo[key])) / (n_hi - n_lo))
    return out


def identify_roles(name: str, log_values: Sequence[Any] | None = None) -> dict[str, Any]:
    """Match each empirical slope to the nearest certified rate and compare with the roles
    used for the bound (``roles`` in the benchmark specification).  ``consistent`` is ``True``
    iff the leading coefficient and the form in ``1, pi`` are matched to those roles."""
    spec = _check_name(name)
    if log_values is None:
        log_values = saddle_rates(name)["log_abs_values"]
    mids = [float(sum(_iv_bounds(x)) / 2) for x in log_values]
    slopes = empirical_rates(name)
    matched = {k: min(range(len(mids)), key=lambda i: abs(mids[i] - v)) for k, v in slopes.items()}
    # complex-conjugate critical points carry the same rate: compare the rates, not the indices
    same = lambda i, j: abs(mids[i] - mids[j]) < 1e-9  # noqa: E731
    ok = same(matched["leading"], spec["roles"]["leading"]) and same(matched["form"], spec["roles"]["form"])
    return {"slopes": slopes, "matched_rank": matched, "consistent": bool(ok)}


# =============================================================================================
# 10. The bound
# =============================================================================================
def _measure(arith: Any, log_form: Any, log_leading: Any) -> Any:
    """``1 + sigma / tau`` with ``sigma = arith + log_leading`` and ``tau = -(arith + log_form)``.

    This is the conclusion of Hata's Lemma 2.1 / Remark 2.1 (used verbatim by Salikhov and by
    Zeilberger-Zudilin): if ``q_n theta - p_n = eps_n`` with integers (or Gaussian integers)
    ``p_n, q_n``, ``lim (1/n) log |q_n| = sigma`` and ``limsup (1/n) log |eps_n| <= -tau``
    with ``sigma, tau > 0``, then ``theta`` has irrationality measure at most ``1 + sigma/tau``."""
    sigma = arith + log_leading
    tau = -(arith + log_form)
    if not (_iv_bounds(sigma)[0] > 0 and _iv_bounds(tau)[0] > 0):
        raise ArithmeticError("sigma and tau are not certified positive")
    return 1 + sigma / tau


@lru_cache(maxsize=None)
def _blind_bound_cached(name: str, dps: int, density_terms: int, with_recurrence: bool) -> dict[str, Any]:
    spec = _check_name(name)
    with interval_precision(dps):
        lo, hi = spec["saved_interval"]
        dens = density_constant(lo, hi, density_terms)
        dens_closed = density_constant_digamma(lo, hi)
        arith = arithmetic_exponent(name, density=dens)
        arith_closed = arithmetic_exponent(name, density=dens_closed)
        roles = spec["roles"]
        sad = saddle_rates(name)["log_abs_values"]
        mu_saddle = _measure(arith, sad[roles["form"]], sad[roles["leading"]])
        ref_lo, ref_hi = _iv_bounds(_measure(arith_closed, sad[roles["form"]], sad[roles["leading"]]))
        result: dict[str, Any] = {
            "benchmark": name,
            "citation": spec["citation"],
            "arithmetic_exponent": _enclosure_strings(arith),
            "saved_prime_density": _enclosure_strings(dens),
            "saved_prime_density_digamma": _enclosure_strings(dens_closed),
            "density_methods_agree": _iv_meet(dens, dens_closed),
            "saddle": {
                "log_abs_critical_values": [_enclosure_strings(x) for x in sad],
                "mu_upper_bound": _enclosure_strings(mu_saddle),
            },
        }
        lo_f, hi_f = _iv_bounds(mu_saddle)
        if with_recurrence:
            rec = recurrence_rates(name)
            rl = rec["log_abs_values"]
            mu_rec = _measure(arith, rl[roles["form"]], rl[roles["leading"]])
            fit = rec["fit"]
            agree = _iv_meet(mu_rec, mu_saddle)
            result["recurrence"] = {
                "independent_of_saddle_method": True,
                "order": fit["order"],
                "degree": fit["degree"],
                "index_step": fit["index_step"],
                "terms_used": fit["terms_used"],
                "primes_used": fit["primes_used"],
                "verified_instances": fit["verified_instances"],
                "characteristic_polynomial_monic": [[str(c[0]), str(c[1])] for c in fit["characteristic_monic"]],
                "characteristic_polynomial_integer": integer_characteristic_polynomial(fit),
                "log_abs_characteristic_roots": [_enclosure_strings(x) for x in rl],
                "mu_upper_bound": _enclosure_strings(mu_rec),
            }
            result["methods_agree"] = agree
            if agree:
                rl_lo, rl_hi = _iv_bounds(mu_rec)
                lo_f, hi_f = max(lo_f, rl_lo), min(hi_f, rl_hi)
                rr_lo, rr_hi = _iv_bounds(_measure(arith_closed, rl[roles["form"]], rl[roles["leading"]]))
                if rr_lo <= ref_hi and ref_lo <= rr_hi:
                    ref_lo, ref_hi = max(ref_lo, rr_lo), min(ref_hi, rr_hi)
        else:
            result["recurrence"] = {"independent_of_saddle_method": False, "note": "not run"}
            result["methods_agree"] = None
        result["mu_upper_bound"] = [_decimal(lo_f, 40, up=False), _decimal(hi_f, 40, up=True)]
        result["mu_upper_bound_fraction_bounds"] = [str(lo_f), str(hi_f)]
        # Same bound with the saved-prime constant evaluated as psi(hi) - psi(lo) by Gauss's
        # digamma theorem instead of the elementary series enclosure: many more digits.
        result["mu_upper_bound_refined"] = [_decimal(ref_lo, 40, up=False), _decimal(ref_hi, 40, up=True)]
        result["empirical_role_check"] = identify_roles(name, sad)
        if spec["family"] == "hata":
            result["note"] = (
                "Hata's theorem is a linear-independence measure mu = sigma/tau for (1, pi, log 2) "
                "with Gaussian-integer approximants; the bound for pi is 1 + sigma/tau."
            )
    return result


def blind_bound(name: str, dps: int = DEFAULT_IV_DPS, density_terms: int = 20000, with_recurrence: bool = True) -> dict[str, Any]:
    """Certified enclosure of the benchmark's upper bound ``1 + sigma/tau`` for ``mu(pi)``.

    ``mu_upper_bound`` is ``[lower, upper]`` as decimal strings rounded outward; when both
    methods ran and agree it is the intersection of their enclosures.  The value is JSON-safe."""
    return json.loads(json.dumps(_blind_bound_cached(name, dps, density_terms, with_recurrence)))


def bound_interval(name: str, **kwargs: Any) -> tuple[Fraction, Fraction]:
    """``(lower, upper)`` exact rational bounds of the certified enclosure."""
    lo, hi = blind_bound(name, **kwargs)["mu_upper_bound_fraction_bounds"]
    return Fraction(lo), Fraction(hi)


def blind_report(small_n: int = 3, audit_n: Sequence[int] = (4, 10, 20), **kwargs: Any) -> dict[str, Any]:
    """Full JSON-safe blind report: bounds, a few exact forms, and denominator audits."""
    report: dict[str, Any] = {
        "schema": SCHEMA_BLIND,
        "generated_by": "irrationality_lab.blind_audit.verify_t3_1_blind",
        "benchmarks": {},
    }
    for name in BENCHMARK_NAMES:
        spec = BENCHMARKS[name]
        step = spec["index_step"]
        entry = blind_bound(name, **kwargs)
        entry["id"] = name
        forms = []
        for t in range(1, small_n + 1):
            n = step * t
            if spec["family"] == "hata":
                f = hata_form(n)
                forms.append({"n": n, "v": [str(f["v"][0]), str(f["v"][1])], "P": [str(f["P"][0]), str(f["P"][1])]})
            else:
                rat, coeff = (salikhov_form if name == "salikhov_2008" else zz_form)(n)
                forms.append({"n": n, "a": str(rat), "b": str(coeff)})
        entry["exact_forms"] = forms
        audits = []
        for t in audit_n:
            a = padic_audit(name, step * t)
            audits.append({k: a[k] for k in ("n", "integral", "worst_violation", "claimed_subset_of_observed", "common_content")})
        entry["denominator_audits"] = audits
        report["benchmarks"][name] = entry
    return report


# =============================================================================================
# 11. Fail-closed cross-check of a report produced elsewhere
# =============================================================================================
_NAME_PATTERNS = {
    "hata_1993": re.compile(r"hata", re.I),
    "salikhov_2008": re.compile(r"salikhov", re.I),
    "zeilberger_zudilin_2020": re.compile(r"zeilberger|zudilin|(?<![a-z])zz(?![a-z])", re.I),
}
_LABEL_KEYS = ("id", "name", "benchmark", "label", "key", "source", "reference", "paper", "author", "authors", "title", "citation")
_BOUND_KEYS = (
    "mu_upper_bound",
    "mu_pi_upper_bound",
    "irrationality_measure_upper_bound",
    "mu_upper",
    "mu_bound",
    "irrationality_measure_bound",
    "irrationality_measure",
    "upper_bound",
    "mu_pi",
    "mu",
    "bound",
)
_FORM_LIST_KEYS = ("exact_forms", "linear_forms", "forms", "small_n_forms")


def _norm_key(k: str) -> str:
    return re.sub(r"[^a-z0-9]+", "_", k.lower()).strip("_")


def _reject_constant(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant {token!r} is not allowed")


def _parse_number(x: Any) -> Fraction | None:
    """Exact rational value of a JSON number or numeric string; ``None`` if not a finite number."""
    if isinstance(x, bool) or x is None:
        return None
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, float):
        return Fraction(repr(x)) if math.isfinite(x) else None
    if isinstance(x, str):
        s = x.strip().rstrip(".").rstrip("…").strip()
        s = re.sub(r"\.\.\.$", "", s).strip()
        if not re.fullmatch(r"[-+]?(\d+(\.\d*)?|\.\d+)([eE][-+]?\d+)?|[-+]?\d+\s*/\s*\d+", s):
            return None
        try:
            return Fraction(s.replace(" ", ""))
        except (ValueError, ZeroDivisionError):
            return None
    return None


def _parse_bound(x: Any) -> tuple[Fraction, Fraction] | None:
    """A point value or an interval ``[lo, hi]`` / ``{"lo": .., "hi": ..}`` as exact bounds."""
    v = _parse_number(x)
    if v is not None:
        return v, v
    pair: Sequence[Any] | None = None
    if isinstance(x, (list, tuple)) and len(x) == 2:
        pair = x
    elif isinstance(x, dict):
        keys = {_norm_key(k): val for k, val in x.items()}
        for a, b in (("lo", "hi"), ("lower", "upper"), ("min", "max")):
            if a in keys and b in keys:
                pair = (keys[a], keys[b])
                break
    if pair is None:
        return None
    lo, hi = _parse_number(pair[0]), _parse_number(pair[1])
    if lo is None or hi is None or lo > hi:
        return None
    return lo, hi


def _label_of(node: dict[str, Any], parent_key: str | None) -> str:
    parts = [parent_key or ""]
    for k, v in node.items():
        if _norm_key(k) in _LABEL_KEYS and isinstance(v, (str, list)):
            parts.append(" ".join(v) if isinstance(v, list) and all(isinstance(i, str) for i in v) else str(v))
    return " | ".join(parts)


def _find_benchmark_nodes(doc: Any) -> dict[str, list[tuple[str, dict[str, Any]]]]:
    """For each benchmark the dict nodes whose own label names it and no other benchmark."""
    found: dict[str, list[tuple[str, dict[str, Any]]]] = {k: [] for k in BENCHMARK_NAMES}

    def walk(node: Any, path: str, parent_key: str | None) -> None:
        if isinstance(node, dict):
            label = _label_of(node, parent_key)
            hits = [name for name, pat in _NAME_PATTERNS.items() if pat.search(label)]
            if len(hits) == 1:
                found[hits[0]].append((path, node))
                return  # do not descend: sub-nodes belong to this benchmark
            for k, v in node.items():
                walk(v, f"{path}/{k}", k)
        elif isinstance(node, list):
            for i, v in enumerate(node):
                walk(v, f"{path}[{i}]", parent_key)

    walk(doc, "", None)
    return found


def _collect_bounds(node: Any, path: str) -> list[tuple[int, str, Any]]:
    """All ``(priority, path, raw value)`` under ``node`` whose key is a recognised bound key."""
    out: list[tuple[int, str, Any]] = []
    if isinstance(node, dict):
        for k, v in node.items():
            nk = _norm_key(k)
            if nk in _BOUND_KEYS:
                out.append((_BOUND_KEYS.index(nk), f"{path}/{k}", v))
            else:
                out.extend(_collect_bounds(v, f"{path}/{k}"))
    elif isinstance(node, list):
        for i, v in enumerate(node):
            out.extend(_collect_bounds(v, f"{path}[{i}]"))
    return out


def _check_forms(name: str, node: dict[str, Any], path: str) -> list[dict[str, Any]]:
    """Optional check of exact small-``n`` forms, by the normalisation-free ratio ``a / b``."""
    out: list[dict[str, Any]] = []
    if BENCHMARKS[name]["family"] != "szz":
        return out
    getter = salikhov_form if name == "salikhov_2008" else zz_form
    for k, v in node.items():
        if _norm_key(k) not in _FORM_LIST_KEYS or not isinstance(v, list):
            continue
        for i, item in enumerate(v):
            where = f"{path}/{k}[{i}]"
            if not isinstance(item, dict):
                out.append({"path": where, "status": "UNPARSEABLE"})
                continue
            keys = {_norm_key(kk): vv for kk, vv in item.items()}
            n = keys.get("n")
            a = _parse_number(keys.get("a", keys.get("a_n", keys.get("rational"))))
            b = _parse_number(keys.get("b", keys.get("b_n", keys.get("pi_coefficient"))))
            if not isinstance(n, int) or isinstance(n, bool) or a is None or b is None or b == 0 or not 0 <= n <= 400:
                out.append({"path": where, "status": "UNPARSEABLE"})
                continue
            try:
                mine_a, mine_b = getter(n)
            except DegenerateFormError as exc:
                out.append({"path": where, "status": "MISMATCH", "detail": str(exc)})
                continue
            ok = mine_b != 0 and a * mine_b == b * mine_a
            out.append({"path": where, "n": n, "status": "MATCH" if ok else "MISMATCH"})
    return out


def cross_check_report(report_path: Path | str, abs_tol: Fraction | float | str = Fraction(1, 10**6), **bound_kwargs: Any) -> dict[str, Any]:
    """Validate a ``t3_1_benchmarks.json`` file against the blind enclosures.  Fails closed.

    For each of the three benchmarks the file must contain a JSON object whose identifying
    string (its key in the parent object, or a field such as ``id`` / ``name`` / ``benchmark``
    / ``citation``) names exactly one benchmark (``hata``, ``salikhov``, ``zeilberger`` /
    ``zudilin`` / ``zz``).  Inside it the reported bound is read from the best-ranked key among
    ``mu_upper_bound``, ``irrationality_measure_upper_bound``, ``mu_upper``, ``mu_bound``,
    ``irrationality_measure``, ``upper_bound``, ``mu_pi``, ``mu``, ``bound``; it may be a
    number, a decimal string or an interval.

    Status per benchmark: ``MATCH`` iff the reported value (or interval) meets the blind
    enclosure widened by ``abs_tol``.  Everything else is a failure: ``MISSING`` (no such
    object), ``AMBIGUOUS`` (several objects or several disagreeing values), ``UNPARSEABLE``
    (no recognised key, a non-numeric or non-finite value), ``MISMATCH``.

    The verdict is ``PASS`` only if all three are ``MATCH`` and no optional exact-form check
    (``exact_forms`` lists with ``n``, ``a``, ``b``; Salikhov and Zeilberger-Zudilin only,
    compared through the ratio ``a/b``) is a ``MISMATCH`` or ``UNPARSEABLE``.  A missing or
    malformed file, and JSON containing ``NaN`` or ``Infinity``, give ``FAIL``.  Fields that
    were not examined are not endorsed: only the items listed in the result were checked."""
    result: dict[str, Any] = {
        "schema": SCHEMA_CROSS,
        "report_path": str(report_path),
        "verdict": "FAIL",
        "reasons": [],
        "benchmarks": {},
        "optional_checks": [],
        "checked": "upper bounds for mu(pi); exact forms where listed; nothing else",
    }
    tol = Fraction(str(abs_tol)) if not isinstance(abs_tol, Fraction) else abs_tol
    if tol < 0:
        result["reasons"].append("negative tolerance")
        return result
    try:
        text = Path(report_path).read_text(encoding="utf-8")
        doc = json.loads(text, parse_constant=_reject_constant)
    except (OSError, ValueError, RecursionError) as exc:
        result["reasons"].append(f"cannot read report: {exc}")
        return result
    nodes = _find_benchmark_nodes(doc)
    all_match = True
    for name in BENCHMARK_NAMES:
        entry: dict[str, Any] = {"status": "MISSING"}
        result["benchmarks"][name] = entry
        try:
            lo, hi = bound_interval(name, **bound_kwargs)
        except Exception as exc:  # the blind side must never fail open
            entry["status"] = "BLIND_ERROR"
            entry["detail"] = repr(exc)
            all_match = False
            continue
        entry["blind_enclosure"] = [_decimal(lo, 30, up=False), _decimal(hi, 30, up=True)]
        cands = nodes[name]
        if not cands:
            all_match = False
            continue
        if len(cands) > 1:
            entry["status"] = "AMBIGUOUS"
            entry["detail"] = "several objects name this benchmark: " + ", ".join(p or "/" for p, _ in cands)
            all_match = False
            continue
        path, node = cands[0]
        bounds = _collect_bounds(node, path)
        if not bounds:
            entry["status"] = "UNPARSEABLE"
            entry["detail"] = "no recognised bound key under " + (path or "/")
            all_match = False
            continue
        best = min(b[0] for b in bounds)
        chosen = [(p, raw) for prio, p, raw in bounds if prio == best]
        parsed = [(p, _parse_bound(raw)) for p, raw in chosen]
        if any(v is None for _, v in parsed):
            entry["status"] = "UNPARSEABLE"
            entry["detail"] = "non-numeric or non-finite value at " + ", ".join(p for p, v in parsed if v is None)
            all_match = False
            continue
        values = {v for _, v in parsed}
        if len(values) > 1:
            entry["status"] = "AMBIGUOUS"
            entry["detail"] = "disagreeing values at " + ", ".join(p for p, _ in parsed)
            all_match = False
            continue
        r_lo, r_hi = parsed[0][1]  # type: ignore[misc]
        entry["reported_path"] = parsed[0][0]
        entry["reported"] = [str(r_lo), str(r_hi)] if r_lo != r_hi else str(r_lo)
        ok = r_lo <= hi + tol and r_hi >= lo - tol
        entry["status"] = "MATCH" if ok else "MISMATCH"
        gap = max(lo - r_hi, r_lo - hi, Fraction(0))
        entry["distance_to_enclosure"] = _decimal(gap, 30, up=True)
        if not ok:
            all_match = False
        for chk in _check_forms(name, node, path):
            chk["benchmark"] = name
            result["optional_checks"].append(chk)
            if chk["status"] != "MATCH":
                all_match = False
    for name in BENCHMARK_NAMES:
        st = result["benchmarks"][name]["status"]
        if st != "MATCH":
            result["reasons"].append(f"{name}: {st}")
    for chk in result["optional_checks"]:
        if chk["status"] != "MATCH":
            result["reasons"].append(f"{chk['benchmark']}: exact form {chk['status']} at {chk['path']}")
    if all_match:
        result["verdict"] = "PASS"
    return result


# =============================================================================================
# 12. Command line
# =============================================================================================
def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.add_argument("--json", action="store_true", help="print the full blind report as JSON")
    parser.add_argument("--cross-check", metavar="PATH", help="validate a t3_1_benchmarks.json file")
    parser.add_argument("--no-recurrence", action="store_true", help="skip the recurrence method")
    parser.add_argument("--audit-upto", metavar="N", type=int, help="exact denominator audit for every index n <= N")
    args = parser.parse_args(list(argv) if argv is not None else None)
    kwargs = {"with_recurrence": not args.no_recurrence}
    if args.cross_check:
        res = cross_check_report(args.cross_check, **kwargs)
        print(json.dumps(res, indent=1))
        return 0 if res["verdict"] == "PASS" else 1
    if args.audit_upto:
        summaries = [audit_range(name, args.audit_upto) for name in BENCHMARK_NAMES]
        print(json.dumps(summaries, indent=1))
        return 0 if all(x["all_integral"] and not x["saved_set_violations"] for x in summaries) else 1
    if args.json:
        print(json.dumps(blind_report(**kwargs), indent=1))
        return 0
    for name in BENCHMARK_NAMES:
        b = blind_bound(name, **kwargs)
        lo, hi = b["mu_upper_bound"]
        print(f"{name}: mu(pi) <= [{lo[:28]}, {hi[:28]}]  methods agree: {b['methods_agree']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
