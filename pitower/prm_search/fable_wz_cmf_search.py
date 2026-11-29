"""Clean-room Wilf-Zeilberger certificate / conservative-matrix-field (CMF) explorer.

PiTower Round 4, Track III (R4.2a / R4.2b).  Everything in this module is derived
directly from the mathematics of hypergeometric rational summands:

* a *kernel* is a rational function ``R(t) = scale * prod_c (t + c)^{e_c}`` with exact
  ``gmpy2.mpq`` data, normally assembled from integer-valued *bricks*
  ``(t + a)_m / m!`` and ``m! / (t + b)_{m+1}``;
* a *linear form* is the exact partial-fraction evaluation of a (possibly twisted)
  sum ``sum_m w * sigma^m * R(s + m)`` as a rational combination of Hurwitz-type
  constants (zeta(2), zeta(3), Catalan G, L(2, chi_-3), ...) plus a rational number;
* a *WZ certificate* is the Gosper-Zeilberger telescoper of a finite set of
  contiguous kernels, found by exact linear algebra and re-verified as a polynomial
  identity on more points than its degree;
* a *conservative matrix field* is the family of contiguity matrices ``M_i(x)`` these
  certificates generate on the parameter lattice; flatness
  ``M_j(x + e_i) M_i(x) = M_i(x + e_j) M_j(x)`` is checked exactly.

Nothing here is copied from any external repository.

Certification vocabulary (used consistently in reports):

* ``exponents_enclosed``  - growth/decay exponents are interval-enclosed;
* ``remainder_rate_proved`` - the remainder is proved to follow the claimed root;
* ``denominator_law_proved`` - the denominator bound is proved for all n.

A bound is called *certified* only when all three hold; otherwise it is reported as
conditional / numerical.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Iterable, Sequence

import gmpy2
import mpmath as mp
from gmpy2 import mpq, mpz

__all__ = [
    # kernels and exact linear forms
    "Kernel",
    "Coset",
    "SumSpec",
    "LinearForm",
    "linear_form",
    "NAMED_CONSTANT_TABLE",
    "iv_constant",
    # WZ certificates and conservative matrix fields
    "WZCertificate",
    "find_wz_relation",
    "verify_wz_certificate",
    "HyperCMF",
    "cmf_zeta2_beukers",
    "cmf_zeta2_2d",
    "cmf_zeta3_2d",
    "cmf_L3_cubic",
    "cmf_G_symmetric",
    # trajectories, exponents, denominators
    "Ray",
    "two_term_form",
    "remainder_iv",
    "score_ray",
    "window_valuations",
    "validate_window_bound",
    "certified_window_exponent",
    "certified_laplace_exponent",
    "certified_growth_bound",
    "mu_interval",
    # transformation orbits
    "Representation",
    "beukers_generators",
    "beukers_orbit",
    "beukers_representations",
    "orbit_bound",
    "orbit_law",
]


# --------------------------------------------------------------------------------------
# Section 0: small exact helpers
# --------------------------------------------------------------------------------------

def _q(x) -> mpq:
    """Coerce ints / Fractions / strings / mpz / mpq to an exact ``mpq``."""
    if isinstance(x, type(mpq(0))):
        return x
    if isinstance(x, Fraction):
        return mpq(x.numerator, x.denominator)
    if isinstance(x, (int, str)) or isinstance(x, type(mpz(0))):
        return mpq(x)
    raise TypeError(f"cannot coerce {type(x).__name__} to mpq exactly")


def _is_int(x: mpq) -> bool:
    return x.denominator == 1


def _floor(x: mpq) -> int:
    return int(gmpy2.f_div(x.numerator, x.denominator))


def _ceil(x: mpq) -> int:
    return int(gmpy2.c_div(x.numerator, x.denominator))


# --------------------------------------------------------------------------------------
# Section 1: kernels
# --------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Kernel:
    """Rational summand ``R(t) = scale * prod (t + c)^e`` with exact rational data."""

    scale: mpq
    factors: tuple[tuple[mpq, int], ...]  # sorted by c, all e != 0

    @staticmethod
    def build(
        num: Iterable[tuple[object, int]] = (),
        den: Iterable[tuple[object, int]] = (),
        extra: Iterable[tuple[object, int]] = (),
        scale: object = 1,
        normalize: bool = True,
    ) -> "Kernel":
        """Assemble a kernel from bricks.

        ``num`` brick ``(a, m)``  ->  ``(t + a)_m / m!``        (integer-valued polynomial)
        ``den`` brick ``(b, m)``  ->  ``m! / (t + b)_{m+1}``    (binomial partial fractions)
        ``extra`` entry ``(c, e)`` ->  ``(t + c)^e``            (e.g. well-poised ``t + n/2``)
        """
        exps: dict[mpq, int] = {}
        s = _q(scale)
        for a, m in num:
            if m < 0:
                raise ValueError(f"negative numerator brick length {m}")
            a = _q(a)
            for i in range(m):
                exps[a + i] = exps.get(a + i, 0) + 1
            if normalize:
                s /= gmpy2.fac(m)
        for b, m in den:
            if m < 0:
                raise ValueError(f"negative denominator brick length {m}")
            b = _q(b)
            for i in range(m + 1):
                exps[b + i] = exps.get(b + i, 0) - 1
            if normalize:
                s *= gmpy2.fac(m)
        for c, e in extra:
            c = _q(c)
            exps[c] = exps.get(c, 0) + e
        factors = tuple(sorted((c, e) for c, e in exps.items() if e != 0))
        return Kernel(s, factors)

    # -- basic structure ---------------------------------------------------------
    @property
    def degree(self) -> int:
        """Degree at infinity (numerator degree minus denominator degree)."""
        return sum(e for _, e in self.factors)

    def poles(self) -> list[tuple[mpq, int]]:
        """Poles as ``(c, order)`` meaning a pole of that order at ``t = -c``."""
        return [(c, -e) for c, e in self.factors if e < 0]

    def exponent(self, c: mpq) -> int:
        for cc, e in self.factors:
            if cc == c:
                return e
        return 0

    def eval(self, t: object) -> mpq:
        """Exact value ``R(t)``; raises ``ZeroDivisionError`` on a pole."""
        t = _q(t)
        num = mpz(1)
        den = mpz(1)
        # accumulate numerator / denominator as integers and reduce once at the end
        for c, e in self.factors:
            v = t + c
            if v == 0:
                if e > 0:
                    return mpq(0)
                raise ZeroDivisionError(f"pole of R at t = {t}")
            if e > 0:
                num *= v.numerator ** e
                den *= v.denominator ** e
            else:
                num *= v.denominator ** (-e)
                den *= v.numerator ** (-e)
        return self.scale * mpq(num, den)

    def laurent(self, c: mpq, order: int) -> list[mpq]:
        """Laurent coefficients ``[C_order, ..., C_1]`` of ``R`` at the pole ``t = -c``.

        ``R(t) = sum_{j=1}^{order} C_j / (t + c)^j + O(1)``.
        """
        c = _q(c)
        num = mpz(1)
        den = mpz(1)
        # power sums s_m = sum_{c' != c} e_{c'} / (c' - c)^m
        sums = [mpq(0)] * order  # sums[m-1] = s_m
        for cc, e in self.factors:
            if cc == c:
                continue
            d = cc - c
            if e > 0:
                num *= d.numerator ** e
                den *= d.denominator ** e
            else:
                num *= d.denominator ** (-e)
                den *= d.numerator ** (-e)
            if order > 1:
                inv = 1 / d
                pw = inv
                for m in range(1, order):
                    sums[m - 1] += e * pw
                    pw *= inv
        g0 = self.scale * mpq(num, den)
        # g(eps)/g0 = exp( sum_{m>=1} (-1)^{m+1} s_m eps^m / m ) =: sum h_k eps^k
        h = [mpq(1)]
        for k in range(1, order):
            acc = mpq(0)
            for m in range(1, k + 1):
                sgn = 1 if (m % 2 == 1) else -1
                acc += sgn * sums[m - 1] * h[k - m]
            h.append(acc / k)
        # R = g(eps) / eps^order  =>  C_{order - k} = g0 * h_k
        return [g0 * h[k] for k in range(order)]


# --------------------------------------------------------------------------------------
# Section 2: exact linear forms from (twisted) sums of a kernel
# --------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Coset:
    """One summation coset: ``sum_{m >= 0} weight * sigma^m * R(shift + m)``."""

    shift: mpq
    weight: mpq = mpq(1)
    sigma: int = 1


@dataclass(frozen=True)
class SumSpec:
    """A finite combination of cosets; ``deriv=1`` sums ``-R'(t)`` instead of ``R(t)``."""

    cosets: tuple[Coset, ...]
    deriv: int = 0

    @staticmethod
    def plain(start: object = 0) -> "SumSpec":
        return SumSpec((Coset(_q(start)),))

    @staticmethod
    def derivative(start: object = 0) -> "SumSpec":
        return SumSpec((Coset(_q(start)),), deriv=1)

    @staticmethod
    def alternating(start: object = 0) -> "SumSpec":
        return SumSpec((Coset(_q(start), mpq(1), -1),))

    @staticmethod
    def chi3(start: object = 0) -> "SumSpec":
        """``sum_m [R(start + m + 1/3) - R(start + m + 2/3)]`` (character mod 3)."""
        s = _q(start)
        return SumSpec((Coset(s + mpq(1, 3), mpq(1)), Coset(s + mpq(2, 3), mpq(-1))))

    @staticmethod
    def chi4(start: object = 0) -> "SumSpec":
        """``sum_m (-1)^m R(start + m + 1/2)`` (character mod 4 after doubling)."""
        return SumSpec((Coset(_q(start) + mpq(1, 2), mpq(1), -1),))


# Primitive constants are keyed as (kind, j, a0) with a0 in (0, 1]:
#   ("zeta", j, a0) = sum_{m>=0} 1/(m + a0)^j          (j >= 2)
#   ("eta",  j, a0) = sum_{m>=0} (-1)^m/(m + a0)^j     (j >= 1)
#   ("psi",  1, a0) = digamma(a0)                      (regularised j = 1 Hurwitz sums)
PrimKey = tuple[str, int, mpq]


def _T(**kw: object) -> dict[str, mpq]:
    return {k: _q(v) for k, v in kw.items()}


#: Exact expansions of primitive constants over named periods.  Every row is a classical
#: identity and is re-verified numerically at high precision in the test-suite.
NAMED_CONSTANT_TABLE: dict[PrimKey, dict[str, mpq]] = {
    ("zeta", 2, mpq(1)): _T(zeta2=1),
    ("zeta", 2, mpq(1, 2)): _T(zeta2=3),
    ("zeta", 2, mpq(1, 3)): _T(zeta2=4, L3=Fraction(9, 2)),
    ("zeta", 2, mpq(2, 3)): _T(zeta2=4, L3=Fraction(-9, 2)),
    ("zeta", 2, mpq(1, 4)): _T(zeta2=6, G=8),
    ("zeta", 2, mpq(3, 4)): _T(zeta2=6, G=-8),
    ("zeta", 2, mpq(1, 6)): _T(zeta2=12, L3=Fraction(45, 2)),
    ("zeta", 2, mpq(5, 6)): _T(zeta2=12, L3=Fraction(-45, 2)),
    ("eta", 2, mpq(1)): _T(zeta2=Fraction(1, 2)),
    ("eta", 2, mpq(1, 2)): _T(G=4),
    ("eta", 2, mpq(1, 3)): _T(zeta2=2, L3=Fraction(27, 4)),
    ("eta", 2, mpq(2, 3)): _T(zeta2=-2, L3=Fraction(27, 4)),
    ("zeta", 3, mpq(1)): _T(zeta3=1),
    ("zeta", 3, mpq(1, 2)): _T(zeta3=7),
    ("eta", 3, mpq(1)): _T(zeta3=Fraction(3, 4)),
    ("eta", 4, mpq(1)): _T(zeta4=Fraction(7, 8)),
    ("zeta", 4, mpq(1)): _T(zeta4=1),
    ("zeta", 4, mpq(1, 2)): _T(zeta4=15),
    ("zeta", 5, mpq(1)): _T(zeta5=1),
    ("psi", 1, mpq(1)): _T(gamma=-1),
    ("psi", 1, mpq(1, 2)): _T(gamma=-1, log2=-2),
    ("psi", 1, mpq(1, 3)): _T(gamma=-1, log3=Fraction(-3, 2), pi_sqrt3=Fraction(-1, 2)),
    ("psi", 1, mpq(2, 3)): _T(gamma=-1, log3=Fraction(-3, 2), pi_sqrt3=Fraction(1, 2)),
    ("psi", 1, mpq(1, 4)): _T(gamma=-1, log2=-3, pi=Fraction(-1, 2)),
    ("psi", 1, mpq(3, 4)): _T(gamma=-1, log2=-3, pi=Fraction(1, 2)),
    ("psi", 1, mpq(1, 6)): _T(gamma=-1, log2=-2, log3=Fraction(-3, 2), pi_sqrt3=Fraction(-3, 2)),
    ("psi", 1, mpq(5, 6)): _T(gamma=-1, log2=-2, log3=Fraction(-3, 2), pi_sqrt3=Fraction(3, 2)),
    ("eta", 1, mpq(1)): _T(log2=1),
    ("eta", 1, mpq(1, 2)): _T(pi=Fraction(1, 2)),
    ("eta", 1, mpq(1, 3)): _T(log2=1, pi_sqrt3=1),
    ("eta", 1, mpq(2, 3)): _T(log2=-1, pi_sqrt3=1),
}


def prim_key_name(key: PrimKey) -> str:
    kind, j, a0 = key
    return f"{kind}({j},{a0.numerator}/{a0.denominator})"


def _polar_sum(j: int, a: mpq, sigma: int) -> tuple[PrimKey, mpq, mpq]:
    """Return ``(key, mult, rat)`` with ``sum_{m>=0} sigma^m/(m+a)^j = mult*CONST(key) + rat``.

    For ``sigma = +1, j = 1`` the (divergent) sum is represented by the formal key
    ``("zeta", 1, a0)``; the caller must check that the total coefficient vanishes and
    then substitutes ``-psi(a0)``.
    """
    if _is_int(a) and a <= 0:
        raise ZeroDivisionError("summation set hits a pole of the kernel")
    r = _ceil(a) - 1  # a = a0 + r with a0 in (0, 1]
    a0 = a - r
    rat = mpq(0)
    if sigma == 1:
        if r >= 0:
            for i in range(r):
                rat -= 1 / (a0 + i) ** j
        else:
            for i in range(r, 0):
                rat += 1 / (a0 + i) ** j
        return ("zeta", j, a0), mpq(1), rat
    if sigma == -1:
        sgn = -1 if (r % 2) else 1
        if r >= 0:
            for i in range(r):
                rat -= (-1 if (i % 2) else 1) / (a0 + i) ** j
        else:
            for i in range(r, 0):
                rat += (-1 if (i % 2) else 1) / (a0 + i) ** j
        return ("eta", j, a0), mpq(sgn), sgn * rat
    raise ValueError("sigma must be +1 or -1")


@dataclass
class LinearForm:
    """Exact value of a kernel sum: ``rational + sum_k coeff_k * PRIMITIVE_k``."""

    rational: mpq
    prim: dict[PrimKey, mpq]

    def named(self) -> tuple[dict[str, mpq], dict[str, mpq]]:
        """Expand over named periods; returns ``(named_coeffs, unresolved_primitives)``.

        ``named_coeffs["1"]`` is the rational part.  Euler's gamma must cancel exactly
        (it does whenever the kernel sum converges) and is dropped after that check.
        """
        out: dict[str, mpq] = {"1": self.rational}
        unresolved: dict[str, mpq] = {}
        for key, coef in self.prim.items():
            if coef == 0:
                continue
            row = NAMED_CONSTANT_TABLE.get(key)
            if row is None:
                unresolved[prim_key_name(key)] = coef
                continue
            for name, mult in row.items():
                out[name] = out.get(name, mpq(0)) + coef * mult
        if out.get("gamma", mpq(0)) != 0:
            raise ArithmeticError("Euler gamma failed to cancel: divergent kernel sum")
        out.pop("gamma", None)
        out = {k: v for k, v in out.items() if (v != 0 or k == "1")}
        return out, unresolved

    def periods(self) -> set[str]:
        named, unresolved = self.named()
        return ({k for k in named if k != "1"}) | set(unresolved)

    def coeff(self, name: str) -> mpq:
        return self.named()[0].get(name, mpq(0))

    def numeric(self, dps: int = 50) -> mp.mpf:
        """Non-rigorous numerical value (used only for cross-checks)."""
        with mp.workdps(dps + 10):
            total = mp.mpf(self.rational.numerator) / mp.mpf(self.rational.denominator)
            for (kind, j, a0), coef in self.prim.items():
                a = mp.mpf(a0.numerator) / mp.mpf(a0.denominator)
                if kind == "zeta":
                    v = mp.zeta(j, a)
                elif kind == "psi":
                    v = mp.digamma(a)
                else:  # eta
                    v = (mp.zeta(j, a / 2) - mp.zeta(j, (a + 1) / 2)) / mp.mpf(2) ** j if j > 1 else (
                        (mp.digamma((a + 1) / 2) - mp.digamma(a / 2)) / 2
                    )
                total += (mp.mpf(coef.numerator) / mp.mpf(coef.denominator)) * v
            return +total


def linear_form(kernel: Kernel, spec: SumSpec) -> LinearForm:
    """Exact partial-fraction evaluation of the kernel sum described by ``spec``."""
    if spec.deriv not in (0, 1):
        raise ValueError("only deriv in {0, 1} is supported")
    degree = kernel.degree - spec.deriv  # decay order of the summand at infinity
    if any(c.sigma == -1 for c in spec.cosets):
        if degree > -1:
            raise ValueError("alternating kernel sum diverges (degree too large)")
    elif degree > -1:
        raise ValueError("kernel sum diverges (degree too large)")
    # degree == -1 without alternation converges only for weight-balanced coset combinations
    # (e.g. the character sum over 1/3, 2/3); that case is decided exactly by the zeta(1)
    # cancellation check below.
    prim: dict[PrimKey, mpq] = {}
    rational = mpq(0)
    div_check = mpq(0)  # total coefficient of the formal divergent zeta(1, .) sums
    for c, order in kernel.poles():
        lau = kernel.laurent(c, order)  # [C_order .. C_1]
        for idx, coef in enumerate(lau):
            j = order - idx
            if coef == 0:
                continue
            jj = j + spec.deriv
            cc = coef * (j if spec.deriv else 1)
            for cos in spec.cosets:
                key, mult, rat = _polar_sum(jj, cos.shift + c, cos.sigma)
                w = cc * cos.weight
                rational += w * rat
                if key[0] == "zeta" and key[1] == 1:
                    div_check += w * mult
                    key = ("psi", 1, key[2])
                    mult = -mult
                prim[key] = prim.get(key, mpq(0)) + w * mult
    if div_check != 0:
        raise ArithmeticError("divergent kernel sum: residues do not cancel across cosets")
    prim = {k: v for k, v in prim.items() if v != 0}
    return LinearForm(rational, prim)


# --------------------------------------------------------------------------------------
# Section 3: rigorous interval enclosures of the target periods
# --------------------------------------------------------------------------------------

def _iv_from_mpq(x: mpq) -> "mp.iv.mpf":
    return mp.iv.mpf(int(x.numerator)) / mp.iv.mpf(int(x.denominator))


def _enclose_series(partial: mpq, tail_bound: mpq, signed: bool) -> "mp.iv.mpf":
    """Interval hull of ``partial + [-tail, tail]`` (signed) or ``partial + [0, tail]``."""
    lo = partial - tail_bound if signed else partial
    hi = partial + tail_bound
    lo_iv = _iv_from_mpq(lo)
    hi_iv = _iv_from_mpq(hi)
    return mp.iv.mpf([lo_iv.a, hi_iv.b])


def iv_constant(name: str, dps: int) -> "mp.iv.mpf":
    """Rigorous ``mpmath.iv`` enclosure of a named period at ``dps`` decimal digits.

    * ``zeta2 = pi^2/6``;
    * ``zeta3 = (5/2) sum_{k>=1} (-1)^{k-1} / (k^3 binom(2k,k))``  (alternating, decreasing:
      error <= first omitted term);
    * ``G = (pi/8) log(2+sqrt 3) + (3/8) sum_{k>=0} 1/((2k+1)^2 binom(2k,k))``  (positive
      terms, ratio <= 1/3 for k >= 1);
    * ``L3 = L(2,chi_-3) = (4/(3 sqrt 3)) sum_{k>=0} binom(2k,k)/(16^k (2k+1)^2)``  (positive
      terms, ratio < 1/4).
    """
    mp.iv.dps = dps + 10
    if name == "1":
        return mp.iv.mpf(1)
    if name == "pi":
        return mp.iv.pi
    if name == "zeta2":
        return mp.iv.pi ** 2 / 6
    if name == "log2":
        return mp.iv.log(mp.iv.mpf(2))
    if name == "log3":
        return mp.iv.log(mp.iv.mpf(3))
    if name == "pi_sqrt3":
        return mp.iv.pi / mp.iv.sqrt(mp.iv.mpf(3))
    n_terms = int((dps + 15) * math.log(10) / math.log(4)) + 8
    if name == "zeta3":
        s = mpq(0)
        binom = mpz(1)  # binom(2k, k)
        term = mpq(0)
        for k in range(1, n_terms + 2):
            binom = binom * (2 * (2 * k - 1)) // k
            term = mpq(1, k ** 3 * binom)
            if k <= n_terms:
                s += term if (k % 2 == 1) else -term
        return mp.iv.mpf(5) / 2 * _enclose_series(s, term, signed=True)
    if name == "G":
        s = mpq(0)
        binom = mpz(1)
        term = mpq(1)
        for k in range(0, n_terms + 2):
            if k > 0:
                binom = binom * (2 * (2 * k - 1)) // k
            term = mpq(1, (2 * k + 1) ** 2 * binom)
            if k <= n_terms:
                s += term
        tail = term * mpq(3, 2)  # sum_{k>n} t_k <= t_{n+1} / (1 - 1/3)
        series = _enclose_series(s, tail, signed=False)
        return mp.iv.pi / 8 * mp.iv.log(2 + mp.iv.sqrt(mp.iv.mpf(3))) + mp.iv.mpf(3) / 8 * series
    if name == "L3":
        s = mpq(0)
        binom = mpz(1)
        term = mpq(1)
        for k in range(0, n_terms + 2):
            if k > 0:
                binom = binom * (2 * (2 * k - 1)) // k
            term = mpq(binom, mpz(16) ** k * (2 * k + 1) ** 2)
            if k <= n_terms:
                s += term
        tail = term * mpq(4, 3)  # ratio < 1/4
        series = _enclose_series(s, tail, signed=False)
        return mp.iv.mpf(4) / (3 * mp.iv.sqrt(mp.iv.mpf(3))) * series
    raise KeyError(f"no rigorous enclosure implemented for period {name!r}")


# --------------------------------------------------------------------------------------
# Section 4: Gosper-Zeilberger telescoping = WZ rational certificates
# --------------------------------------------------------------------------------------
#
# Given contiguous kernels R_0, ..., R_K we look for rational numbers c_j (not all zero)
# and a rational function S(t) with
#
#       sum_j c_j R_j(t) = sigma * S(t + 1) - S(t).                       (WZ)
#
# Write R_j = P_j * U with the common envelope U(t) = prod_c (t + c)^{u_c},
# u_c = min_j e_c(R_j), so every P_j is a polynomial of small degree, and write
# U(t + 1) / U(t) = A(t) / B(t) with monic A, B (equal degree g).  With the ansatz
# S(t) = w(t) B(t - 1) U(t), w a polynomial, (WZ) is equivalent to the polynomial identity
#
#       sigma * w(t + 1) A(t) - w(t) B(t - 1) = sum_j c_j P_j(t),           (GZ)
#
# a linear system for (w, c).  This is Zeilberger's algorithm with the parameters kept
# generic (no dispersion pairing), which is exactly what yields certificates valid on the
# whole parameter lattice.  Y(t) = S(t) / R_0(t) is the WZ rational certificate.

Poly = list  # list[mpq], ascending coefficients


def _poly_trim(p: Poly) -> Poly:
    while p and p[-1] == 0:
        p.pop()
    return p


def _poly_mul_linear(p: Poly, c: mpq) -> Poly:
    """``p(t) * (t + c)``."""
    out = [mpq(0)] * (len(p) + 1)
    for i, a in enumerate(p):
        out[i] += a * c
        out[i + 1] += a
    return out


def _poly_from_roots(cs: Sequence[mpq]) -> Poly:
    p: Poly = [mpq(1)]
    for c in cs:
        p = _poly_mul_linear(p, c)
    return p


def _poly_mul(p: Poly, q: Poly) -> Poly:
    if not p or not q:
        return []
    out = [mpq(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def _poly_eval(p: Poly, t: mpq) -> mpq:
    acc = mpq(0)
    for a in reversed(p):
        acc = acc * t + a
    return acc


def _poly_deriv(p: Poly) -> Poly:
    return [p[i] * i for i in range(1, len(p))]


def _monomial_shift(i: int) -> Poly:
    """Coefficients of ``(t + 1)^i``."""
    return [mpq(int(gmpy2.comb(i, k))) for k in range(i + 1)]


def nullspace_mpq(rows: list[list[mpq]], ncols: int) -> list[list[mpq]]:
    """Exact right nullspace of a dense rational matrix (Gauss-Jordan over ``mpq``)."""
    mat = [list(r) for r in rows if any(v != 0 for v in r)]
    pivots: list[int] = []
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = 1 / mat[r][col]
        mat[r] = [v * inv for v in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][col] != 0:
                f = mat[i][col]
                row_r = mat[r]
                mat[i] = [a - f * b for a, b in zip(mat[i], row_r)]
        pivots.append(col)
        r += 1
        if r == len(mat):
            break
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fc in free:
        vec = [mpq(0)] * ncols
        vec[fc] = mpq(1)
        for i, pc in enumerate(pivots):
            vec[pc] = -mat[i][fc]
        basis.append(vec)
    return basis


def _primitive_integer_vector(vec: Sequence[mpq]) -> list[mpq]:
    """Scale a rational vector to coprime integers with positive last non-zero entry."""
    nz = [v for v in vec if v != 0]
    if not nz:
        return [mpq(0) for _ in vec]
    den = mpz(1)
    for v in nz:
        den = gmpy2.lcm(den, v.denominator)
    ints = [mpz(v * den) for v in vec]
    g = mpz(0)
    for v in ints:
        g = gmpy2.gcd(g, v)
    sgn = 1
    for v in reversed(ints):
        if v != 0:
            sgn = 1 if v > 0 else -1
            break
    return [mpq(sgn * v // g) for v in ints]


class TelescopingError(ArithmeticError):
    """Raised when no (or no unique) WZ relation exists for the requested kernels."""


@dataclass(frozen=True)
class WZCertificate:
    """Exact certificate of ``sum_j c_j R_j(t) = sigma S(t+1) - S(t)``.

    ``S(t) = w(t) * prod_c (t + c)^{s_exps[c]}`` (the product is ``B(t-1) U(t)``).
    """

    coeffs: tuple[mpq, ...]
    w: tuple[mpq, ...]
    s_exps: tuple[tuple[mpq, int], ...]
    a_roots: tuple[mpq, ...]
    b_roots: tuple[mpq, ...]
    u_exps: tuple[tuple[mpq, int], ...]
    sigma: int

    @property
    def s_degree(self) -> int:
        return (len(self.w) - 1) + sum(e for _, e in self.s_exps)

    def S(self, t: object, deriv: int = 0) -> mpq:
        """Exact ``S(t)`` (or ``S'(t)`` for ``deriv=1``) with zero/pole bookkeeping."""
        t = _q(t)
        num = mpz(1)
        den = mpz(1)
        logd = mpq(0)
        vanishing = 0
        for c, e in self.s_exps:
            v = t + c
            if v == 0:
                vanishing += e
                continue
            if e > 0:
                num *= v.numerator ** e
                den *= v.denominator ** e
            else:
                num *= v.denominator ** (-e)
                den *= v.numerator ** (-e)
            if deriv:
                logd += mpq(e) / v
        if vanishing < 0:
            raise ZeroDivisionError(f"certificate S has a pole at t = {t}")
        rest = mpq(num, den)
        wv = _poly_eval(list(self.w), t)
        if deriv == 0:
            return mpq(0) if vanishing > 0 else wv * rest
        if deriv == 1:
            if vanishing >= 2:
                return mpq(0)
            if vanishing == 1:
                return wv * rest
            wd = _poly_eval(_poly_deriv(list(self.w)), t)
            return (wd + wv * logd) * rest
        raise ValueError("deriv must be 0 or 1")

    def rational_certificate(self, r0: Kernel, t: object) -> mpq:
        """The WZ rational certificate ``Y(t) = S(t) / R_0(t)`` at a regular point."""
        return self.S(t) / r0.eval(t)


def _envelope(kernels: Sequence[Kernel]) -> dict[mpq, int]:
    keys: set[mpq] = set()
    for k in kernels:
        keys.update(c for c, _ in k.factors)
    u: dict[mpq, int] = {}
    for c in keys:
        e = min(k.exponent(c) for k in kernels)
        if e != 0:
            u[c] = e
    return u


def _exps_dict(k: Kernel) -> dict[mpq, int]:
    return dict(k.factors)


def find_wz_relation(
    kernels: Sequence[Kernel],
    sigma: int = 1,
    pad: int = 0,
) -> WZCertificate:
    """Solve (GZ) exactly.  Raises ``TelescopingError`` unless the relation is unique."""
    u = _envelope(kernels)
    # quotient polynomials P_j = R_j / U
    polys: list[Poly] = []
    for k in kernels:
        ed = _exps_dict(k)
        roots: list[mpq] = []
        for c in set(ed) | set(u):
            diff = ed.get(c, 0) - u.get(c, 0)
            if diff < 0:
                raise AssertionError("envelope is not a common divisor")
            roots.extend([c] * diff)
        p = _poly_from_roots(roots)
        polys.append([k.scale * v for v in p])
    # U(t+1)/U(t) = prod (t + c)^{u_{c-1} - u_c}
    a_roots: list[mpq] = []
    b_roots: list[mpq] = []
    for c in set(u) | {c + 1 for c in u}:
        e = u.get(c - 1, 0) - u.get(c, 0)
        if e > 0:
            a_roots.extend([c] * e)
        elif e < 0:
            b_roots.extend([c] * (-e))
    a_roots.sort()
    b_roots.sort()
    g = len(a_roots)
    if g != len(b_roots):
        raise AssertionError("A and B must have equal degree")
    a_poly = _poly_from_roots(a_roots)
    bm_poly = _poly_from_roots([b - 1 for b in b_roots])  # B(t - 1)
    deg_p = max(len(p) - 1 for p in polys)
    d = deg_p - g + (1 if sigma == 1 else 0) + pad
    d = max(d, 0)
    big_d = max(d + g, deg_p)
    nw = d + 1
    ncols = nw + len(kernels)
    cols: list[Poly] = []
    for i in range(nw):
        left = _poly_mul(_monomial_shift(i), a_poly)
        right = [mpq(0)] * i + list(bm_poly)
        col = [mpq(0)] * (big_d + 1)
        for idx, v in enumerate(left):
            col[idx] += sigma * v
        for idx, v in enumerate(right):
            col[idx] -= v
        cols.append(col)
    for p in polys:
        col = [mpq(0)] * (big_d + 1)
        for idx, v in enumerate(p):
            col[idx] -= v
        cols.append(col)
    rows = [[cols[j][i] for j in range(ncols)] for i in range(big_d + 1)]
    basis = nullspace_mpq(rows, ncols)
    # keep only solutions with a non-trivial coefficient vector c
    cproj = [vec for vec in basis if any(v != 0 for v in vec[nw:])]
    if not cproj:
        raise TelescopingError("no WZ relation among these kernels (rank too small)")
    if len(basis) != 1:
        # project onto the c-coordinates: the relation must be unique there
        crows = [vec[nw:] for vec in basis]
        rank = len(crows) - len(nullspace_mpq([list(col) for col in zip(*crows)], len(crows)))
        if rank != 1:
            raise TelescopingError(f"WZ relation not unique (c-rank {rank})")
        # choose the solution of minimal certificate degree: eliminate pure-w directions
        vec = cproj[0]
    else:
        vec = basis[0]
    scaled = _primitive_integer_vector(vec[nw:])
    # rescale the whole vector consistently
    ref = next(i for i, v in enumerate(vec[nw:]) if v != 0)
    factor = scaled[ref] / vec[nw + ref]
    full = [v * factor for v in vec]
    w = _poly_trim(list(full[:nw])) or [mpq(0)]
    s_exps: dict[mpq, int] = dict(u)
    for b in b_roots:
        s_exps[b - 1] = s_exps.get(b - 1, 0) + 1
    return WZCertificate(
        coeffs=tuple(full[nw:]),
        w=tuple(w),
        s_exps=tuple(sorted((c, e) for c, e in s_exps.items() if e != 0)),
        a_roots=tuple(a_roots),
        b_roots=tuple(b_roots),
        u_exps=tuple(sorted(u.items())),
        sigma=sigma,
    )


def verify_wz_certificate(kernels: Sequence[Kernel], cert: WZCertificate) -> bool:
    """Independent exact proof of (WZ).

    Clearing denominators turns (WZ) into a polynomial identity of degree at most
    ``bound``; it is evaluated exactly (through ``Kernel.eval`` and ``cert.S``, i.e. not
    through the solver's matrix) at ``bound + 1`` distinct regular points.
    """
    all_c = [c for k in kernels for c, _ in k.factors] + [c for c, _ in cert.s_exps]
    span = max((abs(c) for c in all_c), default=mpq(0))
    total = sum(abs(e) for k in kernels for _, e in k.factors) + sum(abs(e) for _, e in cert.s_exps)
    bound = 2 * total + 2 * len(cert.w) + 8
    start = _ceil(span) + 3
    for i in range(bound + 1):
        t = mpq(start + i) + mpq(1, 7)
        lhs = sum((c * k.eval(t) for c, k in zip(cert.coeffs, kernels)), mpq(0))
        rhs = cert.sigma * cert.S(t + 1) - cert.S(t)
        if lhs != rhs:
            return False
    return True


# --------------------------------------------------------------------------------------
# Section 5: conservative matrix fields generated by WZ certificates
# --------------------------------------------------------------------------------------

Point = tuple[int, ...]


def _add(x: Point, y: Sequence[int], k: int = 1) -> Point:
    return tuple(a + k * b for a, b in zip(x, y))


def _unit(dim: int, i: int) -> Point:
    return tuple(1 if j == i else 0 for j in range(dim))


def _mat_mul(a: list[list[mpq]], b: list[list[mpq]]) -> list[list[mpq]]:
    n, m, p = len(a), len(b), len(b[0])
    return [[sum((a[i][k] * b[k][j] for k in range(m)), mpq(0)) for j in range(p)] for i in range(n)]


def _mat_inv(a: list[list[mpq]]) -> list[list[mpq]]:
    n = len(a)
    aug = [list(row) + [mpq(1 if i == j else 0) for j in range(n)] for i, row in enumerate(a)]
    for col in range(n):
        piv = next((i for i in range(col, n) if aug[i][col] != 0), None)
        if piv is None:
            raise ZeroDivisionError("singular CMF matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = 1 / aug[col][col]
        aug[col] = [v * inv for v in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] != 0:
                f = aug[i][col]
                aug[i] = [x - f * y for x, y in zip(aug[i], aug[col])]
    return [row[n:] for row in aug]


class HyperCMF:
    """Conservative matrix field of a multi-parameter kernel family.

    ``family(x)`` maps a lattice point to a ``Kernel``; ``spec`` is the summation rule.
    The state at ``x`` is ``(1, l(x), l(x + e_b), ..., l(x + (rank-1) e_b))`` where
    ``l(x)`` is the kernel sum; the leading ``1`` carries the WZ boundary terms so the
    rational parts ``p`` live in the state.  ``matrix(x, i)`` is the exact
    ``(rank+1) x (rank+1)`` matrix with ``state(x + e_i) = matrix(x, i) state(x)``.
    """

    def __init__(
        self,
        family: Callable[[Point], Kernel],
        spec: SumSpec,
        dim: int,
        rank: int = 2,
        basis_axis: int = 0,
        name: str = "cmf",
    ) -> None:
        self.family = family
        self.spec = spec
        self.dim = dim
        self.rank = rank
        self.basis_axis = basis_axis
        self.name = name
        sig = {c.sigma for c in spec.cosets}
        if len(sig) != 1:
            raise ValueError("all cosets of a CMF sum must share the same sigma")
        self.sigma = sig.pop()
        self._mat_cache: dict[tuple[Point, int], list[list[mpq]]] = {}
        self._cert_cache: dict[tuple[Point, ...], WZCertificate] = {}

    # -- relations -------------------------------------------------------------------
    def certificate(self, points: Sequence[Point]) -> WZCertificate:
        key = tuple(points)
        if key not in self._cert_cache:
            kernels = [self.family(p) for p in points]
            self._cert_cache[key] = find_wz_relation(kernels, sigma=self.sigma)
        return self._cert_cache[key]

    def boundary(self, cert: WZCertificate) -> mpq:
        """``sum_j c_j l(x_j)`` equals this exact rational (the WZ boundary term)."""
        if cert.s_degree - self.spec.deriv >= 0:
            raise TelescopingError("certificate does not vanish at infinity")
        total = mpq(0)
        for cos in self.spec.cosets:
            if self.spec.deriv == 0:
                total -= cos.weight * cert.S(cos.shift)
            else:
                total += cos.weight * cert.S(cos.shift, deriv=1)
        return total

    def relation(self, points: Sequence[Point]) -> tuple[tuple[mpq, ...], mpq, WZCertificate]:
        cert = self.certificate(points)
        return cert.coeffs, self.boundary(cert), cert

    # -- matrices --------------------------------------------------------------------
    def basis_points(self, x: Point) -> list[Point]:
        eb = _unit(self.dim, self.basis_axis)
        return [_add(x, eb, k) for k in range(self.rank)]

    def matrix(self, x: Point, i: int) -> list[list[mpq]]:
        key = (tuple(x), i)
        if key in self._mat_cache:
            return self._mat_cache[key]
        r = self.rank
        base = self.basis_points(x)
        ei = _unit(self.dim, i)
        eb = _unit(self.dim, self.basis_axis)
        rows: list[list[mpq]] = [[mpq(1)] + [mpq(0)] * r]
        for k in range(r):
            target = _add(_add(x, ei), eb, k)
            if target in base:
                row = [mpq(0)] * (r + 1)
                row[1 + base.index(target)] = mpq(1)
                rows.append(row)
                continue
            coeffs, beta, _ = self.relation(base + [target])
            if coeffs[r] == 0:
                raise TelescopingError(f"degenerate contiguity relation at {x} axis {i}")
            row = [beta / coeffs[r]] + [-coeffs[j] / coeffs[r] for j in range(r)]
            rows.append(row)
        self._mat_cache[key] = rows
        return rows

    def flatness_defect(self, x: Point, i: int, j: int) -> list[list[mpq]]:
        """``M_j(x + e_i) M_i(x) - M_i(x + e_j) M_j(x)`` (zero matrix iff flat at x)."""
        ei, ej = _unit(self.dim, i), _unit(self.dim, j)
        left = _mat_mul(self.matrix(_add(x, ei), j), self.matrix(x, i))
        right = _mat_mul(self.matrix(_add(x, ej), i), self.matrix(x, j))
        return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(left, right)]

    def is_flat(self, x: Point, i: int, j: int) -> bool:
        return all(v == 0 for row in self.flatness_defect(x, i, j) for v in row)

    # -- states and walks ------------------------------------------------------------
    def form(self, x: Point) -> LinearForm:
        return linear_form(self.family(x), self.spec)

    def state(self, x: Point) -> dict[str, list[mpq]]:
        """Exact coefficient vectors of the state over every named period."""
        forms = [self.form(p).named() for p in self.basis_points(x)]
        names: set[str] = set()
        for named, unresolved in forms:
            if unresolved:
                raise ArithmeticError(f"unresolved primitive periods {sorted(unresolved)}")
            names.update(named)
        return {nm: [named.get(nm, mpq(0)) for named, _ in forms] for nm in sorted(names)}

    def step_state(self, state: dict[str, list[mpq]], x: Point, i: int, sign: int = 1) -> dict[str, list[mpq]]:
        """Transport a state across the edge ``x -> x + sign * e_i``."""
        if sign == 1:
            m = self.matrix(x, i)
        else:
            m = _mat_inv(self.matrix(_add(x, _unit(self.dim, i), -1), i))
        out: dict[str, list[mpq]] = {}
        for nm, vec in state.items():
            lead = mpq(1) if nm == "1" else mpq(0)
            full = [lead] + list(vec)
            new = [sum((m[a][b] * full[b] for b in range(self.rank + 1)), mpq(0)) for a in range(1, self.rank + 1)]
            out[nm] = new
        return out

    def walk(
        self,
        x0: Point,
        v: Sequence[int],
        steps: int,
        order: Sequence[int] | None = None,
    ) -> list[tuple[Point, dict[str, list[mpq]]]]:
        """Exact cocycle walk ``x0 -> x0 + v -> ... -> x0 + steps * v`` (staircase path).

        ``order`` lists the axes in the order their unit moves are taken inside each step
        (flatness makes the result path-independent; the order only matters for staying
        inside the convergence domain of the kernel sums).
        """
        x = tuple(x0)
        st = self.state(x)
        out = [(x, st)]
        axes = list(order) if order is not None else list(range(self.dim))
        for _ in range(steps):
            for i in axes:
                vi = v[i]
                for _ in range(abs(vi)):
                    sgn = 1 if vi > 0 else -1
                    st = self.step_state(st, x, i, sgn)
                    x = _add(x, _unit(self.dim, i), sgn)
            out.append((x, st))
        return out


# --------------------------------------------------------------------------------------
# Section 6: rays (1-parameter trajectories), exact forms and rigorous remainders
# --------------------------------------------------------------------------------------

@dataclass(frozen=True)
class RayBrick:
    """A brick whose offset and length are affine in the trajectory parameter n."""

    kind: str  # "num" -> (t + a)_m / m!,  "den" -> m! / (t + a)_{m+1}
    off: tuple[mpq, mpq]  # a = off[0] + off[1] * n
    length: tuple[int, int]  # m = length[0] + length[1] * n

    def at(self, n: int) -> tuple[mpq, int]:
        return self.off[0] + self.off[1] * n, self.length[0] + self.length[1] * n


def num_brick(off0: object, off1: object, len0: int, len1: int) -> RayBrick:
    return RayBrick("num", (_q(off0), _q(off1)), (len0, len1))


def den_brick(off0: object, off1: object, len0: int, len1: int) -> RayBrick:
    return RayBrick("den", (_q(off0), _q(off1)), (len0, len1))


@dataclass(frozen=True)
class Ray:
    """A trajectory ``n -> kernel_n`` together with its summation rule and target period."""

    name: str
    target: str
    bricks: tuple[RayBrick, ...]
    kind: str = "plain"  # plain | deriv | alt | chi3 | chi4 | alt3
    start: tuple[mpq, mpq] = (mpq(0), mpq(0))
    scale: mpq = mpq(1)

    def brick_lists(self, n: int) -> tuple[list[tuple[mpq, int]], list[tuple[mpq, int]]]:
        nums, dens = [], []
        for b in self.bricks:
            a, m = b.at(n)
            if m < 0:
                raise ValueError(f"brick length {m} < 0 at n = {n}")
            (nums if b.kind == "num" else dens).append((a, m))
        return nums, dens

    def kernel(self, n: int) -> Kernel:
        nums, dens = self.brick_lists(n)
        return Kernel.build(num=nums, den=dens, scale=self.scale)

    def spec(self, n: int) -> SumSpec:
        s = self.start[0] + self.start[1] * n
        if self.kind == "plain":
            return SumSpec.plain(s)
        if self.kind == "deriv":
            return SumSpec.derivative(s)
        if self.kind == "alt":
            return SumSpec.alternating(s)
        if self.kind == "chi3":
            return SumSpec.chi3(s)
        if self.kind == "chi4":
            return SumSpec.chi4(s)
        if self.kind == "alt3":
            return SumSpec((Coset(s + mpq(1, 3), mpq(1), -1), Coset(s + mpq(2, 3), mpq(1), -1)))
        if self.kind == "chi3d":
            base = SumSpec.chi3(s)
            return SumSpec(base.cosets, deriv=1)
        if self.kind == "chi4d":
            base = SumSpec.chi4(s)
            return SumSpec(base.cosets, deriv=1)
        raise ValueError(f"unknown ray kind {self.kind!r}")

    @property
    def sigma(self) -> int:
        return -1 if self.kind in ("alt", "chi4", "alt3", "chi4d") else 1

    def form(self, n: int) -> LinearForm:
        return linear_form(self.kernel(n), self.spec(n))


class ContaminationError(ArithmeticError):
    """A linear form carries a period other than its target (3-term degeneracy)."""


def two_term_form(ray: Ray, n: int) -> tuple[mpq, mpq]:
    """Return exact ``(q, p)`` with ``sum = q * TARGET - p``; gate everything else at -inf."""
    named, unresolved = ray.form(n).named()
    extra = {k for k, v in named.items() if k not in ("1", ray.target) and v != 0}
    if unresolved or extra:
        raise ContaminationError(
            f"{ray.name} n={n}: extra periods {sorted(extra) + sorted(unresolved)}"
        )
    q = named.get(ray.target, mpq(0))
    if q == 0:
        raise ContaminationError(f"{ray.name} n={n}: degenerate form (q = 0)")
    return q, -named["1"]


def remainder_iv(q: mpq, p: mpq, target: str, min_dps: int = 100) -> tuple["mp.iv.mpf", int]:
    """Rigorous enclosure of ``q * TARGET - p``; precision is raised until 0 is excluded.

    Returns ``(interval, dps_used)``.  Raises if the interval still contains zero at the
    final precision (which would mean the form is numerically indistinguishable from 0).
    """
    digits = len(str(abs(q.numerator))) + len(str(q.denominator)) + 10
    dps = max(min_dps, 2 * digits + 40)
    for _ in range(4):
        const = iv_constant(target, dps)
        mp.iv.dps = dps + 10
        val = _iv_from_mpq(q) * const - _iv_from_mpq(p)
        if not (val.a <= 0 <= val.b):
            return val, dps
        dps *= 2
    raise ArithmeticError("remainder interval contains zero even at very high precision")


def iv_log_abs(val: "mp.iv.mpf") -> "mp.iv.mpf":
    lo = min(abs(val.a), abs(val.b))
    hi = max(abs(val.a), abs(val.b))
    return mp.iv.log(mp.iv.mpf([lo, hi]))


# --------------------------------------------------------------------------------------
# Section 7: asymptotic exponents (saddle points, recurrences, characteristic roots)
# --------------------------------------------------------------------------------------

def _xlogx(v: "mp.mpf") -> "mp.mpf":
    return mp.mpf(0) if v == 0 else v * mp.log(abs(v))


def ray_slopes(ray: Ray) -> tuple[list[tuple[mpq, int]], list[tuple[mpq, int]]]:
    """Leading (n -> infinity) brick data ``(alpha, mu)`` for numerator / denominator bricks."""
    nums = [(b.off[1], b.length[1]) for b in ray.bricks if b.kind == "num" and b.length[1] > 0]
    dens = [(b.off[1], b.length[1]) for b in ray.bricks if b.kind == "den" and b.length[1] > 0]
    return nums, dens


def size_function(ray: Ray) -> Callable[["mp.mpf"], "mp.mpf"]:
    """``f(x) = lim (1/n) log |R_n(x n)|`` for a brick-normalised ray (scale ignored)."""
    nums, dens = ray_slopes(ray)

    def f(x: "mp.mpf") -> "mp.mpf":
        x = mp.mpf(x)
        tot = mp.mpf(0)
        for al, mu in nums:
            a = mp.mpf(al.numerator) / al.denominator
            tot += _xlogx(x + a + mu) - _xlogx(x + a) - mu * mp.log(mu)
        for be, mu in dens:
            b = mp.mpf(be.numerator) / be.denominator
            tot -= _xlogx(x + b + mu) - _xlogx(x + b) - mu * mp.log(mu)
        return tot

    return f


def saddle_polynomial(ray: Ray, sign: int) -> list[Fraction]:
    """Coefficients (descending) of ``prod_num(x+a+mu) prod_den(x+b) - sign*prod_num(x+a) prod_den(x+b+mu)``."""
    nums, dens = ray_slopes(ray)

    def mul(p: list[Fraction], c: Fraction) -> list[Fraction]:
        out = [Fraction(0)] * (len(p) + 1)
        for i, a in enumerate(p):
            out[i] += a
            out[i + 1] += a * c
        return out

    def fr(v: mpq) -> Fraction:
        return Fraction(int(v.numerator), int(v.denominator))

    left = [Fraction(1)]
    right = [Fraction(1)]
    for al, mu in nums:
        left = mul(left, fr(al) + mu)
        right = mul(right, fr(al))
    for be, mu in dens:
        left = mul(left, fr(be))
        right = mul(right, fr(be) + mu)
    poly = [a - sign * b for a, b in zip(left, right)]
    while poly and poly[0] == 0:
        poly.pop(0)
    return poly


def real_critical_points(ray: Ray, dps: int = 40) -> list["mp.mpf"]:
    """Real critical points of the size function (roots of both saddle polynomials)."""
    pts: list[mp.mpf] = []
    with mp.workdps(dps + 20):
        for sign in (1, -1):
            poly = saddle_polynomial(ray, sign)
            if len(poly) <= 1:
                continue
            coeffs = [mp.mpf(c.numerator) / c.denominator for c in poly]
            try:
                roots = mp.polyroots(coeffs, maxsteps=500, extraprec=200)
            except mp.libmp.libhyper.NoConvergence:  # pragma: no cover - defensive
                roots = mp.polyroots(coeffs, maxsteps=5000, extraprec=1000)
            for r in roots:
                if abs(mp.im(r)) < mp.mpf(10) ** (-(dps // 2)):
                    pts.append(mp.re(r))
    return sorted(pts)


def first_nonzero_term(ray: Ray, n: int) -> mpq:
    """Smallest summation point ``t`` (over all cosets) at which ``R_n(t) != 0``."""
    k = ray.kernel(n)
    exps = dict(k.factors)
    best = None
    for cos in ray.spec(n).cosets:
        t = cos.shift
        while exps.get(-t, 0) > 0:
            t += 1
        best = t if best is None else min(best, t)
    return best


def effective_start_slope(ray: Ray, n1: int = 12, n2: int = 24) -> Fraction:
    """Slope ``lim t_first(n)/n`` of the first non-vanishing summation point."""
    d = (first_nonzero_term(ray, n2) - first_nonzero_term(ray, n1)) / (n2 - n1)
    return Fraction(int(d.numerator), int(d.denominator))


def laplace_decay_exponent(ray: Ray, dps: int = 40) -> "mp.mpf | None":
    """``-sup_{x >= x_start} f(x)``: rigorous decay rate of a positive-term kernel sum.

    Returns ``None`` when the kernel does not decay at infinity (no Laplace bound).
    """
    nums, dens = ray_slopes(ray)
    if sum(m for _, m in nums) >= sum(m for _, m in dens):
        return None
    f = size_function(ray)
    with mp.workdps(dps + 20):
        es = effective_start_slope(ray)
        xs = mp.mpf(es.numerator) / es.denominator
        cands = [xs] + [x for x in real_critical_points(ray, dps) if x > xs]
        return -max(f(x) for x in cands)


def pole_order_segments(ray: Ray) -> list[tuple[Fraction, Fraction, int]]:
    """Asymptotic pole-order profile: list of ``(x_lo, x_hi, order)`` on the t = x n axis."""
    nums, dens = ray_slopes(ray)

    def fr(v: mpq) -> Fraction:
        return Fraction(int(v.numerator), int(v.denominator))

    ends: set[Fraction] = set()
    for al, mu in nums + dens:
        ends.add(-fr(al) - mu)
        ends.add(-fr(al))
    pts = sorted(ends)
    out = []
    for lo, hi in zip(pts[:-1], pts[1:]):
        mid = (lo + hi) / 2
        order = sum(1 for be, mu in dens if -fr(be) - mu < mid < -fr(be)) - sum(
            1 for al, mu in nums if -fr(al) - mu < mid < -fr(al)
        )
        out.append((lo, hi, order))
    return out


def coefficient_growth_bound(ray: Ray, dps: int = 40) -> "mp.mpf":
    """``sup f`` over the top-order pole region: rigorous upper bound for ``(1/n) log |q_n|``."""
    f = size_function(ray)
    segs = pole_order_segments(ray)
    top = max(o for _, _, o in segs)
    with mp.workdps(dps + 20):
        crit = real_critical_points(ray, dps)
        best = None
        for lo, hi, o in segs:
            if o != top:
                continue
            lo_m = mp.mpf(lo.numerator) / lo.denominator
            hi_m = mp.mpf(hi.numerator) / hi.denominator
            cands = [lo_m, hi_m] + [x for x in crit if lo_m < x < hi_m]
            val = max(f(x) for x in cands)
            best = val if best is None else max(best, val)
        return best


def ray_relation(ray: Ray, n: int, order: int) -> WZCertificate:
    """Exact WZ relation ``sum_{j=0}^{order} c_j l(n + j) = boundary`` at a numeric n."""
    kernels = [ray.kernel(n + j) for j in range(order + 1)]
    return find_wz_relation(kernels, sigma=ray.sigma)


def ray_recurrence_order(ray: Ray, n: int = 6, max_order: int = 5) -> int:
    """Smallest order for which a (unique) telescoping recurrence exists at ``n``."""
    for order in range(1, max_order + 1):
        try:
            ray_relation(ray, n, order)
            return order
        except TelescopingError:
            continue
    raise TelescopingError(f"no recurrence of order <= {max_order} for {ray.name}")


def characteristic_polynomial(ray: Ray, order: int, base: int = 48, levels: int = 7, dps: int = 60) -> list["mp.mpf"]:
    """Limit of the normalised recurrence coefficients ``c_j(n)/c_order(n)`` as n -> infinity.

    The exact relation is solved at ``n = base * 2^i`` and the (rational-in-n) ratios are
    extrapolated to ``1/n -> 0`` by Neville's algorithm.  Returns descending coefficients
    of the monic characteristic polynomial ``sum_j r_j lambda^j``.
    """
    with mp.workdps(dps):
        hs = []
        rows = []
        for i in range(levels):
            n = base * 2 ** i
            cert = ray_relation(ray, n, order)
            c = cert.coeffs
            rows.append([mp.mpf(int(v.numerator)) / int(v.denominator) / (mp.mpf(int(c[order].numerator)) / int(c[order].denominator)) for v in c])
            hs.append(mp.mpf(1) / n)
        out = []
        for j in range(order + 1):
            vals = [r[j] for r in rows]
            # Neville extrapolation to h = 0
            tab = list(vals)
            for k in range(1, levels):
                tab = [
                    (hs[i] * tab[i + 1] - hs[i + k] * tab[i]) / (hs[i] - hs[i + k])
                    for i in range(levels - k)
                ]
            out.append(tab[0])
        return list(reversed(out))


def characteristic_roots(ray: Ray, order: int, dps: int = 60, **kw: object) -> list["mp.mpc"]:
    coeffs = characteristic_polynomial(ray, order, dps=dps, **kw)
    with mp.workdps(dps):
        return sorted(mp.polyroots(coeffs, maxsteps=500, extraprec=200), key=lambda r: abs(r))


# --------------------------------------------------------------------------------------
# Section 8: p-adic prime-window denominator laws
# --------------------------------------------------------------------------------------
#
# Let N be the common denominator of all brick offsets / coset shifts and p a prime with
# p not dividing N and p^2 > X (X = largest |N (c - c')| occurring), so that every linear
# factor value is divisible by p at most once.  For a pole kappa of order o write
#
#   E_p(kappa) = v_p(scale) + sum_{c != kappa} e_c [p | N (c - kappa)]
#
# for the (exact) valuation of the leading Laurent coefficient, w(kappa) = 1 iff p divides
# some factor value at kappa, and u(kappa) = 1 iff p divides some element of the finite
# harmonic range attached to kappa by a summation coset.  The lower Laurent coefficients
# are C_o * (polynomial in power sums of valuation >= -w each) and the polar sums have
# valuation >= -(order) u, hence for the period coefficient q and the rational part p
#
#   v_p(q), v_p(p)  >=  nu_p := min_kappa [ E_p(kappa)
#                                   - max((o-1) w + (1+deriv) u, (o+deriv) u) ].
#
# nu_p depends only on the brick data and is evaluated exactly below; nu_p > 0 is a
# "prime-window elimination" (p divides the whole form), nu_p < 0 a genuine denominator.

class WindowPrimeError(ArithmeticError):
    """The sampling prime violates ``p^2 > extent`` (or is ramified): the window law does not apply.

    Deliberately NOT a ``ValueError``: cell evaluators treat ``ValueError`` as "degenerate
    kernel at n = 0, nothing is divisible", and a too-small prime must fail loudly instead.
    """


def primes_upto(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def _vp(x: mpq, p: int) -> int:
    """Exact p-adic valuation of a non-zero rational."""
    if x == 0:
        raise ValueError("valuation of zero")
    a, b = mpz(x.numerator), mpz(x.denominator)
    va = 0
    while a % p == 0:
        a //= p
        va += 1
    vb = 0
    while b % p == 0:
        b //= p
        vb += 1
    return va - vb


@dataclass(frozen=True)
class WindowData:
    """Integer-scaled brick data of a kernel sum used by the window engine."""

    modulus: int  # N
    nums: tuple[tuple[int, int], ...]  # (N * a, m): factor values N a + N i, i < m
    dens: tuple[tuple[int, int], ...]  # (N * b, m): factor values N b + N i, i <= m
    cosets: tuple[int, ...]  # N * shift
    deriv: int
    scale: mpq
    extent: int  # X: bound for |N (c - c')| and harmonic ranges


def window_data(ray: Ray, n: int) -> WindowData:
    nums, dens = ray.brick_lists(n)
    spec = ray.spec(n)
    mod = 1
    for a, _ in nums + dens:
        mod = int(gmpy2.lcm(mod, a.denominator))
    for cos in spec.cosets:
        mod = int(gmpy2.lcm(mod, cos.shift.denominator))
    sn = tuple((int(a * mod), m) for a, m in nums if m > 0)
    sd = tuple((int(b * mod), m) for b, m in dens)
    sc = tuple(int(c.shift * mod) for c in spec.cosets)
    lo = min([a for a, _ in sn + sd] + [-c for c in sc])
    hi = max([a + mod * m for a, m in sn + sd] + [-c for c in sc])
    return WindowData(mod, sn, sd, sc, spec.deriv, ray.scale, 2 * (hi - lo) + 4 * mod)


def window_valuations(wd: WindowData, primes: Sequence[int]) -> dict[int, int]:
    """Exact ``nu_p`` (see section header) for every admissible prime in ``primes``."""
    import numpy as np

    mod = wd.modulus
    # pole table: positions (scaled) with their orders, one arithmetic run per coset class
    pos_parts = []
    ord_parts = []
    classes = sorted({b % mod for b, _ in wd.dens})
    for r in classes:
        lo = min(b for b, _ in wd.dens if b % mod == r)
        hi = max(b + mod * m for b, m in wd.dens if b % mod == r)
        run = lo + mod * np.arange((hi - lo) // mod + 1, dtype=np.int64)
        o = np.zeros(len(run), dtype=np.int64)
        for b, m in wd.dens:
            if b % mod == r:
                o += ((run >= b) & (run <= b + mod * m)).astype(np.int64)
        for a, m in wd.nums:
            if a % mod == r:
                o -= ((run >= a) & (run <= a + mod * (m - 1))).astype(np.int64)
        keep = o > 0
        pos_parts.append(run[keep])
        ord_parts.append(o[keep])
    pos = np.concatenate(pos_parts)
    order = np.concatenate(ord_parts)
    if len(pos) == 0:
        raise ValueError("kernel has no poles")
    out: dict[int, int] = {}
    for p in primes:
        if mod % p == 0 or p * p <= wd.extent:
            continue
        ninv = pow(mod, -1, p)
        e = np.zeros(len(pos), dtype=np.int64)
        w = np.zeros(len(pos), dtype=np.int64)
        for blocks, sign, extra in ((wd.nums, 1, 0), (wd.dens, -1, 1)):
            for a, m in blocks:
                cnt = m + extra  # number of factors in the block
                diff = pos - a
                i0 = ((diff % p) * ninv) % p
                c = (cnt - 1 - i0) // p + 1
                inside = (diff % mod == 0) & (diff >= 0) & (diff <= mod * (cnt - 1))
                c = c - inside.astype(np.int64)  # drop the vanishing factor itself
                e += sign * c
                w += c
            # factorial normalisation of the bricks
        vs = _vp(wd.scale, p) if wd.scale != 0 else 0
        for _, m in wd.dens:
            vs += m // p
        for _, m in wd.nums:
            vs -= m // p
        e += vs
        wflag = (w > 0).astype(np.int64)
        u = np.zeros(len(pos), dtype=np.int64)
        for s in wd.cosets:
            a_sc = pos + s  # N * (shift + c_kappa)
            r = -((-a_sc) // mod) - 1  # ceil(a) - 1
            a0 = a_sc - mod * r  # scaled a0 in (0, N]
            # r >= 0: elements a0 + N i, 0 <= i < r ; r < 0: elements a0 + N i, r <= i < 0
            start = np.where(r >= 0, a0, a0 + mod * r)
            length = np.abs(r)
            i0 = (((-start) % p) * ninv) % p
            c = (length - 1 - i0) // p + 1
            c = np.where(length > 0, c, 0)
            u = np.maximum(u, (c > 0).astype(np.int64))
        loss = np.maximum((order - 1) * wflag + (1 + wd.deriv) * u, (order + wd.deriv) * u)
        out[p] = int((e - loss).min())
    return out


def window_exponent_finite(ray: Ray, n: int) -> tuple[float, dict[int, int]]:
    """Finite-n value of ``(1/n) sum_p (-nu_p) log p`` over admissible primes (a proxy)."""
    wd = window_data(ray, n)
    nu = window_valuations(wd, primes_upto(wd.extent))
    return sum(-v * math.log(p) for p, v in nu.items()) / n, nu


def actual_valuations(q: mpq, p: mpq, primes: Iterable[int]) -> dict[int, int]:
    """Exact ``min(v_p(q), v_p(p))`` (the truth the window law must lower-bound)."""
    out = {}
    for pr in primes:
        vals = [_vp(v, pr) for v in (q, p) if v != 0]
        out[pr] = min(vals)
    return out


def _prime_in_class(lower: int, residue: int, modulus: int) -> int:
    """Smallest prime ``p >= lower`` with ``p = residue (mod modulus)``."""
    p = int(gmpy2.next_prime(lower - 1))
    while p % modulus != residue % modulus:
        p = int(gmpy2.next_prime(p))
    return p


def ray_modulus(ray: Ray) -> int:
    return window_data(ray, 12).modulus


def window_breakpoints(ray: Ray, x_max: int) -> list[Fraction]:
    """All x in [0, x_max] at which the limiting window function can jump.

    With landmark slopes Lambda (brick endpoints, summation start, 0) the jumps lie in
    ``(1 / (N d)) Z`` for ``d`` a non-zero difference of landmark slopes.
    """
    mod = ray_modulus(ray)

    def fr(v: mpq) -> Fraction:
        return Fraction(int(v.numerator), int(v.denominator))

    lam = {Fraction(0), fr(ray.start[1])}
    for b in ray.bricks:
        lam.add(fr(b.off[1]))
        lam.add(fr(b.off[1]) + b.length[1])
    diffs = {abs(a - b) for a in lam for b in lam if a != b}
    pts = {Fraction(0), Fraction(x_max)}
    for d in diffs:
        step = 1 / (mod * d)
        k = 1
        while k * step < x_max:
            pts.add(k * step)
            k += 1
    return sorted(pts)


def window_value_at(ray: Ray, x: Fraction, p: int) -> int:
    """``nu_p`` at ``n = round(x p)`` (a sample of the limiting window function)."""
    n = int(round(x * p))
    wd = window_data(ray, n)
    if p * p <= wd.extent or wd.modulus % p == 0:
        raise WindowPrimeError("sampling prime too small (or ramified) for this x")
    return window_valuations(wd, [p])[p]


@dataclass(frozen=True)
class WindowLaw:
    """Asymptotic denominator law of a ray.

    ``exponent`` is ``lim (1/n) log D_n`` for the provable normaliser
    ``D_n = prod_p p^{-nu_p}`` (unramified primes) times the ramified part.
    """

    exponent: float
    unramified: float
    ramified: float
    generic: float  # same integral with every prime-window gain (nu > 0 regions and savings) removed
    cells: int
    periodic_ok: bool
    method: str


def ramified_slopes(ray: Ray) -> dict[int, Fraction]:
    """Asymptotic slopes ``s_p`` with ``v_p(leading Laurent coefficients) >= s_p n - O(log n)``
    for the primes p dividing the offset modulus N.

    Fix a pole coset and a brick, and let ``a/b`` (lowest terms) be the fractional part of
    (brick offset - pole coset).  If ``p | b`` every factor value has a p-unit numerator
    and denominator ``b``, so a brick of length ``mu n`` contributes
    ``-/+ mu (v_p(b) + 1/(p-1))`` (the ``1/(p-1)`` is the brick factorial); if ``p`` does
    not divide ``b`` the brick is binomial-like and contributes ``O(log n)``.  The result
    is the minimum over pole cosets.  It is re-checked against exact valuations in the
    test-suite (``validate_window_bound``).
    """
    mod = ray_modulus(ray)
    out: dict[int, Fraction] = {}
    if mod == 1:
        return out

    def fr(v: mpq) -> Fraction:
        return Fraction(int(v.numerator), int(v.denominator))

    pole_cosets = {fr(b.off[0]) % 1 for b in ray.bricks if b.kind == "den"}
    for p in [q for q in primes_upto(mod) if mod % q == 0]:
        best = None
        for coset in pole_cosets:
            sl = Fraction(0)
            for b in ray.bricks:
                if b.length[1] == 0:
                    continue
                den = ((fr(b.off[0]) - coset) % 1).denominator
                vb = 0
                while den % p == 0:
                    den //= p
                    vb += 1
                if vb == 0:
                    continue
                amount = b.length[1] * (vb + Fraction(1, p - 1))
                sl += -amount if b.kind == "num" else amount
            best = sl if best is None else min(best, sl)
        out[p] = best
    return out


def validate_window_bound(ray: Ray, ns: Iterable[int]) -> dict:
    """Finite-n audit of the denominator law against the exact linear forms.

    For every admissible prime the window bound ``nu_p`` must not exceed the true
    ``min(v_p(q_n), v_p(p_n))``; for ramified primes the true valuation must stay above
    ``slope * n - 3 log_p(extent) - 6``.  Returns violation counts (all must be zero).
    """
    checked = violations = attained = 0
    ram_viol = 0
    slopes = ramified_slopes(ray)
    for n in ns:
        q, p = two_term_form(ray, n)
        wd = window_data(ray, n)
        nu = window_valuations(wd, primes_upto(wd.extent))
        act = actual_valuations(q, p, nu.keys())
        for pr, v in nu.items():
            checked += 1
            if act[pr] < v:
                violations += 1
            elif act[pr] == v:
                attained += 1
        for pr, sl in slopes.items():
            a = actual_valuations(q, p, [pr])[pr]
            if a < float(sl) * n - 3 * math.log(wd.extent) / math.log(pr) - 6:
                ram_viol += 1
    return {"checked": checked, "violations": violations, "attained": attained, "ramified_violations": ram_viol}


def window_cells(ray: Ray, x_max: int = 3, p_min: int = 2003, safety: int = 8) -> dict[int, list[tuple[Fraction, Fraction, int]]]:
    """Exact limiting window function of a single kernel, per residue class of p mod N.

    Returns ``{residue: [(lo, hi, nu), ...]}`` on the breakpoint arrangement of
    ``[0, x_max)``; the function is periodic beyond ``x_max - 1`` (checked by callers).
    """
    mod = ray_modulus(ray)
    residues = [r for r in range(1, mod + 1) if math.gcd(r, mod) == 1] if mod > 1 else [0]
    pts = window_breakpoints(ray, x_max)
    out: dict[int, list[tuple[Fraction, Fraction, int]]] = {}
    for res in residues:
        cells = []
        for lo, hi in zip(pts[:-1], pts[1:]):
            p_need = max(p_min, int(safety * mod / (hi - lo)) + 1)
            p = _prime_in_class(p_need, res, mod) if mod > 1 else int(gmpy2.next_prime(p_need))
            try:
                v = window_value_at(ray, (lo + hi) / 2, p)
            except ValueError:
                v = 0  # degenerate kernel (n = 0 at this x): no factor is divisible by p
            cells.append((lo, hi, v))
        out[res] = cells
    return out


def cells_periodic(cells: Sequence[tuple[Fraction, Fraction, int]], x_max: int) -> bool:
    """Do the last two unit intervals of a step function agree (periodicity reached)?"""

    def step(x: Fraction) -> int:
        for lo, hi, v in cells:
            if lo <= x < hi:
                return v
        return 0

    marks = sorted({lo % 1 for lo, _, _ in cells if lo >= x_max - 2} | {Fraction(1)})
    return all(step((a + b) / 2 + x_max - 1) == step((a + b) / 2 + x_max - 2) for a, b in zip(marks[:-1], marks[1:]))


def certified_window_exponent(ray: Ray, x_max: int = 3, dps: int = 110) -> dict:
    """Interval enclosure of the single-kernel denominator exponent c2 (incl. ramified part)."""
    per_class = window_cells(ray, x_max=x_max)
    mp.iv.dps = dps
    total = mp.iv.mpf(0)
    for cells in per_class.values():
        total += certified_step_integral(cells, x_max, dps=dps) / len(per_class)
    ram = mp.iv.mpf(0)
    slopes = ramified_slopes(ray)
    for p, sl in slopes.items():
        ram += -_iv_frac(sl) * mp.iv.log(mp.iv.mpf(p))
    return {
        "c2": total + ram,
        "unramified": total,
        "ramified": ram,
        "ramified_slopes": {str(p): str(sl) for p, sl in slopes.items()},
        "cells": sum(len(c) for c in per_class.values()),
        "periodic_ok": all(cells_periodic(c, x_max) for c in per_class.values()),
    }


def window_law(ray: Ray, samples: int | None = None, x_max: int = 3, p_min: int = 20011) -> WindowLaw:
    """Asymptotic denominator exponent ``c_2`` of a ray.

    ``samples=None``: exact evaluation on every cell of the breakpoint arrangement (cell
    midpoints sampled with a prime large enough that the O(1) offsets stay inside the
    cell).  ``samples=k``: midpoint rule on ``k`` equal sub-intervals per unit of x (a fast
    proxy used while scanning).
    """
    mod = ray_modulus(ray)
    residues = [r for r in range(1, mod + 1) if math.gcd(r, mod) == 1] if mod > 1 else [0]
    total = 0.0
    generic = 0.0
    ncell = 0
    periodic_ok = True
    for res in residues:
        if samples is None:
            pts = window_breakpoints(ray, x_max)
        else:
            pts = [Fraction(k, samples) for k in range(samples * x_max + 1)]
        vals: list[tuple[Fraction, Fraction, int]] = []
        for lo, hi in zip(pts[:-1], pts[1:]):
            mid = (lo + hi) / 2
            width = hi - lo
            p_need = max(p_min, int(40 / width) + 1) if samples is None else p_min
            p = _prime_in_class(p_need, res, mod) if mod > 1 else int(gmpy2.next_prime(p_need))
            try:
                v = window_value_at(ray, mid, p)
            except ValueError:
                # p > all linear values: nothing is divisible by p
                v = 0
            vals.append((lo, hi, v))
        ncell += len(vals)
        # non-periodic part on [0, x_max - 1), periodic tail from the last unit interval
        tail = [(lo, hi, v) for lo, hi, v in vals if lo >= x_max - 1]
        prev = [(lo, hi, v) for lo, hi, v in vals if x_max - 2 <= lo < x_max - 1]
        if samples is not None and [v for _, _, v in tail] != [v for _, _, v in prev]:
            periodic_ok = False
        if samples is None:
            # compare the two last unit intervals as step functions on a common refinement
            def step(cells, x):
                for lo, hi, v in cells:
                    if lo <= x < hi:
                        return v
                return 0
            grid = sorted({lo - (x_max - 1) for lo, _, _ in tail} | {lo - (x_max - 2) for lo, _, _ in prev} | {Fraction(1)})
            for a, b in zip(grid[:-1], grid[1:]):
                m = (a + b) / 2
                if step(tail, m + x_max - 1) != step(prev, m + x_max - 2):
                    periodic_ok = False
                    break
        acc = 0.0
        gen = 0.0
        for lo, hi, v in vals:
            if hi <= x_max - 1 or lo < x_max - 1:
                w = (1 / float(lo) if lo > 0 else None, 1 / float(hi))
                if w[0] is None:
                    if v != 0:
                        raise ArithmeticError("window function must vanish near x = 0")
                    continue
                acc += -v * (w[0] - w[1])
                gen += max(-v, 0) * (w[0] - w[1])
            else:
                # periodic tail: sum_{k>=0} [1/(lo+k) - 1/(hi+k)] = psi(hi) - psi(lo)
                wgt = float(mp.digamma(mp.mpf(hi.numerator) / hi.denominator) - mp.digamma(mp.mpf(lo.numerator) / lo.denominator))
                acc += -v * wgt
                gen += max(-v, 0) * wgt
        total += acc / len(residues)
        generic += gen / len(residues)
    ram = 0.0
    for p, sl in ramified_slopes(ray).items():
        ram += -float(sl) * math.log(p)
    return WindowLaw(total + ram, total, ram, generic + ram, ncell, periodic_ok, "cells" if samples is None else f"samples={samples}")


# --------------------------------------------------------------------------------------
# Section 9: trajectory scoring (process reward for a ray)
# --------------------------------------------------------------------------------------

@dataclass
class RayScore:
    """All measured / proved quantities of one trajectory."""

    name: str
    target: str
    gate: str  # "ok" or the -infinity reason
    order: int | None = None
    roots_log_abs: list[float] | None = None
    c0_sharp: float | None = None  # decay exponent of the remainder (root-identified)
    c1_sharp: float | None = None  # growth exponent of q_n (root-identified)
    c0_laplace: float | None = None  # rigorous for positive-term sums
    c1_bound: float | None = None  # rigorous sup bound
    fit_decay: float | None = None  # finite-n fitted slope of log|remainder|
    fit_growth: float | None = None
    c2: float | None = None  # provable denominator exponent (window law)
    c2_generic: float | None = None
    c2_method: str | None = None
    c2_empirical: float | None = None  # (1/n) log of the true reduced denominator at n_fit
    tau: float | None = None  # c0 - c2
    sigma: float | None = None  # c1 + c2
    mu_hat: float | None = None  # 1 + sigma/tau when tau > 0
    efficiency: float | None = None  # c0 / c2   (> 1 is needed for an irrationality proof)
    remainder_rate_proved: bool = False
    denominator_law_proved: bool = False
    notes: str = ""

    def as_dict(self) -> dict:
        return dict(self.__dict__)


def _fit_slope(ns: Sequence[int], logs: Sequence[float]) -> float:
    """Solve ``log|y_n| = a + g log n + s n`` through three points; return ``s``."""
    (n1, n2, n3), (l1, l2, l3) = ns, logs
    a11, a12, b1 = math.log(n2) - math.log(n1), n2 - n1, l2 - l1
    a21, a22, b2 = math.log(n3) - math.log(n2), n3 - n2, l3 - l2
    det = a11 * a22 - a12 * a21
    return (a11 * b2 - a21 * b1) / det


def score_ray(
    ray: Ray,
    fit_ns: tuple[int, int, int] = (20, 30, 40),
    window_samples: int | None = 40,
    order_probe: int = 14,
    max_order: int = 4,
    root_levels: tuple[int, int] = (48, 7),
) -> RayScore:
    """Process reward of a trajectory: gate, exponents (two methods), denominators, mu-hat."""
    sc = RayScore(ray.name, ray.target, "ok")
    # --- hard gate: exact 2-term forms, no third period, q != 0 -------------------------
    try:
        forms = [two_term_form(ray, n) for n in fit_ns]
    except (ContaminationError, ArithmeticError, ZeroDivisionError, ValueError) as exc:
        sc.gate = f"-inf: {exc}"
        return sc
    logs_l, logs_q = [], []
    for (q, p) in forms:
        val, _ = remainder_iv(q, p, ray.target)
        logs_l.append(float(iv_log_abs(val).mid))
        logs_q.append(float(mp.log(abs(mp.mpf(int(q.numerator)) / int(q.denominator)))))
    sc.fit_decay = -_fit_slope(fit_ns, logs_l)
    sc.fit_growth = _fit_slope(fit_ns, logs_q)
    # --- recurrence + characteristic roots ----------------------------------------------
    try:
        sc.order = ray_recurrence_order(ray, n=order_probe, max_order=max_order)
        roots = characteristic_roots(ray, sc.order, base=root_levels[0], levels=root_levels[1])
        la = [float(mp.log(abs(r))) for r in roots if abs(r) > 0]
        sc.roots_log_abs = la
        sc.c0_sharp = -min(la, key=lambda v: abs(v + sc.fit_decay))
        sc.c1_sharp = min(la, key=lambda v: abs(v - sc.fit_growth))
    except (TelescopingError, ZeroDivisionError, ValueError) as exc:
        sc.notes += f"recurrence: {exc}; "
    # --- rigorous one-sided bounds --------------------------------------------------------
    try:
        if ray.kind == "plain":
            c0 = laplace_decay_exponent(ray)
            sc.c0_laplace = None if c0 is None else float(c0)
        sc.c1_bound = float(coefficient_growth_bound(ray))
    except (ValueError, ZeroDivisionError) as exc:  # pragma: no cover - defensive
        sc.notes += f"saddle: {exc}; "
    # --- denominators ---------------------------------------------------------------------
    law = window_law(ray, samples=window_samples, p_min=5003 if window_samples else 20011)
    sc.c2, sc.c2_generic, sc.c2_method = law.exponent, law.generic, law.method
    if not law.periodic_ok:
        sc.notes += "window function not yet periodic on the sampled range; "
    q, p = forms[-1]
    den = gmpy2.lcm(q.denominator, p.denominator)
    g = gmpy2.gcd(mpz(q * den), mpz(p * den))
    sc.c2_empirical = float(mp.log(mp.mpf(int(den)) / int(g))) / fit_ns[-1]
    sc.denominator_law_proved = window_samples is None
    # --- verdict ----------------------------------------------------------------------------
    c0 = sc.c0_laplace if sc.c0_laplace is not None else sc.c0_sharp
    c1 = sc.c1_sharp if sc.c1_sharp is not None else sc.c1_bound
    if sc.c0_laplace is not None and sc.c0_sharp is not None:
        sc.remainder_rate_proved = abs(sc.c0_laplace - sc.c0_sharp) < 1e-8
    if c0 is not None and c1 is not None:
        sc.tau = c0 - sc.c2
        sc.sigma = c1 + sc.c2
        sc.efficiency = c0 / sc.c2 if sc.c2 > 0 else float("inf")
        if sc.tau > 0:
            sc.mu_hat = 1 + sc.sigma / sc.tau
    return sc


# --------------------------------------------------------------------------------------
# Section 10: kernel families (all derived here from first principles)
# --------------------------------------------------------------------------------------

def ray_zeta2_beukers(h: int, i: int, j: int, k: int, l: int, name: str | None = None) -> Ray:
    """Beukers / Rhin-Viola family: ``int int x^h(1-x)^i y^k(1-y)^j / (1-xy)^{i+j-l+1}``.

    As a series: ``sum_{t>=0} [(t+1)_{i+j-l}/(i+j-l)!] [i!/(t+h+1)_{i+1}] [j!/(t+k+1)_{j+1}]``.
    The kernel vanishes at ``t = -1, ..., -min(i+j-l, h, k)``, so the summation may start
    there; starting as close to the poles as possible keeps the harmonic ranges (and hence
    the provable denominators) minimal.
    """
    if i + j - l < 0 or l < 0:
        raise ValueError("need 0 <= l <= i + j")
    return Ray(
        name or f"zeta2-beukers({h},{i},{j},{k},{l})",
        "zeta2",
        (num_brick(1, 0, 0, i + j - l), den_brick(1, h, 0, i), den_brick(1, k, 0, j)),
        kind="plain",
        start=(mpq(0), mpq(-min(i + j - l, h, k))),
    )


def ray_zeta3_ball(a: int = 1, name: str | None = None) -> Ray:
    """Well-poised series ``sum_{t>=1} (2t+n) n!^2 (t-n)_n (t+n+1)_n / (t)_{n+1}^4`` (n -> a n)."""
    return Ray(
        name or f"zeta3-ball({a})",
        "zeta3",
        (
            num_brick(0, -a, 0, a),
            num_brick(1, a, 0, a),
            num_brick(0, Fraction(a, 2), 1, 0),
            den_brick(0, 0, 0, a),
            den_brick(0, 0, 0, a),
            den_brick(0, 0, 0, a),
            den_brick(0, 0, 0, a),
        ),
        kind="plain",
        start=(mpq(1), mpq(0)),
        scale=mpq(2),
    )


def ray_zeta3_derivative(n1: int, m1: int, name: str | None = None) -> Ray:
    """Nesterenko-type ``sum_{t>=1} -d/dt [(t-n)_n/n!]^2 [m!/(t)_{m+1}]^2`` along (n, m) = k (n1, m1)."""
    return Ray(
        name or f"zeta3-deriv({n1},{m1})",
        "zeta3",
        (num_brick(0, -n1, 0, n1), num_brick(0, -n1, 0, n1), den_brick(0, 0, 0, m1), den_brick(0, 0, 0, m1)),
        kind="deriv",
        start=(mpq(1), mpq(0)),
    )


def ray_L3_cubic(m1: int, m2: int, h: int, i: int, k: int, j: int, name: str | None = None) -> Ray:
    """Cubic kernel for ``L(2, chi_-3)``.

    ``R = [(t-M1+1/3)_{M1}/M1!] [(t-M2+2/3)_{M2}/M2!] [I!/(t+H)_{I+1}] [J!/(t+K)_{J+1}]`` with
    ``(M1, M2, H, I, K, J) = n (m1, m2, h, i, k, j)``, summed as
    ``sum_m [R(m+1/3) - R(m+2/3)]``.  The numerator bricks vanish on the two summation
    cosets (the ``(3k+1)(3k+2)`` cubic structure), the poles are at integers.
    """
    return Ray(
        name or f"L3-cubic({m1},{m2};{h},{i};{k},{j})",
        "L3",
        (
            num_brick(Fraction(1, 3), -m1, 0, m1),
            num_brick(Fraction(2, 3), -m2, 0, m2),
            den_brick(0, h, 0, i),
            den_brick(0, k, 0, j),
        ),
        kind="chi3",
        start=(mpq(0), mpq(0)),
    )


def ray_G_wellpoised(m: int, n: int, odd_factor: bool = False, name: str | None = None) -> Ray:
    """Well-poised kernel for Catalan's constant.

    ``R = [(t-M+1/2)_M/M!] [(t+N+1/2)_M/M!] [N!/(t)_{N+1}]^2 (2t+N)^{odd}`` summed as
    ``sum_k (-1)^k R(k+1/2)``; the reflection ``t -> -N - t`` kills the pi-term.
    """
    bricks = [
        num_brick(Fraction(1, 2), -m, 0, m),
        num_brick(Fraction(1, 2), n, 0, m),
        den_brick(0, 0, 0, n),
        den_brick(0, 0, 0, n),
    ]
    scale = mpq(1)
    if odd_factor:
        bricks.append(num_brick(0, Fraction(n, 2), 1, 0))
        scale = mpq(2)
    return Ray(
        name or f"G-wp({m},{n}{',odd' if odd_factor else ''})",
        "G",
        tuple(bricks),
        kind="chi4",
        start=(mpq(0), mpq(0)),
        scale=scale,
    )


def ray_G_symmetric(
    c: int,
    b1: int,
    b2: int,
    half_pairs: Sequence[tuple[Fraction, int]] = (),
    *,
    extra_b: Sequence[int] = (),
    odd_factor: bool = False,
    int_pairs: Sequence[tuple[int, int]] = (),
    self_half: Sequence[tuple[Fraction, int]] = (),
    name: str | None = None,
) -> Ray:
    """General reflection-symmetric Catalan kernel (well-poised, ``t -> -C - t``).

    Poles: two symmetric denominator bricks ``(t + B_k)_{C - 2 B_k + 1}``, k = 1, 2.
    Zeros: mirror pairs ``(t + A)_M (t + C - A - M + 1)_M``; ``half_pairs`` have
    half-integer ``A`` (they vanish on the summation set ``t in 1/2 + Z``), ``int_pairs``
    have integer ``A`` (pure arithmetic/size shaping).  All arguments are slopes in n;
    constant parts are chosen so that the first half pair ``(-M + 1/2, M)`` kills the
    first M terms.  The sum is ``sum_k (-1)^k R(k + 1/2)`` and must be taken on n with
    ``(-1)^C = parity of the kernel`` (the scorer's exact gate enforces this).

    ``half_pairs`` entries are ``(alpha, mu)``: brick ``(t + alpha n + 1/2)_{mu n}`` and
    its mirror; ``int_pairs`` entries ``(alpha, mu)``: brick ``(t + alpha n + 1)_{mu n}``
    and its mirror.
    """
    bricks: list[RayBrick] = []
    for al, mu in half_pairs:
        bricks.append(num_brick(Fraction(1, 2), al, 0, mu))
        # mirror: offset C - A - M + 1 with A = al n + 1/2  ->  (C - al - mu) n + 1/2
        bricks.append(num_brick(Fraction(1, 2), c - al - mu, 0, mu))
    for al, mu in int_pairs:
        bricks.append(num_brick(1, al, 0, mu))
        # mirror of (t + al n + 1)_{mu n}: offset C - (al n + 1) - mu n + 1 = (C - al - mu) n
        bricks.append(num_brick(0, c - al - mu, 0, mu))
    for al, mu in self_half:
        bricks.append(num_brick(Fraction(1, 2), al, 0, mu))
    for b in (b1, b2) + tuple(extra_b):
        bricks.append(den_brick(0, b, 0, c - 2 * b))
    scale = mpq(1)
    if odd_factor:
        # the antisymmetric factor (2t + C n) = 2 (t + C n / 2)
        bricks.append(num_brick(0, Fraction(c, 2), 1, 0))
        scale = mpq(2)
    return Ray(
        name
        or f"G-sym(C={c};b={[b1, b2] + list(extra_b)};half={list(half_pairs)};int={list(int_pairs)};self={list(self_half)};odd={int(odd_factor)})",
        "G",
        tuple(bricks),
        kind="chi4",
        start=(mpq(0), mpq(0)),
        scale=scale,
    )


def ray_L3_dual(m: int, n: int, den_mult: int = 2, name: str | None = None) -> Ray:
    """Dual well-poised kernel for ``L(2, chi_-3)``: poles at thirds, plain sum over integers.

    ``R = (2t+N+1) [(t-M+1)_M (t+N+1)_M / M!^2] [N!/(t+1/3)_{N+1}]^d [N!/(t+2/3)_{N+1}]^d``
    with ``(M, N) = k (m, n)`` and ``d = den_mult``.  The antisymmetry under
    ``t -> -N-1-t`` (which exchanges the two pole cosets) removes zeta(2), pi/sqrt(3) and
    log 3; integer-valued numerator bricks avoid the 3-adic loss of the cubic kernel.
    """
    bricks = [
        num_brick(1, -m, 0, m),
        num_brick(1, n, 0, m),
        num_brick(Fraction(1, 2), Fraction(n, 2), 1, 0),
    ]
    for _ in range(den_mult):
        bricks.append(den_brick(Fraction(1, 3), 0, 0, n))
        bricks.append(den_brick(Fraction(2, 3), 0, 0, n))
    return Ray(
        name or f"L3-dual(M={m},N={n},d={den_mult})",
        "L3",
        tuple(bricks),
        kind="plain",
        start=(mpq(0), mpq(0)),
        scale=mpq(2),
    )


def ray_L3_blocks(
    thirds: Sequence[tuple[int, int, int]],
    ints: Sequence[tuple[int, int]],
    dens: Sequence[tuple[int, int]],
    name: str | None = None,
) -> Ray:
    """General cubic kernel for ``L(2, chi_-3)`` summed over the cosets 1/3, 2/3.

    ``thirds`` entries ``(r, alpha, mu)``: numerator brick ``(t + alpha n + r/3)_{mu n}``
    (r in {1, 2}); ``ints`` entries ``(alpha, mu)``: numerator brick ``(t + alpha n + 1)_{mu n}``;
    ``dens`` entries ``(beta, mu)``: denominator brick ``mu n! / (t + beta n)_{mu n + 1}``.
    Poles sit at integers, so the form is automatically 2-term in (1, L(2, chi_-3)).
    """
    bricks: list[RayBrick] = []
    for r, al, mu in thirds:
        bricks.append(num_brick(Fraction(r, 3), al, 0, mu))
    for al, mu in ints:
        bricks.append(num_brick(1, al, 0, mu))
    for be, mu in dens:
        bricks.append(den_brick(0, be, 0, mu))
    return Ray(
        name or f"L3-blocks(thirds={list(thirds)};ints={list(ints)};dens={list(dens)})",
        "L3",
        tuple(bricks),
        kind="chi3",
        start=(mpq(0), mpq(0)),
    )


def quick_score(ray: Ray, fit_ns: tuple[int, int, int] = (8, 12, 16), samples: int = 24) -> dict:
    """Cheap scan-time score of a ray (never raises; errors are recorded in the gate)."""
    try:
        sc = score_ray(ray, fit_ns=fit_ns, window_samples=samples, order_probe=fit_ns[0] + 1, root_levels=(24, 6))
        return sc.as_dict()
    except Exception as exc:  # noqa: BLE001 - scan workers must not die
        return RayScore(ray.name, ray.target, f"-inf: unexpected {type(exc).__name__}: {exc}").as_dict()


# --------------------------------------------------------------------------------------
# Section 11: transformation orbits (several kernels with the same sum) and orbit laws
# --------------------------------------------------------------------------------------
#
# For the Beukers family the kernel sum I(h,i,j,k,l) satisfies (all three identities are
# re-verified exactly by the test-suite on the engine's own linear forms):
#
#   tau   : I(h,i,j,k,l) = I(i,j,k,l,h)
#   sigma : I(h,i,j,k,l) = I(k,j,i,h,l)
#   phi   : I(x) / (h! i! j! k! l!) is invariant under x -> (l+h-j, j, i, k+l-i, i+j-l)
#   chi   : I(x) / (h! i! j! k! l!) is invariant under x -> (h, i, k+l-i, i+j-l, l)
#
# (phi is Thomae's 3F2(1) transformation written on the parameters; chi was found by the
# engine itself: an exact search over all 5-tuples with the same multiset of the ten
# integers showed 120 invariant tuples where tau, sigma, phi generate only 60 - an index-2
# subgroup - and chi is the simplest element of the missing coset).  Together they generate
# the full group of order 120.  Every element g gives another kernel with the same value
# up to an explicit ratio of factorials, hence for every admissible prime
#
#   v_p(q), v_p(p)  >=  max_g [ nu_p(kernel_g) + sum_i floor(x_i/p) - sum_i floor((g x)_i/p) ].

Vec5 = tuple[int, int, int, int, int]


def beukers_ten(x: Sequence[int]) -> tuple[int, ...]:
    h, i, j, k, l = x
    return (h, i, j, k, l, j + k - h, k + l - i, l + h - j, h + i - k, i + j - l)


def beukers_generators() -> dict[str, Callable[[Sequence[int]], Vec5]]:
    return {
        "tau": lambda x: (x[1], x[2], x[3], x[4], x[0]),
        "sigma": lambda x: (x[3], x[2], x[1], x[0], x[4]),
        "phi": lambda x: (x[4] + x[0] - x[2], x[2], x[1], x[3] + x[4] - x[1], x[1] + x[2] - x[4]),
        "chi": lambda x: (x[0], x[1], x[3] + x[4] - x[1], x[1] + x[2] - x[4], x[4]),
    }


def beukers_orbit(x: Sequence[int]) -> list[Vec5]:
    """Orbit of a parameter vector under the group generated by tau, sigma, phi, chi."""
    gens = list(beukers_generators().values())
    seen = {tuple(x)}
    frontier = [tuple(x)]
    while frontier:
        nxt = []
        for y in frontier:
            for g in gens:
                z = g(y)
                if z not in seen:
                    seen.add(z)
                    nxt.append(z)
        frontier = nxt
    return sorted(seen)


def orbit_value_at(direction: Sequence[int], reps: Sequence[Vec5], x: Fraction, p: int) -> int:
    """Orbit-enhanced valuation lower bound at ``n = round(x p)`` for the Beukers family."""
    n = int(round(x * p))
    base = sum((v * n) // p for v in direction)
    best = None
    for y in reps:
        ray = ray_zeta2_beukers(*y)
        wd = window_data(ray, n)
        if p * p <= wd.extent:
            raise WindowPrimeError("sampling prime too small")
        val = window_valuations(wd, [p])[p] + base - sum((v * n) // p for v in y)
        best = val if best is None else max(best, val)
    return best


def distinct_beukers_kernels(reps: Sequence[Vec5]) -> list[Vec5]:
    """One representative per distinct kernel (sigma swaps the two denominator bricks)."""
    out: dict[tuple, Vec5] = {}
    for y in reps:
        h, i, j, k, l = y
        key = (i + j - l, tuple(sorted([(h, i), (k, j)])), sum(y))
        # the factorial normaliser depends on the multiset {h,i,j,k,l}; keep it in the key
        key = key + (tuple(sorted(y)),)
        out.setdefault(key, y)
    return list(out.values())


def step_integral(cells: Sequence[tuple[Fraction, Fraction, int]], x_max: int) -> tuple[float, float]:
    """``int_0^inf (-nu(x)) dx / x^2`` for a step function known on [0, x_max), periodic after.

    Returns ``(exponent, generic)`` where ``generic`` drops the cells with nu > 0.
    """
    acc = 0.0
    gen = 0.0
    for lo, hi, v in cells:
        if lo < x_max - 1:
            if lo == 0:
                if v != 0:
                    raise ArithmeticError("window function must vanish near x = 0")
                continue
            wgt = 1 / float(lo) - 1 / float(hi)
        else:
            wgt = float(
                mp.digamma(mp.mpf(hi.numerator) / hi.denominator)
                - mp.digamma(mp.mpf(lo.numerator) / lo.denominator)
            )
        acc += -v * wgt
        gen += max(-v, 0) * wgt
    return acc, gen


def beukers_orbit_law(direction: Sequence[int], samples: int = 100, x_max: int = 3, p_min: int = 1009) -> dict:
    """Midpoint-rule orbit window law for a Beukers direction (numerical proxy)."""
    reps = distinct_beukers_kernels([y for y in beukers_orbit(direction) if min(beukers_ten(y)) >= 0])
    pts = [Fraction(k, samples) for k in range(samples * x_max + 1)]
    p = int(gmpy2.next_prime(p_min))
    cells = []
    single = []
    for lo, hi in zip(pts[:-1], pts[1:]):
        mid = (lo + hi) / 2
        try:
            v = orbit_value_at(direction, reps, mid, p)
            v1 = orbit_value_at(direction, [tuple(direction)], mid, p)
        except ValueError:
            v, v1 = 0, 0
        cells.append((lo, hi, v))
        single.append((lo, hi, v1))
    c2, _ = step_integral(cells, x_max)
    c2_single, _ = step_integral(single, x_max)
    return {"c2_orbit": c2, "c2_single": c2_single, "representations": len(reps), "samples": samples, "p": p}


def _orbit_cell_worker(args: tuple) -> tuple[Fraction, Fraction, int, int]:
    direction, reps, lo, hi, p = args
    mid = (lo + hi) / 2
    try:
        v = orbit_value_at(direction, reps, mid, p)
        v1 = orbit_value_at(direction, [tuple(direction)], mid, p)
    except ValueError:
        v, v1 = 0, 0  # p exceeds every linear factor value: nothing is divisible
    return lo, hi, v, v1


def beukers_orbit_cells(
    direction: Sequence[int],
    x_max: int = 3,
    p_min: int = 2003,
    safety: int = 8,
    processes: int = 1,
) -> dict:
    """Exact orbit window function of a Beukers direction on the breakpoint arrangement.

    Inside an open cell the limiting window function is constant; a sample at the cell
    midpoint with a prime ``p > safety / width`` is that constant, because every finite-p
    transition is displaced from its limiting breakpoint by at most ``2 / p`` in x.
    """
    reps = distinct_beukers_kernels([y for y in beukers_orbit(direction) if min(beukers_ten(y)) >= 0])
    pts: set[Fraction] = set()
    for y in reps:
        pts.update(window_breakpoints(ray_zeta2_beukers(*y), x_max))
    for m in {abs(v) for y in reps for v in y if v}:
        k = 1
        while Fraction(k, m) < x_max:
            pts.add(Fraction(k, m))
            k += 1
    grid = sorted(pts)
    jobs = []
    for lo, hi in zip(grid[:-1], grid[1:]):
        p = int(gmpy2.next_prime(max(p_min, int(safety / (hi - lo)) + 1)))
        jobs.append((tuple(direction), reps, lo, hi, p))
    if processes > 1:
        from multiprocessing import Pool

        with Pool(processes) as pool:
            res = pool.map(_orbit_cell_worker, jobs, chunksize=4)
    else:
        res = [_orbit_cell_worker(j) for j in jobs]
    res.sort()
    orbit_cells = [(lo, hi, v) for lo, hi, v, _ in res]
    single_cells = [(lo, hi, v1) for lo, hi, _, v1 in res]
    c2, _ = step_integral(orbit_cells, x_max)
    c2s, _ = step_integral(single_cells, x_max)

    def periodic(cells: list[tuple[Fraction, Fraction, int]]) -> bool:
        def step(x: Fraction) -> int:
            for lo, hi, v in cells:
                if lo <= x < hi:
                    return v
            return 0

        marks = sorted({lo % 1 for lo, _, _ in cells if lo >= x_max - 2} | {Fraction(1)})
        return all(
            step((a + b) / 2 + x_max - 1) == step((a + b) / 2 + x_max - 2)
            for a, b in zip(marks[:-1], marks[1:])
        )

    return {
        "c2_orbit": c2,
        "c2_single": c2s,
        "representations": len(reps),
        "cells": len(res),
        "max_prime": max(j[4] for j in jobs),
        "periodic_ok": periodic(orbit_cells) and periodic(single_cells),
        "orbit_cells": orbit_cells,
    }


def beukers_direction_score(direction: Sequence[int], processes: int = 1, x_max: int = 3) -> dict:
    """Full score of a Beukers/RV zeta(2) direction: Laplace exponents + exact orbit law."""
    ray = ray_zeta2_beukers(*direction)
    c0 = float(laplace_decay_exponent(ray))
    c1 = float(coefficient_growth_bound(ray))
    law = beukers_orbit_cells(direction, x_max=x_max, processes=processes)
    law.pop("orbit_cells")
    out = {"direction": list(direction), "c0": c0, "c1": c1, **law}
    for key, tag in (("c2_orbit", "mu_orbit"), ("c2_single", "mu_single")):
        tau = c0 - law[key]
        out[tag] = 1 + (c1 + law[key]) / tau if tau > 0 else None
    return out


def beukers_canonical(direction: Sequence[int]) -> Vec5:
    """Canonical representative of a direction under the tau/sigma/phi group."""
    return min(y for y in beukers_orbit(direction))


# --------------------------------------------------------------------------------------
# Section 12: a second hypergeometric representation (Whipple) and generic orbit laws
# --------------------------------------------------------------------------------------
#
# Whipple's transformation turns the 3F2(1) behind the Beukers kernel into a very-well-
# poised 6F5(-1).  On the integer parameters (h,i,j,k,l) it reads (re-verified exactly on
# the engine's linear forms in the test-suite):
#
#   I(h,i,j,k,l) = [ i! j! l! / ((h+l-j)! (k+l-i)!) ] * sum_{t>=0} (-1)^t Rwp(t),
#   Rwp(t) = (2t+a) (t+1)_{a-1} / [ (t+b)_{a+1-2b} (t+c)_{a+1-2c} (t+d)_{a+1-2d} (t+e)_{a+1-2e} ],
#   a = h+k+l+2,  b = k+l-i+1,  c = h+l-j+1,  d = h+1,  e = k+1.
#
# The alternating well-poised kernel has poles of order up to 3 but the same 2-term value;
# its prime-window law is different from the 3F2 one, and for every prime the better of
# the two (over the whole tau/sigma/phi orbit) may be used.

@dataclass(frozen=True)
class Representation:
    """A kernel whose sum equals the target form up to an explicit ratio of factorials.

    ``target_form(n) = C(n) * form(ray, n)`` with
    ``C(n) = prod_{(s,c) in fact_num} (s n + c)! / prod_{(s,c) in fact_den} (s n + c)!``.
    """

    ray: Ray
    fact_num: tuple[tuple[int, int], ...]
    fact_den: tuple[tuple[int, int], ...]
    label: str = ""

    def constant(self, n: int) -> mpq:
        num = mpz(1)
        den = mpz(1)
        for s, c in self.fact_num:
            num *= gmpy2.fac(s * n + c)
        for s, c in self.fact_den:
            den *= gmpy2.fac(s * n + c)
        return mpq(num, den)

    def vp_constant(self, n: int, p: int) -> int:
        """``v_p(C(n))`` for a prime with ``p^2 >`` every factorial argument."""
        return sum((s * n + c) // p for s, c in self.fact_num) - sum((s * n + c) // p for s, c in self.fact_den)

    def max_argument(self, n: int) -> int:
        return max([s * n + c for s, c in self.fact_num + self.fact_den] + [1])


def whipple_parameters(y: Sequence[int]) -> dict[str, tuple[int, int]]:
    """Slopes ``(position, length)`` of the four symmetric blocks of the 6F5(-1) kernel."""
    h, i, j, k, l = y
    return {
        "b": (k + l - i, h + 2 * i - k - l),
        "c": (h + l - j, k + 2 * j - h - l),
        "d": (h, k + l - h),
        "e": (k, h + l - k),
    }


def ray_zeta2_whipple(h: int, i: int, j: int, k: int, l: int) -> Ray | None:
    """Very-well-poised alternating kernel with the same sum as the Beukers kernel (up to a
    factorial ratio).  Returns ``None`` when one of the four blocks is not a pole block."""
    blocks = whipple_parameters((h, i, j, k, l))
    if any(length < 0 for _, length in blocks.values()):
        return None
    if h + k + l > 2 * (i + j):
        return None  # kernel degree (h+k+l-2i-2j) n - 2 would be >= 0: series diverges
    a_slope = h + k + l
    bricks = [
        num_brick(1, Fraction(a_slope, 2), 1, 0),  # (t + a/2), a = a_slope n + 2
        num_brick(1, 0, 1, a_slope),  # (t+1)_{a-1} / (a-1)!
    ]
    for pos, length in blocks.values():
        bricks.append(den_brick(1, pos, 0, length))
    start = -min(pos for pos, _ in blocks.values())
    return Ray(
        f"zeta2-whipple({h},{i},{j},{k},{l})",
        "zeta2",
        tuple(bricks),
        kind="alt",
        start=(mpq(0), mpq(start)),
        scale=mpq(2),
    )


def beukers_series_valid(y: Sequence[int]) -> bool:
    """Is ``y`` a convergent Beukers *series* kernel with overlapping pole bricks?

    The series needs ``h, i, j, k >= 0`` and ``0 <= l <= i + j``; the two pole bricks
    overlap iff ``h + i - k >= 0`` and ``j + k - h >= 0``.  This region is strictly larger
    than the classical cone (which also requires ``k + l - i >= 0`` and ``l + h - j >= 0``),
    but the engine finds that the zeta(2)-coefficient vanishes identically on the excess
    (562 of 562 lattice points with entries <= 4): the classical cone is the complete
    non-degenerate domain, and directions leaving it are gated at -infinity (q_n = 0).
    """
    h, i, j, k, l = y
    return min(h, i, j, k, l) >= 0 and i + j - l >= 0 and h + i - k >= 0 and j + k - h >= 0


def beukers_representations(
    x: Sequence[int],
    with_whipple: bool = True,
    domain: str = "cone",
) -> list[Representation]:
    """All kernels (3F2 orbit, optionally with their Whipple images) summing to ``I(x)``.

    ``domain="cone"`` keeps orbit elements with all ten Rhin-Viola integers >= 0;
    ``domain="series"`` keeps every orbit element that is a valid series kernel (this is
    what survives of the orbit for directions outside the classical cone).
    """
    reps: list[Representation] = []
    seen: set[tuple] = set()
    base = tuple((v, 0) for v in x)
    for y in beukers_orbit(x):
        if domain == "cone" and min(beukers_ten(y)) < 0:
            continue
        if domain == "series" and not beukers_series_valid(y):
            continue
        h, i, j, k, l = y
        ray = ray_zeta2_beukers(*y)
        key = ("3F2", tuple(sorted(ray.bricks, key=repr)), ray.start, tuple(sorted(y)))
        if key not in seen:
            seen.add(key)
            reps.append(Representation(ray, base, tuple((v, 0) for v in y), f"3F2{y}"))
        if not with_whipple:
            continue
        wray = ray_zeta2_whipple(*y) if min(beukers_ten(y)) >= 0 else None
        if wray is None:
            continue
        blocks = whipple_parameters(y)
        fnum = base + ((i, 0), (j, 0), (l, 0), (h + k + l, 1))
        fden = tuple((v, 0) for v in y) + ((h + l - j, 0), (k + l - i, 0)) + tuple((length, 0) for _, length in blocks.values())
        key = ("6F5", tuple(sorted(wray.bricks, key=repr)), wray.start, tuple(sorted(fnum)), tuple(sorted(fden)))
        if key not in seen:
            seen.add(key)
            reps.append(Representation(wray, fnum, fden, f"6F5{y}"))
    return reps


def representation_value(rep: Representation, n: int, p: int) -> int:
    """Valuation lower bound for the target form through one representation."""
    wd = window_data(rep.ray, n)
    if p * p <= max(wd.extent, rep.max_argument(n)):
        raise WindowPrimeError("prime too small for the window law")
    if wd.modulus % p == 0:
        raise WindowPrimeError("ramified prime")
    return window_valuations(wd, [p])[p] + rep.vp_constant(n, p)


def orbit_bound(reps: Sequence[Representation], n: int, p: int) -> int:
    return max(representation_value(r, n, p) for r in reps)


def _reps_cell_worker(args: tuple) -> tuple[Fraction, Fraction, int]:
    reps, lo, hi, p = args
    mid = (lo + hi) / 2
    n = int(round(mid * p))
    try:
        return lo, hi, orbit_bound(reps, n, p)
    except ValueError:
        return lo, hi, 0  # degenerate kernels at n = 0: no factor is divisible by p


def representation_breakpoints(reps: Sequence[Representation], x_max: int) -> list[Fraction]:
    pts: set[Fraction] = set()
    for r in reps:
        pts.update(window_breakpoints(r.ray, x_max))
        for s, _ in r.fact_num + r.fact_den:
            if s:
                k = 1
                while Fraction(k, abs(s)) < x_max:
                    pts.add(Fraction(k, abs(s)))
                    k += 1
    return sorted(pts)


def orbit_law(
    reps: Sequence[Representation],
    x_max: int = 3,
    p_min: int = 2003,
    safety: int = 8,
    processes: int = 1,
    odd_only: bool = False,
) -> dict:
    """Exact orbit prime-window law ``c2 = lim (1/n) log D_n`` over a set of representations.

    ``odd_only`` restricts to odd sampling primes (needed when some kernel has
    half-integer offsets; p = 2 then contributes nothing exponential for these kernels).
    """
    grid = representation_breakpoints(reps, x_max)
    jobs = []
    for lo, hi in zip(grid[:-1], grid[1:]):
        p = int(gmpy2.next_prime(max(p_min, int(safety / (hi - lo)) + 1)))
        jobs.append((tuple(reps), lo, hi, p))
    if processes > 1:
        from multiprocessing import Pool

        with Pool(processes) as pool:
            res = pool.map(_reps_cell_worker, jobs, chunksize=4)
    else:
        res = [_reps_cell_worker(j) for j in jobs]
    res.sort()
    c2, generic = step_integral(res, x_max)

    def step(x: Fraction) -> int:
        for lo, hi, v in res:
            if lo <= x < hi:
                return v
        return 0

    marks = sorted({lo % 1 for lo, _, _ in res if lo >= x_max - 2} | {Fraction(1)})
    periodic = all(
        step((a + b) / 2 + x_max - 1) == step((a + b) / 2 + x_max - 2) for a, b in zip(marks[:-1], marks[1:])
    )
    return {"c2": c2, "generic": generic, "cells": len(res), "representations": len(reps), "periodic_ok": periodic, "cell_values": res}


def ray_zeta3_deriv_general(n1: int, n2: int, m1: int, k2: int, m2: int, name: str | None = None) -> Ray:
    """Nesterenko-type derivative family for zeta(3) (no symmetry needed).

    ``R = [(t-N1)_{N1}/N1!] [(t-N2)_{N2}/N2!] [M1!/(t)_{M1+1}] [M2!/(t+K2)_{M2+1}]`` and the
    form is ``sum_{t>=1} -R'(t)``.  The zeta(2)-coefficient is the residue sum of R, which
    vanishes automatically when ``N1 + N2 <= M1 + M2`` (degree <= -2).
    """
    if n1 + n2 > m1 + m2:
        raise ValueError("need n1 + n2 <= m1 + m2")
    return Ray(
        name or f"zeta3-deriv({n1},{n2};{m1};{k2},{m2})",
        "zeta3",
        (num_brick(0, -n1, 0, n1), num_brick(0, -n2, 0, n2), den_brick(0, 0, 0, m1), den_brick(0, k2, 0, m2)),
        kind="deriv",
        start=(mpq(1), mpq(0)),
    )


# --------------------------------------------------------------------------------------
# Section 13: named conservative matrix fields (multi-variable WZ certificates)
# --------------------------------------------------------------------------------------

def cmf_zeta2_beukers() -> HyperCMF:
    """5-axis rank-2 CMF of ``I(h,i,j,k,l) = q zeta(2) - p`` (sum over t >= 0)."""

    def family(x: Point) -> Kernel:
        h, i, j, k, l = x
        return Kernel.build(num=[(1, i + j - l)], den=[(h + 1, i), (k + 1, j)])

    return HyperCMF(family, SumSpec.plain(0), dim=5, rank=2, basis_axis=4, name="zeta2-beukers-5d")


def cmf_zeta2_2d() -> HyperCMF:
    """2-axis rank-2 CMF ``R = [(t-n)_n/n!] [m!/(t)_{m+1}]^2`` (Apery on the diagonal)."""

    def family(x: Point) -> Kernel:
        n, m = x
        return Kernel.build(num=[(-n, n)], den=[(0, m), (0, m)])

    return HyperCMF(family, SumSpec.plain(1), dim=2, rank=2, basis_axis=0, name="zeta2-2d")


def cmf_zeta3_2d() -> HyperCMF:
    """2-axis rank-3 CMF of ``sum -d/dt [(t-n)_n/n!]^2 [m!/(t)_{m+1}]^2`` (Apery on n = m)."""

    def family(x: Point) -> Kernel:
        n, m = x
        return Kernel.build(num=[(-n, n), (-n, n)], den=[(0, m), (0, m)])

    return HyperCMF(family, SumSpec.derivative(1), dim=2, rank=3, basis_axis=1, name="zeta3-2d")


def cmf_L3_cubic(rank: int = 3) -> HyperCMF:
    """2-axis CMF of the cubic ``L(2, chi_-3)`` kernel, ``x = (M, n)``."""

    def family(x: Point) -> Kernel:
        m, n = x
        return Kernel.build(
            num=[(mpq(1, 3) - m, m), (mpq(2, 3) - m, m)],
            den=[(0, n), (0, n)],
        )

    return HyperCMF(family, SumSpec.chi3(0), dim=2, rank=rank, basis_axis=1, name="L3-cubic-2d")


def cmf_G_symmetric(rank: int = 2) -> HyperCMF:
    """2-axis CMF of the reflection-symmetric Catalan kernel, ``x = (M, K)`` with ``N = 2K``."""

    def family(x: Point) -> Kernel:
        m, k = x
        n = 2 * k
        return Kernel.build(
            num=[(mpq(1, 2) - m, m), (mpq(1, 2) + n, m)],
            den=[(0, n), (0, n)],
        )

    return HyperCMF(family, SumSpec.chi4(0), dim=2, rank=rank, basis_axis=1, name="G-symmetric-2d")


# --------------------------------------------------------------------------------------
# Section 14: interval certification (mpmath.iv, >= 100 dps) and exact-form digests
# --------------------------------------------------------------------------------------

def _fr(v: mpq) -> Fraction:
    return Fraction(int(v.numerator), int(v.denominator))


def _iv_frac(x: Fraction) -> "mp.iv.mpf":
    return mp.iv.mpf(x.numerator) / mp.iv.mpf(x.denominator)


def _iv_xlogx(arg: "mp.iv.mpf | Fraction") -> "mp.iv.mpf":
    """Rigorous ``x log|x|`` for an exact rational or an interval bounded away from 0."""
    if isinstance(arg, Fraction):
        if arg == 0:
            return mp.iv.mpf(0)
        return _iv_frac(arg) * mp.iv.log(_iv_frac(abs(arg)))
    if arg.a > 0:
        return arg * mp.iv.log(arg)
    if arg.b < 0:
        return arg * mp.iv.log(-arg)
    raise ArithmeticError("interval for x log|x| straddles zero")


def size_function_iv(ray: Ray, x: "mp.iv.mpf | Fraction") -> "mp.iv.mpf":
    """Interval enclosure of the size function ``f`` at an exact rational or an interval."""
    nums, dens = ray_slopes(ray)
    tot = mp.iv.mpf(0)
    for sign, group in ((1, nums), (-1, dens)):
        for al, mu in group:
            a = _fr(al)
            if isinstance(x, Fraction):
                hi_arg: object = x + a + mu
                lo_arg: object = x + a
            else:
                hi_arg = x + _iv_frac(a + mu)
                lo_arg = x + _iv_frac(a)
            tot += sign * (_iv_xlogx(hi_arg) - _iv_xlogx(lo_arg) - mu * mp.iv.log(mp.iv.mpf(mu)))
    return tot


def certified_real_critical_points(ray: Ray, signs: Sequence[int], dps: int) -> list["mp.iv.mpf"]:
    """Krawczyk-certified enclosures of the real roots of the saddle polynomials."""
    from irrationality_lab.intervals import certify_polynomial_roots_iv

    out = []
    for sign in signs:
        poly = saddle_polynomial(ray, sign)
        if len(poly) <= 1:
            continue
        roots = certify_polynomial_roots_iv([(c, Fraction(0)) for c in poly], dps=dps)
        for r in roots:
            if r.box.imag.a <= 0 <= r.box.imag.b:
                # a box certified to hold exactly one root of a real polynomial and meeting
                # the real axis holds its own conjugate, hence the root is real
                out.append(r.box.real)
    return out


def _iv_max(vals: Sequence["mp.iv.mpf"]) -> "mp.iv.mpf":
    return mp.iv.mpf([max(v.a for v in vals), max(v.b for v in vals)])


def certified_laplace_exponent(ray: Ray, dps: int = 110) -> "mp.iv.mpf":
    """Interval for ``c0 = -sup_{x >= x_start} f(x)`` of a positive-term (plain) kernel sum.

    Requires the first non-vanishing summation point to lie to the right of every brick
    endpoint, so that all log-arguments are positive and the critical points on the range
    are exactly the real roots of the ``+`` saddle polynomial.
    """
    if ray.kind != "plain":
        raise ValueError("Laplace certification needs a plain positive-term sum")
    nums, dens = ray_slopes(ray)
    if sum(m for _, m in nums) >= sum(m for _, m in dens):
        raise ValueError("kernel does not decay at infinity")
    mp.iv.dps = dps
    xs = effective_start_slope(ray)
    landmarks = [-_fr(a) for a, _ in nums + dens] + [-_fr(a) - m for a, m in nums + dens]
    if xs < max(landmarks):
        raise ValueError("summation range is not to the right of all brick endpoints")
    cands = [size_function_iv(ray, xs)]
    for box in certified_real_critical_points(ray, (1,), dps):
        if box.a > float(xs):
            cands.append(size_function_iv(ray, box))
    return -_iv_max(cands)


def certified_growth_bound(ray: Ray, dps: int = 110) -> "mp.iv.mpf":
    """Interval for the rigorous upper bound ``sup f`` over the top-order pole segments."""
    mp.iv.dps = dps
    segs = pole_order_segments(ray)
    top = max(o for _, _, o in segs)
    crit = certified_real_critical_points(ray, (1, -1), dps)
    cands = []
    for lo, hi, o in segs:
        if o != top:
            continue
        cands.append(size_function_iv(ray, lo))
        cands.append(size_function_iv(ray, hi))
        for box in crit:
            if box.a > float(lo) and box.b < float(hi):
                cands.append(size_function_iv(ray, box))
    return _iv_max(cands)


def certified_step_integral(cells: Sequence[tuple[Fraction, Fraction, int]], x_max: int, dps: int = 110) -> "mp.iv.mpf":
    """Interval enclosure of ``int (-nu) dx/x^2`` for exact cells (periodic beyond x_max - 1)."""
    from irrationality_lab.intervals import certify_digamma_diff_iv

    mp.iv.dps = dps
    acc = mp.iv.mpf(0)
    for lo, hi, v in cells:
        if v == 0:
            continue
        if lo < x_max - 1:
            if lo == 0:
                raise ArithmeticError("window function must vanish near x = 0")
            acc += -v * _iv_frac(Fraction(1) / lo - Fraction(1) / hi)
        else:
            acc += -v * certify_digamma_diff_iv(lo, hi, dps=dps, cutoff_k=160, euler_maclaurin_order=30)
    return acc


def iv_pair(val: "mp.iv.mpf", digits: int = 30) -> list[str]:
    return [mp.nstr(mp.mpf(val.a), digits), mp.nstr(mp.mpf(val.b), digits)]


def exact_form_table(ray: Ray, ns: Iterable[int], min_dps: int = 100) -> dict:
    """Exact ``(q_n, p_n)`` for the given n with rigorous remainders and a SHA-256 digest."""
    import hashlib

    h = hashlib.sha256()
    rows = []
    for n in ns:
        q, p = two_term_form(ray, n)
        h.update(f"{n}:{q.numerator}/{q.denominator}:{p.numerator}/{p.denominator};".encode())
        val, dps = remainder_iv(q, p, ray.target, min_dps=min_dps)
        la = iv_log_abs(val)
        rows.append(
            {
                "n": n,
                "q_digits": len(str(abs(q.numerator))),
                "dps": dps,
                "log_abs_remainder_over_n": mp.nstr(mp.mpf(la.b) / n, 12),
                "remainder_sign": 1 if val.a > 0 else -1,
            }
        )
    return {"n_values": [r["n"] for r in rows], "sha256": h.hexdigest(), "rows": rows}


def mu_interval(c0: "mp.iv.mpf", c1: "mp.iv.mpf", c2: "mp.iv.mpf") -> "mp.iv.mpf | None":
    """``1 + (c1 + c2)/(c0 - c2)`` when the lower end of ``c0 - c2`` is positive."""
    tau = c0 - c2
    if tau.a <= 0:
        return None
    return 1 + (c1 + c2) / tau


# --------------------------------------------------------------------------------------
# Section 15: rank-1 WZ fields = series accelerations (scored, never assumed to converge)
# --------------------------------------------------------------------------------------

def ray_acceleration(target: str) -> Ray:
    """Pure-pole kernel ``[n!/(t+a)_{n+1}]^2`` (or its derivative trick) for a given period.

    These kernels satisfy a *first-order* WZ relation with a non-zero boundary term: a
    rank-1 conservative field, i.e. a Markov-WZ acceleration of the defining series
    (``q_n = binom(2n,n)``-type, ratio 1/4).  They converge geometrically but carry no
    numerator zeros, so the integer-normalised remainder does not decay.
    """
    if target == "zeta2":
        return Ray("acc-zeta2", "zeta2", (den_brick(1, 0, 0, 1), den_brick(1, 0, 0, 1)), "plain")
    if target == "zeta3":
        return Ray("acc-zeta3", "zeta3", (den_brick(1, 0, 0, 1), den_brick(1, 0, 0, 1)), "deriv")
    if target == "L3":
        return Ray("acc-L3", "L3", (den_brick(0, 0, 0, 1), den_brick(0, 0, 0, 1)), "chi3")
    if target == "G":
        return Ray("acc-G", "G", (den_brick(0, 0, 0, 1),), "chi4d")
    raise KeyError(target)


def acceleration_report(target: str, n_max: int = 30) -> dict:
    """Exact rank-1 walk: approximants ``p_n/q_n`` with certified errors and efficiency."""
    ray = ray_acceleration(target)
    order = ray_recurrence_order(ray, n=6, max_order=2)
    q, p = two_term_form(ray, n_max)
    val, dps = remainder_iv(q, p, target)
    const = iv_constant(target, dps)
    mp.iv.dps = dps + 10
    err = _iv_from_mpq(p) / _iv_from_mpq(q) - const
    q10, p10 = two_term_form(ray, n_max // 3)
    v10, _ = remainder_iv(q10, p10, target)
    den = gmpy2.lcm(q.denominator, p.denominator)
    g = gmpy2.gcd(mpz(q * den), mpz(p * den))
    step = n_max - n_max // 3
    return {
        "target": target,
        "recurrence_order": order,
        "q_n": str(q),
        "log_abs_error_over_n": float(iv_log_abs(err).b) / n_max,
        "remainder_decay_per_step": -(float(iv_log_abs(val).b) - float(iv_log_abs(v10).b)) / step,
        "log_true_denominator_over_n": float(mp.log(mp.mpf(int(den)) / int(g))) / n_max,
        "verdict": "series acceleration: geometric convergence of p_n/q_n, but the remainder q_n*xi - p_n itself does not decay exponentially, so no irrationality certificate",
    }


def ray_zeta3_deriv6(n1: int, n2: int, b1: int, m1: int, b2: int, m2: int, name: str | None = None) -> Ray:
    """Six-parameter derivative family for zeta(3).

    ``R = [(t-N1)_{N1}/N1!] [(t-N2)_{N2}/N2!] [M1!/(t+B1)_{M1+1}] [M2!/(t+B2)_{M2+1}]`` summed as
    ``sum_{t>=1} -R'(t)``; needs ``N1 + N2 <= M1 + M2`` and overlapping pole bricks.  The
    engine finds genuine transformations inside this family: distinct kernels whose forms
    are proportional along whole rays with factorial multipliers, e.g.
    ``(1,2;1,1;1,2) ~ (1,3;0,2;0,2)`` with multiplier ``(-1)^n C(2n,n)/C(3n,n)`` (exact for
    n <= 6).  The general action of this group on the six parameters is NOT yet identified
    (a guessed "gap absorption" rule was falsified on 20 of 20 further instances).
    """
    if n1 + n2 > m1 + m2:
        raise ValueError("need n1 + n2 <= m1 + m2")
    return Ray(
        name or f"zeta3-deriv6({n1},{n2};{b1},{m1};{b2},{m2})",
        "zeta3",
        (num_brick(0, -n1, 0, n1), num_brick(0, -n2, 0, n2), den_brick(0, b1, 0, m1), den_brick(0, b2, 0, m2)),
        kind="deriv",
        start=(mpq(1), mpq(0)),
    )


# --------------------------------------------------------------------------------------
# Section 16: zeta(3) kernels as Barnes integrals and their transformation orbit
# --------------------------------------------------------------------------------------
#
# A balanced derivative kernel is the residue sum of a Barnes integral
#
#   J(L; R; D) = (1/2 pi i) int  prod_{i=1}^4 Gamma(L_i + s) Gamma(R - s) Gamma(-s)
#                                / [Gamma(D_1 + s) Gamma(D_2 + s)] ds,   D_1 + D_2 = sum L_i + R,
#
# namely J = -/+ sum_{s >= 0} K'(s) with
#   K(s) = prod Gamma(L_i + s) / [Gamma(1 + s) Gamma(1 + s - R) Gamma(D_1 + s) Gamma(D_2 + s)].
#
# Bailey's formula identifies J with a very-well-poised 7F6(1): with b, c, d = three of the
# L_i, 1 + a - e - f = the fourth ("special") one, R = 1 + a - b - c - d and
# D = (1 + a - e, 1 + a - f),
#
#   J(K) / N(K, j) = W(a; b, c, d, e, f),     N(K, j) = prod_i Gamma(L_i) prod_{i != j} Gamma(R + L_i),
#
# where W is symmetric in (b, c, d, e, f).  Choosing another pair for (e, f) gives another
# kernel K' with J(K)/N(K, j) = J(K')/N(K', j'); choosing another special index j on the same
# kernel links different 7F6's.  Along a ray L_i = l_i n + 1, R = r n, D_i = d_i n + 2, so
# every Gamma value is a factorial (l n)! and the cocycle is a ratio of factorials - exactly
# what `Representation` / `orbit_law` consume.  Every edge used is re-verified exactly on
# the engine's linear forms (`zeta3_orbit(..., verify_ns=...)`); nothing is taken on trust.

Zeta3Kernel = tuple[tuple[int, int, int, int], int, tuple[int, int]]


def zeta3_kernel_normalise(l: Sequence[int], r: int, d: Sequence[int]) -> Zeta3Kernel:
    """Canonical slopes ``(sorted L, R >= 0, sorted D)``; ``R < 0`` is undone by ``s -> s + R``."""
    ll = list(l)
    dd = list(d)
    if r < 0:
        ll = [x + r for x in ll]
        dd = [x + r for x in dd]
        r = -r
    return tuple(sorted(ll)), r, tuple(sorted(dd))


def zeta3_kernel_from_deriv6(n1: int, n2: int, b1: int, m1: int, b2: int, m2: int) -> Zeta3Kernel:
    """Barnes slopes of the balanced derivative kernel ``(n1, n2; b1, m1; b2, m2)``."""
    if n1 + n2 != m1 + m2:
        raise ValueError("only balanced kernels (n1 + n2 = m1 + m2) are Barnes integrals of this type")
    if n1 > n2:
        n1, n2 = n2, n1
    return zeta3_kernel_normalise((n1, n1, n1 + b1, n1 + b2), n2 - n1, (n1 + b1 + m1, n1 + b2 + m2))


def zeta3_kernel_bricks(kernel: Zeta3Kernel) -> tuple[Ray, tuple, tuple] | None:
    """One valid brick bracketing of ``K``: ``(ray, num, den)`` with ``R_brick = K num!/den!``.

    ``K`` has double zeros exactly at ``s = -1, ..., -min(L_i) + 1``, so the derivative sum
    may start at ``s = -min(l) n`` (as close to the poles as possible, which keeps the
    harmonic ranges and hence the provable denominators minimal).
    """
    l, r, d = kernel
    if min(l) < 0 or r < 0:
        return None
    import itertools

    for p, q in itertools.permutations(range(4), 2):
        rest = [i for i in range(4) if i not in (p, q)]
        for c, e in (rest, rest[::-1]):
            m1 = d[0] - l[c]
            m2 = d[1] - l[e]
            if m1 < 0 or m2 < 0:
                continue
            za, zb = l[p], l[q] + r
            if za + zb > m1 + m2:
                continue
            ray = Ray(
                f"zeta3-barnes(l={l},r={r},d={d})",
                "zeta3",
                (num_brick(1, 0, 0, za), num_brick(1, -r, 0, zb), den_brick(1, l[c], 0, m1), den_brick(1, l[e], 0, m2)),
                kind="deriv",
                start=(mpq(0), mpq(-min(l))),
            )
            return ray, ((m1, 0), (m2, 0)), ((za, 0), (zb, 0))
    return None


def zeta3_kernel_neighbours(kernel: Zeta3Kernel) -> list[tuple[Zeta3Kernel, list[int], list[int]]]:
    """Edges ``(K', num, den)`` with ``J(K) = J(K') prod (num n)! / prod (den n)!``."""
    import itertools

    l, r, d = kernel
    out = []
    for j in range(4):
        three = [l[i] for i in range(4) if i != j]
        a = r + sum(three)  # slope of a (constant part 2)
        five = three + [a - d[0], a - d[1]]  # slopes of b, c, d, e, f (constant part 1)
        if min(five) < 0:
            continue
        n_here = list(l) + [r + x for x in three]
        for pair in itertools.combinations(range(5), 2):
            others = [five[i] for i in range(5) if i not in pair]
            l2 = others + [a - five[pair[0]] - five[pair[1]]]
            r2 = a - sum(others)
            d2 = [a - five[pair[0]], a - five[pair[1]]]
            n_there = l2 + [r2 + x for x in others]
            if min(n_there) < 0:
                continue  # a Gamma factor of the 7F6 normalisation would be singular
            out.append((zeta3_kernel_normalise(l2, r2, d2), n_here, n_there))
    return out


def _cancel(num: list[int], den: list[int]) -> tuple[list[int], list[int]]:
    from collections import Counter

    cn, cd = Counter(num), Counter(den)
    common = cn & cd
    return sorted((cn - common).elements()), sorted((cd - common).elements())


def zeta3_orbit(kernel: Zeta3Kernel, verify_ns: Sequence[int] = (1, 2), max_size: int = 4000) -> list[Representation]:
    """All kernels reachable from ``kernel`` by Bailey / S5 edges, as verified representations.

    Each returned representation satisfies ``form(base) = +- C(n) form(rep.ray)`` exactly for
    every ``n`` in ``verify_ns`` (edges that fail the exact check are discarded, so a wrong
    formula can never enter an orbit law).
    """
    base = zeta3_kernel_bricks(kernel)
    if base is None:
        raise ValueError("base kernel has no valid brick bracketing")
    base_ray, base_num, base_den = base
    base_forms = {n: two_term_form(base_ray, n) for n in verify_ns}
    reps: dict[Zeta3Kernel, Representation] = {}
    cocycle: dict[Zeta3Kernel, tuple[list[int], list[int]]] = {kernel: ([], [])}
    frontier = [kernel]
    while frontier and len(cocycle) < max_size:
        nxt = []
        for k in frontier:
            num_k, den_k = cocycle[k]
            for k2, n_here, n_there in zeta3_kernel_neighbours(k):
                if k2 in cocycle:
                    continue
                cocycle[k2] = _cancel(num_k + n_here, den_k + n_there)
                nxt.append(k2)
        frontier = nxt
    for k, (num, den) in cocycle.items():
        br = zeta3_kernel_bricks(k)
        if br is None:
            continue
        ray, k_num, k_den = br
        fnum, fden = _cancel(
            [s for s, _ in base_num] + [s for s, _ in k_den] + num,
            [s for s, _ in base_den] + [s for s, _ in k_num] + den,
        )
        rep = Representation(ray, tuple((s, 0) for s in fnum), tuple((s, 0) for s in fden), f"barnes{k}")
        ok = True
        for n in verify_ns:
            try:
                q, p = two_term_form(ray, n)
            except (ArithmeticError, ValueError, ZeroDivisionError):
                ok = False
                break
            c = rep.constant(n)
            q0, p0 = base_forms[n]
            if (q0, p0) != (c * q, c * p) and (q0, p0) != (-c * q, -c * p):
                ok = False
                break
        if ok:
            reps[k] = rep
    return list(reps.values())


def zeta3_vwp_representation(kernel: Zeta3Kernel, verify_ns: Sequence[int] = (1, 2)) -> Representation | None:
    """The very-well-poised 7F6(1) *positive* series with the same value as a Barnes kernel.

    With (a; b, c, d, e, f) attached to ``kernel`` and a special index j as in the section
    header, Bailey's formula reads
    ``J(K) = N(K, j) / prod_y Gamma(y) * sum_{mu >= 0} T(mu)``,
    ``T(mu) = (2 mu + a) (mu + 1)_{a-1} prod_{y in {b,c,d,e,f}} 1 / (mu + y)_{a+1-2y}``.
    All terms are positive, so this representation gives the decay of the forms rigorously
    (Laplace).  The identity is re-verified exactly on the engine's forms for ``verify_ns``;
    ``None`` is returned if no special index yields a valid, verified series.
    """
    base = zeta3_kernel_bricks(kernel)
    if base is None:
        return None
    base_ray, base_num, base_den = base
    l, r, d = kernel
    for j in range(4):
        three = [l[i] for i in range(4) if i != j]
        a = r + sum(three)
        five = three + [a - d[0], a - d[1]]
        if min(five) < 0 or any(a - 2 * y < 0 for y in five):
            continue
        bricks = [num_brick(1, Fraction(a, 2), 1, 0), num_brick(1, 0, 1, a)]
        for y in five:
            bricks.append(den_brick(1, y, 0, a - 2 * y))
        ray = Ray(f"zeta3-vwp(a={a};{sorted(five)})", "zeta3", tuple(bricks), kind="plain", start=(mpq(0), mpq(0)), scale=mpq(2))
        n_slopes = list(l) + [r + x for x in three]
        fnum = [(s, 0) for s, _ in base_num] + [(s, 0) for s in n_slopes] + [(a, 1)]
        fden = [(s, 0) for s, _ in base_den] + [(y, 0) for y in five] + [(a - 2 * y, 0) for y in five]
        rep = Representation(ray, tuple(fnum), tuple(fden), f"vwp7F6(a={a};{sorted(five)})")
        ok = True
        for n in verify_ns:
            try:
                q, p = two_term_form(ray, n)
                q0, p0 = two_term_form(base_ray, n)
            except (ArithmeticError, ValueError, ZeroDivisionError):
                ok = False
                break
            c = rep.constant(n)
            if (q0, p0) != (c * q, c * p) and (q0, p0) != (-c * q, -c * p):
                ok = False
                break
        if ok:
            return rep
    return None


def factorial_ratio_rate(rep: Representation, dps: int = 110) -> "mp.iv.mpf":
    """``lim (1/n) log C(n)`` for a balanced ratio of factorials (interval enclosure)."""
    if sum(s for s, _ in rep.fact_num) != sum(s for s, _ in rep.fact_den):
        raise ValueError("factorial ratio is not balanced: it grows like n log n")
    mp.iv.dps = dps
    tot = mp.iv.mpf(0)
    for sign, group in ((1, rep.fact_num), (-1, rep.fact_den)):
        for s, _ in group:
            if s > 0:
                tot += sign * s * mp.iv.log(mp.iv.mpf(s))
    return tot


def certified_zeta3_decay(kernel: Zeta3Kernel, dps: int = 110) -> "mp.iv.mpf":
    """Rigorous decay exponent c0 of the forms of a Barnes kernel via its positive 7F6 series."""
    rep = zeta3_vwp_representation(kernel)
    if rep is None:
        raise ValueError("no verified very-well-poised representation for this kernel")
    return certified_laplace_exponent(rep.ray, dps) - factorial_ratio_rate(rep, dps)


# --------------------------------------------------------------------------------------
# Section 17: scan enumerators (so every reported scan can be re-run from this module)
# --------------------------------------------------------------------------------------

def scan_specs_catalan() -> list[tuple]:
    """Reflection-symmetric Catalan kernels of the reported scan.

    Entries are ``("G", C, bs, half_pairs, int_pairs, odd)``: two pole bricks (double poles,
    no antisymmetric factor) or three pole bricks (triple poles, WITH the factor 2t + C n
    that the reflection parity requires).
    """
    import itertools

    out = []
    for c in (2, 4):
        bvals = list(range(-1, c // 2))
        for nb in (2, 3):
            for bs in itertools.combinations_with_replacement(bvals, nb):
                budget = sum(c - 2 * b for b in bs) - (1 if nb == 3 else 0)
                for mu in range(1, budget // 2 + 1):
                    half = [(-mu, mu)]
                    out.append(("G", c, bs, half, [], nb == 3))
                    left = budget - 2 * mu
                    for mi in range(1, min(left // 2, 2) + 1):
                        out.append(("G", c, bs, half, [(-mi, mi)], nb == 3))
    return out


def scan_specs_L3() -> list[tuple]:
    """Cubic ``L(2, chi_-3)`` kernels of the reported scan: ``("L", thirds, ints, dens)``."""
    out = []
    for m1, m2 in [(1, 1), (2, 2), (1, 2), (2, 1), (3, 3), (2, 3)]:
        for b1, b2 in [(0, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1), (0, 2), (1, 2)]:
            for d1 in (1, 2, 3):
                for d2 in (1, 2, 3):
                    if d2 < d1 and b1 == b2:
                        continue
                    if m1 + m2 > d1 + d2:
                        continue
                    thirds = [(1, -m1, m1), (2, -m2, m2)]
                    out.append(("L", thirds, [], [(b1, d1), (b2, d2)]))
                    if d1 + d2 - m1 - m2 >= 1:
                        out.append(("L", thirds, [(-1, 1)], [(b1, d1), (b2, d2)]))
    return out


def build_scan_ray(spec: tuple) -> Ray:
    """Ray of a scan spec produced by ``scan_specs_catalan`` / ``scan_specs_L3``."""
    if spec[0] == "G":
        _, c, bs, half, ints, odd = spec
        return ray_G_symmetric(c, bs[0], bs[1], half_pairs=half, int_pairs=ints, extra_b=tuple(bs[2:]), odd_factor=odd)
    if spec[0] == "L":
        _, thirds, ints, dens = spec
        return ray_L3_blocks(thirds, ints, dens)
    raise ValueError(f"unknown scan spec {spec[0]!r}")


def exact_scan_score(spec: tuple) -> dict:
    """Score of a twisted (G / L) scan ray with the EXACT window law (never the proxy).

    The gate uses exact forms, the decay / growth exponents are the numerically
    identified recurrence roots, and c2 is the interval-certified single-kernel law.
    """
    out: dict = {"spec": repr(spec)}
    try:
        ray = build_scan_ray(spec)
        out["name"] = ray.name
        sc = score_ray(ray, fit_ns=(8, 12, 16), window_samples=24, order_probe=9, root_levels=(24, 6))
        out["gate"] = sc.gate
        if sc.gate != "ok":
            return out
        # exponents: recurrence roots when a recurrence of order <= 4 exists, otherwise the
        # slopes fitted on the exact forms (flagged as such)
        c0, c1 = sc.c0_sharp, sc.c1_sharp
        out["exponents"] = "recurrence roots"
        if c0 is None or c1 is None:
            c0, c1 = sc.fit_decay, sc.fit_growth
            out["exponents"] = "fitted on exact forms n = 8, 12, 16 (no recurrence of order <= 4)"
        cw = certified_window_exponent(ray, dps=40)
        c2 = float(mp.mpf(cw["c2"].b))
        out.update(
            order=sc.order,
            c0_sharp=c0,
            c1_sharp=c1,
            c2_exact=c2,
            tau=c0 - c2,
            efficiency=c0 / c2,
            mu_hat=(1 + (c1 + c2) / (c0 - c2)) if c0 > c2 else None,
            window_periodic_ok=cw["periodic_ok"],
        )
    except Exception as exc:  # noqa: BLE001 - scan workers must not die
        out["gate"] = f"-inf: unexpected {type(exc).__name__}: {exc}"
    return out


def zeta2_scan_directions(max_entry: int) -> list[Vec5]:
    """One Beukers direction per orbit of the full group: entries 1..max_entry, gcd 1, cone interior."""
    import itertools

    seen: set[Vec5] = set()
    out = []
    for v in itertools.product(range(1, max_entry + 1), repeat=5):
        if math.gcd(*v) != 1 or min(beukers_ten(v)) <= 0:
            continue
        c = beukers_canonical(v)
        if c in seen:
            continue
        seen.add(c)
        out.append(v)
    return out


def zeta3_kernel_class(kernel: Zeta3Kernel) -> list[Zeta3Kernel]:
    """All kernels reachable from ``kernel`` by Bailey / S5 edges (before exact verification)."""
    seen = {kernel}
    frontier = [kernel]
    while frontier:
        nxt = []
        for k in frontier:
            for k2, _, _ in zeta3_kernel_neighbours(k):
                if k2 not in seen:
                    seen.add(k2)
                    nxt.append(k2)
        frontier = nxt
    return sorted(seen)


def zeta3_scan_classes(l_max: int, r_max: int) -> list[list[Zeta3Kernel]]:
    """Kernel classes of the reported zeta(3) scan: balanced kernels with L <= l_max, R <= r_max."""
    import itertools

    seen: set[Zeta3Kernel] = set()
    out = []
    for l in itertools.combinations_with_replacement(range(1, l_max + 1), 4):
        for r in range(0, r_max + 1):
            tot = sum(l) + r
            for d1 in range(max(l[0], 1), tot // 2 + 1):
                k = zeta3_kernel_normalise(l, r, (d1, tot - d1))
                if k in seen:
                    continue
                if math.gcd(*[v for v in k[0] + (k[1],) + k[2] if v]) != 1:
                    continue
                if zeta3_kernel_bricks(k) is None:
                    continue
                cls = zeta3_kernel_class(k)
                seen.update(cls)
                out.append(cls)
    return out


def zeta3_class_score(members: Sequence[Zeta3Kernel]) -> dict:
    """Orbit-law score of a zeta(3) kernel class (rigorous decay, growth bound, exact orbit law)."""
    out: dict = {"class_size": len(members)}
    base = None
    for k in sorted(members):
        if zeta3_kernel_bricks(k) is not None and zeta3_vwp_representation(k, verify_ns=(1,)) is not None:
            base = k
            break
    if base is None:
        out["error"] = "no member with a verified 7F6 series"
        return out
    out["kernel"] = [list(base[0]), base[1], list(base[2])]
    ray = zeta3_kernel_bricks(base)[0]
    c0 = float(mp.mpf(certified_zeta3_decay(base, 40).a))
    c1 = float(mp.mpf(certified_growth_bound(ray, 40).b))
    out.update(c0=c0, c1=c1)
    if c0 <= 0:
        return out
    c2s = float(mp.mpf(certified_window_exponent(ray, dps=40)["c2"].b))
    reps = zeta3_orbit(base, verify_ns=(1,))
    law = orbit_law(reps)
    c2 = law["c2"]
    out.update(
        c2_single=c2s,
        c2_orbit=c2,
        representations=len(reps),
        cells=law["cells"],
        periodic_ok=law["periodic_ok"],
        mu_orbit=(1 + (c1 + c2) / (c0 - c2)) if c0 > c2 else None,
        mu_single=(1 + (c1 + c2s) / (c0 - c2s)) if c0 > c2s else None,
    )
    return out
