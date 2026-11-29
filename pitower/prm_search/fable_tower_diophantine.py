"""Diophantine / non-archimedean probe of the height-4 rational tower (PiTower Round 4, R4.4a-b).

Question.  For a non-integer rational r = p/q > 1 put u = tet3(r) = r^(r^r).  The hypothesis

    H(r):  tet4(r) = r^u = N  for some integer N >= 2      (equivalently  u = ln N / ln r)

is what R4.4a-b want to refute.  This module tests, with certified numerics, the route

    convergents a_k/b_k of u   +   a lower bound for |b_k ln N - a_k ln r|

for four lower bounds: the integer gap (elementary), explicit abc, Laurent-Mignotte-Nesterenko
and Matveev.  Every one of them turns into a CAP on  -ln|Lambda_k| ~ ln b_{k+1}, i.e. it says
that u is NOT too well approximable.  A refutation of H would need a convergent that breaks a
cap.  The module measures how far the certified convergents are from doing so, and runs the
same pipeline on true negatives (real exponents theta with r^theta an integer), where every
sound cap must hold.

What is certified and what is not.
  * Partial quotients and convergents are exact integers, certified by Lehmer's criterion on a
    rigorous enclosure of u.  Two independent enclosures are used: mpmath interval arithmetic
    and MPFR directed rounding (gmpy2).  A partial quotient counts only if both agree.
  * Comparisons "actual <= cap" are done in mpmath interval arithmetic.
  * For r = 22/7 the integers N, p^a_k and B_k = p^a_k - q^a_k N^b_k cannot be written down
    (ln N ~ 1.7e18).  All rows for 22/7 are therefore statements "under H", in the log domain.
  * For the decoys the integers are real and every identity is checked exactly.

Proofs of the statements used here are in curriculum_memory/TOWER_DIOPHANTINE_FRONTIER_FABLE.md.
Literature constants (24.34; 1.4*30^(n+3)*n^4.5; exponent 7/4) are quoted, with their
verification status, in Section 9 of that note.

Run:  python -m prm_search.fable_tower_diophantine [--depth 20000] [--write-snapshot]
"""

from __future__ import annotations

import argparse
import json
import math
import time
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence

import gmpy2
import mpmath as mp
from gmpy2 import mpz
from mpmath import iv, libmp

SNAPSHOT_PATH = Path(__file__).resolve().parent / "snapshots" / "fable_diophantine_snapshot.json"

LEVY_CONSTANT = math.pi**2 / (12.0 * math.log(2.0))  # lim (ln b_k)/k for almost every real
WORK_DPS = 60  # decimal digits for every non-certified mpmath evaluation in this module
KHINCHIN_CONSTANT = 2.6854520010653064

# --- quoted literature constants (see the note, Section 9, for what was and was not re-read) ---
with mp.workdps(WORK_DPS):
    LMN_CONSTANT = mp.mpf("24.34")  # Laurent-Mignotte-Nesterenko 1995, two logarithms, D = 1
    LMN_FLOOR = mp.mpf(21)  # max{ln b' + 0.14, 21/D, 1/2} with D = 1
    LMN_SHIFT = mp.mpf("0.14")
    # Matveev 2000 as quoted by Bugeaud-Mignotte-Siksek 2006, Thm 9.4: real field, n = 2, D = 1
    MATVEEV_CONSTANT_N2_REAL = mp.mpf("1.4") * 30**5 * mp.mpf(2) ** mp.mpf("4.5")
    # Explicit abc statements: c <= K * rad(abc)^(1 + eps) for coprime a + b = c.
    ABC_FORMS: dict[str, tuple[mp.mpf, mp.mpf]] = {
        # name: (eps, K)
        "baker_explicit_7_4": (mp.mpf(3) / 4, mp.mpf(1)),  # Laishram-Shorey 2012, from Baker's explicit abc
        "chim_shorey_sinha_1_72": (mp.mpf("0.72"), mp.mpf(1)),  # Chim-Shorey-Sinha 2019
        "chim_shorey_sinha_32_1_6": (mp.mpf("0.6"), mp.mpf(32)),  # same paper
    }


# =============================================================================================
# 1. Rigorous enclosures of towers, two independent methods
# =============================================================================================
@dataclass(frozen=True)
class Enclosure:
    """lo/den <= x <= hi/den with exact integers; den is a power of two."""

    lo: Any
    hi: Any
    den: Any

    @property
    def width_bits(self) -> float:
        """-log2(hi - lo) + log2(den); +inf for a point."""
        w = self.hi - self.lo
        if w <= 0:
            return math.inf
        return float(gmpy2.log2(self.den)) - float(gmpy2.log2(w))

    def contains(self, other: "Enclosure") -> bool:
        return self.lo * other.den <= other.lo * self.den and other.hi * self.den <= self.hi * other.den

    def intersect(self, other: "Enclosure") -> "Enclosure":
        den = max(self.den, other.den)
        lo = max(self.lo * (den // self.den), other.lo * (den // other.den))
        hi = min(self.hi * (den // self.den), other.hi * (den // other.den))
        if lo > hi:
            raise ArithmeticError("enclosures are disjoint: the two methods contradict each other")
        return Enclosure(lo, hi, den)


def _common_den(lo_pq: tuple[int, int], hi_pq: tuple[int, int]) -> Enclosure:
    (ln, ld), (hn, hd) = lo_pq, hi_pq
    den = mpz(max(ld, hd))
    return Enclosure(mpz(ln) * (den // ld), mpz(hn) * (den // hd), den)


def _iv_to_enclosure(x: Any) -> Enclosure:
    a_raw, b_raw = x._mpi_
    return _common_den(libmp.to_rational(a_raw), libmp.to_rational(b_raw))


def _mpfr_pair_to_enclosure(lo: Any, hi: Any) -> Enclosure:
    ln, ld = lo.as_integer_ratio()
    hn, hd = hi.as_integer_ratio()
    return _common_den((ln, ld), (hn, hd))


def tower_enclosure_iv(p: int, q: int, height: int, bits: int, *, times_log: bool = False) -> Enclosure:
    """Enclosure of tet_height(p/q) by mpmath interval arithmetic (times ln(p/q) if asked)."""
    old = iv.prec
    iv.prec = bits
    try:
        r = iv.mpf(p) / iv.mpf(q)
        lam = iv.log(r)
        x = r
        for _ in range(height - 1):
            x = iv.exp(x * lam)
        if times_log:
            x = x * lam
        return _iv_to_enclosure(x)
    finally:
        iv.prec = old


def tower_enclosure_mpfr(p: int, q: int, height: int, bits: int, *, times_log: bool = False) -> Enclosure:
    """Enclosure of tet_height(p/q) by MPFR directed rounding.

    All quantities are positive and every map used (division by q, ln, product of positives,
    exp) is increasing, so rounding every operation down (up) gives a lower (upper) bound.
    """
    if not p > q >= 1:
        raise ValueError("need p > q >= 1")
    ends = []
    for rnd in (gmpy2.RoundDown, gmpy2.RoundUp):
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd):
            r = gmpy2.div(gmpy2.mpfr(p), gmpy2.mpfr(q))
            lam = gmpy2.log(r)
            x = r
            for _ in range(height - 1):
                x = gmpy2.exp(gmpy2.mul(x, lam))
            if times_log:
                x = gmpy2.mul(x, lam)
            ends.append(x)
    return _mpfr_pair_to_enclosure(ends[0], ends[1])


def log_ratio_enclosure_iv(n: int, p: int, q: int, bits: int) -> Enclosure:
    """Enclosure of ln(n)/ln(p/q) by mpmath interval arithmetic."""
    old = iv.prec
    iv.prec = bits
    try:
        return _iv_to_enclosure(iv.log(iv.mpf(int(n))) / iv.log(iv.mpf(p) / iv.mpf(q)))
    finally:
        iv.prec = old


def log_ratio_enclosure_mpfr(n: int, p: int, q: int, bits: int) -> Enclosure:
    """Enclosure of ln(n)/ln(p/q) by MPFR directed rounding (n >= 2, p > q >= 1)."""
    out = []
    for rnd_num, rnd_den in ((gmpy2.RoundDown, gmpy2.RoundUp), (gmpy2.RoundUp, gmpy2.RoundDown)):
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd_num):
            num = gmpy2.log(gmpy2.mpfr(mpz(n)))  # n may need more than `bits` bits: rounded in direction
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd_den):
            den = gmpy2.log(gmpy2.div(gmpy2.mpfr(p), gmpy2.mpfr(q)))
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd_num):
            out.append(gmpy2.div(num, den))
    return _mpfr_pair_to_enclosure(out[0], out[1])


# =============================================================================================
# 2. Certified continued fractions (Lehmer) and convergents
# =============================================================================================
def certified_cf(enc: Enclosure, max_terms: int | None = None) -> list[int]:
    """Partial quotients c_0, c_1, ... shared by EVERY real in the enclosure.

    Invariant: every x in the enclosure has complete quotient x_j in [n1/d1, n2/d2].  A term is
    emitted only if both ends have the same floor and the lower end is not an integer.
    """
    n1, d1, n2, d2 = mpz(enc.lo), mpz(enc.den), mpz(enc.hi), mpz(enc.den)
    out: list[int] = []
    while max_terms is None or len(out) < max_terms:
        if d1 <= 0 or d2 <= 0:
            break
        a1, r1 = gmpy2.f_divmod(n1, d1)
        a2, r2 = gmpy2.f_divmod(n2, d2)
        if a1 != a2 or r1 == 0:
            break
        out.append(int(a1))
        # x_j - a in [r1/d1, r2/d2] with 0 < r1/d1; so x_{j+1} in [d2/r2, d1/r1]
        if r2 == 0:  # cannot happen when a1 == a2 and r1 > 0, kept as a guard
            break
        n1, d1, n2, d2 = d2, r2, d1, r1
    return out


def convergents(cf: Sequence[int]) -> tuple[list[Any], list[Any]]:
    """Convergents a_k/b_k of [c_0; c_1, ...] as exact integers."""
    a_prev, a = mpz(1), mpz(cf[0])
    b_prev, b = mpz(0), mpz(1)
    aa, bb = [a], [b]
    for c in cf[1:]:
        a_prev, a = a, c * a + a_prev
        b_prev, b = b, c * b + b_prev
        aa.append(a)
        bb.append(b)
    return aa, bb


def shared_prefix(x: Sequence[int], y: Sequence[int]) -> int:
    """Number of leading partial quotients on which two expansions agree."""
    n = 0
    for s, t in zip(x, y):
        if s != t:
            break
        n += 1
    return n


@dataclass
class CertifiedCF:
    """Continued fraction certified by both enclosure methods."""

    label: str
    bits: int
    cf: list[int]
    a: list[Any]
    b: list[Any]
    n_iv: int
    n_mpfr: int
    enclosure: Enclosure

    @property
    def n(self) -> int:
        return len(self.cf)


def dual_certified_cf(label: str, enc_iv: Enclosure, enc_mpfr: Enclosure, bits: int,
                      max_terms: int | None = None) -> CertifiedCF:
    """Keep the partial quotients certified by both methods; fail loudly if they disagree."""
    cf_iv = certified_cf(enc_iv, max_terms)
    cf_mp = certified_cf(enc_mpfr, max_terms)
    n = shared_prefix(cf_iv, cf_mp)
    if n < min(len(cf_iv), len(cf_mp)):
        raise ArithmeticError(f"{label}: the two certified expansions disagree at index {n}")
    cf = cf_iv[:n]
    a, b = convergents(cf)
    return CertifiedCF(label, bits, cf, a, b, len(cf_iv), len(cf_mp), enc_iv.intersect(enc_mpfr))


def tower3_cf(p: int, q: int, bits: int, max_terms: int | None = None) -> CertifiedCF:
    """Certified continued fraction of u = tet3(p/q)."""
    return dual_certified_cf(f"tet3({p}/{q})", tower_enclosure_iv(p, q, 3, bits),
                             tower_enclosure_mpfr(p, q, 3, bits), bits, max_terms)


def log_ratio_cf(n: int, p: int, q: int, bits: int, max_terms: int | None = None) -> CertifiedCF:
    """Certified continued fraction of theta = ln n / ln(p/q) (a true negative: r^theta = n)."""
    return dual_certified_cf(f"log_{p}/{q}({n if n < 10**12 else 'N'})",
                             log_ratio_enclosure_iv(n, p, q, bits),
                             log_ratio_enclosure_mpfr(n, p, q, bits), bits, max_terms)


def bits_for_depth(depth: int, integer_part_bits: int, guard: int = 256) -> int:
    """Working precision that certifies about `depth` partial quotients (2 * Levy bits each)."""
    return int(integer_part_bits + 2.0 * depth * LEVY_CONSTANT / math.log(2.0) * 1.08 + guard)


# =============================================================================================
# 3. Caps on  -ln|Lambda|,  Lambda = b ln N - a ln r   (all are consequences of r^x = N)
# =============================================================================================
def _lnp(p: int) -> mp.mpf:
    return mp.log(p)


def cap_integer_gap(p: int, q: int, a: Any, b: Any, ln_n: mp.mpf) -> mp.mpf:
    """Elementary cap: p^a and q^a N^b are distinct positive integers, so
    |Lambda| >= ln(1 + 1/min) >= 1/(min + 1) and  -ln|Lambda| <= ln(p^a + 1) <= a ln p + ln 2."""
    return mp.mpf(int(a)) * _lnp(p) + mp.log(2)


def cap_abc(p: int, q: int, a: Any, b: Any, ln_n: mp.mpf, *, eps: mp.mpf, big_k: mp.mpf,
            ln_rad_n: mp.mpf | None = None) -> mp.mpf:
    """Cap from  c <= K rad(abc)^(1+eps)  applied to the coprime triple obtained from
    (p^a, q^a N^b) after dividing by g = gcd(p^a, N^b):

        -ln|Lambda| <= eps/(1+eps) * (a ln p + ln r) + ln K/(1+eps) + ln rad(p q N).

    `ln_rad_n` is ln rad(N).  The default ln N is the only value that needs no knowledge of N.
    """
    ln_r = mp.log(mp.mpf(p) / q)
    ln_rad_pq = mp.log(_radical(p * q))
    if ln_rad_n is None:
        ln_rad_n = ln_n
    return (eps / (1 + eps)) * (mp.mpf(int(a)) * _lnp(p) + ln_r) + mp.log(big_k) / (1 + eps) \
        + ln_rad_pq + ln_rad_n


def cap_lmn(p: int, q: int, a: Any, b: Any, ln_n: mp.mpf) -> mp.mpf:
    """Laurent-Mignotte-Nesterenko, two logarithms, D = 1, alpha_1 = p/q (b_1 = a), alpha_2 = N
    (b_2 = b):  -ln|Lambda| <= 24.34 (max{ln b' + 0.14, 21, 1/2})^2 ln A_1 ln A_2."""
    ln_a1 = max(_lnp(p), mp.mpf(1))
    ln_a2 = max(ln_n, mp.mpf(1))
    b_prime = mp.mpf(int(a)) / ln_a2 + mp.mpf(int(b)) / ln_a1
    h = max(mp.log(b_prime) + LMN_SHIFT, LMN_FLOOR, mp.mpf("0.5"))
    return LMN_CONSTANT * h**2 * ln_a1 * ln_a2


def cap_matveev(p: int, q: int, a: Any, b: Any, ln_n: mp.mpf) -> mp.mpf:
    """Matveev (real case, n = 2, D = 1) for |r^a N^(-b) - 1|, converted to the linear form:
    -ln|Lambda| <= 1.4 * 30^5 * 2^4.5 * (1 + ln max(a, b)) * A_1 * A_2 + ln r."""
    a1 = max(_lnp(p), mp.mpf("0.16"))
    a2 = max(ln_n, mp.mpf("0.16"))
    big_b = max(int(a), int(b), 1)
    return MATVEEV_CONSTANT_N2_REAL * (1 + mp.log(big_b)) * a1 * a2 + mp.log(mp.mpf(p) / q)


CapFn = Callable[[int, int, Any, Any, mp.mpf], mp.mpf]

SOUND_CAPS: dict[str, CapFn] = {
    "integer_gap": cap_integer_gap,
    "lmn_two_logs": cap_lmn,
    "matveev": cap_matveev,
}
# abc caps are sound only if the quoted abc statement is true: `restatement (conditional)`.
CONDITIONAL_CAPS: dict[str, CapFn] = {
    f"abc_{name}": (lambda p, q, a, b, ln_n, _e=eps, _k=big_k: cap_abc(p, q, a, b, ln_n, eps=_e, big_k=_k))
    for name, (eps, big_k) in ABC_FORMS.items()
}


def cap_unsound_bounded_quotients(p: int, q: int, a: Any, b: Any, ln_n: mp.mpf) -> mp.mpf:
    """NEGATIVE CONTROL, deliberately false: pretends every partial quotient is at most 5.
    The O3 gate must reject it by exhibiting a true negative that violates it."""
    return mp.log(int(b)) + mp.log(7) - mp.log(mp.log(mp.mpf(p) / q))


def _radical(n: int) -> int:
    """Radical of a small positive integer by trial division."""
    n = int(n)
    rad, d = 1, 2
    while d * d <= n:
        if n % d == 0:
            rad *= d
            while n % d == 0:
                n //= d
        d += 1
    return rad * (n if n > 1 else 1)


# =============================================================================================
# 4. The convergent table "under H" and the obstruction detector
# =============================================================================================
@dataclass
class Row:
    k: int
    next_quotient: int
    log10_b: float
    actual_lo: mp.mpf  # ln b_{k+1} - ln ln r        <  -ln|Lambda_k|
    actual_hi: mp.mpf  # ln(b_k + b_{k+1}) - ln ln r  >  -ln|Lambda_k|
    caps: dict[str, mp.mpf]
    best_cap_name: str
    best_cap: mp.mpf
    violated: list[str] = field(default_factory=list)

    @property
    def slack(self) -> mp.mpf:
        return self.best_cap - self.actual_hi

    def digits_of_quotient_needed(self, ln_ln_r: mp.mpf, ln_b: mp.mpf) -> mp.mpf:
        """Decimal digits the next partial quotient would need for the best cap to break."""
        return (self.best_cap + ln_ln_r - ln_b) / mp.log(10)


def convergent_rows(p: int, q: int, cf: CertifiedCF, ln_n: mp.mpf,
                    caps: dict[str, CapFn], k_max: int | None = None) -> list[Row]:
    """Rows k = 0 .. for which b_{k+1} is certified.  `ln_n` is ln N (exact for a decoy,
    u * ln r under H for the tower).  Uses 1/(b_k + b_{k+1}) < |b_k x - a_k| < 1/b_{k+1}."""
    rows: list[Row] = []
    last = cf.n - 2 if k_max is None else min(cf.n - 2, k_max)
    with mp.workdps(WORK_DPS):
        ln_ln_r = mp.log(mp.log(mp.mpf(p) / q))
        for k in range(last + 1):
            a, b, b_next = cf.a[k], cf.b[k], cf.b[k + 1]
            actual_lo = mp.log(int(b_next)) - ln_ln_r
            actual_hi = mp.log(int(b + b_next)) - ln_ln_r
            values = {name: fn(p, q, a, b, ln_n) for name, fn in caps.items()}
            best = min(values, key=lambda s: values[s])
            violated = [name for name, v in values.items() if actual_lo > v]
            rows.append(Row(k, cf.cf[k + 1], float(mp.log10(int(b))), actual_lo, actual_hi, values, best,
                            values[best], violated))
    return rows


def detect_contradiction(rows: Iterable[Row]) -> list[tuple[int, str]]:
    """All (k, cap) at which a cap is broken, i.e. at which H would be refuted by that cap."""
    return [(row.k, name) for row in rows for name in row.violated]


def certify_no_violation(p: int, q: int, cf: CertifiedCF, k_max: int | None = None) -> int:
    """Interval-arithmetic proof that NO cap of this module is broken for k <= k_max, with
    ln N = u ln r (the value under H).  Row k is certified if

        ln(b_k + b_{k+1}) - ln ln r  <=  min( e* a_k ln p,  LMN_low,  Matveev_low ),

    where each term is a lower bound for the caps it covers:
      * integer gap >= a_k ln p, and every abc form >= e* a_k ln p with
        e* = min eps/(1+eps) over ABC_FORMS (the other abc terms are >= 0 because K >= 1);
      * LMN >= 24.34 * 21^2 * max(ln p, 1) * max(ln N, 1);
      * Matveev >= C_M * ln p * ln N   (because 1 + ln max(a, b) >= 1).
    ln N is taken at the lower end of the enclosure of u.  Returns the number of rows
    certified and raises if a row cannot be certified.
    """
    old = iv.prec
    iv.prec = 128
    try:
        ln_r = iv.log(iv.mpf(p) / iv.mpf(q))
        ln_ln_r = iv.log(ln_r)
        ln_p = iv.log(iv.mpf(p))
        u_low = iv.mpf(int(cf.enclosure.lo)) / iv.mpf(int(cf.enclosure.den))
        ln_n_low = (u_low * ln_r).a  # lower end, as an interval of width 0
        e_star = min(eps / (1 + eps) for eps, _ in ABC_FORMS.values())
        e_star_iv = iv.mpf([float(e_star) - 1e-12, float(e_star) - 1e-12])  # rounded down
        one = iv.mpf(1)
        lmn_low = (iv.mpf("24.34") * 21 * 21 * (ln_p if ln_p.a > 1 else one)
                   * (ln_n_low if ln_n_low.a > 1 else one)).a
        mat_low = (iv.mpf("1.4") * 30**5 * iv.mpf(2) ** iv.mpf("4.5") * ln_p * ln_n_low).a
        flat_low = lmn_low if lmn_low.a < mat_low.a else mat_low
        last = cf.n - 2 if k_max is None else min(cf.n - 2, k_max)
        for k in range(last + 1):
            actual_hi = iv.log(iv.mpf(int(cf.b[k] + cf.b[k + 1]))) - ln_ln_r
            linear_low = (e_star_iv * iv.mpf(int(cf.a[k])) * ln_p).a
            if not (actual_hi.b <= linear_low.a and actual_hi.b <= flat_low.a):
                raise ArithmeticError(f"row {k}: caps not certified unbroken")
        return last + 1
    finally:
        iv.prec = old


# =============================================================================================
# 5. True negatives: exact arithmetic on r^theta = N
# =============================================================================================
@dataclass
class ExactDecoyRow:
    k: int
    a: int
    b: int
    gcd_bits: int  # bit length of g = gcd(p^a, q^a N^b)
    sign: int  # sign of B = p^a - q^a N^b
    neg_ln_lambda: mp.mpf  # exact value of -ln|b ln N - a ln r| (60 digits)
    gap_cap_exact: mp.mpf  # ln(min(p^a, q^a N^b) + 1)
    quality_lower: mp.mpf  # ln max / ln(rad(A'C') * B')  <= true abc quality
    quality_exact: mp.mpf | None  # set when B' was fully factored
    caps_ok: dict[str, bool]
    valuations: dict[int, int]  # ell -> v_ell(B) for small primes ell not dividing p q N


def exact_decoy_rows(p: int, q: int, n: int, cf: CertifiedCF, *, max_bits: int = 2_000_000,
                     factor_limit: int = 2**64, primes: Sequence[int] = (2, 3, 5, 7, 11, 13, 17, 19),
                     extra_caps: dict[str, CapFn] | None = None) -> list[ExactDecoyRow]:
    """For the true negative r^theta = n: build the integers A = p^a, C = q^a n^b, B = A - C at
    each convergent and check every cap against the exact value of -ln|Lambda|.

    abc quality of the coprime triple (A', B', C') = (A, |B|, C)/g:  ln max / ln rad(A'B'C').
    `quality_lower` uses rad(B') <= B' and, when n is too large to factor, rad(n) <= n.
    `quality_exact` is set when n is small and B' < 2^64 (deterministic factorisation).
    """
    old_dps = mp.mp.dps
    mp.mp.dps = 60
    try:
        ln_n = mp.log(int(n))
        ln_p = mp.log(p)
        n_is_small = n <= 10**30
        support_a = _prime_factors(p)
        support_c = _prime_factors(q * int(n)) if n_is_small else []
        caps = dict(SOUND_CAPS)
        caps.update(CONDITIONAL_CAPS)
        if extra_caps:
            caps.update(extra_caps)
        rows: list[ExactDecoyRow] = []
        for k in range(cf.n - 1):
            a, b = int(cf.a[k]), int(cf.b[k])
            if a * float(ln_p) / math.log(2.0) > max_bits:
                break
            big_a = mpz(p) ** a
            big_c = mpz(q) ** a * mpz(n) ** b
            big_b = big_a - big_c
            if big_b == 0:
                raise ArithmeticError("p^a = q^a N^b: impossible for a non-integer rational base")
            g = gmpy2.gcd(big_a, big_c)
            a1, c1, b1 = big_a // g, big_c // g, abs(big_b) // g
            big_m = max(a1, c1)
            lam = mp.log1p(mp.mpf(int(big_b)) / mp.mpf(int(big_c)))  # = a ln r - b ln N, signed
            neg_ln = -mp.log(abs(lam))
            gap_exact = mp.log(int(min(big_a, big_c)) + 1)
            rad_a1 = math.prod(ell for ell in support_a if a1 % ell == 0)
            if n_is_small:
                ln_rad_ac = mp.log(rad_a1 * math.prod(ell for ell in support_c if c1 % ell == 0))
            else:  # rad(C') <= rad(q) * n
                ln_rad_ac = mp.log(rad_a1 * _radical(q)) + ln_n
            q_lower = mp.log(int(big_m)) / (ln_rad_ac + mp.log(int(b1)))
            q_exact = None
            if n_is_small and b1 < factor_limit:
                q_exact = mp.log(int(big_m)) / (ln_rad_ac + mp.log(_radical_by_factoring(int(b1))))
            ok = {name: bool(neg_ln <= fn(p, q, a, b, ln_n)) for name, fn in caps.items()}
            ok["integer_gap_exact"] = bool(neg_ln <= gap_exact)
            vals = {ell: _valuation(abs(big_b), ell) for ell in primes
                    if (p * q) % ell != 0 and int(n) % ell != 0}
            rows.append(ExactDecoyRow(k, a, b, int(g).bit_length(), 1 if big_b > 0 else -1, neg_ln,
                                      gap_exact, q_lower, q_exact, ok, vals))
        return rows
    finally:
        mp.mp.dps = old_dps


def _radical_by_factoring(x: int) -> int:
    """Radical of 1 <= x < 2^64 by full factorisation (sympy; primality is deterministic there)."""
    import sympy

    if not 1 <= x < 2**64:
        raise ValueError("only for 1 <= x < 2^64")
    return math.prod(int(ell) for ell in sympy.factorint(x))


def _prime_factors(n: int) -> list[int]:
    n = int(n)
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def _valuation(x: Any, ell: int) -> int:
    x = mpz(x)
    if x == 0:
        raise ValueError("valuation of zero")
    v = 0
    while x % ell == 0:
        x //= ell
        v += 1
    return v


# =============================================================================================
# 6. Decoy coincidence (the O3 true negative that kills the route)
# =============================================================================================
def guaranteed_shared_depth(cf: CertifiedCF, bound_num: Any, bound_den: Any) -> int:
    """Largest K such that 4 b_{k+1} b_{k+2} <= bound_num/bound_den for all k < K (within the
    certified range); exact integer comparison.  By the cylinder lemma, every real y with
    |x - y| <= bound_den/bound_num shares the partial quotients c_0..c_{K-1} with x."""
    shared = 0
    for k in range(cf.n - 2):
        if 4 * cf.b[k + 1] * cf.b[k + 2] * bound_den <= bound_num:
            shared = k + 1
        else:
            break
    return shared


def ln_ratio_lower_bound(p: int, q: int, bits: int = 256) -> tuple[Any, Any]:
    """Exact rational (num, den) with num/den <= ln(p/q), by MPFR rounding down."""
    with gmpy2.context(gmpy2.get_context(), precision=bits, round=gmpy2.RoundDown):
        lam = gmpy2.log(gmpy2.div(gmpy2.mpfr(p), gmpy2.mpfr(q)))
    num, den = lam.as_integer_ratio()
    return mpz(num), mpz(den)


@dataclass
class FloorCertificate:
    p: int
    q: int
    bits: int
    floor: Any  # N_- = floor(tet4(p/q)), exact integer
    frac_lo: mp.mpf
    frac_hi: mp.mpf
    is_non_integer: bool
    decimal_digits: int


def tet4_floor(p: int, q: int, bits: int) -> FloorCertificate:
    """Certified floor of tet4(p/q) = exp(tet3 * ln r), by both enclosure methods.  Feasible
    only for small towers (5/2: 3407 digits).  This re-derives the Round 3 rung, it is not new."""
    floors, fracs = [], []
    for method in ("iv", "mpfr"):
        if method == "iv":
            enc = tower_enclosure_iv(p, q, 4, bits)
        else:
            enc = tower_enclosure_mpfr(p, q, 4, bits)
        f_lo, r_lo = gmpy2.f_divmod(mpz(enc.lo), mpz(enc.den))
        f_hi, r_hi = gmpy2.f_divmod(mpz(enc.hi), mpz(enc.den))
        if f_lo != f_hi:
            raise ArithmeticError(f"{method}: precision too low to pin the floor")
        floors.append(f_lo)
        with mp.workdps(WORK_DPS):
            fracs.append((mp.mpf(int(r_lo)) / mp.mpf(int(enc.den)), mp.mpf(int(r_hi)) / mp.mpf(int(enc.den)),
                          r_lo > 0))
    if floors[0] != floors[1]:
        raise ArithmeticError("the two methods give different floors")
    lo = max(fracs[0][0], fracs[1][0])
    hi = min(fracs[0][1], fracs[1][1])
    return FloorCertificate(p, q, bits, floors[0], lo, hi, bool(fracs[0][2] and fracs[1][2]),
                            len(str(int(floors[0]))))


@dataclass
class Coincidence:
    p: int
    q: int
    digits_of_n: int
    frac: mp.mpf
    nearest_is_floor: bool
    n_certified_u: int
    shared_with_floor: int
    shared_with_ceil: int
    shared_floor_ceil: int
    guaranteed_shared: int
    ln_gap_bound: mp.mpf  # ln((2 N0 - 1) ln r): |u - theta_0| <= exp(-this)
    log10_b_at_split: float
    predicted_split_levy: float


def decoy_coincidence(p: int, q: int, bits: int) -> tuple[Coincidence, FloorCertificate, CertifiedCF,
                                                          CertifiedCF, CertifiedCF]:
    """Compare the continued fraction of u = tet3(p/q) with those of the two true negatives
    theta_- = log_r(N_-) and theta_+ = log_r(N_- + 1), where N_- = floor(tet4(p/q))."""
    cert = tet4_floor(p, q, bits)
    n_minus = cert.floor
    cf_u = tower3_cf(p, q, bits)
    cf_lo = log_ratio_cf(n_minus, p, q, bits)
    cf_hi = log_ratio_cf(n_minus + 1, p, q, bits)
    if not (cert.frac_hi < mp.mpf("0.5") or cert.frac_lo > mp.mpf("0.5")):
        raise ArithmeticError("fractional part too close to 1/2 to name the nearest integer")
    nearest_is_floor = bool(cert.frac_hi < mp.mpf("0.5"))
    n0 = n_minus if nearest_is_floor else n_minus + 1
    lam_num, lam_den = ln_ratio_lower_bound(p, q)
    # |u - log_r(N0)| <= 1/((2 N0 - 1) ln r) <= lam_den / ((2 N0 - 1) lam_num)
    guaranteed = guaranteed_shared_depth(cf_u, (2 * n0 - 1) * lam_num, lam_den)
    s_lo, s_hi = shared_prefix(cf_u.cf, cf_lo.cf), shared_prefix(cf_u.cf, cf_hi.cf)
    s_near = s_lo if nearest_is_floor else s_hi
    with mp.workdps(WORK_DPS):
        frac = (cert.frac_lo + cert.frac_hi) / 2
        ln_gap = mp.log(2 * int(n0) - 1) + mp.log(mp.log(mp.mpf(p) / q))
        co = Coincidence(
            p, q, cert.decimal_digits, frac, nearest_is_floor, cf_u.n, s_lo, s_hi,
            shared_prefix(cf_lo.cf, cf_hi.cf), guaranteed, ln_gap,
            float(mp.log10(int(cf_u.b[max(s_near - 1, 0)]))),
            float(mp.log(int(n0)) / (2 * LEVY_CONSTANT)),
        )
    return co, cert, cf_u, cf_lo, cf_hi


# =============================================================================================
# 7. Stage B gate (O3): score of a cap as an obstruction ansatz
# =============================================================================================
@dataclass
class GateResult:
    cap: str
    reward: float  # -inf: unsound on a true negative;  0.0: sound, refutes nothing;  1.0: refutes H
    reason: str


def true_negative_library(depth_bits: int = 900) -> list[tuple[int, int, int, CertifiedCF]]:
    """Small exact true negatives (p, q, N, cf of ln N / ln(p/q))."""
    cases = [(3, 2, 2), (3, 2, 3), (3, 2, 10), (5, 2, 3), (5, 2, 7), (22, 7, 2), (22, 7, 10),
             (22, 7, 2**20), (4, 3, 2), (7, 5, 30), (6, 5, 12), (10, 3, 20)]  # last three: gcd(p, N) > 1
    return [(p, q, n, log_ratio_cf(n, p, q, depth_bits)) for p, q, n in cases]


def stage_b_gate(name: str, cap: CapFn, target_rows_violations: int,
                 negatives: Sequence[tuple[int, int, int, CertifiedCF]], k_max: int = 60) -> GateResult:
    """Hard O3 filter.  A cap that is broken on any true negative would 'prove' a false
    statement, so it scores -inf.  A cap that survives all true negatives and breaks on the
    target scores 1; one that breaks nowhere scores 0."""
    for p, q, n, cf in negatives:
        with mp.workdps(WORK_DPS):
            ln_n = mp.log(int(n))
        rows = convergent_rows(p, q, cf, ln_n, {name: cap}, k_max)
        hits = detect_contradiction(rows)
        if hits:
            k = hits[0][0]
            return GateResult(name, -math.inf,
                              f"breaks on the true negative ({p}/{q})^theta = {n} at k = {k}")
    if target_rows_violations > 0:
        return GateResult(name, 1.0, "survives every true negative and breaks on the target")
    return GateResult(name, 0.0, "survives every true negative; never breaks on the target")


def near_rational_exclusion(p: int, q: int, a: int, b: int, delta_log2: int) -> bool:
    """POSITIVE CONTROL for the integer-gap cap: is x = a/b + 2^(-delta_log2) certified to have
    r^x not an integer?  True iff  b * 2^(-delta_log2) * ln r * (p^a + 1) < 1  (rigorous)."""
    old = iv.prec
    iv.prec = 128
    try:
        lhs = iv.mpf(b) * iv.mpf(2) ** (-delta_log2) * iv.log(iv.mpf(p) / iv.mpf(q)) * (iv.mpf(p) ** a + 1)
        return bool(lhs.b < 1)
    finally:
        iv.prec = old


# =============================================================================================
# 8. Reports
# =============================================================================================
def cf_statistics(cf: CertifiedCF) -> dict[str, Any]:
    qs = cf.cf[1:]
    if not qs:
        return {"n_quotients": 0}
    geo = math.exp(sum(math.log(c) for c in qs) / len(qs))
    big = max(range(len(qs)), key=lambda i: qs[i])
    return {
        "n_quotients": len(qs),
        "max_quotient": int(qs[big]),
        "max_quotient_index": big + 1,
        "khinchin_geometric_mean": geo,
        "khinchin_constant": KHINCHIN_CONSTANT,
        "levy_rate": float(mp.log(int(cf.b[-1])) / (len(cf.b) - 1)),
        "levy_constant": LEVY_CONSTANT,
        "log10_last_denominator": float(mp.log10(int(cf.b[-1]))),
    }


def _s(x: Any, n: int = 10) -> str:
    return mp.nstr(mp.mpf(x), n)


def under_h_report(p: int, q: int, depth: int, table_rows: int = 24) -> dict[str, Any]:
    """Everything about the tower base p/q that needs no knowledge of N beyond ln N = u ln r."""
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        coarse = tower_enclosure_mpfr(p, q, 3, 256)
        int_bits = int(mpz(coarse.hi // coarse.den).bit_length()) + 1
        bits = bits_for_depth(depth, int_bits)
        t0 = time.time()
        cf = tower3_cf(p, q, bits, depth + 2)
        elapsed = time.time() - t0
        ln_r = mp.log(mp.mpf(p) / q)
        u = mp.mpf(int(cf.enclosure.lo)) / mp.mpf(int(cf.enclosure.den))
        ln_n = u * ln_r
        caps: dict[str, CapFn] = dict(SOUND_CAPS)
        caps.update(CONDITIONAL_CAPS)
        rows = convergent_rows(p, q, cf, ln_n, caps)
        hits = detect_contradiction(rows)
        n_certified_clean = certify_no_violation(p, q, cf)
        ln_ln_r = mp.log(ln_r)
        table = []
        for row in rows[:table_rows]:
            ln_b = mp.log(int(cf.b[row.k]))
            favourable = cap_abc(p, q, cf.a[row.k], cf.b[row.k], ln_n, eps=ABC_FORMS["baker_explicit_7_4"][0],
                                 big_k=mp.mpf(1), ln_rad_n=mp.mpf(0))
            table.append({
                "k": row.k,
                "a_k": str(cf.a[row.k]) if row.k < 8 else _s(cf.a[row.k], 12),
                "b_k": str(cf.b[row.k]) if row.k < 12 else _s(cf.b[row.k], 12),
                "next_quotient": row.next_quotient,
                "neg_ln_Lambda_between": [_s(row.actual_lo, 8), _s(row.actual_hi, 8)],
                "cap_integer_gap": _s(row.caps["integer_gap"]),
                "cap_abc_7_4_radN_unknown": _s(row.caps["abc_baker_explicit_7_4"]),
                "cap_abc_7_4_if_radN_divides_pq": _s(favourable),
                "cap_lmn": _s(row.caps["lmn_two_logs"]),
                "cap_matveev": _s(row.caps["matveev"]),
                "best_cap": row.best_cap_name,
                "slack_nats": _s(row.slack),
                "decimal_digits_of_next_quotient_needed_to_break": _s(
                    row.digits_of_quotient_needed(ln_ln_r, ln_b)),
            })
        worst = max(rows, key=lambda rw: rw.actual_hi / rw.best_cap)
        crossover = next((rw.k for rw in rows if rw.caps["lmn_two_logs"] < rw.caps["integer_gap"]), None)
        crossover_m = next((rw.k for rw in rows if rw.caps["matveev"] < rw.caps["integer_gap"]), None)
        return {
            "base": f"{p}/{q}",
            "precision_bits": bits,
            "seconds": round(elapsed, 3),
            "u_leading": _s(u, 40),
            "ln_N_under_H": _s(ln_n, 25),
            "decimal_digits_of_N_under_H": _s(ln_n / mp.log(10), 15),
            "certified_partial_quotients": cf.n,
            "certified_by_iv": cf.n_iv,
            "certified_by_mpfr": cf.n_mpfr,
            "first_partial_quotients": [int(c) for c in cf.cf[:40]],
            "statistics": cf_statistics(cf),
            "violations_found": [[k, name] for k, name in hits],
            "violations_by_cap": {name: sum(1 for _, nm in hits if nm == name) for name in caps},
            "rows_certified_clean_by_interval_arithmetic": n_certified_clean,
            "largest_actual_over_best_cap": _s(worst.actual_hi / worst.best_cap, 6),
            "largest_actual_over_best_cap_at_k": worst.k,
            "first_k_where_lmn_beats_integer_gap": crossover,
            "first_k_where_matveev_beats_integer_gap": crossover_m,
            "matveev_irrationality_exponent_bound_under_H": _s(
                1 + MATVEEV_CONSTANT_N2_REAL * mp.log(p) * ln_n, 8),
            "levy_predicted_coincidence_depth": _s(ln_n / (2 * LEVY_CONSTANT), 8),
            "table": table,
        }
    finally:
        mp.mp.dps = old_dps


def calibration_report(p: int = 5, q: int = 2, bits: int = 26000, exact_bits: int = 600_000) -> dict[str, Any]:
    """r = 5/2: the tower value is a 3407-digit number, so the decoys are real integers."""
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        t0 = time.time()
        co, cert, cf_u, cf_lo, cf_hi = decoy_coincidence(p, q, bits)
        n0 = cert.floor if co.nearest_is_floor else cert.floor + 1
        cf_near = cf_lo if co.nearest_is_floor else cf_hi
        rows = exact_decoy_rows(p, q, int(n0), cf_near, max_bits=exact_bits)
        ln_n0 = mp.log(int(n0))
        caps: dict[str, CapFn] = dict(SOUND_CAPS)
        caps.update(CONDITIONAL_CAPS)
        dec_rows = convergent_rows(p, q, cf_near, ln_n0, caps, k_max=co.guaranteed_shared)
        return {
            "base": f"{p}/{q}",
            "precision_bits": bits,
            "seconds": round(time.time() - t0, 3),
            "tet4_is_non_integer_certified": cert.is_non_integer,
            "decimal_digits_of_floor": cert.decimal_digits,
            "floor_leading_digits": str(int(cert.floor))[:30],
            "floor_trailing_digits": str(int(cert.floor))[-30:],
            "fractional_part": _s(co.frac, 30),
            "nearest_integer_is_floor": co.nearest_is_floor,
            "certified_partial_quotients_of_u": co.n_certified_u,
            "shared_partial_quotients_u_vs_log_floor": co.shared_with_floor,
            "shared_partial_quotients_u_vs_log_ceil": co.shared_with_ceil,
            "shared_partial_quotients_log_floor_vs_log_ceil": co.shared_floor_ceil,
            "guaranteed_shared_by_cylinder_lemma": co.guaranteed_shared,
            "log10_denominator_at_split": co.log10_b_at_split,
            "half_log10_N": float(mp.log10(int(n0)) / 2),
            "levy_predicted_split_index": co.predicted_split_levy,
            "decoy_rows_with_any_cap_broken": [[k, name] for k, name in detect_contradiction(dec_rows)],
            "decoy_rows_checked": len(dec_rows),
            "exact_rows": [
                {
                    "k": row.k, "a": row.a, "b": row.b, "sign_B": row.sign,
                    "gcd_bits": row.gcd_bits,
                    "neg_ln_Lambda_exact": _s(row.neg_ln_lambda, 12),
                    "integer_gap_cap_exact": _s(row.gap_cap_exact, 12),
                    "abc_quality_lower_bound": _s(row.quality_lower, 8),
                    "all_caps_hold": all(row.caps_ok.values()),
                    "valuations_of_B": {str(k): v for k, v in row.valuations.items()},
                }
                for row in rows
            ],
        }
    finally:
        mp.mp.dps = old_dps


def small_decoy_report(depth_bits: int = 900) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for p, q, n, cf in true_negative_library(depth_bits):
        rows = exact_decoy_rows(p, q, n, cf, max_bits=40_000)
        out[f"({p}/{q})^theta={n}"] = {
            "theta_partial_quotients": [int(c) for c in cf.cf[:16]],
            "rows": len(rows),
            "rows_with_gcd_above_1": sum(1 for r in rows if r.gcd_bits > 1),
            "rows_fully_factored": sum(1 for r in rows if r.quality_exact is not None),
            "all_caps_hold": all(all(r.caps_ok.values()) for r in rows),
            "max_abc_quality_exact": _s(max((r.quality_exact for r in rows if r.quality_exact is not None),
                                            default=mp.mpf(0)), 8),
            "max_abc_quality_lower_bound": _s(max(r.quality_lower for r in rows), 8),
            "max_valuation_of_B": max((v for r in rows for v in r.valuations.values()), default=0),
        }
    return out


def gate_report(target: tuple[int, int] = (22, 7), target_rows: int = 600) -> list[dict[str, Any]]:
    """Score every cap as an obstruction ansatz.  The number of rows of the TARGET on which the
    cap is broken is computed here, not assumed: for a sound cap it turns out to be 0, for the
    false control cap it is large, and the gate rejects the control because it also breaks on
    true negatives."""
    p, q = target
    negatives = true_negative_library()
    caps: dict[str, CapFn] = dict(SOUND_CAPS)
    caps.update(CONDITIONAL_CAPS)
    caps["NEGATIVE_CONTROL_bounded_quotients"] = cap_unsound_bounded_quotients
    cf = tower3_cf(p, q, bits_for_depth(target_rows, 64), target_rows + 2)
    with mp.workdps(WORK_DPS):
        ln_n = mp.mpf(int(cf.enclosure.lo)) / mp.mpf(int(cf.enclosure.den)) * mp.log(mp.mpf(p) / q)
    rows = convergent_rows(p, q, cf, ln_n, caps)
    hits = detect_contradiction(rows)
    out = []
    for name, fn in caps.items():
        broken_on_target = sum(1 for _, nm in hits if nm == name)
        res = stage_b_gate(name, fn, broken_on_target, negatives)
        out.append({"cap": res.cap, "target": f"tet3({p}/{q}), {len(rows)} rows",
                    "rows_broken_on_target": broken_on_target,
                    "reward": "-inf" if res.reward == -math.inf else res.reward, "reason": res.reason})
    return out


# Hand-maintained record of the Lean check described in Section 10 of the note.  The harness
# does not run Lean; this block is documentation carried in the snapshot.
LEAN_SCRATCH_CHECK: dict[str, Any] = {
    "date": "2026-11-28",
    "toolchain": "leanprover/lean4:v4.36.0; Mathlib and PiTower.Verified.FrozenRound4 oleans of the main "
                 "checkout of pitower/formal_lean; plain `lean` outside lake",
    "frozen_round4_source_sha256": "1b2dda0239a05e298718a9d158a0f500cfb1d4455ecf6254ee048f534756f40f",
    "location": "source printed in TOWER_DIOPHANTINE_FRONTIER_FABLE.md, Section 10; the block was extracted "
                "from the committed note and compiled as extracted; not in formal_lean/, not imported by "
                "PiTower.lean, not covered by Gates 3-5",
    "theorems_compiled": ["pow_ne_pow_mul", "inv_succ_le_abs_log_sub_log", "tower_exponent_gap",
                          "exists_nat_logb_near", "rpow_ne_nat_of_near_rational",
                          "tet4_ne_nat_of_tet3_near_rational", "tetration_three", "tetration_four",
                          "exists_nat_of_int_tetration_four", "not_exists_int_tetration_four_of_near_rational",
                          "T_R4_4b_of_near_rational", "not_exists_int_tetration_four_of_S3"],
    "axioms_reported": ["propext", "Classical.choice", "Quot.sound"],
    "gate4_pattern_matches_in_block": 0,
    "statements_only": ["ABC", "S_abc_cap", "TwoLogBound", "S_not_liouville", "S_tet3_log_not_log_nat"],
}


def build_snapshot(depth: int = 20000, quick: bool = False) -> dict[str, Any]:
    t0 = time.time()
    t22 = under_h_report(22, 7, 400 if quick else depth)
    t52 = under_h_report(5, 2, 400 if quick else depth)
    cal = calibration_report(bits=26000)
    gate = gate_report()
    shared = max(cal["shared_partial_quotients_u_vs_log_floor"], cal["shared_partial_quotients_u_vs_log_ceil"])
    snap: dict[str, Any] = {
        "agent": "fable52-r4-diophantine-tower",
        "model": "claude-fable-5-2",
        "round": 4,
        "updated_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        "generated_by": "python -m prm_search.fable_tower_diophantine --write-snapshot",
        "note": "curriculum_memory/TOWER_DIOPHANTINE_FRONTIER_FABLE.md",
        "evidence_class": "certified computation (convergents, floors, exact decoy integers); "
                          "LLM-audited (unrefereed) for the proofs in the note",
        "verdict": "OBSTRUCTION, not a reduction. Convergents of tet3(p/q) plus any true lower bound for "
                   "|b ln N - a ln r| (integer gap, abc in any form, Lang-Waldschmidt, LMN, Matveev, p-adic) "
                   "cannot refute tet4(p/q) in Z with fewer bits of tet3 than direct floor certification.",
        "headline": [
            "Every cap is an UPPER bound on the next convergent denominator of tet3(r): a contradiction "
            "would need tet3(r) to be abnormally well approximable.",
            f"22/7: {t22['certified_partial_quotients']} certified partial quotients, no cap broken; largest "
            f"value/cap = {t22['largest_actual_over_best_cap']}; at k = 0 the next partial quotient would need "
            f"{t22['table'][0]['decimal_digits_of_next_quotient_needed_to_break']} decimal digits; the largest "
            f"observed is {t22['statistics']['max_quotient']}.",
            "abc's cap keeps the term ln rad(pqN), and rad(N) is unknown (ln N = 1.74e18 for 22/7). Even if "
            "rad(N) divided pq the explicit forms would leave at least 0.375 a_k ln p >= 1.7e18 "
            "(3/7 a_k ln p = 2.0e18 for the 7/4 form).",
            "Thresholds: integer gap needs limsup ln b_{k+1}/b_k > u ln p; abc needs it > 0; Matveev needs "
            f"mu(tet3) > {t22['matveev_irrationality_exponent_bound_under_H']}. Liouville is not enough for abc.",
            f"Decoy (O3): tet3(5/2) shares its first {shared} partial quotients with log_(5/2)(floor tet4(5/2)), "
            f"a true negative; the proved guarantee is {cal['guaranteed_shared_by_cylinder_lemma']}. No cap "
            "breaks on any of 13 exact true negatives; a false cap is rejected with reward -inf.",
            "Sensitivity: tet4(5/2) is certified NOT an integer (3407 digits) yet the route finds nothing "
            f"through {t52['certified_partial_quotients']} partial quotients, at 6.5x brute-force precision.",
            "Only implication produced: if tet3(r) is a Liouville number then tet4(r) is not an integer "
            "(not expected to apply).",
            "Named conjecture: none about integers alone works by this route. Sufficient: Schanuel at "
            "(ln r, r^r ln r, ln N). The Marques-Sondow Schanuel Subset Conjecture is the named statement "
            "that covers power towers; its exact wording was not re-read.",
            "Lean: integer-gap lemma, decoy-distance lemma, corollaries and a bridge concluding the frozen "
            "target T_R4_4b from one good approximation compiled (scratch, standard axioms only); see "
            "lean_scratch_check.",
        ],
        "stage_b_reward_of_the_route": max(
            (g["reward"] for g in gate if not g["cap"].startswith("NEGATIVE_CONTROL") and g["reward"] != "-inf"),
            default=0.0),
        "lean_scratch_check": LEAN_SCRATCH_CHECK,
        "tower_22_7_under_H": t22,
        "tower_5_2_under_H": t52,
        "calibration_5_2": cal,
        "small_true_negatives": small_decoy_report(),
        "stage_b_gate": gate,
        "positive_control_near_rational": {
            "x = 7/2 + 2^-200, r = 3/2, certified r^x not an integer": near_rational_exclusion(3, 2, 7, 2, 200),
            "x = 7/2 + 2^-5,  r = 3/2, certified (must be False)": near_rational_exclusion(3, 2, 7, 2, 5),
        },
    }
    snap["total_seconds"] = round(time.time() - t0, 2)
    return snap


def compact_json(obj: Any) -> str:
    """json.dumps(indent=2) with every list of scalars collapsed onto one line."""
    import re

    text = json.dumps(obj, indent=2, default=str)
    pattern = re.compile(r"\[\s*((?:-?\d+(?:\.\d+)?(?:e[+-]?\d+)?|\"[^\"\n]{0,24}\")(?:,\s*"
                         r"(?:-?\d+(?:\.\d+)?(?:e[+-]?\d+)?|\"[^\"\n]{0,24}\"))*)\s*\]")
    return pattern.sub(lambda m: "[" + re.sub(r"\s+", " ", m.group(1)) + "]", text)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--depth", type=int, default=20000, help="partial quotients of tet3 to certify")
    parser.add_argument("--quick", action="store_true", help="depth 400 only")
    parser.add_argument("--write-snapshot", action="store_true")
    args = parser.parse_args(argv)
    snap = build_snapshot(args.depth, args.quick)
    text = compact_json(snap)
    if args.write_snapshot:
        SNAPSHOT_PATH.parent.mkdir(parents=True, exist_ok=True)
        SNAPSHOT_PATH.write_text(text + "\n", encoding="utf-8")
        print(f"wrote {SNAPSHOT_PATH}")
    for key in ("tower_22_7_under_H", "tower_5_2_under_H"):
        rep = snap[key]
        print(f"{rep['base']}: {rep['certified_partial_quotients']} certified partial quotients, "
              f"violations {rep['violations_found']}, max quotient {rep['statistics']['max_quotient']}, "
              f"largest actual/cap {rep['largest_actual_over_best_cap']}")
    cal = snap["calibration_5_2"]
    print(f"5/2 calibration: shared prefix with nearer decoy "
          f"{max(cal['shared_partial_quotients_u_vs_log_floor'], cal['shared_partial_quotients_u_vs_log_ceil'])}"
          f" (guaranteed {cal['guaranteed_shared_by_cylinder_lemma']}); broken caps on decoy "
          f"{cal['decoy_rows_with_any_cap_broken']}")
    for g in snap["stage_b_gate"]:
        print(f"gate {g['cap']}: {g['reward']}  ({g['reason']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
