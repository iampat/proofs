"""Double-lock Laurent / Waldschmidt probe for tet4(pi) and pi^pi (PiTower Round 4, R4.4c-d).

Question.  Put L = ln(pi), w2 = pi^pi, w3 = pi^(pi^pi), w4 = tet4(pi).  The five numbers

    u0 = i*pi,   u1 = L,   u2 = pi*L,   u3 = w2*L,   u4 = w3*L

have exponentials  -1, pi, w2, w3, w4.  Under the counterfactual hypothesis

    H:  w4 = N  for an integer N

all ten numbers lie in Q(i, pi, L, w2, w3).  This module tests whether the transcendence
machine of Gel'fond, Schneider, Laurent, Philippon and Waldschmidt (auxiliary functions or
interpolation determinants, a Schwarz lemma on a disc that contains real and imaginary points
of the lattice Sigma = Z*u0 + ... + Z*u4, and an arithmetic lower bound) can refute H, or can
at least prove that Q(pi, L, w2, w3) has transcendence degree 2.

Verdict (details and proofs: curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md).
  * Sigma has Q-rank at least 4 unconditionally.  That is true and it is not a hypothesis of
    any theorem audited here.  The one-variable theorems that give transcendence degree 2 need a
    rectangular grid {x_i * y_j} with at least two rows and two columns.  In the free tower ring
    the lattice contains no such grid (Section 3), so the tower is a 1 x 5 configuration.
    Statements in several variables were not audited.
  * For a 1 x r configuration the exponent count of the method stays below 2 for every r
    (Section 4).  The method then proves transcendence degree at least 1, which Lindemann's
    theorem gives already.  H is compatible with every transcendence degree up to 4.
  * Holomorphy enters through one number, the order of vanishing of Laurent's dilated
    determinant.  It is L(L-1)/2 for exp and drops to AK(A+K-2)/2 for the anisotropic decoy
    E_b(x+iy) = exp(x + i*b*y) on a mixed real and imaginary grid (Section 5).  This is certified
    on all 23 red-team decoys.

What is certified and what is not.
  * Enclosures of pi, L, w2, w3 come from two independent methods (mpmath interval arithmetic
    and MPFR directed rounding) and must overlap.
  * "No integer relation with coefficients up to M" is certified by exact lattice reduction
    (Section 2).  It is a bounded statement.  It does not certify a Q-rank.
  * Orders of vanishing are computed in exact Gaussian-integer arithmetic.  Statements at pi and
    at the decoys are certified in interval arithmetic.
  * The exponent count of Section 4 is a model of the method (parameters of the auxiliary
    function, Schwarz gain, degree and height of the values, Philippon's criterion).  It is
    checked against published thresholds before it is applied to the tower.
  * N and exp(w3*L) cannot be evaluated.  Every numeric determinant uses only the points
    i*pi, L, pi*L and w2*L with small coefficients.  N enters symbolically.

Run:  python -m prm_search.double_lock_laurent_probe [--write-snapshot]
"""

from __future__ import annotations

import argparse
import json
import math
import time
from dataclasses import asdict, dataclass
from datetime import datetime
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from typing import Any, Callable, Sequence

import gmpy2
import mpmath as mp
import sympy as sp
from mpmath import iv, libmp

from redteam_filter.decoy_bases import get_decoy_suite

SNAPSHOT_PATH = Path(__file__).resolve().parent / "snapshots" / "fable_double_lock_laurent_snapshot.json"

ENCLOSURE_BITS = 800  # about 240 decimal digits; every certified statement uses at least 100
RELATION_SCALE_DIGITS = 120  # scale 10^120 in the integer-relation lattice
DECOY_DPS = 520  # the decoy constants of redteam_filter are stored to 520 digits
CERT_DPS = 700  # interval precision for statements about the decoys


# =============================================================================================
# 1. The tower constants: two independent enclosures
# =============================================================================================
TOWER_NAMES: tuple[str, ...] = ("pi", "L", "w2", "w3", "lnN_H")


def pi_tower_enclosure_iv(bits: int = ENCLOSURE_BITS) -> dict[str, tuple[Fraction, Fraction]]:
    """Enclosures of pi, L = ln pi, w2 = pi^pi, w3 = pi^w2 and w3*L by mpmath interval arithmetic."""
    old = iv.prec
    iv.prec = bits
    try:
        p = iv.pi
        lam = iv.log(p)
        w2 = iv.exp(p * lam)
        w3 = iv.exp(w2 * lam)
        values = {"pi": p, "L": lam, "w2": w2, "w3": w3, "lnN_H": w3 * lam}
        out: dict[str, tuple[Fraction, Fraction]] = {}
        for name, x in values.items():
            a_raw, b_raw = x._mpi_
            an, ad = libmp.to_rational(a_raw)
            bn, bd = libmp.to_rational(b_raw)
            out[name] = (Fraction(int(an), int(ad)), Fraction(int(bn), int(bd)))
        return out
    finally:
        iv.prec = old


def pi_tower_enclosure_mpfr(bits: int = ENCLOSURE_BITS) -> dict[str, tuple[Fraction, Fraction]]:
    """The same enclosures by MPFR directed rounding.

    Every quantity is positive and every map used (ln, product of positives, exp) is increasing,
    so rounding each operation down (up) gives a lower (upper) bound.
    """
    ends: list[dict[str, Any]] = []
    for rnd in (gmpy2.RoundDown, gmpy2.RoundUp):
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd):
            p = gmpy2.const_pi()
            lam = gmpy2.log(p)
            w2 = gmpy2.exp(gmpy2.mul(p, lam))
            w3 = gmpy2.exp(gmpy2.mul(w2, lam))
            ends.append({"pi": p, "L": lam, "w2": w2, "w3": w3, "lnN_H": gmpy2.mul(w3, lam)})
    out: dict[str, tuple[Fraction, Fraction]] = {}
    for name in TOWER_NAMES:
        lo_n, lo_d = ends[0][name].as_integer_ratio()
        hi_n, hi_d = ends[1][name].as_integer_ratio()
        out[name] = (Fraction(int(lo_n), int(lo_d)), Fraction(int(hi_n), int(hi_d)))
    return out


@lru_cache(maxsize=4)
def pi_tower_dual(bits: int = ENCLOSURE_BITS) -> dict[str, tuple[Fraction, Fraction]]:
    """Intersection of the two enclosures.  Raises if the two methods contradict each other."""
    a = pi_tower_enclosure_iv(bits)
    b = pi_tower_enclosure_mpfr(bits)
    out: dict[str, tuple[Fraction, Fraction]] = {}
    for name in TOWER_NAMES:
        lo = max(a[name][0], b[name][0])
        hi = min(a[name][1], b[name][1])
        if lo > hi:
            raise ArithmeticError(f"enclosures of {name} are disjoint: the two methods contradict each other")
        out[name] = (lo, hi)
    return out


def _frac_to_str(x: Fraction, digits: int = 40) -> str:
    with mp.workdps(digits + 10):
        return mp.nstr(mp.mpf(x.numerator) / mp.mpf(x.denominator), digits)


def tower_constants_report(bits: int = ENCLOSURE_BITS) -> dict[str, Any]:
    enc = pi_tower_dual(bits)
    rep: dict[str, Any] = {"bits": bits, "methods": ["mpmath.iv", "MPFR directed rounding (gmpy2)"]}
    for name in TOWER_NAMES:
        lo, hi = enc[name]
        width = hi - lo
        rep[name] = {
            "value": _frac_to_str(lo, 40),
            "log2_width": None if width == 0 else round(math.log2(width.numerator) - math.log2(width.denominator), 1),
        }
    ln_n = enc["lnN_H"][0]
    with mp.workdps(60):
        rep["log10_tet4_pi"] = mp.nstr(mp.mpf(ln_n.numerator) / mp.mpf(ln_n.denominator) / mp.log(10), 22)
    return rep


# =============================================================================================
# 2. Rank audit of Sigma: one proved statement and one bounded certificate
# =============================================================================================
RANK_FACTS: tuple[dict[str, str], ...] = (
    {
        "statement": "i*pi and ln(pi) are Q-linearly independent",
        "status": "proved",
        "reason": "one is purely imaginary and nonzero, the other is real and nonzero",
    },
    {
        "statement": "1, i, pi are Q-linearly independent",
        "status": "proved",
        "reason": "pi is irrational and i is not real",
    },
    {
        "statement": "dim_Q span(1, pi, pi^pi, pi^(pi^pi)) >= 3",
        "status": "proved (Lean kernel)",
        "reason": "PiTower.CauchyRiemannAndDim3.dim_span_superroot_ge_three with t = pi (1 < pi, pi not an integer)",
    },
    {
        "statement": "rank_Q(Sigma) >= 4, Sigma = Z*i*pi + Z*L + Z*pi*L + Z*w2*L + Z*w3*L",
        "status": "proved",
        "reason": "x -> L*x is Q-linear and injective on R (L != 0), so the four real generators have rank >= 3; "
                  "i*pi is not real",
    },
    {
        "statement": "rank_Q(Sigma) = 5",
        "status": "open",
        "reason": "would imply that pi^pi is irrational, which is open; Schanuel's conjecture implies it",
    },
)


def _gram_schmidt(basis: Sequence[Sequence[int]]) -> tuple[list[list[Fraction]], list[Fraction]]:
    n = len(basis)
    width = len(basis[0])
    star: list[list[Fraction]] = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    norms: list[Fraction] = []
    for i in range(n):
        v = [Fraction(x) for x in basis[i]]
        for j in range(i):
            mu[i][j] = sum(Fraction(basis[i][k]) * star[j][k] for k in range(width)) / norms[j]
            v = [v[k] - mu[i][j] * star[j][k] for k in range(width)]
        star.append(v)
        norms.append(sum(x * x for x in v))
    return mu, norms


def lll_reduce(basis: Sequence[Sequence[int]], delta: Fraction = Fraction(3, 4)) -> list[list[int]]:
    """Textbook LLL in exact rational arithmetic (small dimension only)."""
    b = [list(row) for row in basis]
    n = len(b)
    k = 1
    mu, norms = _gram_schmidt(b)
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                b[k] = [b[k][t] - q * b[j][t] for t in range(len(b[k]))]
                mu, norms = _gram_schmidt(b)
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            mu, norms = _gram_schmidt(b)
            k = max(k - 1, 1)
    return b


def _int_det(m: Sequence[Sequence[int]]) -> int:
    return int(sp.Matrix(m).det())


def relation_exclusion_bound(enclosures: Sequence[tuple[Fraction, Fraction]], digits: int) -> dict[str, Any]:
    """Largest M for which the lattice argument excludes every relation sum m_i x_i = 0 with 0 < max|m_i| <= M.

    Method.  Let C = 10^digits and X_i integers with |X_i - C*x_i| <= 1.  A relation m gives the
    nonzero vector v = (m_1, ..., m_n, sum m_i X_i) of the lattice spanned by the rows (e_i, X_i),
    and |sum m_i X_i| = |sum m_i (X_i - C*x_i)| <= n*M, so |v|^2 <= (n + n^2) M^2.  Every nonzero
    vector of a lattice is at least as long as the shortest Gram-Schmidt vector of any of its
    bases.  Hence (n + n^2) M^2 < min |b_i^*|^2 excludes the relation.
    """
    n = len(enclosures)
    scale = 10**digits
    ints: list[int] = []
    for lo, hi in enclosures:
        xi = math.floor(scale * lo)
        if not (scale * hi - xi <= 1):
            raise ArithmeticError("enclosure too wide for the requested scale")
        ints.append(xi)
    basis = [[1 if i == j else 0 for j in range(n)] + [ints[i]] for i in range(n)]
    reduced = lll_reduce(basis)
    # The reduced rows must span the same lattice: reduced = U * basis with U integral, det U = +-1.
    same_lattice = all(row[n] == sum(u * x for u, x in zip(row[:n], ints)) for row in reduced)
    det_u = _int_det([row[:n] for row in reduced])
    _, norms = _gram_schmidt(reduced)
    min_norm = min(norms)
    bound = math.isqrt(max(math.floor(min_norm) - 1, 0) // (n + n * n))
    return {
        "lattice_is_unchanged": bool(same_lattice and abs(det_u) == 1),
        "min_gram_schmidt_norm_squared": min_norm,
        "certified_bound_M": bound,
    }


def bounded_relation_exclusion(bits: int = ENCLOSURE_BITS, digits: int = RELATION_SCALE_DIGITS) -> dict[str, Any]:
    """Certify: no (m0, m1, m2, m3) != 0 with max|m_i| <= M and m0 + m1*pi + m2*pi^pi + m3*pi^(pi^pi) = 0."""
    enc = pi_tower_dual(bits)
    cert = relation_exclusion_bound([(Fraction(1), Fraction(1)), enc["pi"], enc["w2"], enc["w3"]], digits)
    bound = cert["certified_bound_M"]
    with mp.workdps(150):
        vec = [mp.mpf(1), +mp.pi, mp.pi**mp.pi, mp.pi ** (mp.pi**mp.pi)]
        pslq_hit = mp.pslq(vec, maxcoeff=10**18, maxsteps=20000)
    return {
        "numbers": ["1", "pi", "pi^pi", "pi^(pi^pi)"],
        "scale_digits": digits,
        "lattice_is_unchanged": cert["lattice_is_unchanged"],
        "log10_min_gram_schmidt_norm": round(_log10_fraction(cert["min_gram_schmidt_norm_squared"]) / 2, 3),
        "certified_bound_M": str(bound),
        "log10_certified_bound_M": round(math.log10(bound), 3),
        "pslq_relation_found_up_to_1e18": pslq_hit,
        "meaning": "no nonzero integer relation with max|m_i| <= M; a bounded statement, not a rank certificate",
    }


def _log10_fraction(x: Fraction) -> float:
    with mp.workdps(30):
        return float(mp.log10(mp.mpf(x.numerator)) - mp.log10(mp.mpf(x.denominator)))


# =============================================================================================
# 3. The free tower ring: which products x*y stay in the lattice
# =============================================================================================
# A monomial is (u, e_p, e_l, e_w2, e_w3) and stands for i^u * p^e_p * l^e_l * w2^e_w2 * w3^e_w3,
# where p, l, w2, w3 are algebraically independent symbols for pi, ln pi, pi^pi, pi^(pi^pi).
Monomial = tuple[int, int, int, int, int]

ATOMS: dict[str, Monomial] = {
    "1": (0, 0, 0, 0, 0),
    "i": (1, 0, 0, 0, 0),
    "pi": (0, 1, 0, 0, 0),
    "pi^2": (0, 2, 0, 0, 0),
    "w2": (0, 0, 0, 1, 0),
    "w3": (0, 0, 0, 0, 1),
    "i*pi": (1, 1, 0, 0, 0),
    "L": (0, 0, 1, 0, 0),
    "pi*L": (0, 1, 1, 0, 0),
    "pi^2*L": (0, 2, 1, 0, 0),
    "w2*L": (0, 0, 1, 1, 0),
    "w3*L": (0, 0, 1, 0, 1),
    "i*pi/L": (1, 1, -1, 0, 0),
}

# The five generators of Sigma, with the exponential of each.
LATTICE_POINTS: dict[Monomial, tuple[str, str]] = {
    (1, 1, 0, 0, 0): ("i*pi", "-1"),
    (0, 0, 1, 0, 0): ("L", "pi"),
    (0, 1, 1, 0, 0): ("pi*L", "pi^pi"),
    (0, 0, 1, 1, 0): ("w2*L", "tet3(pi)"),
    (0, 0, 1, 0, 1): ("w3*L", "tet4(pi)"),
}

# Products that leave the lattice, with the usual name of their exponential.  Such an exponential
# is not one of the five tower values -1, pi, w2, w3, w4.  Whether it is algebraic over the tower
# field is not known and is not claimed anywhere in this module.
_NAMED_OUTSIDE: dict[tuple[int, int, int, int, int], str] = {
    (0, 0, 0, 0, 0): "e",
    (1, 0, 0, 0, 0): "e^i",
    (0, 1, 0, 0, 0): "e^pi",
    (1, 2, 0, 0, 0): "e^(i*pi^2)",
    (0, 2, 0, 0, 0): "e^(pi^2)",
    (0, 2, 1, 0, 0): "pi^(pi^2)",
    (0, 3, 1, 0, 0): "pi^(pi^3)",
    (0, 4, 1, 0, 0): "pi^(pi^4)",
    (1, 0, 1, 0, 0): "pi^i",
    (1, 1, 1, 0, 0): "pi^(i*pi)",
    (0, 1, 1, 1, 0): "pi^(pi*w2) = w2^w2",
    (0, 0, 1, 2, 0): "pi^(w2^2) = w3^w2",
    (0, 1, 1, 0, 1): "pi^(pi*w3) = w4^pi",
    (0, 0, 1, 1, 1): "pi^(w2*w3) = w4^w2",
    (0, 0, 1, 0, 2): "pi^(w3^2) = w4^w3",
    (0, 2, -1, 0, 0): "e^(pi^2/L)",
    (1, 2, -1, 0, 0): "e^(i*pi^2/L)",
}


def mono_mul(a: Monomial, b: Monomial) -> Monomial:
    return ((a[0] + b[0]) % 4, a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4])


def _up_to_sign(m: Monomial) -> Monomial:
    """exp(-u) lies in the same field as exp(u): identify a monomial with its negative."""
    return (m[0] % 2, m[1], m[2], m[3], m[4])


def lattice_point(m: Monomial) -> tuple[str, str] | None:
    """(name, exponential) if +-m is a generator of Sigma, else None."""
    return LATTICE_POINTS.get(_up_to_sign(m))


def exponential_name(m: Monomial) -> str:
    key = _up_to_sign(m)
    hit = LATTICE_POINTS.get(key)
    if hit is not None:
        return hit[1]
    if key in _NAMED_OUTSIDE:
        return _NAMED_OUTSIDE[key]
    u, ep, el, e2, e3 = key
    parts = (["i"] if u else []) + [f"{s}^{e}" for s, e in (("pi", ep), ("L", el), ("w2", e2), ("w3", e3)) if e]
    return "exp(" + "*".join(parts or ["1"]) + ")"


@dataclass(frozen=True)
class GridReport:
    """A d x l grid of products x_i * y_j and the exponentials it needs.

    tower_values: exponentials whose exponent is, up to sign, a generator of Sigma.
    extra: the other exponentials.  Their exponents leave the lattice in the free ring.
    """

    xs: tuple[str, ...]
    ys: tuple[str, ...]
    d: int
    ell: int
    tower_values: tuple[str, ...]
    extra: tuple[str, ...]

    @property
    def extra_count(self) -> int:
        return len(self.extra)


def grid_report(xs: Sequence[str], ys: Sequence[str]) -> GridReport:
    tower_values: list[str] = []
    extra: list[str] = []
    for x in xs:
        for y in ys:
            name = exponential_name(mono_mul(ATOMS[x], ATOMS[y]))
            target = tower_values if lattice_point(mono_mul(ATOMS[x], ATOMS[y])) is not None else extra
            if name not in target:
                target.append(name)
    return GridReport(tuple(xs), tuple(ys), len(xs), len(ys), tuple(tower_values), tuple(extra))


def enumerate_atom_grids(max_side: int = 3) -> dict[str, Any]:
    """All grids X x Y with X, Y subsets of ATOMS, 2 <= |X|, |Y| <= max_side.

    Distinct monomials are Q-linearly independent in the free ring, so every such pair satisfies
    the independence hypotheses there.  The count of interest is the number of exponentials whose
    exponent is not, up to sign, a generator of Sigma ("extra" exponentials): a grid theorem
    applied to such a grid bounds the transcendence degree of a field that contains them.
    """
    names = list(ATOMS)
    subsets = [c for size in range(2, max_side + 1) for c in combinations(names, size)]
    best = None
    best_grids: list[tuple[tuple[str, ...], tuple[str, ...]]] = []
    histogram: dict[int, int] = {}
    total = 0
    monos = {n: ATOMS[n] for n in names}
    for xs in subsets:
        for ys in subsets:
            out = {
                _up_to_sign(mono_mul(monos[x], monos[y]))
                for x in xs
                for y in ys
                if _up_to_sign(mono_mul(monos[x], monos[y])) not in LATTICE_POINTS
            }
            k = len(out)
            total += 1
            histogram[k] = histogram.get(k, 0) + 1
            if best is None or k < best:
                best, best_grids = k, [(xs, ys)]
            elif k == best and len(best_grids) < 12:
                best_grids.append((xs, ys))
    return {
        "atoms": names,
        "grids_checked": total,
        "min_extra_exponentials": best,
        "grids_with_only_tower_values": histogram.get(0, 0),
        "histogram_extra_exponentials": {str(k): histogram[k] for k in sorted(histogram)[:6]},
        "examples_at_minimum": [{"x": list(x), "y": list(y)} for x, y in best_grids[:6]],
    }


# --- the general statement: no 2 x 2 grid in the free lattice (exact linear algebra) -----------
# An element of V = Q*(i*p) + l*(Q + Q*p + Q*w2 + Q*w3) is a vector (q0; a, b, c, d).
_QUAD_MONOS = ["1", "p", "w2", "w3", "p*p", "p*w2", "p*w3", "w2*w2", "w2*w3", "w3*w3"]
_LIN = ["1", "p", "w2", "w3"]


def _lin_times_lin(a: Sequence[Fraction], b: Sequence[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * len(_QUAD_MONOS)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x == 0 or y == 0:
                continue
            key = "*".join(sorted((_LIN[i], _LIN[j]), key=_LIN.index))
            key = {"1*1": "1", "1*p": "p", "1*w2": "w2", "1*w3": "w3"}.get(key, key)
            out[_QUAD_MONOS.index(key)] += x * y
    return out


def free_product(v: Sequence[Fraction], w: Sequence[Fraction]) -> list[Fraction]:
    """Coefficients of v*w on the 15 monomials p^2, i*p*l*{1,p,w2,w3}, l^2*{10 quadratic monomials}."""
    q0, a = v[0], v[1:]
    r0, b = w[0], w[1:]
    head = [-q0 * r0]
    mixed = [q0 * b[k] + r0 * a[k] for k in range(4)]
    return head + mixed + _lin_times_lin(a, b)


def _rank(rows: list[list[Fraction]]) -> int:
    m = [row[:] for row in rows]
    rank = 0
    cols = len(m[0]) if m else 0
    for c in range(cols):
        piv = next((r for r in range(rank, len(m)) if m[r][c] != 0), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        pv = m[rank][c]
        for r in range(rank + 1, len(m)):
            if m[r][c] != 0:
                f = m[r][c] / pv
                m[r] = [x - f * y for x, y in zip(m[r], m[rank])]
        rank += 1
    return rank


def second_row_nullity(v11: Sequence[int], v12: Sequence[int]) -> int:
    """Dimension of {(v21, v22) in V^2 : v11*v22 = v12*v21}.  It is 1 when only multiples of the first row solve it."""
    f11 = [Fraction(x) for x in v11]
    f12 = [Fraction(x) for x in v12]
    columns: list[list[Fraction]] = []
    for k in range(10):
        e = [Fraction(0)] * 5
        e[k % 5] = Fraction(1)
        if k < 5:  # unknown coefficient of v21: contributes -v12 * e
            columns.append([-x for x in free_product(f12, e)])
        else:  # unknown coefficient of v22: contributes v11 * e
            columns.append(free_product(f11, e))
    rows = [[columns[c][r] for c in range(10)] for r in range(15)]
    return 10 - _rank(rows)


def _proportional(a: Sequence[int], b: Sequence[int]) -> bool:
    return all(a[i] * b[j] == a[j] * b[i] for i in range(5) for j in range(i + 1, 5))


def free_grid_exhaustive_check(support: int = 2, random_trials: int = 300, seed: int = 20261128) -> dict[str, Any]:
    """Check on a box that a 2 x 2 grid in V has proportional rows or proportional columns.

    Every pair (v11, v12) of nonzero, non-proportional elements with at most `support` nonzero
    coefficients in {-1, 1} is tested, plus `random_trials` pairs with coefficients in [-9, 9].
    Nullity 1 means that the second row is a rational multiple of the first.
    """
    import random

    box: list[tuple[int, ...]] = []
    for size in range(1, support + 1):
        for idx in combinations(range(5), size):
            for signs in product((-1, 1), repeat=size):
                v = [0] * 5
                for i, s in zip(idx, signs):
                    v[i] = s
                box.append(tuple(v))
    tested = 0
    worst = 0
    for v11 in box:
        for v12 in box:
            if _proportional(v11, v12):
                continue
            tested += 1
            worst = max(worst, second_row_nullity(v11, v12))
    rng = random.Random(seed)
    random_tested = 0
    while random_tested < random_trials:
        v11 = tuple(rng.randint(-9, 9) for _ in range(5))
        v12 = tuple(rng.randint(-9, 9) for _ in range(5))
        if not any(v11) or not any(v12) or _proportional(v11, v12):
            continue
        random_tested += 1
        worst = max(worst, second_row_nullity(v11, v12))
    return {
        "box_pairs_tested": tested,
        "random_pairs_tested": random_tested,
        "max_nullity": worst,
        "conclusion": "nullity 1 in every case: the second row is a rational multiple of the first, "
                      "so no 2 x 2 grid with Q-independent rows and columns lies in the free lattice",
    }


# =============================================================================================
# 4. Exponent count of the method, benchmark-gated
# =============================================================================================
def solve_lp_max(objective: Sequence[int], rows: Sequence[Sequence[Fraction | int]],
                 rhs: Sequence[Fraction | int]) -> Fraction | None:
    """max objective.x subject to rows.x <= rhs, by exact vertex enumeration (small problems only)."""
    n = len(objective)
    a = [[Fraction(v) for v in row] for row in rows]
    b = [Fraction(v) for v in rhs]
    best: Fraction | None = None
    for active in combinations(range(len(a)), n):
        m = [a[i][:] + [b[i]] for i in active]
        ok = True
        for c in range(n):
            piv = next((r for r in range(c, n) if m[r][c] != 0), None)
            if piv is None:
                ok = False
                break
            m[c], m[piv] = m[piv], m[c]
            pv = m[c][c]
            m[c] = [x / pv for x in m[c]]
            for r in range(n):
                if r != c and m[r][c] != 0:
                    f = m[r][c]
                    m[r] = [x - f * y for x, y in zip(m[r], m[c])]
        if not ok:
            continue
        x = [m[i][n] for i in range(n)]
        if all(sum(a[i][j] * x[j] for j in range(n)) <= b[i] for i in range(len(a))):
            val = sum(Fraction(objective[j]) * x[j] for j in range(n))
            if best is None or val > best:
                best = val
    return best


def aux_function_exponent_lp(d0: int, d1: int, ell: int, method: str, redundant_k: int | None = None) -> Fraction:
    """Largest exponent eta with |Q_N(theta)| <= exp(-N^eta), deg Q_N <= N, height <= e^N.

    Model of the auxiliary-function method on G = G_a^d0 x G_m^d1 (d0 in {0, 1}), one-parameter
    subgroup, point group of rank ell.  Unknowns are exponents of N:

        lam0  degree in z                 lam   degree in each exponential
        rho   size of the integer box     theta order of derivation (Gel'fond's method only)
        eta   smallness of the values

    Constraints:
        lam + rho <= 1, lam0 <= 1, theta <= 1      degree and height of the values are at most N
        (k+1)*eta <= k*(d0*lam0 + d1*lam) + 1      Dirichlet box principle, k redundant variables
        lam + rho <= eta, lam0 <= eta              growth of the auxiliary function
        d0*lam0 + d1*lam <= ell*rho + theta        the zero estimate is granted
    redundant_k = None is the limit k -> infinity (eta <= d0*lam0 + d1*lam).
    The criterion then gives transcendence degree t > eta - 1.
    """
    if d0 not in (0, 1) or method not in ("schneider", "gelfond"):
        raise ValueError("d0 must be 0 or 1 and method schneider or gelfond")
    # variables: lam0, lam, rho, theta, eta
    rows: list[list[Fraction | int]] = [
        [0, 1, 1, 0, 0],
        [1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 1, 1, 0, -1],
        [1, 0, 0, 0, -1],
        [d0, d1, -ell, -1, 0],
        [-1, 0, 0, 0, 0],
        [0, -1, 0, 0, 0],
        [0, 0, -1, 0, 0],
        [0, 0, 0, -1, 0],
        [0, 0, 0, 0, -1],
    ]
    rhs: list[Fraction | int] = [1, 1 if d0 else 0, 1 if method == "gelfond" else 0, 0, 0, 0, 0, 0, 0, 0, 0]
    if redundant_k is None:
        rows.append([-d0, -d1, 0, 0, 1])
        rhs.append(0)
    else:
        k = redundant_k
        rows.append([-k * d0, -k * d1, 0, 0, k + 1])
        rhs.append(1)
    best = solve_lp_max([0, 0, 0, 0, 1], rows, rhs)
    if best is None:
        raise ArithmeticError("exponent LP is infeasible")
    return best


def schneider_exponent(d0: int, d1: int, ell: int) -> Fraction:
    """Closed form of the k -> infinity count without derivatives: d*ell/(ell + d1), d = d0 + d1."""
    return Fraction((d0 + d1) * ell, ell + d1)


def gelfond_exponent(d0: int, d1: int, ell: int) -> Fraction:
    """Closed form with derivatives: (d*ell + d1)/(ell + d1)."""
    return Fraction((d0 + d1) * ell + d1, ell + d1)


def trdeg_strict(exponent: Fraction) -> int:
    """floor(exponent) when exponent > 1, else 0.

    The published statements read t > x - 1, i.e. t >= floor(x), under the hypothesis x > 1
    (d*l > l + d1).  At x = 1 the same reading would be the four exponentials conjecture.
    """
    return math.floor(exponent) if exponent > 1 else 0


def trdeg_weak(exponent: Fraction) -> int:
    """Smallest integer t with t >= exponent - 1 (what the count gives without the boundary case)."""
    return max(math.ceil(exponent - 1), 0)


# Published statements (sources and read status: the note, Section 10).
def six_exponentials(d: int, ell: int) -> bool:
    """d*ell > d + ell: the d*ell numbers exp(x_i y_j) are not all algebraic."""
    return d * ell > d + ell


def small_degree_line1(d: int, ell: int) -> bool:
    """d*ell >= 2(d + ell): two of the exp(x_i y_j) are algebraically independent."""
    return d * ell >= 2 * (d + ell)


def small_degree_line2(d: int, ell: int) -> bool:
    """d*ell >= d + 2*ell: trdeg Q(x_i, exp(x_i y_j)) >= 2 (d is the number of adjoined x)."""
    return d * ell >= d + 2 * ell


def small_degree_line3(d: int, ell: int) -> bool:
    """d*ell > d + ell: trdeg Q(x_i, y_j, exp(x_i y_j)) >= 2."""
    return d * ell > d + ell


def benchmark_table(box: int = 8, lp_shapes: Sequence[tuple[int, int, int, str]] | None = None) -> dict[str, Any]:
    """The count must reproduce published thresholds from (d0, d1, ell) alone before it is used."""
    checks: dict[str, bool] = {}
    grid = [(d, ell) for d in range(1, box + 1) for ell in range(1, box + 1)]
    checks["six_exponentials: exponent > 1  <=>  d*l > d + l"] = all(
        (schneider_exponent(0, d, ell) > 1) == six_exponentials(d, ell) for d, ell in grid)
    checks["four_exponentials (2,2): exponent = 1 exactly, no conclusion"] = schneider_exponent(0, 2, 2) == 1
    checks["line 1: exponent >= 2  <=>  d*l >= 2(d + l)"] = all(
        (schneider_exponent(0, d, ell) >= 2) == small_degree_line1(d, ell) for d, ell in grid)
    checks["line 2: exponent >= 2  <=>  d*l >= d + 2l"] = all(
        (gelfond_exponent(0, d, ell) >= 2) == small_degree_line2(d, ell) for d, ell in grid)
    checks["line 3: exponent > 2  <=>  d*l > d + l"] = all(
        (gelfond_exponent(1, d, ell) > 2) == small_degree_line3(d, ell) for d, ell in grid)
    checks["Brownawell-Waldschmidt (2,2): exponent = 2 exactly, boundary of line 3"] = gelfond_exponent(1, 2, 2) == 2
    checks["Hermite-Lindemann (1,1,1) with derivatives: exponent 3/2, t >= 1"] = (
        gelfond_exponent(1, 1, 1) == Fraction(3, 2) and trdeg_strict(gelfond_exponent(1, 1, 1)) == 1)
    checks["Gel'fond-Schneider (1,1,2): exponent 4/3, t >= 1"] = (
        schneider_exponent(1, 1, 2) == Fraction(4, 3) and trdeg_strict(schneider_exponent(1, 1, 2)) == 1)
    checks["Gel'fond-Schneider, Gel'fond's form (0,2,1): exponent 4/3"] = gelfond_exponent(0, 2, 1) == Fraction(4, 3)
    checks["Tijdeman 1971: (3,3) and (4,2) with x adjoined, (3,2) with x and y adjoined"] = (
        trdeg_strict(gelfond_exponent(0, 3, 3)) == 2 and trdeg_strict(gelfond_exponent(0, 4, 2)) == 2
        and trdeg_weak(gelfond_exponent(1, 3, 2)) == 2)
    checks["Diaz, Corollary 2.8: floor(exponent(0,d,d)) = floor((d+1)/2), d = 2..12"] = all(
        trdeg_strict(gelfond_exponent(0, d, d)) == (d + 1) // 2 for d in range(2, 13))
    checks["Gel'fond 1949: beta cubic gives 2"] = trdeg_strict(gelfond_exponent(0, 3, 3)) == 2
    shapes = list(lp_shapes) if lp_shapes is not None else [
        (0, 2, 3, "schneider"), (0, 2, 2, "schneider"), (0, 4, 4, "schneider"), (0, 3, 3, "gelfond"),
        (1, 2, 2, "gelfond"), (1, 1, 2, "schneider"), (1, 1, 5, "schneider"), (1, 1, 5, "gelfond"),
        (0, 2, 1, "gelfond"), (1, 1, 1, "gelfond"),
    ]
    lp_rows = []
    for d0, d1, ell, method in shapes:
        closed = schneider_exponent(d0, d1, ell) if method == "schneider" else gelfond_exponent(d0, d1, ell)
        lp = aux_function_exponent_lp(d0, d1, ell, method)
        lp_rows.append({"shape": [d0, d1, ell], "method": method, "lp": str(lp), "closed_form": str(closed),
                        "agree": lp == closed if closed >= 1 else lp <= 1})
    checks["LP optimum equals the closed form on every listed shape"] = all(r["agree"] for r in lp_rows)
    # The direct count (k = 1) of the source: eta = (d*l + l + d) / (2(l + d)) on G_m^d.
    checks["direct count k = 1 on G_m^d: (d*l + l + d)/(2(l + d))"] = all(
        aux_function_exponent_lp(0, d, ell, "schneider", redundant_k=1) == Fraction(d * ell + ell + d, 2 * (ell + d))
        for d, ell in ((2, 3), (3, 3), (4, 4)))
    return {"checks": checks, "all_pass": all(checks.values()), "lp_rows": lp_rows}


def tower_shape_table(max_rank: int = 5) -> dict[str, Any]:
    """Every shape the tower offers: one frequency and r <= 5 points, or m <= 5 frequencies u_j/L and the point L."""
    rows = []
    for r in range(1, max_rank + 1):
        s = schneider_exponent(1, 1, r)
        g = gelfond_exponent(1, 1, r)
        rows.append({"shape": "G_a x G_m, 1 frequency, rank r points", "d0": 1, "d1": 1, "ell": r,
                     "schneider_exponent": str(s), "gelfond_exponent": str(g),
                     "trdeg_from_schneider": trdeg_strict(s), "trdeg_from_gelfond": trdeg_strict(g)})
    for m in range(1, 6):
        s = schneider_exponent(1, m, 1)
        g = gelfond_exponent(1, m, 1)
        rows.append({"shape": "G_a x G_m^m, frequencies among 1, pi, w2, w3, i*pi/L, one point L", "d0": 1, "d1": m,
                     "ell": 1, "schneider_exponent": str(s), "gelfond_exponent": str(g),
                     "trdeg_from_schneider": trdeg_strict(s), "trdeg_from_gelfond": trdeg_strict(g)})
    best = max(max(Fraction(r["schneider_exponent"]), Fraction(r["gelfond_exponent"])) for r in rows)
    return {
        "rows": rows,
        "largest_exponent": str(best),
        "supremum_over_all_ranks": "2 (never attained): 2r/(r+1) and (2r+1)/(r+1)",
        "largest_trdeg_bound": max(max(r["trdeg_from_schneider"], r["trdeg_from_gelfond"]) for r in rows),
        "exponent_needed_to_refute_H": "at least 5: H leaves 4 generators for 5 points, so t >= 5 is needed",
        "smallest_square_grid_that_would_refute_H": smallest_refuting_square_grid(),
    }


def smallest_refuting_square_grid() -> dict[str, Any]:
    """Smallest d for which the count gives transcendence degree 5 on a d x d grid, x and y adjoined.

    The count gives the exponent d/2 + 1, so d = 8.  This is a statement about the count; the
    corresponding published bound was not legible in the source.
    """
    d = 2
    while trdeg_strict(gelfond_exponent(1, d, d)) < 5:
        d += 1
    return {"d": d, "bound": "exponent d/2 + 1 = 5 in the count", "tower_supplies": "1 x 5"}


def determinant_exponent(rank: int, multiplicities: bool = False) -> Fraction:
    """Criterion exponent a = log V / log N of one Laurent determinant on a rank-r lattice, functions z^a e^(kz).

    A = L^alpha, K = L^(1-alpha), |m_j| <= L^sigma, derivation order < L^theta.  The Schwarz gain
    is at most L^2 (up to logarithms), and the determinant is a polynomial in the generators of
    degree and logarithmic height about L^(1 + max(alpha, 1 - alpha + sigma, theta)), with
    theta + r*sigma >= 1 rows available.  The optimum is 4r/(3r+1), and (4r+2)/(3r+2) with
    multiplicities.  Both are below 4/3.
    """
    if multiplicities:
        return Fraction(4 * rank + 2, 3 * rank + 2)
    return Fraction(4 * rank, 3 * rank + 1)


def determinant_exponent_lp(rank: int, multiplicities: bool = False) -> Fraction:
    """The same optimum from the linear programme: minimise m >= alpha, 1 - alpha + sigma, theta."""
    # variables: alpha, sigma, theta, m ; maximise -m
    rows: list[list[Fraction | int]] = [
        [1, 0, 0, -1],
        [-1, 1, 0, -1],
        [0, 0, 1, -1],
        [0, -rank, -1, 0],
        [1, 0, 0, 0],
        [-1, 0, 0, 0],
        [0, -1, 0, 0],
        [0, 0, -1, 0],
        [0, 0, 1, 0],
    ]
    rhs: list[Fraction | int] = [0, -1, 0, -1, 1, 0, 0, 0, 1 if multiplicities else 0]
    best = solve_lp_max([0, 0, 0, -1], rows, rhs)
    if best is None:
        raise ArithmeticError("determinant LP is infeasible")
    return Fraction(2) / (1 + (-best))


def determinant_table(max_rank: int = 5) -> dict[str, Any]:
    rows = []
    for r in range(1, max_rank + 1):
        plain = determinant_exponent(r)
        mult = determinant_exponent(r, multiplicities=True)
        rows.append({"rank": r, "exponent": str(plain), "exponent_with_multiplicities": str(mult),
                     "contradiction_needs_trdeg_below": str(max(plain, mult) - 1)})
    return {
        "rows": rows,
        "supremum": "4/3",
        "needed_for_trdeg_t": "exponent >= t + 1: values exp(-c N^(t+1)) exist in every field of transcendence degree t",
        "critical_trdeg": 1,
        "meaning": "a nonvanishing Laurent determinant contradicts transcendence degree 0 only",
    }


# =============================================================================================
# 5. Where holomorphy enters: the order of vanishing of the dilated determinant
# =============================================================================================
def holomorphic_order(a_deg: int, k_deg: int) -> int:
    """Order at s = 0 of det[f_j(s*zeta_m)] for L = A*K holomorphic functions: L(L-1)/2."""
    n = a_deg * k_deg
    return n * (n - 1) // 2


def anisotropic_order(a_deg: int, k_deg: int) -> int:
    """Order for z^a * E_b(z)^k, b != 1, on a mixed grid in general position: A*K*(A+K-2)/2."""
    return a_deg * k_deg * (a_deg + k_deg - 2) // 2


def _truncated_det(rows: list[list[sp.Poly]], order: int) -> sp.Poly:
    """Determinant of a matrix of polynomials in (s, ...), truncated at s^order after every product."""
    gens = rows[0][0].gens
    domain = rows[0][0].domain

    def trunc(poly: sp.Poly) -> sp.Poly:
        kept = {m: c for m, c in poly.terms() if m[0] < order}
        return sp.Poly.from_dict(kept, *gens, domain=domain) if kept else sp.Poly(0, *gens, domain=domain)

    def det(sub: list[list[sp.Poly]]) -> sp.Poly:
        if len(sub) == 1:
            return sub[0][0]
        total = sp.Poly(0, *gens, domain=domain)
        for j in range(len(sub)):
            if sub[0][j].is_zero:
                continue
            minor = [r[:j] + r[j + 1:] for r in sub[1:]]
            term = trunc(sub[0][j] * det(minor))
            total = total + term if j % 2 == 0 else total - term
        return total

    return det(rows)


@lru_cache(maxsize=1)
def unit_cell_symbolic() -> dict[str, Any]:
    """Exact identities on the cell {0, lam, i*tau, lam + i*tau} for the functions 1, z, E, z*E.

    The dilated determinant is Psi_b(s) = det[(s*zeta)^a * exp(k*s*(Re zeta + i*b*Im zeta))].
    Its Taylor coefficient of order 4 is the bivariate determinant det[1, zeta, ell, zeta*ell]
    with ell = Re zeta + i*b*Im zeta.
    """
    s, lam, tau, b = sp.symbols("s lambda tau b")
    gens = (s, lam, tau, b)
    cell = [(0, 0), (lam, 0), (0, tau), (lam, tau)]
    d2 = sp.Matrix([[1, x + sp.I * y, x + sp.I * b * y, (x + sp.I * y) * (x + sp.I * b * y)] for x, y in cell]).det()
    d2 = sp.factor(sp.expand(d2))
    order = 7

    def poly(expr: sp.Expr) -> sp.Poly:
        return sp.Poly(sp.expand(expr), *gens, domain="QQ<I>")

    def texp(arg: sp.Expr) -> sp.Expr:
        return sum(arg**n / sp.factorial(n) for n in range(order))

    def coeffs(rows: list[list[sp.Poly]]) -> list[sp.Expr]:
        det = _truncated_det(rows, order)
        by_order: list[sp.Expr] = [sp.Integer(0)] * order
        for (n, e_lam, e_tau, e_b), c in det.terms():
            by_order[n] += sp.sympify(c) * lam**e_lam * tau**e_tau * b**e_b
        return [sp.factor(sp.expand(c)) for c in by_order]

    four = coeffs([[poly(1), poly(s * (x + sp.I * y)), poly(texp(s * (x + sp.I * b * y))),
                    poly(s * (x + sp.I * y) * texp(s * (x + sp.I * b * y)))] for x, y in cell])
    three = coeffs([[poly(1), poly(s * (x + sp.I * y)), poly(texp(s * (x + sp.I * b * y)))] for x, y in cell[:3]])
    c6_at_b1 = sp.factor(four[6].subs(b, 1))
    return {
        "bivariate_determinant": d2,
        "four_point_coefficients": four,
        "three_point_coefficients": three,
        "c6_at_b_equal_1": c6_at_b1,
        "symbols": (lam, tau, b),
    }


def unit_cell_identities() -> dict[str, Any]:
    """The identities of unit_cell_symbolic as booleans and strings."""
    u = unit_cell_symbolic()
    lam, tau, b = u["symbols"]
    four = u["four_point_coefficients"]
    three = u["three_point_coefficients"]
    return {
        "four_point_orders_0_to_3_vanish": all(c == 0 for c in four[:4]),
        "four_point_c4": str(four[4]),
        "c4_equals_lam2_tau2_(1-b^2)": sp.simplify(four[4] - lam**2 * tau**2 * (1 - b**2)) == 0,
        "c4_equals_bivariate_determinant": sp.simplify(four[4] - u["bivariate_determinant"]) == 0,
        "c4_and_c5_vanish_at_b_1": sp.simplify(four[4].subs(b, 1)) == 0 and sp.simplify(four[5].subs(b, 1)) == 0,
        "c6_at_b_1": str(u["c6_at_b_equal_1"]),
        "c6_at_b_1_equals_lam2_tau2_(lam2+tau2)/12": sp.simplify(
            u["c6_at_b_equal_1"] - lam**2 * tau**2 * (lam**2 + tau**2) / 12) == 0,
        "three_point_c2": str(three[2]),
        "three_point_c2_equals_i_lam_tau_(b-1)": sp.simplify(three[2] - sp.I * lam * tau * (b - 1)) == 0,
        "three_point_orders_0_1_vanish": all(c == 0 for c in three[:2]),
    }


# --- exact orders of vanishing on rational surrogate grids (Gaussian integers) -----------------
GInt = tuple[int, int]


def _gmul(a: GInt, b: GInt) -> GInt:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _gpow(a: GInt, n: int) -> GInt:
    out: GInt = (1, 0)
    for _ in range(n):
        out = _gmul(out, a)
    return out


def _poly_mul(a: list[GInt], b: list[GInt], trunc: int) -> list[GInt]:
    out = [[0, 0] for _ in range(trunc)]
    for i, x in enumerate(a):
        if x == (0, 0):
            continue
        for j, y in enumerate(b):
            if i + j >= trunc:
                break
            if y == (0, 0):
                continue
            out[i + j][0] += x[0] * y[0] - x[1] * y[1]
            out[i + j][1] += x[0] * y[1] + x[1] * y[0]
    return [(u, v) for u, v in out]


def dilated_determinant_series(points: Sequence[tuple[int, int]], a_deg: int, k_deg: int,
                               b_num: int, b_den: int, trunc: int) -> list[GInt]:
    """Taylor coefficients (up to a positive rescaling of s) of Psi_b(s) on integer points (X, Y), b = b_num/b_den.

    zeta = X + i*Y and ell = X + i*b*Y.  With s replaced by b_den * trunc! * s every coefficient is
    a Gaussian integer, and the order of vanishing at 0 is unchanged.
    """
    n = len(points)
    if n != a_deg * k_deg:
        raise ValueError("need A*K points")
    scale = math.factorial(trunc)
    cols = [(a, k) for k in range(k_deg) for a in range(a_deg)]
    entries: list[list[list[GInt]]] = []
    for x, y in points:
        zeta: GInt = (b_den * x, b_den * y)
        ell: GInt = (b_den * x, b_num * y)
        row = []
        for a, k in cols:
            series: list[GInt] = [(0, 0)] * trunc
            za = _gpow(zeta, a)
            for m in range(trunc - a):
                # coefficient of s^(a+m): zeta^a * (k*ell)^m * scale^(a+m) / m!
                kl = _gpow((k * ell[0], k * ell[1]), m)
                factor = scale ** (a + m) // math.factorial(m)
                val = _gmul(za, kl)
                series[a + m] = (val[0] * factor, val[1] * factor)
            row.append(series)
        entries.append(row)
    # Laplace expansion over column subsets.
    dp: dict[int, list[GInt]] = {0: [(1, 0)] + [(0, 0)] * (trunc - 1)}
    for mask in range(1, 1 << n):
        row = bin(mask).count("1") - 1
        acc = [[0, 0] for _ in range(trunc)]
        for j in range(n):
            if not mask >> j & 1:
                continue
            sign = -1 if bin(mask >> (j + 1)).count("1") % 2 else 1
            term = _poly_mul(entries[row][j], dp[mask ^ (1 << j)], trunc)
            for t in range(trunc):
                acc[t][0] += sign * term[t][0]
                acc[t][1] += sign * term[t][1]
        dp[mask] = [(u, v) for u, v in acc]
    return dp[(1 << n) - 1]


def vanishing_order(points: Sequence[tuple[int, int]], a_deg: int, k_deg: int, b_num: int, b_den: int) -> int | None:
    """Exact order of vanishing of Psi_b at s = 0, or None if it exceeds L(L-1)/2 + 1."""
    trunc = holomorphic_order(a_deg, k_deg) + 2
    series = dilated_determinant_series(points, a_deg, k_deg, b_num, b_den, trunc)
    return next((i for i, c in enumerate(series) if c != (0, 0)), None)


def box_cell(n_real: int, n_imag: int, lam: int = 2, tau: int = 3) -> list[tuple[int, int]]:
    """Integer surrogate of the lattice cell {m1*lam + i*m0*tau}."""
    return [(m1 * lam, m0 * tau) for m1 in range(n_real) for m0 in range(n_imag)]


def order_table() -> dict[str, Any]:
    """Exact orders on surrogate grids: holomorphic (b = 1) against anisotropic (b = 5/7, 9/8)."""
    cases = []
    for a_deg, k_deg, cell, label in (
        (2, 2, box_cell(2, 2), "mixed 2 x 2 cell"),
        (3, 2, box_cell(3, 2), "mixed 3 x 2 cell"),
        (2, 3, box_cell(3, 2), "mixed 3 x 2 cell"),
        (2, 2, [(0, 0), (2, 0), (4, 0), (6, 0)], "real points only"),
        (2, 2, [(0, 0), (0, 3), (0, 6), (0, 9)], "imaginary points only"),
    ):
        hol = vanishing_order(cell, a_deg, k_deg, 1, 1)
        ani = [vanishing_order(cell, a_deg, k_deg, num, den) for num, den in ((5, 7), (9, 8))]
        cases.append({
            "A": a_deg, "K": k_deg, "grid": label,
            "order_b_1": hol, "order_b_5_7": ani[0], "order_b_9_8": ani[1],
            "predicted_holomorphic": holomorphic_order(a_deg, k_deg),
            "predicted_anisotropic_mixed": anisotropic_order(a_deg, k_deg),
        })
    return {"cases": cases}


# --- certified statements at pi and at the 23 decoys --------------------------------------------
# Every decision below compares exact rational endpoints of interval results.
def _ends(x: Any) -> tuple[Fraction, Fraction]:
    """Exact endpoints of a real interval."""
    a_raw, b_raw = x._mpi_
    an, ad = libmp.to_rational(a_raw)
    bn, bd = libmp.to_rational(b_raw)
    return Fraction(int(an), int(ad)), Fraction(int(bn), int(bd))


def _abs_lower(x: Any) -> Fraction:
    lo, hi = _ends(x)
    return Fraction(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))


def _abs_upper(x: Any) -> Fraction:
    lo, hi = _ends(x)
    return max(abs(lo), abs(hi))


def _abs_sq_bounds(z: Any) -> tuple[Fraction, Fraction]:
    """(lower, upper) bounds of |z|^2 for a complex interval, as exact rationals."""
    return (_abs_lower(z.real) ** 2 + _abs_lower(z.imag) ** 2,
            _abs_upper(z.real) ** 2 + _abs_upper(z.imag) ** 2)


def _log10(x: Fraction) -> float | None:
    if x <= 0:
        return None
    with mp.workdps(30):
        return float(mp.log10(mp.mpf(x.numerator)) - mp.log10(mp.mpf(x.denominator)))


def _sqrt_str(x: Fraction, digits: int = 25) -> str:
    with mp.workdps(digits + 15):
        return mp.nstr(mp.sqrt(mp.mpf(x.numerator) / mp.mpf(x.denominator)), digits)


def _iv_det(rows: list[list[Any]]) -> Any:
    n = len(rows)
    if n == 1:
        return rows[0][0]
    total = iv.mpc(0)
    for j in range(n):
        minor = [r[:j] + r[j + 1:] for r in rows[1:]]
        term = rows[0][j] * _iv_det(minor)
        total = total + term if j % 2 == 0 else total - term
    return total


def _cell_rows(s: Any, lam: Any, tau: Any, half_period: Any, cell: Sequence[tuple[int, int]]) -> list[list[Any]]:
    """Rows [1, s*zeta, E(s*zeta), s*zeta*E(s*zeta)], zeta = m1*lam + i*m0*tau, E-argument m1*lam + i*m0*half_period.

    half_period = tau is the holomorphic exponential.  half_period = pi with tau = t != pi is the
    anisotropic model E_b, b = pi/t, at the base t: there E_b(i*t) = -1.
    """
    rows = []
    for m1, m0 in cell:
        zeta = iv.mpc(m1 * lam, m0 * tau) * s
        e = iv.exp(iv.mpc(m1 * lam, m0 * half_period) * s)
        rows.append([iv.mpc(1), zeta, e, zeta * e])
    return rows


def _hadamard_bound(s_abs: Any, lam: Any, tau: Any, half_period: Any, cell: Sequence[tuple[int, int]]) -> Any:
    """Interval whose upper end bounds max_{|s| = s_abs} |Psi(s)|, by Hadamard's inequality."""
    total = iv.mpf(1)
    for m1, m0 in cell:
        z_abs = iv.sqrt((m1 * lam) ** 2 + (m0 * tau) ** 2) * s_abs
        e_abs = iv.exp(iv.sqrt((m1 * lam) ** 2 + (m0 * half_period) ** 2) * s_abs)
        total = total * iv.sqrt(1 + z_abs**2 + e_abs**2 + (z_abs * e_abs) ** 2)
    return total


UNIT_CELL: tuple[tuple[int, int], ...] = ((0, 0), (1, 0), (0, 1), (1, 1))
REAL_CELL: tuple[tuple[int, int], ...] = ((0, 0), (1, 0), (2, 0), (3, 0))
HOLOMORPHIC_ORDER_UNIT_CELL = 6


def _two_radius_test(s1: Any, s2: Any, lam: Any, tau: Any, half_period: Any,
                     cell: Sequence[tuple[int, int]]) -> dict[str, Any]:
    """|Psi(s1)| against (s1/s2)^6 * max_{|s| = s2} |Psi(s)|, with exact comparisons of squares."""
    psi = _iv_det(_cell_rows(s1, lam, tau, half_period, cell))
    lo_sq, hi_sq = _abs_sq_bounds(psi)
    allowance = _ends((s1 / s2) ** HOLOMORPHIC_ORDER_UNIT_CELL * _hadamard_bound(s2, lam, tau, half_period, cell))[1]
    return {
        "violated": lo_sq > allowance**2,
        "holds": hi_sq <= allowance**2,
        "log10_psi_lower": None if lo_sq == 0 else _log10(lo_sq) / 2,
        "log10_psi_upper": _log10(hi_sq) / 2,
        "log10_allowance": _log10(allowance),
    }


def cr_defect_at_base(t_lo: Any, t_hi: Any, dps: int = CERT_DPS, outer_log2: int = -2) -> dict[str, Any]:
    """Certified Cauchy-Riemann defect of the anisotropic model at a base t in [t_lo, t_hi].

    c4 = lam^2 (t^2 - pi^2) is the coefficient of s^4 of the unit-cell determinant (lam = ln t).
    The two-radius Schwarz test uses the holomorphic order 6:

        holomorphic  =>  |Psi(s1)| <= (s1/s2)^6 * max_{|s| = s2} |Psi(s)|     (0 < s1 < s2).

    It is "violated" when a certified lower bound of the left side exceeds a certified upper
    bound of the right side.  The same test on four real points is a control: there E_b = exp.
    """
    old = iv.dps
    iv.dps = dps
    try:
        t = iv.mpf([t_lo, t_hi])
        lam = iv.log(t)
        c4_abs = _abs_lower(lam**2 * (t**2 - iv.pi**2))
        gap = _abs_lower(iv.pi / t - 1)
        if gap == 0:
            inner_log2 = -64
        else:
            inner_log2 = min(-8, math.floor(_log10(gap) / math.log10(2) / 2) - 12)
        s1 = iv.mpf(2) ** inner_log2
        s2 = iv.mpf(2) ** outer_log2
        mixed = _two_radius_test(s1, s2, lam, t, iv.pi, UNIT_CELL)
        real = _two_radius_test(s1, s2, lam, t, iv.pi, REAL_CELL)
        return {
            "c4_nonzero_certified": c4_abs > 0,
            "log10_abs_c4": _log10(c4_abs),
            "log10_abs_b_minus_1": _log10(gap),
            "inner_radius_log2": inner_log2,
            "outer_radius_log2": outer_log2,
            "log10_psi_inner_lower": mixed["log10_psi_lower"],
            "log10_schwarz_allowance": mixed["log10_allowance"],
            "schwarz_order_6_violated": mixed["violated"],
            "real_grid_control_violated": real["violated"],
            "real_grid_control_holds": real["holds"],
        }
    finally:
        iv.dps = old


def cr_defect_at_pi(dps: int = CERT_DPS, inner_log2s: Sequence[int] = (-8, -64, -280)) -> dict[str, Any]:
    """The true exponential at pi: the two-radius test must hold at every inner radius."""
    old = iv.dps
    iv.dps = dps
    try:
        lam = iv.log(iv.pi)
        s2 = iv.mpf(2) ** -2
        c6 = lam**2 * iv.pi**2 * (lam**2 + iv.pi**2) / 12
        rows = []
        for e in inner_log2s:
            s1 = iv.mpf(2) ** e
            test = _two_radius_test(s1, s2, lam, iv.pi, iv.pi, UNIT_CELL)
            psi = _iv_det(_cell_rows(s1, lam, iv.pi, iv.pi, UNIT_CELL))
            ratio = psi / (c6 * s1**6)
            r_lo, r_hi = _ends(ratio.real)
            rows.append({
                "inner_radius_log2": e,
                "holds": test["holds"],
                "log10_psi_upper": test["log10_psi_upper"],
                "log10_allowance": test["log10_allowance"],
                "re_psi_over_c6_s6": [float(r_lo), float(r_hi)],
            })
        return {"rows": rows, "all_hold": all(r["holds"] for r in rows),
                "c6": mp.nstr(mp.mpf(_ends(c6)[0].numerator) / _ends(c6)[0].denominator, 20)}
    finally:
        iv.dps = old


def decoy_interval(decoy: Any, dps: int = DECOY_DPS) -> tuple[Any, Any]:
    """Interval of half-width 10^-(dps-10) around the stored decimal value of a decoy."""
    with mp.workdps(dps + 20):
        v = decoy.value_mpf(dps + 10)
        eps = mp.mpf(10) ** (-(dps - 10))
        return v - eps, v + eps


def decoy_cr_report(dps: int = CERT_DPS) -> dict[str, Any]:
    """Both decoys of every red-team base t: the anisotropic model at t, and the true exponential at t."""
    rows = []
    for decoy in get_decoy_suite():
        lo, hi = decoy_interval(decoy)
        rep = cr_defect_at_base(lo, hi, dps=dps)
        old = iv.dps
        iv.dps = dps
        try:
            t = iv.mpf([lo, hi])
            euler_sq = _abs_sq_bounds(iv.exp(iv.mpc(0, 1) * t) + 1)[0]
            t_lo, t_hi = _ends(t)
        finally:
            iv.dps = old
        in_window = 3 < t_lo and t_hi < 4
        rows.append({
            "decoy": decoy.name,
            "family": decoy.family,
            "anisotropic_model": rep,
            # true exponential at t: holomorphic, tet4(t) = N for the super-roots, but exp(i t) != -1
            "true_exp_euler_residual_nonzero": euler_sq > 0,
            "log10_true_exp_euler_residual": None if euler_sq == 0 else _log10(euler_sq) / 2,
            "in_order_window_3_4": in_window,
            "true_exp_decoy_broken": euler_sq > 0 or not in_window,
        })
    fourth = [r for r in rows if "fourth_super_root" in r["family"]]
    return {
        "decoys": len(rows),
        "anisotropic_model_violates_schwarz": sum(r["anisotropic_model"]["schwarz_order_6_violated"] for r in rows),
        "anisotropic_c4_nonzero": sum(r["anisotropic_model"]["c4_nonzero_certified"] for r in rows),
        "real_grid_control_violations": sum(r["anisotropic_model"]["real_grid_control_violated"] for r in rows),
        "real_grid_control_holds": sum(r["anisotropic_model"]["real_grid_control_holds"] for r in rows),
        "true_exp_loses_euler_identity": sum(r["true_exp_euler_residual_nonzero"] for r in rows),
        "true_exp_decoys_broken": sum(r["true_exp_decoy_broken"] for r in rows),
        "fourth_super_roots": len(fourth),
        "fourth_super_roots_broken_by_both_tests": sum(
            r["anisotropic_model"]["schwarz_order_6_violated"] and r["true_exp_euler_residual_nonzero"] for r in fourth),
        "meaning": "the coefficient is lam^2 (t^2 - pi^2), so a violation at every decoy is equivalent to "
                   "t != pi; the test certifies that the Schwarz step detects the anisotropy, it is not an "
                   "independent way to pin pi",
        "rows": rows,
    }


# --- Laurent's lemma at dilation 1 on the mixed lattice -------------------------------------------
def nearest_lattice_points(count: int) -> list[tuple[int, int]]:
    """The `count` points m1*L + i*m0*pi closest to 0, as pairs (m1, m0), in a fixed order."""
    lam, tau = math.log(math.pi), math.pi
    box = [(m1, m0) for m1 in range(-12, 13) for m0 in range(-6, 7)]
    box.sort(key=lambda q: (round((q[0] * lam) ** 2 + (q[1] * tau) ** 2, 9), abs(q[1]), -q[1], abs(q[0]), -q[0]))
    return box[:count]


def _iv_gauss_det(rows: list[list[Any]]) -> Any:
    """Determinant by interval Gaussian elimination.  Raises if a pivot interval contains 0."""
    m = [r[:] for r in rows]
    n = len(m)
    det = iv.mpc(1)
    for c in range(n):
        best, best_sq = None, Fraction(0)
        for r in range(c, n):
            lo_sq = _abs_sq_bounds(m[r][c])[0]
            if lo_sq > best_sq:
                best, best_sq = r, lo_sq
        if best is None:
            raise ArithmeticError("no certified nonzero pivot: raise the precision")
        if best != c:
            m[c], m[best] = m[best], m[c]
            det = -det
        det = det * m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [m[r][k] - f * m[c][k] if k > c else iv.mpc(0) for k in range(n)]
    return det


def laurent_bound_table(shapes: Sequence[tuple[int, int]] = ((2, 2), (3, 2), (6, 2), (10, 2), (14, 2)),
                        dps: int = 260) -> dict[str, Any]:
    """Certified |det[zeta^a exp(k zeta)]| on the mixed lattice against Laurent's bound.

    Laurent's lemma: for entire f_1..f_L and points |zeta| <= r < R,
        |det f_j(zeta_m)| <= (r/R)^(L(L-1)/2) * L! * prod_j max_{|z| = R} |f_j|.
    For f = z^a e^(kz) the product is R^(sum a) e^(R sum k), and the optimal radius is R = A.
    R = r is the bound without the Schwarz factor.
    """
    old = iv.dps
    iv.dps = dps
    try:
        lam = iv.log(iv.pi)
        rows_out = []
        for a_deg, k_deg in shapes:
            n = a_deg * k_deg
            pts = nearest_lattice_points(n)
            zetas = [iv.mpc(m1 * lam, m0 * iv.pi) for m1, m0 in pts]
            det = _iv_gauss_det([[z**a * iv.exp(k * z) for k in range(k_deg) for a in range(a_deg)] for z in zetas])
            lo_sq, hi_sq = _abs_sq_bounds(det)
            radius = max((iv.sqrt((m1 * lam) ** 2 + (m0 * iv.pi) ** 2) for m1, m0 in pts), key=lambda x: _ends(x)[1])
            sum_a = k_deg * a_deg * (a_deg - 1) // 2
            sum_k = a_deg * k_deg * (k_deg - 1) // 2
            order = n * (n - 1) // 2

            def log_bound(big_r: Any) -> Any:
                return (order * iv.log(radius / big_r) + iv.log(iv.mpf(math.factorial(n)))
                        + sum_a * iv.log(big_r) + sum_k * big_r)

            trivial = log_bound(radius)
            use_schwarz = _ends(radius)[1] < a_deg
            laurent = log_bound(iv.mpf(a_deg)) if use_schwarz else trivial
            log_hi = iv.log(iv.mpf(hi_sq.numerator) / hi_sq.denominator) / 2
            ln10 = math.log(10)
            rows_out.append({
                "A": a_deg, "K": k_deg, "L": n,
                "radius_r": round(float(_ends(radius)[1]), 4),
                "optimal_R": a_deg if use_schwarz else None,
                "log10_abs_det": round(_log10(lo_sq) / 2, 3) if lo_sq > 0 else None,
                "det_nonzero_certified": lo_sq > 0,
                "log10_bound_without_schwarz": round(float(_ends(trivial)[1]) / ln10, 3),
                "log10_laurent_bound": round(float(_ends(laurent)[1]) / ln10, 3),
                "schwarz_gain_log10": round((float(_ends(trivial)[0]) - float(_ends(laurent)[1])) / ln10, 3),
                "bound_holds": _ends(log_hi)[1] <= _ends(laurent)[0],
            })
        return {"rows": rows_out, "all_hold": all(r["bound_holds"] for r in rows_out)}
    finally:
        iv.dps = old


def resolution_law(bits: int = ENCLOSURE_BITS) -> dict[str, Any]:
    """Scale at which the Schwarz inequality can separate pi from its nearest fourth super-roots.

    To first order in b - 1 the determinant of L holomorphic functions loses L - 2 orders of
    vanishing when one column is replaced by its anisotropic perturbation.  A determinant at
    dilation 1 on a disc ratio E can therefore see the anisotropy only if (L-2) ln E is about
    ln(1/|b-1|).  For the nearest super-roots |b-1| is about 1/(N * d(ln tet4)/dx).  This is a
    scale estimate, not a theorem.
    """
    enc = pi_tower_dual(bits)
    with mp.workdps(60):
        ln_n = mp.mpf(enc["lnN_H"][0].numerator) / enc["lnN_H"][0].denominator
        pi_v, lam = +mp.pi, mp.log(mp.pi)
        w2 = mp.mpf(enc["w2"][0].numerator) / enc["w2"][0].denominator
        w3 = mp.mpf(enc["w3"][0].numerator) / enc["w3"][0].denominator
        omega4 = w3 * (w2 * (lam * (lam + 1) + 1 / pi_v) * lam + 1 / pi_v)
        ln_inverse_gap = ln_n + mp.log(omega4)
        return {
            "ln_N_under_H": mp.nstr(ln_n, 20),
            "omega4_log_derivative_of_tet4_at_pi": mp.nstr(omega4, 16),
            "ln_of_inverse_gap_to_nearest_super_root": mp.nstr(ln_inverse_gap, 20),
            "rows_times_ln_E_needed": mp.nstr(ln_inverse_gap, 6),
            "unit_cell_crossover_dilation_log10": mp.nstr(-ln_inverse_gap / (2 * mp.log(10)), 6),
        }


# =============================================================================================
# 6. The arithmetic side: the formal determinant and what H changes
# =============================================================================================
def _tower_point(m0: int, m1: int, m2: int, m3: int, m4: int, sym: dict[str, sp.Symbol]) -> tuple[sp.Expr, sp.Expr]:
    """(zeta, exp zeta) for zeta = m0*i*pi + L*(m1 + m2*pi + m3*w2 + m4*w3), as elements of the free ring."""
    p, lam, w2, w3, w4 = sym["p"], sym["l"], sym["w2"], sym["w3"], sym["w4"]
    zeta = m0 * sp.I * p + lam * (m1 + m2 * p + m3 * w2 + m4 * w3)
    value = sp.Integer(-1) ** m0 * p**m1 * w2**m2 * w3**m3 * w4**m4
    return zeta, value


@lru_cache(maxsize=8)
def formal_determinant(points: tuple[tuple[int, int, int, int, int], ...], a_deg: int, k_deg: int) -> dict[str, Any]:
    """det[zeta^a * (exp zeta)^k] as an exact element of Z[i][p, l, w2, w3, w4]."""
    sym = {n: sp.Symbol(n, positive=True) for n in ("p", "l", "w2", "w3", "w4")}
    rows = []
    for pt in points:
        zeta, value = _tower_point(*pt, sym)
        rows.append([zeta**a * value**k for k in range(k_deg) for a in range(a_deg)])
    det = sp.expand(sp.Matrix(rows).det(method="berkowitz"))
    gens = [sym[n] for n in ("p", "l", "w2", "w3", "w4")]
    poly = sp.Poly(det, *gens, extension=sp.I) if det != 0 else None
    used = [str(g) for g in gens if det.has(g)]
    coeffs = [] if poly is None else [max(abs(sp.re(c)), abs(sp.im(c))) for c in poly.coeffs()]
    return {
        "expr": det,
        "symbols": sym,
        "is_zero": det == 0,
        "total_degree": 0 if poly is None else int(poly.total_degree()),
        "terms": 0 if poly is None else len(poly.terms()),
        "max_abs_coefficient": 0 if not coeffs else int(max(coeffs)),
        "generators_used": used,
        "generators_used_under_H": [g for g in used if g != "w4"],
        "factored": str(sp.factor(det)),
    }


FORMAL_GRIDS: dict[str, tuple[tuple[tuple[int, int, int, int, int], ...], int, int]] = {
    # name: (points (m0, m1, m2, m3, m4), A, K)
    "unit cell {0, L, i*pi, L + i*pi}": (((0, 0, 0, 0, 0), (0, 1, 0, 0, 0), (1, 0, 0, 0, 0), (1, 1, 0, 0, 0)), 2, 2),
    "3 x 2 cell {m1*L + m0*i*pi}": (tuple((m0, m1, 0, 0, 0) for m1 in range(3) for m0 in range(2)), 3, 2),
    "tower points {0, L, pi*L, w2*L}": (((0, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0)), 2, 2),
    "top of the tower {0, i*pi, w2*L, w3*L}": (
        ((0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)), 2, 2),
}


def formal_determinant_report(bits: int = ENCLOSURE_BITS) -> dict[str, Any]:
    """Exact formal determinants, and two independent evaluations where the value is computable."""
    out: dict[str, Any] = {}
    for name, (points, a_deg, k_deg) in FORMAL_GRIDS.items():
        data = formal_determinant(points, a_deg, k_deg)
        entry = {k: data[k] for k in ("is_zero", "total_degree", "terms", "max_abs_coefficient",
                                      "generators_used", "generators_used_under_H", "factored")}
        if "w4" not in data["generators_used"]:
            entry["evaluation"] = _evaluate_formal(data, points, a_deg, k_deg, bits)
        else:
            entry["evaluation"] = "not computable: the value involves tet4(pi) (an integer N under H)"
        out[name] = entry
    return out


def _evaluate_formal(data: dict[str, Any], points: Sequence[tuple[int, int, int, int, int]], a_deg: int,
                     k_deg: int, bits: int) -> dict[str, Any]:
    """Method 1: substitute interval values into the exact polynomial.  Method 2: direct determinant with exp."""
    old = iv.prec
    iv.prec = bits
    try:
        p = iv.pi
        lam = iv.log(p)
        w2 = iv.exp(p * lam)
        w3 = iv.exp(w2 * lam)
        sym = data["symbols"]
        poly = sp.Poly(data["expr"], sym["p"], sym["l"], sym["w2"], sym["w3"], extension=sp.I)
        total = iv.mpc(0)
        for (e_p, e_l, e_2, e_3), coeff in poly.terms():
            re, im = sp.re(coeff), sp.im(coeff)
            c = iv.mpc(iv.mpf(int(re.p)) / int(re.q), iv.mpf(int(im.p)) / int(im.q))
            total = total + c * p**e_p * lam**e_l * w2**e_2 * w3**e_3
        rows = []
        for m0, m1, m2, m3, _ in points:
            zeta = iv.mpc(lam * (m1 + m2 * p + m3 * w2), m0 * p)
            e = iv.exp(zeta)
            rows.append([zeta**a * e**k for k in range(k_deg) for a in range(a_deg)])
        direct = _iv_det(rows)
        lo1, hi1 = _abs_sq_bounds(total)
        lo2, hi2 = _abs_sq_bounds(direct)
        diff_lo = _abs_sq_bounds(total - direct)[0]
        re_lo, re_hi = _ends(total.real)
        return {
            "abs_value": _sqrt_str(lo1, 25),
            "nonzero_certified": lo1 > 0 and lo2 > 0,
            "two_methods_overlap": diff_lo == 0 and max(lo1, lo2) <= min(hi1, hi2),
            "real_part": _frac_to_str(re_lo, 25),
            "log2_width_method_1": None if hi1 == lo1 else round(_log10(hi1 - lo1) / math.log10(2), 1),
        }
    finally:
        iv.prec = old


def generator_count_under_h() -> dict[str, Any]:
    """What H changes: one generator of the field, nothing else."""
    return {
        "points": 5,
        "generators_without_H": ["pi", "L", "w2", "w3", "w4"],
        "generators_under_H": ["pi", "L", "w2", "w3"],
        "trdeg_upper_bound_without_H": 5,
        "trdeg_upper_bound_under_H": 4,
        "schanuel_lower_bound_if_rank_5": 5,
        "predimension_under_H": -1,
        "proved_lower_bound": 1,
        "remark": "H does not force transcendence degree <= 3; Q(pi, L, w2, w3) has at most 4 with or without H",
    }


# =============================================================================================
# 7. Hypothesis audit of the published theorems, and the Stage B gate
# =============================================================================================
@dataclass(frozen=True)
class TheoremAudit:
    """One published statement, the shape of its hypothesis, and how the tower meets it."""

    name: str
    needs: str
    shape_ok: Callable[[int, int], bool]
    needs_algebraic_values: bool
    needs_technical_hypothesis: bool
    conclusion: str
    tower_verdict: str


THEOREM_AUDITS: tuple[TheoremAudit, ...] = (
    TheoremAudit(
        "Hermite-Lindemann / Lindemann-Weierstrass", "algebraic points", lambda d, ell: True, True, False,
        "exp of a nonzero algebraic number is transcendental",
        "applies to no tower point: none of L, pi*L, w2*L, w3*L is known to be algebraic; gives pi transcendental"),
    TheoremAudit(
        "Gel'fond-Schneider / Baker", "logarithms of algebraic numbers", lambda d, ell: True, True, False,
        "linear independence over the algebraic numbers",
        "only i*pi (and ln N under H) are logarithms of algebraic numbers; no tower content"),
    TheoremAudit(
        "Six exponentials", "d x l grid, d*l > d + l, conclusion: one exp(x_i y_j) is transcendental",
        six_exponentials, False, False, "one of the d*l exponentials is transcendental",
        "the tower is 1 x 5; and pi is transcendental already, so the conclusion is empty"),
    TheoremAudit(
        "Tijdeman / Brownawell / Waldschmidt, two independent exponentials", "d x l grid, d*l >= 2(d + l)",
        small_degree_line1, False, False, "trdeg Q(exp(x_i y_j)) >= 2",
        "no 2 x 2 grid in the tower lattice"),
    TheoremAudit(
        "Tijdeman 1971, x adjoined", "d x l grid, d*l >= d + 2l", small_degree_line2, False, False,
        "trdeg Q(x_i, exp(x_i y_j)) >= 2", "no 2 x 2 grid in the tower lattice"),
    TheoremAudit(
        "Tijdeman 1971, x and y adjoined", "d x l grid, d*l > d + l", small_degree_line3, False, False,
        "trdeg Q(x_i, y_j, exp(x_i y_j)) >= 2", "no 2 x 2 grid in the tower lattice"),
    TheoremAudit(
        "Brownawell-Waldschmidt 1973/74", "2 x 2 grid and two algebraic exponentials in one line",
        lambda d, ell: d == 2 and ell == 2, True, False, "trdeg Q(x_i, y_j, exp(x_i y_j)) >= 2",
        "needs a 2 x 2 grid; the algebraic values available under H are -1 and N, and they give a statement "
        "about i*pi and ln N that holds for every integer N"),
    TheoremAudit(
        "Diaz 1989 (large transcendence degree)", "d x l grid, d*l > d + l, technical hypothesis on x and on y",
        six_exponentials, False, True, "trdeg >= floor(d*l/(d + l)) and variants",
        "no grid; the technical hypothesis (a measure of linear independence) is not available for 1, pi, pi^pi, "
        "whose linear independence is itself open"),
    TheoremAudit(
        "Waldschmidt's linear subgroup theorem", "points with algebraic coordinates and algebraic exponentials",
        lambda d, ell: True, True, False, "the subgroup lies in a rational subspace",
        "the tower points (u, e^u) have neither coordinate algebraic"),
    TheoremAudit(
        "Nesterenko 1996", "the numbers pi, e^pi, Gamma(1/4)", lambda d, ell: True, False, False,
        "pi, e^pi, Gamma(1/4) are algebraically independent",
        "e^pi is not in the tower field; any grid that brings it in is settled by this theorem, not by the tower"),
)


def theorem_audit_report(tower_shape: tuple[int, int] = (1, 5)) -> list[dict[str, Any]]:
    d, ell = tower_shape
    rows = []
    for a in THEOREM_AUDITS:
        grid_needed = "grid" in a.needs
        rows.append({
            "theorem": a.name,
            "needs": a.needs,
            "shape_hypothesis_met_by_1x5": bool(a.shape_ok(d, ell)) if grid_needed else None,
            "needs_algebraic_values": a.needs_algebraic_values,
            "needs_technical_hypothesis": a.needs_technical_hypothesis,
            "conclusion": a.conclusion,
            "on_the_tower": a.tower_verdict,
        })
    return rows


NEAREST_PROVED_NEIGHBOURS: tuple[dict[str, Any], ...] = (
    {
        "x": ("1", "pi"), "y": ("L", "pi*L", "pi^2*L"), "line": "x and y adjoined, 2 x 3",
        "statement": "trdeg Q(pi, ln pi, pi^pi, pi^(pi^2), pi^(pi^3)) >= 2",
        "independence": "1, pi and 1, pi, pi^2 are Q-independent because pi is transcendental",
        "unconditional": True,
    },
    {
        "x": ("1", "pi", "pi^2"), "y": ("L", "pi*L", "pi^2*L"), "line": "x adjoined, 3 x 3",
        "statement": "trdeg Q(pi, pi^pi, pi^(pi^2), pi^(pi^3), pi^(pi^4)) >= 2",
        "independence": "pi is transcendental",
        "unconditional": True,
    },
    {
        "x": ("1", "pi"), "y": ("L", "pi*L"), "line": "Brownawell-Waldschmidt, 2 x 2",
        "statement": "if pi^pi and pi^(pi^2) are both algebraic, then pi and ln pi are algebraically independent",
        "independence": "pi is irrational",
        "unconditional": True,
    },
    {
        "x": ("1", "pi"), "y": ("L", "pi*L", "w2*L"), "line": "x and y adjoined, 2 x 3",
        "statement": "trdeg Q(pi, ln pi, pi^pi, tet3(pi), pi^(pi^2), w2^w2) >= 2",
        "independence": "needs 1, pi, pi^pi Q-independent, which is open",
        "unconditional": False,
    },
    {
        "x": ("i*pi", "L", "pi*L"), "y": ("1", "pi", "i*pi/L"), "line": "x and y adjoined, 3 x 3 (the brief's grid)",
        "statement": "trdeg Q(i, pi, ln pi, pi^pi, e^(i pi^2), pi^(pi^2), e^(pi^2/ln pi)) >= 2",
        "independence": "real against non-real, and pi irrational",
        "unconditional": True,
    },
    {
        "x": ("1", "i"), "y": ("i*pi", "L", "pi*L"), "line": "x and y adjoined, 2 x 3 (the brief's {1, i, pi} idea)",
        "statement": "trdeg Q(i, pi, ln pi, pi^pi, e^pi, pi^i, pi^(i pi)) >= 2, already implied by Nesterenko",
        "independence": "real against non-real, and pi irrational",
        "unconditional": True,
    },
)


def neighbour_report() -> list[dict[str, Any]]:
    rows = []
    for nb in NEAREST_PROVED_NEIGHBOURS:
        g = grid_report(nb["x"], nb["y"])
        rows.append({
            "x": list(nb["x"]), "y": list(nb["y"]), "shape": [g.d, g.ell], "line": nb["line"],
            "statement": nb["statement"], "independence": nb["independence"], "unconditional": nb["unconditional"],
            "tower_values": list(g.tower_values),
            "extra_exponentials": list(g.extra),
            "only_tower_values": g.extra_count == 0,
        })
    return rows


BASE_FREE_STATEMENTS: tuple[dict[str, Any], ...] = (
    {
        "statement": "Theorem 3.1 (no 2 x 2 grid in the free lattice)",
        "depends_on_the_base_through": "nothing: it is a statement about the free ring",
        "holds_for_every_base": True,
    },
    {
        "statement": "exponent count of Section 4 (Propositions 5.1 and 5.3 of the note)",
        "depends_on_the_base_through": "the shape (d0, d1, rank) only",
        "holds_for_every_base": True,
    },
    {
        "statement": "nearest proved neighbours (Proposition 4.1 of the note)",
        "depends_on_the_base_through": "the base is transcendental",
        "holds_for_every_base": "every transcendental base c > 1",
    },
    {
        "statement": "rank of the lattice is at least 4 (Lemma 1.1 of the note)",
        "depends_on_the_base_through": "the base is a non-integer real > 1",
        "holds_for_every_base": "every non-integer real base > 1, in particular every fourth super-root",
    },
)


@dataclass(frozen=True)
class MechanismOutcome:
    """Stage B outcome of one candidate mechanism for refuting H."""

    mechanism: str
    sound: bool
    separates_pi_from_anisotropic_model: bool
    separates_pi_from_true_exp_at_super_root: bool
    holds_in_ordered_barrier_model: bool
    trdeg_proved: int
    trdeg_needed: int
    reward: float
    status: str
    reason: str


def stage_b_gate(decoy_summary: dict[str, Any] | None = None) -> list[MechanismOutcome]:
    """-inf: unsound, or satisfied by a decoy for which tet4 is an integer.  0: sound, no power on H."""
    summary = decoy_summary if decoy_summary is not None else decoy_cr_report()
    all_violate = summary["anisotropic_model_violates_schwarz"] == summary["decoys"]
    all_lose_euler = summary["true_exp_decoys_broken"] == summary["decoys"]
    no_real_violation = summary["real_grid_control_violations"] == 0
    best = tower_shape_table()["largest_trdeg_bound"]
    return [
        MechanismOutcome(
            "five independent logarithms, hence the subgroup or large-degree theorem, hence trdeg >= 2",
            False, False, False, True, 1, 5, float("-inf"), "KILLED_HYPOTHESIS_SHAPE",
            "independence of points on one line is not a hypothesis of these theorems; they need a d x l grid "
            "with d, l >= 2, or algebraic points; the inference also treats pi and every super-root alike"),
        MechanismOutcome(
            "Laurent determinant on real tower points only, with a Liouville-type lower bound",
            True, False, False, True, 1, 5, float("-inf"), "KILLED_BY_ANISOTROPIC_DECOY",
            "on real points E_b = exp, so the analytic and the arithmetic data at a super-root t_N are those of "
            f"the method; real-grid control violations: {summary['real_grid_control_violations']}"),
        MechanismOutcome(
            "Laurent determinant on the mixed lattice, Schwarz lemma, Liouville inequality",
            True, bool(all_violate and no_real_violation), bool(all_lose_euler), False, 1, 5, 0.0,
            "SOUND_NO_POWER",
            "both decoys fail a step, as they must; the contradiction needs transcendence degree 0, so the "
            "output is Lindemann's theorem"),
        MechanismOutcome(
            "auxiliary function on the mixed lattice, Philippon's criterion",
            True, bool(all_violate and no_real_violation), bool(all_lose_euler), False, int(best), 5, 0.0,
            "SOUND_NO_POWER",
            "the exponent of a 1 x r configuration is below 2 for every r, also in the conjectural optimum of "
            "the method; a degree bound refutes H only at 5 on five points"),
        MechanismOutcome(
            "Brownawell-Waldschmidt with the algebraic values -1 and N supplied by H",
            True, False, False, True, 2, 5, 0.0, "SOUND_NO_TOWER_CONTENT",
            "the statement concerns i*pi and ln N and is true for every integer N >= 2; every bound "
            "trdeg >= dim - 1 holds in the ordered barrier model, where tet4 is an integer"),
    ]


# =============================================================================================
# 8. Snapshot
# =============================================================================================
def _mechanism_json(m: MechanismOutcome) -> dict[str, Any]:
    d = asdict(m)
    d["reward"] = "-inf" if m.reward == float("-inf") else m.reward
    return d


def build_snapshot(quick: bool = False) -> dict[str, Any]:
    t0 = time.time()
    decoys = decoy_cr_report()
    gate = stage_b_gate(decoys)
    idents = unit_cell_identities()
    snap: dict[str, Any] = {
        "agent": "fable52-r4-double-lock-laurent-004",
        "model": "claude-fable-5-2",
        "round": 4,
        "updated_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        "generated_by": "python -m prm_search.double_lock_laurent_probe --write-snapshot",
        "note": "curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md",
        "evidence_class": "certified computation (enclosures, bounded relation exclusion, orders of vanishing, "
                          "decoy tests); LLM-audited (unrefereed) for the proofs in the note",
        "verdict": "OBSTRUCTION, not a reduction. The tower lattice has Q-rank >= 4, but it is a 1 x 5 "
                   "configuration with no 2 x 2 product grid. Every one-variable theorem audited that gives "
                   "transcendence degree 2 needs such a grid or algebraic points (several-variable statements "
                   "were not audited). The exponent count of the method stays below 2 for every rank, so it "
                   "proves transcendence degree 1 only; a degree bound refutes H only at 5 on five points.",
        "headline": [
            "rank_Q(Sigma) >= 4 is proved (Lean lemma dim_span_superroot_ge_three plus one imaginary point). "
            "It is not a hypothesis of any transcendence-degree theorem audited here.",
            "trdeg Q(pi, ln pi, pi^pi, tet3 pi) >= 2 is NOT obtained, with or without H. The proved lower "
            "bound is 1.",
            "H does not force trdeg <= 3. It removes one generator: 5 points, 4 generators, predimension -1.",
            f"Free tower ring: {enumerate_atom_grids(2)['grids_with_only_tower_values']} of the atom grids "
            "with d, l >= 2 use tower values only; every one needs an exponential whose exponent leaves the "
            "lattice.",
            "Exponent count on G_a x G_m with rank r points: 2r/(r+1) (Schneider) and (2r+1)/(r+1) (Gel'fond), "
            "both below 2. Laurent determinant: 4r/(3r+1), below 4/3.",
            f"Holomorphy enters through the order of vanishing: 6 for exp against 4 for the anisotropic model "
            f"on the unit cell, coefficient {idents['four_point_c4']}.",
            f"O3: the anisotropic model violates the order-6 Schwarz inequality at "
            f"{decoys['anisotropic_model_violates_schwarz']} of {decoys['decoys']} decoys; on real points only, "
            f"at {decoys['real_grid_control_violations']}. The true exponential at a decoy loses exp(i t) = -1 "
            f"at {decoys['true_exp_loses_euler_identity']} of {decoys['decoys']}.",
        ],
        "stage_b_reward_of_the_route": max((m.reward for m in gate if m.reward != float("-inf")), default=0.0),
        "tower_constants": tower_constants_report(),
        "rank_audit": {"facts": list(RANK_FACTS), "bounded_relation_exclusion": bounded_relation_exclusion()},
        "product_grids": {
            "atom_enumeration": enumerate_atom_grids(2 if quick else 3),
            "free_lattice_check": free_grid_exhaustive_check(random_trials=60 if quick else 300),
            "nearest_proved_neighbours": neighbour_report(),
        },
        "theorem_audit": theorem_audit_report(),
        "o3_base_free_statements": {
            "rows": list(BASE_FREE_STATEMENTS),
            "consequence": "none of these statements separates pi from a base c with tet4(c) an integer, so "
                           "none carries information about H; a super-root t_N is transcendental under "
                           "Schanuel's conjecture, and unconditionally that is open",
        },
        "exponent_count": {
            "benchmarks": benchmark_table(),
            "tower_shapes": tower_shape_table(),
            "laurent_determinant": determinant_table(),
        },
        "holomorphy": {
            "unit_cell_identities": idents,
            "exact_orders": order_table(),
            "at_pi": cr_defect_at_pi(),
            "laurent_bound_at_dilation_1": laurent_bound_table(),
            "decoys": decoys,
            "resolution_law": resolution_law(),
        },
        "arithmetic_side": {
            "formal_determinants": formal_determinant_report(),
            "what_H_changes": generator_count_under_h(),
        },
        "stage_b_gate": [_mechanism_json(m) for m in gate],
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
    parser.add_argument("--quick", action="store_true", help="smaller enumerations")
    parser.add_argument("--write-snapshot", action="store_true")
    args = parser.parse_args(argv)
    snap = build_snapshot(args.quick)
    if args.write_snapshot:
        SNAPSHOT_PATH.parent.mkdir(parents=True, exist_ok=True)
        SNAPSHOT_PATH.write_text(compact_json(snap) + "\n", encoding="utf-8")
        print(f"wrote {SNAPSHOT_PATH}")
    rel = snap["rank_audit"]["bounded_relation_exclusion"]
    print(f"relations among 1, pi, pi^pi, tet3(pi): none with max|m_i| <= 10^{rel['log10_certified_bound_M']}")
    grids = snap["product_grids"]["atom_enumeration"]
    print(f"atom grids with d, l >= 2: {grids['grids_checked']}, using tower values only: "
          f"{grids['grids_with_only_tower_values']}, minimum of extra exponentials: "
          f"{grids['min_extra_exponentials']}")
    print(f"benchmarks all pass: {snap['exponent_count']['benchmarks']['all_pass']}; largest tower exponent "
          f"{snap['exponent_count']['tower_shapes']['largest_exponent']}; largest trdeg bound "
          f"{snap['exponent_count']['tower_shapes']['largest_trdeg_bound']}")
    dec = snap["holomorphy"]["decoys"]
    print(f"decoys: anisotropic model violates Schwarz at {dec['anisotropic_model_violates_schwarz']}/"
          f"{dec['decoys']}, real-grid control {dec['real_grid_control_violations']}, true exp loses Euler at "
          f"{dec['true_exp_loses_euler_identity']}/{dec['decoys']}")
    for m in snap["stage_b_gate"]:
        print(f"gate [{m['status']}] reward {m['reward']}: {m['mechanism']}")
    print(f"total {snap['total_seconds']} s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
