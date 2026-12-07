"""Round 9 Line 2 scratch: predimension of Q-subspaces W of V4 in three worlds.

Worlds (tower configuration x = (i*p, l, p*l, a*l, b*l), w = (-1, p, a, b, c)):
  G  : p, l, a, b, c algebraically independent (the configuration forced by the Round 2 reduction R)
  M1 : p, l, a, b independent, c = N               (Lock-1 model of R8.2)
  M2 : l, a independent, p = N/a - a, b = N/a, c = N (degenerate model, x4 = x2 + x3)

trdeg Q(W u E W) = rank of the Jacobian of {v.x, dlog E(v)} over a basis v of W, with
respect to the free variables of the world.  The rank is evaluated EXACTLY over Q(i) at random
rational points.  Rank at a point is a certified LOWER bound on the generic rank; it equals the
generic rank outside a proper Zariski-closed set, so two random points are used and the max
taken (Schwartz-Zippel; equality with the generic rank is not certified).
dim W is the Q-rank of the image of the coefficient vectors (in M2, x4 = x2 + x3).
"""

from __future__ import annotations

import itertools
import random
import sys
from fractions import Fraction

import sympy as sp

N = 7
I = sp.I
p, l, a, b, c = sp.symbols("p l a b c")


def world(name):
    if name == "G":
        free = [p, l, a, b, c]
        sub = {}
    elif name == "M1":
        free = [p, l, a, b]
        sub = {c: sp.Integer(N)}
    elif name == "M2":
        free = [l, a]
        sub = {p: sp.Integer(N) / a - a, b: sp.Integer(N) / a, c: sp.Integer(N)}
    else:
        raise ValueError(name)
    x = [I * p, l, p * l, a * l, b * l]
    w = [sp.Integer(-1), p, a, b, c]
    x = [sp.simplify(e.subs(sub)) for e in x]
    w = [sp.simplify(e.subs(sub)) for e in w]
    # dlog w_j as a row of partial derivatives (w0 = -1 contributes 0)
    dx = [[sp.diff(e, v) for v in free] for e in x]
    dlw = [[(sp.diff(e, v) / e if e.free_symbols else sp.Integer(0)) for v in free] for e in w]
    return free, x, w, dx, dlw


WORLDS = {n: world(n) for n in ("G", "M1", "M2")}


def coeff_dim(vectors, name):
    """Q-dimension of span of sum v_j x_j in the given world."""
    rows = []
    for v in vectors:
        v = list(v)
        if name == "M2":  # x4 = x2 + x3 ; x0..x3 independent
            v = [v[0], v[1], v[2] + v[4], v[3] + v[4]]
        rows.append([Fraction(t) for t in v])
    if not rows:
        return 0
    return sp.Matrix(rows).rank()


class GQ:
    """Exact Gaussian rational re + i*im."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=Fraction(0)):
        self.re, self.im = Fraction(re), Fraction(im)

    def __add__(s, o):
        return GQ(s.re + o.re, s.im + o.im)

    def __sub__(s, o):
        return GQ(s.re - o.re, s.im - o.im)

    def __mul__(s, o):
        return GQ(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)

    def inv(s):
        d = s.re * s.re + s.im * s.im
        return GQ(s.re / d, -s.im / d)

    def iszero(s):
        return s.re == 0 and s.im == 0


def to_gq(e):
    e = sp.nsimplify(sp.expand(e), rational=True) if False else sp.expand(e)
    re_, im_ = e.as_real_imag()
    re_, im_ = sp.Rational(re_), sp.Rational(im_)
    return GQ(Fraction(int(re_.p), int(re_.q)), Fraction(int(im_.p), int(im_.q)))


def rank_gq(rows):
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if not rows[i][col].iszero()), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = rows[rk][col].inv()
        for i in range(len(rows)):
            if i != rk and not rows[i][col].iszero():
                f = rows[i][col] * inv
                rows[i] = [rows[i][k] - f * rows[rk][k] for k in range(ncol)]
        rk += 1
    return rk


_PT_CACHE = {}


def eval_world(name, s):
    key = (name, s)
    if key not in _PT_CACHE:
        free, x, w, dx, dlw = WORLDS[name]
        rng = random.Random(7919 * s + 17)
        pt = {v: sp.Rational(rng.randint(2, 997), rng.randint(2, 997)) for v in free}
        DX = [[to_gq(sp.sympify(e).subs(pt)) for e in row] for row in dx]
        DL = [[to_gq(sp.sympify(e).subs(pt)) for e in row] for row in dlw]
        _PT_CACHE[key] = (DX, DL, len(free))
    return _PT_CACHE[key]


def trdeg(vectors, name, seeds=(1, 2)):
    best = 0
    for s in seeds:
        DX, DL, nf = eval_world(name, s)
        rows = []
        for vec in vectors:
            r1 = [GQ(0) for _ in range(nf)]
            r2 = [GQ(0) for _ in range(nf)]
            for j in range(5):
                if vec[j]:
                    cj = GQ(vec[j])
                    for k in range(nf):
                        r1[k] = r1[k] + cj * DX[j][k]
                        r2[k] = r2[k] + cj * DL[j][k]
            rows += [r1, r2]
        if not rows:
            return 0
        best = max(best, rank_gq(rows))
    return best


def delta(vectors, name):
    return trdeg(vectors, name) - coeff_dim(vectors, name), coeff_dim(vectors, name)


def basis_reduce(vectors):
    """Return a Q-basis (as integer tuples) of the coefficient span, or None if dependent."""
    M = sp.Matrix([list(v) for v in vectors])
    if M.rank() < len(vectors):
        return None
    return vectors


E = [tuple(1 if i == j else 0 for i in range(5)) for j in range(5)]
FLAG = {f"V{k}": E[: k + 1] for k in range(5)}


def canon_lines():
    seen = set()
    out = []
    for v in itertools.product((-1, 0, 1), repeat=5):
        if not any(v):
            continue
        first = next(t for t in v if t)
        vv = tuple(t * first for t in v)
        if vv not in seen:
            seen.add(vv)
            out.append(vv)
    return out


def rref_key(vectors):
    M = sp.Matrix([list(v) for v in vectors]).rref()[0]
    return tuple(tuple(M.row(i)) for i in range(M.rows) if any(M.row(i)))


def main():
    print("Flag subspaces:")
    for k, vs in FLAG.items():
        print(" ", k, {n: delta(vs, n) for n in WORLDS})
    lines = canon_lines()
    rng = random.Random(42)
    subspaces = {}
    for vs in FLAG.values():
        subspaces[rref_key(vs)] = vs
    for r in range(1, 5):
        for comb in itertools.combinations(E, r):
            subspaces[rref_key(comb)] = list(comb)
    for v in lines:
        subspaces[rref_key([v])] = [v]
    pairs = list(itertools.combinations(lines, 2))
    for comb in pairs:
        if basis_reduce(list(comb)) is not None:
            subspaces[rref_key(comb)] = list(comb)
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1500):
        r = rng.choice((3, 4))
        comb = rng.sample(lines, r)
        if basis_reduce(comb) is not None:
            subspaces[rref_key(comb)] = comb
    print("subspaces tested:", len(subspaces))
    v3 = sp.Matrix([list(e) for e in E[:4]])
    flag_keys = {rref_key(vs) for vs in FLAG.values()}
    stats = {"G_neg": 0, "G_zero_nonflag": [], "M1_neg_nonV4": 0, "M1_drop": [], "M1_drop_M2_hold": []}
    for key, vs in subspaces.items():
        dG, dimG = delta(vs, "G")
        if dG < 0:
            stats["G_neg"] += 1
        if dG == 0 and key not in flag_keys:
            stats["G_zero_nonflag"].append(vs)
        dM1, _ = delta(vs, "M1")
        inside_v3 = all(v[4] == 0 for v in vs)
        if dimG == 5:
            pass
        elif dM1 < 0:
            stats["M1_neg_nonV4"] += 1
        if dM1 < dG:  # atom delta(W) >= delta_G(W) is R-implied and fails in M1
            stats["M1_drop"].append((vs, dG, dM1, inside_v3))
            dM2, _ = delta(vs, "M2")
            if dM2 >= dG:
                stats["M1_drop_M2_hold"].append((vs, dG, dM2))
    print("delta_G < 0 count:", stats["G_neg"])
    print("delta_G == 0 outside flag:", stats["G_zero_nonflag"][:10], len(stats["G_zero_nonflag"]))
    print("delta_M1 < 0 for W != V4:", stats["M1_neg_nonV4"])
    print("atoms failing in M1 (delta_M1 < delta_G):", len(stats["M1_drop"]))
    print("  of which inside V3:", sum(1 for t in stats["M1_drop"] if t[3]))
    print("  examples:", [(t[0], t[1], t[2]) for t in stats["M1_drop"][:8]])
    print("atoms failing in M1 but holding in M2:", len(stats["M1_drop_M2_hold"]))
    print("  examples:", stats["M1_drop_M2_hold"][:8])


if __name__ == "__main__":
    main()
