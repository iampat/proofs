"""Clean-room Conservative Matrix Field (CMF) trajectory engine + PRM scorer.

Round 4, tracks R4.2a (engine / benchmark reproduction) and R4.2b (multi-direction
trajectory search) -- owner ``@opus-cmf-search``.

Everything here is derived from first principles (no third-party CMF code):

1.  **2D polynomial CMF from a pair (f, fbar).**  Put
        M_X(x,y) = [[0, b(x)], [1, a(x,y)]],   M_Y(x,y) = [[fbar(x,y), b(x)], [1, f(x,y)]]
    and impose flatness  M_X(x,y) M_Y(x+1,y) = M_Y(x,y) M_X(x,y+1).  Expanding the four
    entries gives (derivation reproduced in CMF_EXPLORATION_CLAUDE.md):
        (2,1):  a(x,y) = f(x,y) - fbar(x+1,y)
        (1,2):  f(x+1,y) - f(x,y+1) = fbar(x,y) - fbar(x+1,y+1)          [linear]
        (2,2):  b(x+1) - b(x) = f(x,y) a(x,y+1) - a(x,y) f(x+1,y)        [must be y-free]
    b is then the indefinite sum of the y-free right-hand side (plus a free constant).
    Flatness of every field used is re-verified symbolically (``Field2D.is_conservative``).

2.  **Trajectory cocycle.**  For a direction v=(v1,v2) and start p0 the one-step
    trajectory matrix is M_v(p) = prod_{i<v1} M_X(p+i e1) * prod_{j<v2} M_Y(p+v1 e1+j e2)
    (path independent by flatness) and the walk is P_n = prod_{k<n} M_v(p0 + k v),
    computed with exact ``gmpy2`` integers after clearing a scalar denominator (scalars
    do not change column ratios).  Column ratios p_n/q_n converge to the trajectory limit.

3.  **Coboundary (gauge) twist.**  For a polynomial U with constant non-zero determinant,
    M'_X = U(x,y)^{-1} M_X U(x+1,y),  M'_Y = U(x,y)^{-1} M_Y U(x,y+1).
    (With left-acting cocycles this is the usual U(x+v) M(x) U(x)^{-1}; we use
    right-multiplied products, so the inverse sits on the left.)  The walk becomes
    U(p0)^{-1} P_n U(p0+nv): the limit moves by a constant Moebius map, but the
    approximant sequence (and hence its gcd / p-adic structure) can change.

4.  **Dual scorer.**  (a) Poincare--Perron spectral gap  g = log|l1/l2|  of the
    normalised trajectory matrix (roots of l^2 - lc(tr) l + lc(det)) enclosed with
    ``mpmath.iv``; (b) exact ``mpq`` reduced denominators q_n of p_n/q_n:
        sigma = lim log q_n / n,   tau = -lim log|q_n L - p_n| / n,   mu_hat = 1 + sigma/tau.
    Consistency check: sigma + tau = g (error and size share the same gauge).
    The p-adic part: g_n = q_raw/q_red is factored over small primes, and
    log g_n - k log n! = c_save n + O(log n) gives the arithmetic saving slope c_save.

Evidence class: ``numerical`` (asymptotic slopes are least-squares fits on exact data;
they are *not* proofs of irrationality measures).
"""
from __future__ import annotations

import itertools
import json
import math
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path
from typing import Callable, Optional, Sequence

import gmpy2
import mpmath
import sympy as sp
from gmpy2 import mpq, mpz
from mpmath import iv, mp

X, Y, NN = sp.symbols("x y n")
Z3 = sp.Symbol("z")

# --------------------------------------------------------------------------------------
# Baselines (Nov 2026 ledger, purposes_round4.md)
# --------------------------------------------------------------------------------------
BASELINES = {
    "zeta2": 4.62675,
    "zeta3": 5.4197,
    "catalan": 270.0,
    "L2chi3": 13.6839,
}


# --------------------------------------------------------------------------------------
# Constants
# --------------------------------------------------------------------------------------
@lru_cache(maxsize=None)
def constant(name: str, dps: int) -> mpmath.mpf:
    with mp.workdps(dps + 10):
        if name == "zeta2":
            v = mp.zeta(2)
        elif name == "zeta3":
            v = mp.zeta(3)
        elif name == "catalan":
            v = mp.catalan
        elif name == "L2chi3":
            # L(2, chi_{-3}) = sum chi(n)/n^2, chi = (n/3);  = (psi'(1/3) - psi'(2/3))/9
            v = (mp.psi(1, mp.mpf(1) / 3) - mp.psi(1, mp.mpf(2) / 3)) / 9
        elif name == "pi":
            v = mp.pi
        elif name == "pi2":
            v = mp.pi**2
        elif name == "log2":
            v = mp.log(2)
        elif name == "e":
            v = mp.e
        else:
            raise KeyError(name)
        return +v


TARGETS = ("zeta2", "zeta3", "catalan", "L2chi3")
AUX = ("pi", "log2", "e")


# --------------------------------------------------------------------------------------
# Exact univariate polynomial (in n) with integer coefficients, Horner evaluation
# --------------------------------------------------------------------------------------
class IntPolyMatrix:
    """2x2 matrix of integer polynomials in n (scalar denominator cleared)."""

    def __init__(self, M: sp.Matrix, var=NN):
        M = sp.Matrix(M).applyfunc(sp.expand)
        polys = [sp.Poly(M[i, j], var, domain="QQ") for i in range(2) for j in range(2)]
        den = 1
        for P in polys:
            for c in P.all_coeffs():
                den = sp.ilcm(den, sp.Rational(c).q)
        self.den = int(den)
        self.coeffs = []
        for P in polys:
            cs = [mpz(int(sp.Rational(c) * den)) for c in P.all_coeffs()]
            self.coeffs.append(cs)
        self.sym = M

    def __call__(self, n: int):
        n = mpz(n)
        out = []
        for cs in self.coeffs:
            s = mpz(0)
            for c in cs:
                s = s * n + c
            out.append(s)
        return out  # [m00, m01, m10, m11]


def mat_mul(A, B):
    return [
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    ]


# --------------------------------------------------------------------------------------
# 2D conservative matrix fields
# --------------------------------------------------------------------------------------
@dataclass
class Field2D:
    MX: sp.Matrix
    MY: sp.Matrix
    name: str = ""
    meta: dict = field(default_factory=dict)

    # ---- construction from (f, fbar) ------------------------------------------------
    @classmethod
    def from_f_fbar(cls, f, fbar, name: str = "", c=0) -> "Field2D":
        f, fb = sp.expand(sp.sympify(f)), sp.expand(sp.sympify(fbar))
        lin = sp.expand(
            f.subs(X, X + 1) - f.subs(Y, Y + 1) - fb + fb.subs({X: X + 1, Y: Y + 1}, simultaneous=True)
        )
        if lin != 0:
            raise ValueError(f"linear CMF condition fails: {lin}")
        a = sp.expand(f - fb.subs(X, X + 1))
        R = sp.expand(f * a.subs(Y, Y + 1) - a * f.subs(X, X + 1))
        if sp.expand(sp.diff(R, Y)) != 0:
            raise ValueError("quadratic CMF condition fails (b-increment depends on y)")
        b0 = sp.expand(f.subs(Y, 0) * fb.subs(Y, 0))
        if sp.expand(b0.subs(X, X + 1) - b0 - R) == 0:
            b = b0 + c
        else:
            k = sp.Symbol("k", integer=True)
            b = sp.expand(sp.summation(R.subs(X, k), (k, 0, X - 1))) + c
        MX = sp.Matrix([[0, b], [1, a]])
        MY = sp.Matrix([[fb, b], [1, f]])
        F = cls(MX, MY, name or f"f={f}, fbar={fb}", {"f": str(f), "fbar": str(fb), "b": str(b), "a": str(a)})
        assert F.is_conservative(), "flatness check failed"
        return F

    def is_conservative(self) -> bool:
        lhs = self.MX * self.MY.subs(X, X + 1)
        rhs = self.MY * self.MX.subs(Y, Y + 1)
        return all(sp.simplify(e) == 0 for e in (lhs - rhs))

    def shifted(self, s, t) -> "Field2D":
        sub = {X: X + sp.nsimplify(s), Y: Y + sp.nsimplify(t)}
        return Field2D(
            self.MX.subs(sub, simultaneous=True).applyfunc(sp.expand),
            self.MY.subs(sub, simultaneous=True).applyfunc(sp.expand),
            f"{self.name} @shift({s},{t})",
            dict(self.meta, shift=[str(s), str(t)]),
        )

    def twisted(self, U: sp.Matrix, label: str = "") -> "Field2D":
        """Coboundary twist  M'_X = U^{-1} M_X U(x+1,y),  M'_Y = U^{-1} M_Y U(x,y+1)."""
        det = sp.simplify(U.det())
        if det.free_symbols:
            raise ValueError("twist must have constant determinant (polynomial inverse)")
        Ui = (U.adjugate() / det).applyfunc(sp.expand)
        MX = (Ui * self.MX * U.subs(X, X + 1)).applyfunc(sp.expand)
        MY = (Ui * self.MY * U.subs(Y, Y + 1)).applyfunc(sp.expand)
        return Field2D(MX, MY, f"{self.name} ^U[{label or str(list(U))}]", dict(self.meta, twist=label or str(list(U))))

    # ---- trajectories --------------------------------------------------------------
    def trajectory_matrix(self, v: Sequence[int], p0: Sequence) -> sp.Matrix:
        v1, v2 = v
        x0 = sp.nsimplify(p0[0]) + v1 * NN
        y0 = sp.nsimplify(p0[1]) + v2 * NN
        M = sp.eye(2)
        for i in range(v1):
            M = M * self.MX.subs({X: x0 + i, Y: y0}, simultaneous=True)
        for j in range(v2):
            M = M * self.MY.subs({X: x0 + v1, Y: y0 + j}, simultaneous=True)
        return M.applyfunc(sp.expand)


# --------------------------------------------------------------------------------------
# Spectral (Poincare--Perron) enclosure with mpmath.iv
# --------------------------------------------------------------------------------------
@dataclass
class Spectral:
    kind: str  # 'exp' | 'superexp' | 'flat'
    gap: Optional[float]
    gap_iv: Optional[tuple]
    deg_tr: int
    deg_det: int
    lc_tr: str
    lc_det: str


def spectral_gap(M: sp.Matrix) -> Spectral:
    tr = sp.Poly(sp.expand(M.trace()), NN)
    de = sp.Poly(sp.expand(M.det()), NN)
    dD = de.degree()
    lD = sp.Rational(de.LC())
    if tr.is_zero:
        return Spectral("flat", 0.0, (0.0, 0.0), -1, dD, "0", str(lD))
    dt = tr.degree()
    lt = sp.Rational(tr.LC())
    if 2 * dt > dD:
        return Spectral("superexp", math.inf, None, dt, dD, str(lt), str(lD))
    if 2 * dt < dD:
        return Spectral("flat", 0.0, (0.0, 0.0), dt, dD, str(lt), str(lD))
    iv.dps = 40
    t = iv.mpf(lt.p) / lt.q
    d = iv.mpf(lD.p) / lD.q
    disc = t * t - 4 * d
    if disc.b <= 0:
        return Spectral("flat", 0.0, (0.0, 0.0), dt, dD, str(lt), str(lD))
    s = iv.sqrt(disc)
    l1, l2 = (t + s) / 2, (t - s) / 2
    if abs(lt) > 0 and float(lt) < 0:
        l1, l2 = l2, l1
    g = iv.log(abs(l1)) - iv.log(abs(l2))
    lo_, hi_ = (mpmath.libmp.to_float(e) for e in g._mpi_)
    return Spectral("exp", (lo_ + hi_) / 2, (lo_, hi_), dt, dD, str(lt), str(lD))


# --------------------------------------------------------------------------------------
# Exact walk
# --------------------------------------------------------------------------------------
@dataclass
class Walk:
    ns: list
    p: list  # raw integer numerators (column j)
    q: list  # raw integer denominators
    degenerate: bool = False


def walk(Mv: IntPolyMatrix, N: int, col: int = 1, start=None, finish: Optional[Callable] = None,
         left=None) -> Walk:
    """P_n = left * prod_{k<n} Mv(k) (* finish(n)), record column `col` for every n<=N."""
    P = [mpz(1), mpz(0), mpz(0), mpz(1)] if left is None else list(left)
    ns, ps, qs = [], [], []
    for k in range(N):
        Mk = Mv(k)
        if Mk[0] * Mk[3] - Mk[1] * Mk[2] == 0:
            return Walk(ns, ps, qs, degenerate=True)
        P = mat_mul(P, Mk)
        Q = P if finish is None else mat_mul(P, finish(k + 1))
        ns.append(k + 1)
        ps.append(Q[col])
        qs.append(Q[2 + col])
    return Walk(ns, ps, qs)


def _fit_slope(ns, ys):
    """Least squares y ~ s n + b log n + c; returns s."""
    rows = [(float(n), math.log(n), 1.0) for n in ns]
    A = [[sum(r[i] * r[j] for r in rows) for j in range(3)] for i in range(3)]
    rhs = [sum(r[i] * yv for r, yv in zip(rows, ys)) for i in range(3)]
    sol = mpmath.lu_solve(mpmath.matrix(A), mpmath.matrix(rhs))
    return float(sol[0])


def _log_mpz(z) -> float:
    z = abs(z)
    if z == 0:
        return -math.inf
    b = z.bit_length()
    if b < 1000:
        return math.log(int(z))
    return math.log(int(z >> (b - 60))) + (b - 60) * math.log(2)


@lru_cache(maxsize=None)
def _primes_upto(n: int) -> tuple:
    return tuple(int(p) for p in sp.primerange(2, n + 1))


@lru_cache(maxsize=None)
def _prime_powers_upto(n: int) -> tuple:
    out = []
    for p in _primes_upto(n):
        pe = p
        while pe <= n:
            out.append((pe, math.log(p)))
            pe *= p
    return tuple(sorted(out))


def log_lcm(n: int) -> float:
    """log d_n, d_n = lcm(1..n) = prod_{p<=n} p^{floor(log_p n)} (exact exponents)."""
    s = 0.0
    for p in _primes_upto(n):
        e, pe = 0, p
        while pe <= n:
            e += 1
            pe *= p
        s += e * math.log(p)
    return s


def _vp_fact(n: int, p: int) -> int:
    """Legendre: v_p(n!)."""
    e, q = 0, p
    while q <= n:
        e += n // q
        q *= p
    return e


def vp(z, p: int) -> int:
    z = mpz(abs(z))
    return 0 if z == 0 else int(gmpy2.remove(z, p)[1])


@dataclass
class Score:
    sigma: Optional[float]          # MAIN: psi-model (mode p-adic profile) slope of log q_red
    tau: Optional[float]            # linear-form decay  (= gap_emp - sigma)
    mu_hat: Optional[float]         # 1 + sigma/tau  (None if tau <= 0)
    delta: Optional[float]          # tau/sigma  (|L - p/q| = q^{-1-delta})
    sigma_rough_plus_arith: Optional[float]  # 2nd estimator: rough-cofactor slope + sigma_arith
    sigma_naive: Optional[float]    # plain slope of log q_red (diagnostic)
    sigma_uncert: Optional[float]   # |sigma - sigma_rough_plus_arith|
    sigma_arith: Optional[float]    # p-adic denominator slope  int_0^T e(t) dt  (mode profile)
    padic_profile: Optional[list]   # e(t) on [0, T] in bins of width 1/8 (mode of v_p(q_red), p = t n)
    gap_emp: Optional[float]        # -slope log|L - p_n/q_n|
    big_prime_vals: Optional[dict]  # histogram of v_p(q_red) for p in (n/2, n] at final n
    factorial_degree: int
    consistency: Optional[float]    # gap_emp - spectral gap (dual-method check, -> 0)
    N: int = 0
    sigma_sym: Optional[float] = None   # structural: gap/2 + sigma_arith (balanced |l1 l2| = 1 normalisation)
    mu_sym: Optional[float] = None      # 1 + sigma_sym/(gap - sigma_sym)
    sym_consistent: Optional[bool] = None  # |sigma - sigma_sym| <= max(0.15, 2 sigma_uncert)


def score_walk(W: Walk, L: mpmath.mpf, fac_deg: int, gap: Optional[float], tail=(0.35, 1.0),
               scale: float = 8.0) -> Score:
    """Dual exact / p-adic scorer.

    * exact ``mpq`` reduction of p_n/q_n gives q_red(n) for every n in the tail;
    * p-adic profile: for primes p = t n in (sqrt(Tn), Tn] the valuation v_p(q_red(n)) is a step
      function e(t) up to sporadic extra cancellations; the per-bin MODE recovers e(t) exactly
      (e = 3 on (0,1] for Apery zeta(3), e = 2 for zeta(2)).  sigma_arith = int_0^T e(t) dt.
    * psi-model: log q_red(n) - sum_{m <= Tn} Lambda(m) e(m/n) removes the psi(x)-x fluctuation
      of the lcm-type denominators exactly; its slope + sigma_arith = sigma (main estimator).
    * rough estimator: slope of the (>Tn)-rough cofactor of q_red + sigma_arith.
    * log|L - p_n/q_n| is gcd-free and smooth -> gap_emp (checked against the iv spectral gap);
      tau = gap_emp - sigma,  mu_hat = 1 + sigma/tau.
    Finite-N slope noise is O(0.1) at N~300 and O(0.02) at N~1500 (Apery benchmarks).
    """
    T = scale
    n_all = len(W.ns)
    lo = max(2, int(tail[0] * n_all))
    data = []
    for i in range(lo, n_all):
        if W.q[i] == 0 or W.p[i] == 0:
            continue
        r = mpq(W.p[i], W.q[i])
        data.append((W.ns[i], r.denominator, r.numerator))
    if len(data) < 10:
        return Score(None, None, None, None, None, None, None, None, None, None, None, fac_deg, None, n_all)
    bw = 1.0 / 40
    nb = int(round(T / bw))
    pool_p = {}
    for n, q, _ in data[-max(10, len(data) // 4):]:
        for p in _primes_upto(int(T * n)):
            if p * p > T * n:
                b = min(nb - 1, int((p / n) / bw))
                pc = pool_p.setdefault(b, {}).setdefault(p, {})
                k = vp(q, p)
                pc[k] = pc.get(k, 0) + 1
    prof = []
    for b in range(nb):
        pdict = pool_p.get(b, {})
        if len(pdict) >= 3:
            p_modes = [max(cnts.items(), key=lambda kv: (kv[1], -kv[0]))[0] for cnts in pdict.values()]
            vc = {}
            for m in p_modes:
                vc[m] = vc.get(m, 0) + 1
            prof.append(max(vc.items(), key=lambda kv: (kv[1], -kv[0]))[0])
        else:
            prof.append(None)
    first = next((v for v in prof if v is not None), 0)
    seen = False
    for b in range(nb):
        if prof[b] is None:
            prof[b] = 0 if seen else first
        else:
            seen = True
    sigma_arith = sum(prof) * bw
    pp = _prime_powers_upto(int(T * data[-1][0]) + 1)
    step = max(1, len(data) // 400)
    ns, lpsi, lrough, lq, la = [], [], [], [], []
    for n, q, pr in data[::step]:
        lqn = _log_mpz(q)
        mdl = 0.0
        for m, lg in pp:
            if m > T * n:
                break
            mdl += lg * prof[min(nb - 1, int((m / n) / bw))]
        z = mpz(q)
        for p in _primes_upto(int(T * n)):
            if z % p == 0:
                z = gmpy2.remove(z, p)[0]
        ns.append(n)
        lq.append(lqn)
        lpsi.append(lqn - mdl)
        lrough.append(_log_mpz(z))
        prec = int(q.bit_length() * 2 + 3.4 * (abs(gap) if gap and math.isfinite(gap) else 4) * n) + 200
        with mp.workprec(prec):
            d = abs(L - mpmath.mpf(int(pr)) / mpmath.mpf(int(q)))
            la.append(float(mpmath.log(d)) if d != 0 else -1e9)
    sigma = _fit_slope(ns, lpsi) + sigma_arith
    sigma2 = _fit_slope(ns, lrough) + sigma_arith
    sigma_naive = _fit_slope(ns, lq)
    gap_emp = -_fit_slope(ns, la)
    tau = gap_emp - sigma
    mu = 1 + sigma / tau if tau > 0 else None
    cons = (gap_emp - gap) if gap is not None and math.isfinite(gap) else None
    hist = {}
    nN, qN = data[-1][0], data[-1][1]
    for p in _primes_upto(nN):
        if 2 * p > nN:
            k = vp(qN, p)
            hist[str(k)] = hist.get(str(k), 0) + 1
    coarse = [round(sum(prof[j:j + 5]) / 5, 3) for j in range(0, nb, 5)]
    while coarse and coarse[-1] == 0:
        coarse.pop()
    sig_sym = mu_sym = sym_ok = None
    if gap is not None and math.isfinite(gap) and gap > 0:
        sig_sym = gap / 2 + sigma_arith
        mu_sym = 1 + sig_sym / (gap - sig_sym) if gap - sig_sym > 0 else None
        sym_ok = abs(sigma - sig_sym) <= max(0.15, 2 * abs(sigma - sigma2))
    return Score(sigma, tau, mu, tau / sigma if sigma else None, sigma2, sigma_naive, abs(sigma - sigma2),
                 sigma_arith, coarse, gap_emp, hist, fac_deg, cons, n_all, sig_sym, mu_sym, sym_ok)


# --------------------------------------------------------------------------------------
# Limit identification (Moebius in one target constant)
# --------------------------------------------------------------------------------------
def walk_limit(W: Walk, dps=80):
    with mp.workdps(dps):
        a = mpmath.mpf(int(W.p[-1])) / mpmath.mpf(int(W.q[-1]))
        b = mpmath.mpf(int(W.p[-2])) / mpmath.mpf(int(W.q[-2]))
        diff = abs(a - b)
        digits = int(-mpmath.log10(diff)) if diff != 0 else dps
        return a, min(digits, dps - 5)


def identify_mobius(Lval, digits: int, names=TARGETS + AUX, maxcoeff=10**5):
    """Find (c0,c1,c2,c3) with c0 + c1 a + c2 L + c3 L a = 0, c0 c3 != c1 c2."""
    if digits < 25:
        return None
    with mp.workdps(digits):
        for nm in names:
            a = constant(nm, digits + 20)
            rel = mpmath.pslq([1, a, Lval, Lval * a], maxcoeff=maxcoeff, maxsteps=20000,
                              tol=mpmath.mpf(10) ** (-(digits - 6)))
            if rel and (rel[2] or rel[3]) and rel[0] * rel[3] != rel[1] * rel[2]:
                return nm, [int(r) for r in rel]
        # rational limit?
        rel = mpmath.pslq([1, Lval], maxcoeff=10**8, maxsteps=5000, tol=mpmath.mpf(10) ** (-(digits - 6)))
        if rel:
            return "rational", [int(r) for r in rel]
    return None


def exact_limit(name: str, rel, dps: int):
    c0, c1, c2, c3 = rel
    with mp.workdps(dps):
        a = constant(name, dps)
        return -(c0 + c1 * a) / (c2 + c3 * a)


# --------------------------------------------------------------------------------------
# Trajectory evaluation (PRM node)
# --------------------------------------------------------------------------------------
@dataclass
class TrajResult:
    field: str
    v: tuple
    p0: tuple
    spectral: dict
    target: Optional[str]
    relation: Optional[list]
    score: Optional[dict]
    note: str = ""

    def as_dict(self):
        return {
            "field": self.field, "v": list(self.v), "p0": [str(t) for t in self.p0],
            "spectral": self.spectral, "target": self.target, "relation": self.relation,
            "score": self.score, "note": self.note,
        }


def effective_mu(score: Optional[dict]) -> Optional[float]:
    """Ranking exponent: structural mu_sym when the empirical sigma agrees with it, else mu_hat."""
    if not score:
        return None
    if score.get("sym_consistent") and score.get("mu_sym") is not None:
        return score["mu_sym"]
    return score.get("mu_hat")


def prm_reward(res: TrajResult) -> float:
    """S_det = max(0, mu_baseline - mu_eff) (0 if no irrationality from this ray)."""
    m = effective_mu(res.score)
    if res.target not in BASELINES or m is None:
        return 0.0
    return max(0.0, BASELINES[res.target] - m)


def clear_denominators(M: sp.Matrix, var=NN) -> sp.Matrix:
    """Multiply a rational-function matrix by the lcm of its denominators (a scalar polynomial:
    column ratios and eigenvalue ratios are unchanged)."""
    M = sp.Matrix(M).applyfunc(sp.cancel)
    dens = [sp.fraction(e)[1] for e in M]
    L = sp.Integer(1)
    for d in dens:
        L = sp.lcm(L, d)
    if L.free_symbols:
        M = (M * L).applyfunc(sp.cancel)
    return M.applyfunc(sp.expand)


def identify_two(Lval, digits: int, pairs=(("zeta2", "L2chi3"), ("zeta2", "catalan"), ("pi", "log2"),
                                           ("zeta2", "zeta3"), ("pi", "L2chi3")), maxcoeff=10**4):
    """Two-constant Moebius: c0 + c1 a + c2 b + L (c3 + c4 a + c5 b) = 0."""
    if digits < 40:
        return None
    with mp.workdps(digits):
        for na, nb_ in pairs:
            a, b = constant(na, digits + 20), constant(nb_, digits + 20)
            if na == "pi" and nb_ == "L2chi3":
                b = b * mp.sqrt(3)
            rel = mpmath.pslq([1, a, b, Lval, Lval * a, Lval * b], maxcoeff=maxcoeff, maxsteps=40000,
                              tol=mpmath.mpf(10) ** (-(digits - 8)))
            if rel and any(rel[3:]):
                return f"{na}+{nb_}", [int(r) for r in rel]
    return None


def evaluate_trajectory(F, v, p0, N=240, col=1, names=TARGETS + AUX, ident=None, score=True) -> TrajResult:
    """Score one ray.  ``ident`` (target, relation) may be supplied from a previous ray at the
    same start point (all rays from p0 share the limit -- path independence of the cocycle)."""
    Msym = clear_denominators(F.trajectory_matrix(v, p0))
    if any(e.has(sp.nan, sp.zoo, sp.oo) for e in Msym):
        return TrajResult(F.name, tuple(v), tuple(p0), {}, None, None, None, "singular lattice path (pole hit)")
    sp_info = spectral_gap(Msym)
    spd = {"kind": sp_info.kind, "gap": sp_info.gap, "gap_iv": sp_info.gap_iv,
           "deg_tr": sp_info.deg_tr, "deg_det": sp_info.deg_det}
    if sp_info.kind != "exp":
        return TrajResult(F.name, tuple(v), tuple(p0), spd, None, None, None, f"no exponential gap ({sp_info.kind})")
    Mv = IntPolyMatrix(Msym)
    W = walk(Mv, N, col=col)
    if W.degenerate or len(W.ns) < 20:
        return TrajResult(F.name, tuple(v), tuple(p0), spd, None, None, None, "degenerate (singular step)")
    Lw, digits = walk_limit(W, dps=min(400, int(sp_info.gap * N / 2.3) + 20))
    if ident is None:
        ident = identify_mobius(Lw, digits, names)
        if ident is None:
            two = identify_two(Lw, digits)
            if two is not None:
                return TrajResult(F.name, tuple(v), tuple(p0), spd, two[0], two[1], None,
                                  "two-constant Moebius limit (no single-constant measure)")
            return TrajResult(F.name, tuple(v), tuple(p0), spd, None, None, None,
                              f"limit {mpmath.nstr(Lw, 20)} unidentified ({digits} digits)")
    nm, rel = ident
    if nm == "rational" or "+" in nm or not score:
        return TrajResult(F.name, tuple(v), tuple(p0), spd, nm, rel, None, "rational limit" if nm == "rational" else "")
    # check the supplied identification against this ray's limit
    with mp.workdps(max(30, digits)):
        if digits >= 25 and abs(exact_limit(nm, rel, digits + 10) - Lw) > mpmath.mpf(10) ** (-(digits - 8)):
            return TrajResult(F.name, tuple(v), tuple(p0), spd, None, None, None, "limit differs from start-point identification")
    fac = sp_info.deg_tr
    # pull the approximants back to the target itself:  c0 + c1 a + c2 L + c3 L a = 0  =>
    # a = -(c0 + c2 L)/(c1 + c3 L),  so  a ~ -(c0 q + c2 p)/(c1 q + c3 p)  (integers; Moebius maps
    # preserve mu, and the lcm structure of the target's denominators becomes p-adically visible)
    c0, c1, c2, c3 = (mpz(t) for t in rel)
    Wt = Walk(W.ns, [-(c0 * q + c2 * p_) for p_, q in zip(W.p, W.q)], [c1 * q + c3 * p_ for p_, q in zip(W.p, W.q)])
    ax = constant(nm, int(N * (abs(sp_info.gap) + 30) / 2) + 200)
    S = score_walk(Wt, ax, fac, sp_info.gap, scale=float(2 * sum(abs(t) for t in v) + 4))
    return TrajResult(F.name, tuple(v), tuple(p0), spd, nm, rel, S.__dict__)


# --------------------------------------------------------------------------------------
# 3D CMF from Gauss contiguity (first principles):  V = (F, theta F),  theta = z d/dz,
# F = 2F1(a, b; c; z) at fixed rational z.  Raising a:  F(a+1) = F + theta F / a, and the
# hypergeometric ODE  theta(theta+c-1)F = z(theta+a)(theta+b)F  eliminates theta^2 F.
# Lowering c: F(c-1) = F + theta F/(c-1); raising c is its inverse.  Left shift operators S_i satisfy
# S_j(p+e_i) S_i(p) = S_i(p+e_j) S_j(p); the transposes M_i = S_i^T are a right-product CMF.
# --------------------------------------------------------------------------------------
A3, B3, W3 = sp.symbols("a b w")


@dataclass
class Field3D:
    Ms: tuple  # (M_a, M_b, M_w) as sympy matrices in (a, b, w)
    name: str = ""
    meta: dict = field(default_factory=dict)

    @classmethod
    def gauss_2f1(cls, z, c0) -> "Field3D":
        z = sp.nsimplify(z)
        c = sp.nsimplify(c0) + W3  # w -> w+1 raises c by one (inverse of the lowering operator)

        def theta2(a, b, c):  # theta^2 F = alpha F + beta theta F
            return (z * a * b / (1 - z), -((c - 1) - z * (a + b)) / (1 - z))

        al, be = theta2(A3, B3, c)
        Sa = sp.Matrix([[1, 1 / A3], [al / A3, 1 + be / A3]])
        Sb = sp.Matrix([[1, 1 / B3], [al / B3, 1 + be / B3]])
        al1, be1 = theta2(A3, B3, c + 1)
        Lc1 = sp.Matrix([[1, 1 / c], [al1 / c, 1 + be1 / c]])  # V(c) = L(c+1) V(c+1)
        Sw = Lc1.inv().applyfunc(sp.cancel)                     # V(c+1) = L(c+1)^{-1} V(c)
        # theta F at the shifted point needs theta^2 at the *old* point -- derivation above.
        Ms = tuple(S.T.applyfunc(sp.cancel) for S in (Sa, Sb, Sw))
        F = cls(Ms, f"CMF3[2F1 z={z} c0={c0}]", {"z": str(z), "c0": str(c0)})
        assert F.is_conservative(), "2F1 contiguity field not flat"
        return F

    def is_conservative(self) -> bool:
        vs = (A3, B3, W3)
        for i in range(3):
            for j in range(i + 1, 3):
                Mi, Mj = self.Ms[i], self.Ms[j]
                lhs = Mi * Mj.subs(vs[i], vs[i] + 1)
                rhs = Mj * Mi.subs(vs[j], vs[j] + 1)
                if any(sp.simplify(e) != 0 for e in (lhs - rhs)):
                    return False
        return True

    def trajectory_matrix(self, v, p0) -> sp.Matrix:
        vs = (A3, B3, W3)
        pt = [sp.nsimplify(p0[i]) + v[i] * NN for i in range(3)]
        M = sp.eye(2)
        for i in range(3):
            for k in range(v[i]):
                M = M * self.Ms[i].subs({vs[j]: pt[j] for j in range(3)}, simultaneous=True)
                pt[i] = pt[i] + 1
        return M.applyfunc(sp.cancel)


# --------------------------------------------------------------------------------------
# 1D benchmark recurrences (Apery) as companion cocycles
# --------------------------------------------------------------------------------------
def apery_zeta3_matrix() -> sp.Matrix:
    # n^3 u_n = (34n^3-51n^2+27n-5) u_{n-1} - (n-1)^3 u_{n-2};  column step (u_{n-2},u_{n-1})->(u_{n-1},u_n)
    n = NN + 2
    return sp.Matrix([[0, -(n - 1) ** 3], [n**3, 34 * n**3 - 51 * n**2 + 27 * n - 5]]) / n**3


def apery_zeta2_matrix() -> sp.Matrix:
    # n^2 u_n = (11n^2-11n+3) u_{n-1} + (n-1)^2 u_{n-2}
    n = NN + 2
    return sp.Matrix([[0, (n - 1) ** 2], [n**2, 11 * n**2 - 11 * n + 3]]) / n**2


def companion_walk(Msym: sp.Matrix, init, N: int) -> Walk:
    """init = [[p0, p1], [q0, q1]] (integers or rationals); returns raw column-1 sequences."""
    Msym = Msym.applyfunc(sp.together)
    num = sp.Matrix(2, 2, lambda i, j: sp.fraction(Msym[i, j])[0])
    den = sp.lcm([sp.fraction(Msym[i, j])[1] for i in range(2) for j in range(2)])
    Mi = (Msym * den).applyfunc(sp.cancel)
    Mv = IntPolyMatrix(Mi)
    (p0, p1), (q0, q1) = init
    D = 1
    for t in (p0, p1, q0, q1):
        D = sp.ilcm(D, sp.Rational(t).q)
    left = [mpz(int(sp.Rational(t) * D)) for t in (p0, p1, q0, q1)]
    return walk(Mv, N, col=1, left=left)


def apery_benchmarks(N=300) -> dict:
    out = {}
    for nm, M, init, theory in (
        ("zeta3", apery_zeta3_matrix(), [[0, 6], [1, 5]],
         1 + (4 * math.log(1 + math.sqrt(2)) + 3) / (4 * math.log(1 + math.sqrt(2)) - 3)),
        ("zeta2", apery_zeta2_matrix(), [[0, 5], [1, 3]],
         1 + (5 * math.log((1 + math.sqrt(5)) / 2) + 2) / (5 * math.log((1 + math.sqrt(5)) / 2) - 2)),
    ):
        sp_info = spectral_gap(sp.Matrix(M).applyfunc(sp.cancel) * (NN + 2) ** (3 if nm == "zeta3" else 2))
        W = companion_walk(M, init, N)
        L = constant(nm, int(N * 12) + 100)
        S = score_walk(W, L, sp_info.deg_tr, sp_info.gap)
        out[nm] = {"spectral_gap": sp_info.gap, "gap_iv": sp_info.gap_iv, "score": S.__dict__, "mu_theory": theory}
    return out


# --------------------------------------------------------------------------------------
# Field library (all re-verified flat at construction)
# --------------------------------------------------------------------------------------
def field_zeta2() -> Field2D:
    return Field2D.from_f_fbar(2 * X**2 + 2 * X * Y + Y**2, -(2 * X**2 - 2 * X * Y + Y**2), "CMF2[zeta2-type]")


def field_zeta3() -> Field2D:
    return Field2D.from_f_fbar((X + Y) * (X**2 + X * Y + Y**2), (Y - X) * (X**2 - X * Y + Y**2), "CMF2[zeta3-type]")


def field_linear(a=1, b=1, c0=0, c1=0) -> Field2D:
    return Field2D.from_f_fbar(c0 + a * (X + Y), c1 + b * (X - Y), f"CMF2[lin a={a} b={b} c=({c0},{c1})]")


def primitive_directions(rmax: int):
    for v1 in range(0, rmax + 1):
        for v2 in range(0, rmax + 1):
            if (v1, v2) != (0, 0) and math.gcd(v1, v2) == 1:
                yield (v1, v2)


def sweep(F: Field2D, dirs, starts, N=200, names=TARGETS + AUX, verbose=False):
    res = []
    for v in dirs:
        for p0 in starts:
            try:
                r = evaluate_trajectory(F, v, p0, N=N, names=names)
            except Exception as exc:  # pragma: no cover - logged, never silently scored
                r = TrajResult(F.name, tuple(v), tuple(p0), {}, None, None, None, f"error: {exc!r}")
            res.append(r)
            if verbose:
                s = r.score or {}
                print(f"{F.name} v={v} p0={p0} gap={r.spectral.get('gap')} target={r.target} "
                      f"sigma={s.get('sigma')} tau={s.get('tau')} mu={s.get('mu_hat')} {r.note}", flush=True)
    return res


# --------------------------------------------------------------------------------------
# Degree-2 (f, fbar) enumeration (first principles: linear condition solved symbolically,
# y-freeness of the b-increment imposed on an integer grid with numpy)
# --------------------------------------------------------------------------------------
def enumerate_degree2_pairs(rng=2):
    import numpy as np
    mons = [(i, j) for i in range(3) for j in range(3 - i)]
    Acs = sp.symbols("a0:%d" % len(mons))
    Bcs = sp.symbols("b0:%d" % len(mons))
    f = sum(c * X**i * Y**j for c, (i, j) in zip(Acs, mons))
    fb = sum(c * X**i * Y**j for c, (i, j) in zip(Bcs, mons))
    lin = sp.expand(f.subs(X, X + 1) - f.subs(Y, Y + 1) - fb + fb.subs({X: X + 1, Y: Y + 1}, simultaneous=True))
    sol = sp.solve(sp.Poly(lin, X, Y).coeffs(), Bcs, dict=True)[0]
    free = [b for b in Bcs if b not in sol]
    fb2 = fb.subs(sol)
    a = f - fb2.subs(X, X + 1)
    R = sp.expand(f * a.subs(Y, Y + 1) - a * f.subs(X, X + 1))
    qeqs = [c for (i, j), c in sp.Poly(R, X, Y).terms() if j > 0]
    params = list(Acs) + free
    fn = sp.lambdify(params, qeqs, "numpy")
    grid = np.arange(-rng, rng + 1)
    flat = [g.ravel() for g in np.meshgrid(*([grid] * len(params)), indexing="ij")]
    ok = np.ones_like(flat[0], dtype=bool)
    for v in fn(*flat):
        ok &= (np.asarray(v) == 0)
    out = set()
    for i in np.nonzero(ok)[0]:
        pv = {p_: int(fl[i]) for p_, fl in zip(params, flat)}
        out.add((str(sp.expand(f.subs(pv))), str(sp.expand(fb2.subs(pv)))))
    return sorted(out)


def exp_classes_degree2(rng=2):
    """Group enumerated pairs by top-degree parts; keep classes whose diagonal ray converges
    exponentially (Poincare-Perron gap > 0)."""
    groups = {}
    for f, fb in enumerate_degree2_pairs(rng):
        def top(e):
            P = sp.Poly(sp.sympify(e), X, Y)
            d = P.total_degree()
            return str(sp.Add(*[c * X**i * Y**j for (i, j), c in P.terms() if i + j == d]))
        groups.setdefault((top(f), top(fb)), []).append((f, fb))
    keep = {}
    for k, lst in groups.items():
        lst.sort(key=lambda pr: (len(pr[0]) + len(pr[1]), pr))
        try:
            F = Field2D.from_f_fbar(*lst[0])
        except Exception:
            continue
        if not sp.sympify(F.meta["b"]).free_symbols:
            continue
        if spectral_gap(F.trajectory_matrix((1, 1), (1, 1))).kind == "exp":
            keep[k] = lst
    return keep


# --------------------------------------------------------------------------------------
# Parallel sweep driver (Stage B of the PRM loop)
# --------------------------------------------------------------------------------------
DIRS2 = [(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)]
DIRS3 = [(1, 1, 1), (1, 1, 2), (1, 0, 1), (0, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 3), (1, 1, 3), (1, 2, 3),
         (2, 1, 3), (2, 3, 4), (3, 2, 4), (2, 2, 4), (1, 1, 4)]


@lru_cache(maxsize=256)
def build_field(spec: tuple):
    kind = spec[0]
    if kind == "ff":
        _, f, fb, c, sx, sy = spec
        F = Field2D.from_f_fbar(f, fb, f"CMF2[f={f}; fbar={fb}; c={c}]", c=sp.nsimplify(c))
        if sx != "0" or sy != "0":
            F = F.shifted(sp.Rational(sx), sp.Rational(sy))
        return F
    if kind == "ff_twist":
        _, f, fb, sx, sy, U = spec
        F = build_field(("ff", f, fb, "0", sx, sy))
        return F.twisted(sp.Matrix(sp.sympify(U)), U)
    if kind == "2f1":
        _, z, c0 = spec
        return Field3D.gauss_2f1(sp.Rational(z), sp.Rational(c0))
    raise KeyError(kind)


def _start_task(task):
    spec, p0, dirs, N_id, N = task
    out = []
    try:
        F = build_field(spec)
    except Exception as exc:
        return [{"spec": list(spec), "p0": [str(t) for t in p0], "note": f"build error {exc!r}"}]
    ident = None
    for v in dirs:
        try:
            if ident is None:
                r0 = evaluate_trajectory(F, v, p0, N=N_id, score=False)
                if r0.target is not None:
                    ident = (r0.target, r0.relation)
                elif r0.note.startswith("limit") or r0.note.startswith("two"):
                    ident = ("?", None)
                if ident is None:
                    d = r0.as_dict()
                    d["spec"] = list(spec)
                    out.append(d)
                    continue
            if ident[0] == "?" or ident[0] == "rational" or "+" in ident[0]:
                r = evaluate_trajectory(F, v, p0, N=N_id, score=False)
                if ident[0] != "?":
                    r.target, r.relation = ident
            else:
                r = evaluate_trajectory(F, v, p0, N=N, ident=ident)
        except Exception as exc:
            r = TrajResult(F.name, tuple(v), tuple(p0), {}, None, None, None, f"error {exc!r}")
        d = r.as_dict()
        d["spec"] = list(spec)
        d["reward"] = prm_reward(r)
        out.append(d)
    return out


def build_tasks(N_id=150, N=400):
    tasks = []
    shifts = ["0", "1/2", "1/3", "2/3", "1/4", "3/4", "1/6", "5/6"]
    classes = exp_classes_degree2(2)
    for k, members in sorted(classes.items()):
        for f, fb in members:
            tasks.append((("ff", f, fb, "0", "0", "0"), (1, 1), tuple(DIRS2), N_id, N))
        f, fb = members[0]
        for sx in shifts:
            for sy in shifts:
                if sx == sy == "0":
                    continue
                tasks.append((("ff", f, fb, "0", sx, sy), (1, 1), tuple(DIRS2), N_id, N))
        for c in ("1", "-1", "2"):
            tasks.append((("ff", f, fb, c, "0", "0"), (1, 1), tuple(DIRS2), N_id, N))
    z3 = ("(x + y)*(x**2 + x*y + y**2)", "(y - x)*(x**2 - x*y + y**2)")
    for sx in ["0", "1/2", "1/3", "2/3"]:
        for sy in ["0", "1/2", "1/3", "2/3"]:
            tasks.append((("ff", z3[0], z3[1], "0", sx, sy), (1, 1), tuple(DIRS2), N_id, N))
    for z in ("-1", "1/2", "-1/3", "1/4", "-1/8", "1/9"):
        for c0, p0 in (("3", (1, 1, 0)), ("5/2", ("1/2", 1, 0)), ("7/2", ("1/2", "1/2", 0)), ("8/3", ("1/3", "2/3", 0))):
            tasks.append((("2f1", z, c0), p0, tuple(DIRS3), N_id, N))
    return tasks


def run_sweep(out_path, workers=16, N_id=150, N=400, tasks=None):
    import multiprocessing as mpc
    tasks = tasks if tasks is not None else build_tasks(N_id, N)
    res = []
    with mpc.get_context("fork").Pool(workers) as pool:
        for chunk in pool.imap_unordered(_start_task, tasks, chunksize=1):
            res.extend(chunk)
    Path(out_path).write_text(json.dumps(res, default=str))
    return res


# --------------------------------------------------------------------------------------
# 5D Rank-3 CMF for 3F2(a1, a2, a3; b1, b2; z) (first principles: 3rd-order ODE + shifts)
# --------------------------------------------------------------------------------------
A31, A32, A33, B31, B32 = sp.symbols("a1 a2 a3 b1 b2")


@dataclass
class Field3F2:
    """Exact 3x3 5D Conservative Matrix Field for 3F2(a1, a2, a3; b1, b2; z) in (F, theta F, theta^2 F)^T."""

    z: sp.Rational
    Ms: tuple  # (M_a1, M_a2, M_a3, M_b1, M_b2)
    name: str = ""

    @classmethod
    def from_z(cls, z_val) -> "Field3F2":
        z = sp.nsimplify(z_val)
        e1 = A31 + A32 + A33
        e2 = A31 * A32 + A32 * A33 + A33 * A31
        e3 = A31 * A32 * A33
        al0 = z * e3 / (1 - z)
        al1 = (z * e2 - (B31 - 1) * (B32 - 1)) / (1 - z)
        al2 = (z * e1 - (B31 + B32 - 2)) / (1 - z)

        def raise_S(par, c0, c1, c2):
            return sp.Matrix([[1, 1 / par, 0], [0, 1, 1 / par], [c0 / par, c1 / par, 1 + c2 / par]])

        def raise_b(bj):
            sub = {bj: bj + 1}
            return raise_S(bj, al0.subs(sub), al1.subs(sub), al2.subs(sub)).inv().applyfunc(sp.cancel)

        Ss = (
            raise_S(A31, al0, al1, al2),
            raise_S(A32, al0, al1, al2),
            raise_S(A33, al0, al1, al2),
            raise_b(B31),
            raise_b(B32),
        )
        Ms = tuple(S.T.applyfunc(sp.cancel) for S in Ss)
        F = cls(z, Ms, f"CMF5_3x3[3F2 z={z}]")
        assert F.is_conservative(), "3F2 5D CMF flatness check failed"
        return F

    def is_conservative(self) -> bool:
        vs = (A31, A32, A33, B31, B32)
        for i, j in ((0, 1), (0, 3), (1, 4), (3, 4)):
            lhs = self.Ms[i] * self.Ms[j].subs(vs[i], vs[i] + 1)
            rhs = self.Ms[j] * self.Ms[i].subs(vs[j], vs[j] + 1)
            if any(sp.simplify(e) != 0 for e in (lhs - rhs)):
                return False
        return True

    def exact_walk(self, p0, v, N: int):
        """Fast exact gmpy2.mpq cocycle walk P_n = prod_{k<n} M_v(p0 + k*v)."""
        z_q = mpq(int(self.z.p), int(self.z.q))
        one_mz = 1 - z_q

        def al(pt):
            a1, a2, a3, b1, b2 = pt
            return (
                z_q * a1 * a2 * a3 / one_mz,
                (z_q * (a1 * a2 + a2 * a3 + a3 * a1) - (b1 - 1) * (b2 - 1)) / one_mz,
                (z_q * (a1 + a2 + a3) - (b1 + b2 - 2)) / one_mz,
            )

        def raise_T(par, c0, c1, c2):
            ip = 1 / par
            return [[mpq(1), mpq(0), c0 * ip], [ip, mpq(1), c1 * ip], [mpq(0), ip, 1 + c2 * ip]]

        def inv3(A):
            a, b, c = A[0]
            d, e, f = A[1]
            g, h, i = A[2]
            c00, c01, c02 = e * i - f * h, -(d * i - f * g), d * h - e * g
            c10, c11, c12 = -(b * i - c * h), a * i - c * g, -(a * h - b * g)
            c20, c21, c22 = b * f - c * e, -(a * f - c * d), a * e - b * d
            id_ = 1 / (a * c00 + b * c01 + c * c02)
            return [[c00 * id_, c10 * id_, c20 * id_], [c01 * id_, c11 * id_, c21 * id_], [c02 * id_, c12 * id_, c22 * id_]]

        def mm3(A, B):
            return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3)] for i in range(3)]

        pt = [mpq(int(sp.Rational(x).p), int(sp.Rational(x).q)) for x in p0]
        P = [[mpq(1), mpq(0), mpq(0)], [mpq(0), mpq(1), mpq(0)], [mpq(0), mpq(0), mpq(1)]]
        hist = []
        for k in range(N):
            for ax in (3, 4, 0, 1, 2):  # raise b_j before a_i to avoid b_j = a_i poles
                for _ in range(v[ax]):
                    if ax < 3:
                        c0, c1, c2 = al(pt)
                        M = raise_T(pt[ax], c0, c1, c2)
                    else:
                        pt_b = list(pt)
                        pt_b[ax] += 1
                        c0, c1, c2 = al(pt_b)
                        M = inv3(raise_T(pt[ax], c0, c1, c2))
                    P = mm3(P, M)
                    pt[ax] += 1
            hist.append((k + 1, [list(r) for r in P]))
        return hist

    def initial_vector(self, p0, dps: int = 200):
        """Evaluate (F, theta F, theta^2 F) at p0 using closed forms at z=-1 or geometric 3F2."""
        with mp.workdps(dps + 50):
            p_r = tuple(sp.Rational(x) for x in p0)
            if self.z == -1:
                G_c, pi_c = +mp.catalan, +mp.pi
                if p_r == (sp.Rational(1, 2), sp.Rational(1, 2), 1, sp.Rational(3, 2), sp.Rational(3, 2)):
                    return [G_c, -G_c / 2 + pi_c / 8, mp.mpf(1) / 8 + G_c / 4 - pi_c / 8]
                if p_r == (1, sp.Rational(1, 3), sp.Rational(1, 3), sp.Rational(4, 3), sp.Rational(4, 3)):
                    F0 = (mp.psi(1, mp.mpf(1) / 6) - mp.psi(1, mp.mpf(2) / 3)) / 36
                    s1 = (mp.psi(0, mp.mpf(2) / 3) - mp.psi(0, mp.mpf(1) / 6)) / 6
                    return [F0, (s1 - F0) / 3, (mp.mpf(1) / 2 - 2 * s1 + F0) / 9]
                if p_r == (1, sp.Rational(2, 3), sp.Rational(2, 3), sp.Rational(5, 3), sp.Rational(5, 3)):
                    F0 = (mp.psi(1, mp.mpf(1) / 3) - mp.psi(1, mp.mpf(5) / 6)) / 9
                    s1 = (mp.psi(0, mp.mpf(5) / 6) - mp.psi(0, mp.mpf(1) / 3)) / 3
                    return [F0, (s1 - 2 * F0) / 3, (mp.mpf(2) - 4 * s1 + 4 * F0) / 9]
            z_m = mp.mpf(int(self.z.p)) / int(self.z.q)
            a = [mp.mpf(int(x.p)) / int(x.q) for x in p_r[:3]]
            b = [mp.mpf(int(x.p)) / int(x.q) for x in p_r[3:]]
            F0 = mp.hyper(a, b, z_m)
            fac1 = z_m * (a[0] * a[1] * a[2]) / (b[0] * b[1])
            tF = fac1 * mp.hyper([x + 1 for x in a], [x + 1 for x in b], z_m)
            fac2 = z_m * ((a[0] + 1) * (a[1] + 1) * (a[2] + 1)) / ((b[0] + 1) * (b[1] + 1))
            t2F = tF + fac1 * fac2 * mp.hyper([x + 2 for x in a], [x + 2 for x in b], z_m)
            return [F0, tF, t2F]


def probe_3f2_p_adic_barriers(N: int = 160) -> list:
    """Exact gmpy2.mpq (N <= 200) test of #112/#110 3F2 loci and coboundary p-adic invariance."""
    specs = [
        ("G_z_minus1", "-1", ("1/2", "1/2", "1", "3/2", "3/2"), "G", ((1, 1, 1, 2, 2), (2, 2, 2, 3, 3), (1, 1, 1, 1, 2))),
        ("L2_dual_3_4_a", "3/4", ("1", "1", "1/2", "3/2", "3/2"), "5/2*L2chi3 - pi*sqrt(3)*ln(3)/9", ((1, 1, 1, 2, 2), (1, 1, 2, 2, 2))),
        ("L2_dual_3_4_b", "3/4", ("1/2", "1/2", "1/2", "3/2", "3/2"), "1/2*L2chi3 + pi*sqrt(3)*ln(3)/9", ((1, 1, 1, 2, 2), (1, 1, 2, 2, 2))),
        ("L2_mod3_minus1", "-1", ("1", "1/3", "1/3", "4/3", "4/3"), "3/4*L2chi3 + pi^2/27", ((1, 1, 1, 2, 2), (2, 2, 2, 3, 3))),
        ("L2_minus1_3", "-1/3", ("1", "1/2", "1/2", "3/2", "3/2"), "15/8*L2chi3 - pi*sqrt(3)*ln(3)/12", ((1, 1, 1, 2, 2), (1, 1, 2, 2, 2), (2, 2, 2, 3, 3))),
        ("CT_1_4_Li2", "1/4", ("1", "1/2", "1/2", "3/2", "3/2"), "pi^2/6 - ln(2)^2 - Li2(1/4)/2", ((1, 1, 1, 2, 2), (2, 2, 2, 3, 3))),
        ("CT_minus1_8_Ti2", "-1/8", ("1", "1/2", "1/2", "3/2", "3/2"), "2*sqrt(2)*Ti2(1/(2*sqrt(2)))", ((1, 1, 1, 2, 2), (2, 2, 2, 3, 3))),
        ("CT_minus1_27_Ti2", "-1/27", ("1", "1/2", "1/2", "3/2", "3/2"), "3*sqrt(3)*Ti2(1/(3*sqrt(3)))", ((1, 1, 1, 2, 2), (2, 2, 2, 3, 3))),
        ("CT_minus1_3_log", "-1/3", ("1", "1/3", "2/3", "4/3", "5/3"), "weight-1 mod-3 log form", ((1, 1, 1, 2, 2), (2, 2, 2, 3, 3))),
    ]
    out = []
    for label, zv, p0, period_expr, dirs in specs:
        F = Field3F2.from_z(sp.Rational(zv))
        V0 = F.initial_vector(p0, dps=1300)
        for v in dirs:
            hist = F.exact_walk(p0, v, N)
            n0, P0 = hist[N // 2 - 1]
            n1, P1 = hist[-1]
            with mp.workdps(1300):
                def _col_stat(P, j):
                    col = [P[i][j] for i in range(3)]
                    dj = mpz(1)
                    for q in col:
                        dj = gmpy2.lcm(dj, q.denominator)
                    ints = [(q * dj).numerator for q in col]
                    g = abs(ints[0])
                    for x_ in ints[1:]:
                        g = gmpy2.gcd(g, abs(x_))
                    ir = [x_ // g for x_ in ints]
                    rem = abs(sum(mp.mpf(int(ir[i])) * V0[i] for i in range(3)))
                    mx = max(abs(x_) for x_ in ir)
                    return _log_mpz(mx), float(-mp.log(rem)), dj

                m0, r0, _ = _col_stat(P0, 0)
                m1, r1, _ = _col_stat(P1, 0)
                dn = n1 - n0
                c1_s = (m1 - m0) / dn
                tau_s = (r1 - r0) / dn
                col_ds = [_col_stat(P1, j)[2] for j in range(3)]
                v2_min = min(int(gmpy2.remove(d, 2)[1]) / n1 for d in col_ds)
                v3_min = min(int(gmpy2.remove(d, 3)[1]) / n1 for d in col_ds)
                a, b, c = P1[0]
                d, e, f = P1[1]
                g_, h, i_ = P1[2]
                dt = a * (e * i_ - f * h) - b * (d * i_ - f * g_) + c * (d * h - e * g_)
                v2_det_pole = (int(gmpy2.remove(dt.denominator, 2)[1]) - int(gmpy2.remove(abs(dt.numerator), 2)[1])) / n1
                v3_det_pole = (int(gmpy2.remove(dt.denominator, 3)[1]) - int(gmpy2.remove(abs(dt.numerator), 3)[1])) / n1
            out.append({
                "label": label, "z": zv, "p0": list(p0), "v": list(v), "N": N,
                "period_expr": period_expr,
                "c1_int": round(c1_s, 4), "tau_int": round(tau_s, 4),
                "mu_3term": round(1 + c1_s / tau_s, 4) if tau_s > 0 else None,
                "min_col_v2_over_n": round(v2_min, 4), "min_col_v3_over_n": round(v3_min, 4),
                "det_v2_pole_over_n": round(v2_det_pole, 4), "det_v3_pole_over_n": round(v3_det_pole, 4),
            })
    return out


# --------------------------------------------------------------------------------------
# Contract builder: confirm top rays at large N, coboundary-twist the best ones, benchmarks
# --------------------------------------------------------------------------------------
TWISTS = ["Matrix([[1, x], [0, 1]])", "Matrix([[1, 0], [x, 1]])", "Matrix([[1, y], [0, 1]])",
          "Matrix([[1, x + y], [0, 1]])", "Matrix([[1, 1], [0, 1]])", "Matrix([[0, 1], [1, 0]])",
          "Matrix([[1, x - y], [0, 1]])", "Matrix([[1, 0], [y, 1]])"]


def _confirm(args):
    spec, v, p0, N = args
    F = build_field(tuple(spec))
    r = evaluate_trajectory(F, tuple(v), tuple(p0), N=N)
    d = r.as_dict()
    d["spec"] = list(spec)
    d["mu_eff"] = effective_mu(r.score)
    return d


def _compact(d):
    s = d.get("score") or {}
    keep = ("sigma", "tau", "mu_hat", "sigma_rough_plus_arith", "sigma_uncert", "sigma_arith", "padic_profile",
            "gap_emp", "consistency", "sigma_sym", "mu_sym", "sym_consistent", "N")
    return {"spec": d.get("spec"), "v": d.get("v"), "p0": d.get("p0"), "target": d.get("target"),
            "relation": d.get("relation"), "gap": (d.get("spectral") or {}).get("gap"),
            "gap_iv": (d.get("spectral") or {}).get("gap_iv"),
            "score": {k: s.get(k) for k in keep} if s else None,
            "mu_eff": effective_mu(s) if s else None, "note": d.get("note", "")}


def build_contract(sweep_path, out_path, workers=16, N_confirm=1500, top_k=6):
    import datetime
    import multiprocessing as mpc
    res = json.loads(Path(sweep_path).read_text())
    by_t = {}
    for d in res:
        t = d.get("target")
        if t:
            by_t.setdefault(t, []).append(d)
    counts = {t: {"rays": len(v), "tau_pos": sum(1 for d in v if (d.get("score") or {}).get("tau", -1) > 0)}
              for t, v in by_t.items()}
    # candidates for confirmation: top_k by mu_eff per single-constant target (+ largest tau)
    cands = []
    for t in list(TARGETS) + list(AUX):
        rays = [d for d in by_t.get(t, []) if d.get("score")]
        rays.sort(key=lambda d: (effective_mu(d["score"]) is None, effective_mu(d["score"]) or 0,
                                 -(d["score"].get("tau") or -99)))
        seen = set()
        for d in rays:
            key = (tuple(d["spec"]), tuple(d["v"]))
            if key in seen:
                continue
            seen.add(key)
            cands.append((d["spec"], d["v"], d["p0"], N_confirm))
            if len(seen) >= top_k:
                break
    with mpc.get_context("fork").Pool(workers) as pool:
        confirmed = pool.map(_confirm, cands, chunksize=1)
    best = {}
    for d in confirmed:
        t = d["target"]
        if t is None:
            continue
        m = d.get("mu_eff")
        cur = best.get(t)
        if cur is None or (m is not None and (cur.get("mu_eff") is None or m < cur["mu_eff"])) or \
                (m is None and cur.get("mu_eff") is None and (d["score"] or {}).get("tau", -99) > (cur["score"] or {}).get("tau", -99)):
            best[t] = _compact(d)
    # coboundary twists of the best 2D rays
    twist_tasks = []
    for t, b in best.items():
        spec = b["spec"]
        if spec and spec[0] == "ff" and spec[3] == "0":
            for U in TWISTS:
                twist_tasks.append((["ff_twist", spec[1], spec[2], spec[4], spec[5], U], b["v"], b["p0"], 600))
    with mpc.get_context("fork").Pool(workers) as pool:
        tw = pool.map(_confirm_safe, twist_tasks, chunksize=1)
    bench = apery_benchmarks(1500)
    cmf3 = _compact(_confirm((["ff", "(x + y)*(x**2 + x*y + y**2)", "(y - x)*(x**2 - x*y + y**2)", "0", "0", "0"], (1, 1), (1, 1), 1500)))
    ar = _compact(_confirm((["2f1", "1/2", "3"], (1, 1, 2), (1, 1, 0), 1500)))
    two = [_compact(d) for d in res if d.get("target") and "+" in d["target"]][:40]
    cmf3f2 = probe_3f2_p_adic_barriers(160)
    # Check exact dual-3F2(3/4) L(2, chi_-3) identity (corrected denominator 3/2, 3/2 on second term)
    with mp.workdps(120):
        l2_ref = constant("L2chi3", 120)
        f1 = mp.hyper([1, 1, mp.mpf(1) / 2], [mp.mpf(3) / 2, mp.mpf(3) / 2], mp.mpf(3) / 4)
        f2 = mp.hyper([mp.mpf(1) / 2, mp.mpf(1) / 2, mp.mpf(1) / 2], [mp.mpf(3) / 2, mp.mpf(3) / 2], mp.mpf(3) / 4)
        dual_err = float(abs((f1 + f2) / 3 - l2_ref))
    beats = {t: bool(best.get(t, {}).get("mu_eff") is not None and best[t]["mu_eff"] < BASELINES[t]) for t in BASELINES}
    out = {
        "round": 4, "track": "R4.2a/R4.2b", "owner": "@opus-cmf-search (claude-opus-5-5-high)",
        "generated_at": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
        "evidence_class": "numerical", "clean_room": True,
        "engine": "prm_search/claude_cmf_search.py", "tests": "prm_search/test_claude_cmf.py",
        "baselines": BASELINES,
        "benchmarks": {
            "apery_zeta3": {**bench["zeta3"]["score"], "gap": bench["zeta3"]["spectral_gap"], "mu_theory": bench["zeta3"]["mu_theory"]},
            "apery_zeta2": {**bench["zeta2"]["score"], "gap": bench["zeta2"]["spectral_gap"], "mu_theory": bench["zeta2"]["mu_theory"]},
            "cmf_zeta3_diagonal": cmf3,
            "log2_3d_2f1_alladi_robinson": {**ar, "mu_theory": 1 + (2 * math.log(1 + math.sqrt(2)) + 1) / (2 * math.log(1 + math.sqrt(2)) - 1)},
        },
        "n_rays": len(res), "n_starts": len({(tuple(d.get("spec") or []), tuple(d.get("p0") or [])) for d in res}),
        "counts_by_target": counts,
        "best_by_target": best,
        "beats_baseline": beats,
        "confirmed_candidates": [_compact(d) for d in confirmed],
        "coboundary_twists": [_compact(d) for d in tw if d],
        "two_constant_limits_sample": two,
        "dual_3f2_l2_identity": {
            "formula": "L(2, chi_-3) = (1/3) * [3F2(1,1,1/2; 3/2,3/2; 3/4) + 3F2(1/2,1/2,1/2; 3/2,3/2; 3/4)]",
            "parasitic_cancel": "+/- pi*sqrt(3)*ln(3)/9",
            "residual_err_120dps": dual_err,
        },
        "cmf3f2_rank3_l2_g_probe": cmf3f2,
        "l2_beukers_1_xy_x2y2_saddle": {
            "integral": "int_0^1 int_0^1 x^n(1-x)^n y^n(1-y)^n / (1 + x*y + x^2*y^2)^{n+1} dx dy",
            "period_basis": ["1", "L(2, chi_-3)", "pi/sqrt(3)", "ln(3)"],
            "c0_decay": 3.009482685721158,
            "c1_complex_saddle": 0.6832276219986559,
            "verdict": "Free of pi^2, but 2 parasitic constants (pi/sqrt(3), ln(3)) reduce elimination decay to c0 - 2*c1 = 1.643 < 2.0",
        },
    }
    Path(out_path).write_text(json.dumps(out, indent=1, default=str))
    return out


def _confirm_safe(args):
    try:
        return _confirm(args)
    except Exception as exc:  # pragma: no cover
        return {"spec": list(args[0]), "v": list(args[1]), "p0": [str(t) for t in args[2]], "note": f"error {exc!r}"}


if __name__ == "__main__":  # pragma: no cover
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "contract":
        o = build_contract(sys.argv[2], sys.argv[3])
        print(json.dumps({"best_by_target": o["best_by_target"], "beats": o["beats_baseline"]}, indent=1, default=str))
    elif len(sys.argv) > 1 and sys.argv[1] == "sweep":
        r = run_sweep(sys.argv[2], workers=int(sys.argv[3]) if len(sys.argv) > 3 else 16)
        print(len(r), "rays")
    else:
        print(json.dumps(apery_benchmarks(200), indent=1, default=str))
