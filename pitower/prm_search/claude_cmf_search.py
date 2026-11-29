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
    sigma: Optional[float]          # p-adically corrected reduced-denominator slope
    tau: Optional[float]            # linear-form decay  (= gap_emp - sigma)
    mu_hat: Optional[float]         # 1 + sigma/tau  (None if tau <= 0)
    delta: Optional[float]          # tau/sigma  (|L - p/q| = q^{-1-delta})
    sigma_naive: Optional[float]    # uncorrected slope fit (diagnostic)
    sigma_psi: Optional[float]      # slope after removing the Lambda-model psi fluctuation (diagnostic)
    sigma_rough: Optional[float]    # slope of the (>Tn)-rough cofactor of q_red (analytic part)
    sigma_rough_plus_arith: Optional[float]  # second estimator: sigma_rough + sigma_arith
    sigma_an: Optional[float]       # smooth slope of log|q_raw| - fac log n!
    int_h: Optional[float]          # PNT integral of the gcd profile h(t)
    gap_emp: Optional[float]        # -slope log|L - p_n/q_n|
    k_dn: Optional[int]             # p-adic profile e(t) at t=3/4 (d_n-power for Apery-type)
    sigma_arith: Optional[float]    # n^{-1} sum_{p>sqrt(Tn)} v_p(q_red) log p  via PNT profile
    big_prime_vals: Optional[dict]  # histogram of v_p(q_red) for p in (n/2, n] at final n
    factorial_degree: int
    consistency: Optional[float]    # gap_emp - spectral gap (dual-method check, -> 0)


def score_walk(W: Walk, L: mpmath.mpf, fac_deg: int, gap: Optional[float], tail=(0.35, 1.0), samples=50,
               scale: float = 8.0) -> Score:
    """Dual exact/p-adic scorer.

    * exact ``mpq`` reduction of p_n/q_n gives q_red(n);
    * big primes p in (n/2, n] divide d_n exactly once, so the mode of v_p(q_red) over them is
      the d_n-power k; replacing k log d_n by k n (prime number theorem) removes the slowly
      decaying psi(n)-n fluctuation before the slope fit  ->  sigma;
    * log|L - p_n/q_n| is gcd-free and smooth  ->  gap_emp, and tau = gap_emp - sigma.
    """
    n_all = len(W.ns)
    lo = max(2, int(tail[0] * n_all))
    idx = sorted(set(int(lo + (n_all - 1 - lo) * i / max(1, samples - 1)) for i in range(samples)))
    idx = [i for i in idx if W.q[i] != 0 and W.p[i] != 0]
    ns, lq, la, reds = [], [], [], []
    for i in idx:
        r = mpq(W.p[i], W.q[i])
        qr, pr = r.denominator, r.numerator
        n = W.ns[i]
        ns.append(n)
        lq.append(_log_mpz(qr))
        reds.append(qr)
        prec = int(qr.bit_length() * 2 + 3.4 * (abs(gap) if gap and math.isfinite(gap) else 4) * n) + 200
        with mp.workprec(prec):
            d = abs(L - mpmath.mpf(int(pr)) / mpmath.mpf(int(qr)))
            la.append(float(mpmath.log(d)) if d != 0 else -1e9)
    # p-adic denominator profile: for primes p in (sqrt(Tn), Tn] the valuation v_p(q_red(n)) is
    # (empirically and in all Apery-type families) a step function e(p/n); the prime number
    # theorem turns sum_p v_p log p into n * int_0^T e(t) dt  =: n * sigma_arith.
    T = scale
    bw = 1.0 / 40
    pool = {}
    for n, qr in zip(ns[-25:], reds[-25:]):
        for p in _primes_upto(int(T * n)):
            if p * p > T * n:
                b = int((p / n) / bw)
                pool.setdefault(b, []).append(vp(qr, p))
    nb = int(T / bw)
    prof = [(sum(pool[b]) / len(pool[b])) if b in pool else None for b in range(nb)]
    first = next((v for v in prof if v is not None), 0.0)
    # bins below sqrt(T/n) hold no admissible primes; extrapolate e(t) flat towards t -> 0
    # (prime powers p^2 <= Tn contribute only O(sqrt(n) log n), invisible to the slope).
    seen = False
    for b in range(nb):
        if prof[b] is None:
            prof[b] = 0.0 if seen else first
        else:
            seen = True
    sigma_arith = sum(prof) * bw

    pp = _prime_powers_upto(int(T * ns[-1]) + 1)

    def model(n):
        # sum_{m <= Tn} Lambda(m) e(m/n): the deterministic psi-type part of the denominator
        lim = T * n
        s_ = 0.0
        for m, lg in pp:
            if m > lim:
                break
            s_ += lg * prof[min(nb - 1, int((m / n) / bw))]
        return s_

    lq_corr = [y - model(n) + sigma_arith * n for n, y in zip(ns, lq)]
    # rough (analytic) cofactor: strip every prime <= Tn from q_red exactly
    def rough_log(n, qr):
        z = mpz(qr)
        for p in _primes_upto(int(T * n)):
            if z % p == 0:
                z = gmpy2.remove(z, p)[0]
        return _log_mpz(z)

    lrough = [rough_log(n, qr) for n, qr in zip(ns, reds)]
    sigma_rough = _fit_slope(ns, lrough)
    k_dn = round(prof[int(0.75 / bw)]) if nb > int(0.75 / bw) else None
    hist = {}
    nN, qN = ns[-1], reds[-1]
    for p in _primes_upto(nN):
        if 2 * p > nN:
            k = vp(qN, p)
            hist[str(k)] = hist.get(str(k), 0) + 1
    sigma_psi = _fit_slope(ns, lq_corr)
    # ---- main estimator ----------------------------------------------------------------
    # log q_red = log|q_raw| - log g_n,   g_n = |q_raw| / q_red  (exact integer).
    # Split  log g_n - fac log n! = A_small(n) + B_big(n):
    #   A_small: primes p <= P0 = sqrt(T N_max) (fixed set) -- exact data, no psi-noise;
    #   B_big:   primes p in (P0, Tn] (all single powers): v_p(g_n) - fac floor(n/p) = h(p/n),
    #            h is a step profile pooled over samples; PNT gives B_big ~ n int_{P0/n}^T h.
    # u(n) = log|q_raw| - fac log n! - A_small(n) - n int_{P0/n}^T h  is smooth  -> sigma.
    P0 = int(math.isqrt(int(T * ns[-1]))) + 1
    small = [p for p in _primes_upto(P0)]
    gs = [abs(mpz(W.q[i])) // qr for i, qr in zip(idx, reds)]
    hpool = {}
    for (n, g) in list(zip(ns, gs))[-25:]:
        for p in _primes_upto(int(T * n)):
            if p > P0:
                b = int((p / n) / bw)
                hpool.setdefault(b, []).append(vp(g, p) - fac_deg * (n // p))
    hprof = [(sum(hpool[b]) / len(hpool[b])) if b in hpool else 0.0 for b in range(nb)]

    def theta_s(x):
        # smooth Chebyshev theta(x) = psi(x) - psi(x^{1/2}) - ... ~ x - sqrt(x) - x^{1/3}
        return x - math.sqrt(x) - x ** (1.0 / 3.0)

    def B_model(n):
        tot = 0.0
        for b in range(nb):
            lo_, hi_ = max(P0, n * b * bw), min(T * n, n * (b + 1) * bw)
            if hi_ > lo_:
                tot += hprof[b] * (theta_s(hi_) - theta_s(lo_))
        return tot

    u, lraw = [], []
    for i, n, g in zip(idx, ns, gs):
        lr = _log_mpz(mpz(W.q[i])) - fac_deg * math.lgamma(n + 1)
        A = sum((vp(g, p) - fac_deg * _vp_fact(n, p)) * math.log(p) for p in small)
        lraw.append(lr)
        u.append(lr - A - B_model(n))
    sigma_an = _fit_slope(ns, lraw)
    sigma = _fit_slope(ns, u)
    int_h = sigma_an - sigma
    sigma_naive = _fit_slope(ns, lq)
    gap_emp = -_fit_slope(ns, la)
    tau = gap_emp - sigma
    mu = 1 + sigma / tau if tau > 0 else None
    cons = (gap_emp - gap) if gap is not None and math.isfinite(gap) else None
    return Score(sigma, tau, mu, tau / sigma if sigma else None, sigma_naive, sigma_psi, sigma_rough, sigma_rough + sigma_arith, sigma_an, int_h, gap_emp, k_dn, sigma_arith, hist, fac_deg, cons)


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


def prm_reward(res: TrajResult) -> float:
    """S_det = max(0, mu_baseline - mu_hat) (0 if no irrationality from this ray)."""
    if not res.score or res.target not in BASELINES or res.score.get("mu_hat") is None:
        return 0.0
    return max(0.0, BASELINES[res.target] - res.score["mu_hat"])


def evaluate_trajectory(F: Field2D, v, p0, N=240, col=1, names=TARGETS + AUX, U_end=None) -> TrajResult:
    Msym = F.trajectory_matrix(v, p0)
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
    ident = identify_mobius(Lw, digits, names)
    if ident is None:
        return TrajResult(F.name, tuple(v), tuple(p0), spd, None, None, None, f"limit {mpmath.nstr(Lw, 20)} unidentified ({digits} digits)")
    nm, rel = ident
    if nm == "rational":
        return TrajResult(F.name, tuple(v), tuple(p0), spd, "rational", rel, None, "rational limit")
    fac = sp_info.deg_tr
    Lx = exact_limit(nm, rel, dps=int(N * (abs(sp_info.gap) + 30) / 2) + 200)
    S = score_walk(W, Lx, fac, sp_info.gap, scale=float(2 * (abs(v[0]) + abs(v[1])) + 4))
    return TrajResult(F.name, tuple(v), tuple(p0), spd, nm, rel, S.__dict__)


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


if __name__ == "__main__":  # pragma: no cover
    print(json.dumps(apery_benchmarks(200), indent=1, default=str))
