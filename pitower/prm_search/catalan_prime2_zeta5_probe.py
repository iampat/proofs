"""Prime-2 ledger probe for Catalan's constant (Sun / Wachs) and odd-zeta linear forms.

Context
-------
* Z.-W. Sun, arXiv:2609.04176 (3 Sep 2026) claims G irrational via the scalar
      q_B = det A_B = +- F_B det R[A,J] / prod_{i<N} Pi_i ,   F_B = prod_{r<2B} r!,
  with Pi_i = prod_{h=1}^B (2(h+i)+1)^2 and R_{a,j} = sum_i (-1)^i C(a+2B,i) Pi_i u_{i+j},
  u_m = T_m/(2m+1), T_m = (-1)^m (G - S_{m-1}).
* D. Wachs, arXiv:2609.22339 (16 Sep 2026) shows the ledger misses
  v_2(F_B) log 2 = (2 log 2 + o(1)) B^2: every Pi_i is odd, so H_B (the denominator)
  is odd and the full 2-power of F_B is pure loss in T_B = log H_B + log|q_B(G)|.

What this probe computes (exact ``fractions``/``int`` arithmetic; mpmath only for the
final real evaluation of a fixed rational-coefficient polynomial at G)
---------------------------------------------------------------------------------
A. ``sun_scalar(B, a)`` for S = 1 (the regime S = floor(B/20), 20 <= B < 40): exact
   c_0 + c_1 G, H_B, log|q_B(G)|, T_B -- reproducing Wachs Table 1.
B. The 2-adic ledger: v_2(F_B) = sum_{r<2B} (r - s_2(r)) exactly, and the
   *2-adic twist* ("parity projection") which removes the whole power of 2 of F_B
   (equivalently uses binomial columns C(i,r) instead of i^r on the 2-part):
       T'_B = T_B - v_2(F_B) log 2.
   Since H_B is odd this is exactly the best any 2-adic renormalization can do.
   Also the *full binomial twist* X = q_B / F_B (all primes):
       T''_B = log den(X) + log|X(G)|.
C. ``ball_rivoal_zeta5`` : the classical very-well-poised Ball--Rivoal linear forms
   r_n = sum_{k>=1} R_n(k),  R_n(t) = (2t+n) n!^{a-2r} (t-rn)_{rn} (t+n+1)_{rn} / (t)_{n+1}^a
   (a odd), which equal p_0 + sum_{odd j>=3} p_j zeta(j); we compute the exact p_j, their
   2-adic valuations against d_n^a, and the 2-adic saving slope.  (The well-poised
   symmetry kills even zetas; the probe checks that and measures whether the prime 2
   gives *extra* savings beyond d_n^{a-j}.)

Honest scope: this is a ledger audit, not an irrationality proof.  Nothing here
claims anything about the irrationality of G or zeta(5).
"""
from __future__ import annotations

from fractions import Fraction
from math import comb, factorial, gcd, log
from typing import Dict, List, Tuple

import mpmath

LOG2 = log(2.0)


# ----------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------


def v_p(n: int, p: int) -> int:
    """p-adic valuation of a nonzero integer."""
    if n == 0:
        raise ValueError("v_p(0)")
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def v_p_frac(x: Fraction, p: int) -> int:
    return v_p(x.numerator, p) - v_p(x.denominator, p)


def s2(r: int) -> int:
    return bin(r).count("1")


def v2_FB(B: int) -> int:
    """v_2(prod_{r<2B} r!) = sum_{r<2B} (r - s_2(r))  (Legendre)."""
    return sum(r - s2(r) for r in range(2 * B))


def v2_FB_direct(B: int) -> int:
    return sum(v_p(factorial(r), 2) for r in range(2, 2 * B))


def lcm_list(xs) -> int:
    r = 1
    for x in xs:
        r = r * x // gcd(r, x)
    return r


def log_abs_fraction(x: Fraction) -> float:
    """log|x| for huge rationals without float overflow."""
    return _log_int(abs(x.numerator)) - _log_int(x.denominator)


def _log_int(n: int) -> float:
    if n <= 0:
        raise ValueError
    b = n.bit_length()
    if b < 1000:
        return log(n)
    sh = b - 900
    return log(n >> sh) + sh * LOG2


# ----------------------------------------------------------------------------
# A. Sun's scalar (S = 1)
# ----------------------------------------------------------------------------


def _u_affine(m: int, S_cache: List[Fraction]) -> Tuple[Fraction, Fraction]:
    """u_m = (-1)^m (G - S_{m-1})/(2m+1) as (alpha, beta): alpha + beta*G."""
    sgn = -1 if m % 2 else 1
    Sm1 = S_cache[m]  # S_{m-1}
    return (Fraction(-sgn) * Sm1 / (2 * m + 1), Fraction(sgn, 2 * m + 1))


def _partial_sums(M: int) -> List[Fraction]:
    """S_cache[m] = S_{m-1} = sum_{k<m} (-1)^k/(2k+1)^2, m = 0..M."""
    out = [Fraction(0)]
    s = Fraction(0)
    for k in range(M):
        s += Fraction((-1) ** k, (2 * k + 1) ** 2)
        out.append(s)
    return out


def Pi(B: int, i: int) -> int:
    r = 1
    for h in range(1, B + 1):
        r *= (2 * (h + i) + 1) ** 2
    return r


def sun_R_entry(B: int, a: int, j: int = 1) -> Tuple[Fraction, Fraction]:
    """R_{a,j} = sum_{i=0}^{a+2B} (-1)^i C(a+2B,i) Pi_i u_{i+j}  as alpha + beta G."""
    M = a + 2 * B + j + 2
    Sc = _partial_sums(M)
    al = Fraction(0)
    be = Fraction(0)
    n = a + 2 * B
    for i in range(n + 1):
        w = (-1) ** i * comb(n, i) * Pi(B, i)
        x, y = _u_affine(i + j, Sc)
        al += w * x
        be += w * y
    return al, be


def sun_scalar(B: int, a: int) -> Dict[str, float]:
    """S = 1 scalar q_B = F_B R_{a,1} / prod_{i<N} Pi_i (sign immaterial), N = 2B+4."""
    S = 1
    N = 2 * B + S + 3
    FB = 1
    for r in range(2 * B):
        FB *= factorial(r)
    P = 1
    for i in range(N):
        P *= Pi(B, i)
    al, be = sun_R_entry(B, a, 1)
    c0 = Fraction(FB) * al / P
    c1 = Fraction(FB) * be / P
    H = lcm_list([c0.denominator, c1.denominator])
    mpmath.mp.dps = max(60, int(max(_log_int(abs(x.numerator) + 1) + _log_int(x.denominator)
                                    for x in (c0, c1) if x) / log(10)) + 80)
    G = mpmath.catalan
    val = mpmath.mpf(c0.numerator) / c0.denominator + mpmath.mpf(c1.numerator) / c1.denominator * G
    logq = float(mpmath.log(abs(val)))
    logH = _log_int(H)
    T = logH + logq
    # 2-adic twist: H is odd => entire 2-part of F_B is loss
    v2F = v2_FB(B)
    T2 = T - v2F * LOG2
    # full binomial twist X = q/F_B
    X0, X1 = c0 / FB, c1 / FB
    HX = lcm_list([X0.denominator, X1.denominator])
    TX = _log_int(HX) + logq - _log_int(FB)
    return {"B": B, "a": a, "logH": logH, "logq": logq, "T": T, "T_over_B2": T / B ** 2,
            "H_odd": H % 2 == 1, "v3H": v_p(H, 3), "v2_FB": v2F,
            "two_adic_loss": v2F * LOG2, "T_twisted2": T2, "T_twisted2_over_B2": T2 / B ** 2,
            "T_binomial": TX, "T_binomial_over_B2": TX / B ** 2}


def sun_best_row(B: int) -> Dict[str, float]:
    """Row set A = {a} (S = 1) minimizing T_B, as in Wachs Table 1."""
    rows = [sun_scalar(B, a) for a in range(4)]
    return min(rows, key=lambda r: r["T"])


def _pmul(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out


def _padd(p: List[Fraction], q: List[Fraction], sgn: int = 1) -> List[Fraction]:
    n = max(len(p), len(q))
    p = p + [Fraction(0)] * (n - len(p))
    q = q + [Fraction(0)] * (n - len(q))
    return [x + sgn * y for x, y in zip(p, q)]


def _poly_det(M: List[List[List[Fraction]]]) -> List[Fraction]:
    """Determinant of a small matrix with entries in Q[G] (Laplace expansion)."""
    k = len(M)
    if k == 1:
        return M[0][0]
    out = [Fraction(0)]
    for c in range(k):
        minor = [row[:c] + row[c + 1:] for row in M[1:]]
        out = _padd(out, _pmul(M[0][c], _poly_det(minor)), 1 if c % 2 == 0 else -1)
    return out


def sun_scalar_general(B: int, S: int, A: Tuple[int, ...]) -> Dict[str, float]:
    """General-S scalar q_B = F_B det R[A,J] / prod_{i<N} Pi_i, N = 2B+S+3 (Wachs eq. (1))."""
    if len(A) != S:
        raise ValueError("|A| must equal S")
    N = 2 * B + S + 3
    FB = 1
    for r in range(2 * B):
        FB *= factorial(r)
    P = 1
    for i in range(N):
        P *= Pi(B, i)
    M = [[list(sun_R_entry(B, a, j)) for j in range(1, S + 1)] for a in A]
    det = _poly_det(M)
    c = [Fraction(FB) * x / P for x in det]
    H = lcm_list([x.denominator for x in c])
    # Wachs' rule: precision exceeds the total digit count of the largest coefficient by 80
    digits = max(_log_int(abs(x.numerator) + 1) + _log_int(x.denominator) for x in c if x) / log(10)
    mpmath.mp.dps = int(max(60, digits + 80))
    G = mpmath.catalan
    val = mpmath.fsum(mpmath.mpf(x.numerator) / x.denominator * G ** k for k, x in enumerate(c))
    logq = float(mpmath.log(abs(val)))
    logH = _log_int(H)
    T = logH + logq
    v2F = v2_FB(B)
    X = [x / FB for x in c]
    HX = lcm_list([x.denominator for x in X])
    TX = _log_int(HX) + logq - _log_int(FB)
    return {"B": B, "S": S, "A": tuple(A), "logH": logH, "logq": logq, "T": T,
            "T_over_B2": T / B ** 2, "H_odd": H % 2 == 1, "v3H": v_p(H, 3), "v2_FB": v2F,
            "two_adic_loss": v2F * LOG2, "T_twisted2": T - (v2F * LOG2 if H % 2 == 1 else 0.0),
            "T_binomial": TX, "T_binomial_over_B2": TX / B ** 2}


def sun_best_general(B: int, S: int | None = None) -> Dict[str, float]:
    """Minimize T_B over all S-subsets A of {0..S+2} (default S = max(1, floor(B/20)))."""
    from itertools import combinations
    if S is None:
        S = max(1, B // 20)
    rows = [sun_scalar_general(B, S, A) for A in combinations(range(S + 3), S)]
    rows = [r for r in rows if r["logq"] > -float("inf")]
    return min(rows, key=lambda r: r["T"])


# ----------------------------------------------------------------------------
# C. Ball--Rivoal very-well-poised forms for odd zeta values
# ----------------------------------------------------------------------------


def _poly_mul(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out


def ball_rivoal_coeffs(n: int, a: int, r: int) -> Dict[int, Fraction]:
    """Exact coefficients p_j (j = 0 and odd 3..a) of r_n = sum_{k>=1} R_n(k),
    R_n(t) = (2t+n) n!^{a-2r} (t-rn)_{rn} (t+n+1)_{rn} / (t)_{n+1}^a,  a odd, n odd, 2r < a.

    Partial fractions R = sum_{k=0}^{n} sum_{s=1}^{a} c_{s,k}/(t+k)^s (deg num < deg den);
    then r_n = sum_s (sum_k c_{s,k}) zeta(s) - sum_s sum_k c_{s,k} sum_{l=1}^{k} 1/l^s."""
    if a % 2 == 0 or 2 * r >= a:
        raise ValueError("need a odd and 2r < a")
    # numerator polynomial in t
    num = [Fraction(n), Fraction(2)]  # 2t + n
    for j in range(rn := r * n):
        num = _poly_mul(num, [Fraction(-(rn) + j), Fraction(1)])  # (t - rn + j)
    for j in range(rn):
        num = _poly_mul(num, [Fraction(n + 1 + j), Fraction(1)])
    pref = Fraction(factorial(n)) ** (a - 2 * r)
    num = [x * pref for x in num]

    def num_eval_shift(k: int) -> List[Fraction]:
        # Taylor coefficients of N(t) around t = -k
        x0 = -k
        coeffs = list(num)
        out = []
        for _ in range(a):
            val = Fraction(0)
            for c in reversed(coeffs):
                val = val * x0 + c
            out.append(val)
            coeffs = [c * (i + 1) for i, c in enumerate(coeffs[1:])]
        # out[m] = N^{(m)}(-k)  -> divide by m!
        return [out[m] / factorial(m) for m in range(a)]

    c = {}
    for k in range(n + 1):
        # R(t) = N(t) / ((t+k)^a Q_k(t)),  Q_k(t) = prod_{l != k} (t+l)^a
        # expand g(e) = N(-k+e) / Q_k(-k+e) to order a-1 in e
        Nt = num_eval_shift(k)
        # 1/Q_k(-k+e) = prod_{l!=k} (l-k+e)^{-a}
        inv = [Fraction(1)] + [Fraction(0)] * (a - 1)
        for l in range(n + 1):
            if l == k:
                continue
            d = Fraction(l - k)
            # (d+e)^{-a} = d^{-a} (1+e/d)^{-a} = d^{-a} sum_m C(-a,m) (e/d)^m
            ser = [Fraction(comb(a + m - 1, m) * (-1) ** m) / d ** m for m in range(a)]
            ser = [x / d ** a for x in ser]
            inv = _poly_mul(inv, ser)[:a]
        g = _poly_mul(Nt, inv)[:a]
        # coefficient of (t+k)^{-s} is g[a-s]
        for s in range(1, a + 1):
            c[(s, k)] = g[a - s]
    p: Dict[int, Fraction] = {}
    for s in range(1, a + 1):
        p[s] = sum((c[(s, k)] for k in range(n + 1)), Fraction(0))
    const = Fraction(0)
    for s in range(1, a + 1):
        for k in range(n + 1):
            hs = sum((Fraction(1, l ** s) for l in range(1, k + 1)), Fraction(0))
            const -= c[(s, k)] * hs
    p[0] = const
    return p


def ball_rivoal_value(n: int, a: int, r: int, K: int = 4000) -> float:
    """Direct numerical sum_{k=1}^{K} R_n(k) (cross-check; tail is O(K^{-(a(n+1)-2rn-2)}))."""
    mpmath.mp.dps = 60
    tot = mpmath.mpf(0)
    for k in range(r * n + 1, K + 1):  # R_n(k) = 0 for 1 <= k <= rn
        t = mpmath.mpf(k)
        v = (2 * t + n) * mpmath.factorial(n) ** (a - 2 * r)
        v *= mpmath.rf(t - r * n, r * n) * mpmath.rf(t + n + 1, r * n)
        v /= mpmath.rf(t, n + 1) ** a
        tot += v
    return float(tot)


def ball_rivoal_from_coeffs(p: Dict[int, Fraction]) -> float:
    big = max(_log_int(abs(x.numerator) + 1) - _log_int(x.denominator) for x in p.values() if x)
    mpmath.mp.dps = int(max(80, big / log(10) + 120))
    v = mpmath.mpf(p[0].numerator) / p[0].denominator
    for s, x in p.items():
        if s >= 2:
            v += mpmath.mpf(x.numerator) / x.denominator * mpmath.zeta(s)
    return float(v)


def dn(n: int) -> int:
    return lcm_list(range(1, n + 1)) if n >= 1 else 1


def two_adic_ledger_zeta(n: int, a: int, r: int) -> Dict[str, object]:
    """2-adic valuations of p_j versus the generic denominator d_n^{a-j} (j>=1), d_n^a (j=0)."""
    p = ball_rivoal_coeffs(n, a, r)
    d = dn(n)
    v2d = v_p(d, 2)
    out = {"n": n, "a": a, "r": r, "v2_dn": v2d,
           "even_zero": all(p[s] == 0 for s in range(2, a + 1, 2)),
           "odd_zero": all(p[s] == 0 for s in range(3, a + 1, 2))}
    extra = {}
    for s, x in p.items():
        if x == 0 or s == 1:
            continue
        gen = (a - s) if s >= 2 else a  # p_j * d_n^{a-j} integral (Ball-Rivoal); j=0: d_n^a
        extra[s] = v_p_frac(x, 2) + gen * v2d  # >= 0 means integral at 2; >0 is extra 2-saving
    out["extra_2_saving"] = extra
    out["p1_zero"] = p[1] == 0
    return out


def summary() -> Dict[str, object]:
    sun = [sun_best_row(B) for B in (20, 21, 25)]
    zeta = [two_adic_ledger_zeta(n, 7, 2) for n in (3, 5, 7)]
    return {"sun_wachs": sun, "ball_rivoal_zeta5": zeta}


if __name__ == "__main__":  # pragma: no cover
    import json
    print(json.dumps(summary(), indent=1, default=str))
