"""Holonomy blueprint calculator for Calegari--Dimitrov--Tang, arXiv:2510.04156 §3.3.

Clean-room implementation written from the arXiv HTML of
  F. Calegari, V. Dimitrov, Y. Tang, "Arithmetic holonomy bounds and effective
  Diophantine approximation", arXiv:2510.04156 (5 Oct 2025),
  Theorem 2.1 (= [CDT24, Thm 2.5.1], arXiv:2408.15403), Lemma 3.2, §3.3, Eq. (3.13).
No third-party code was consulted.

What this module certifies / computes
-------------------------------------
1. ``A_coeffs``/``B_coeffs``: exact rational Taylor coefficients of
       A(z) = (1-4z^2)^{-1/2},   B(z) = -2 A(z) arcsin(2z)        (Eq. 3.13)
   and of the Apery-limit form H(z) = B(z) - pi*A(z), plus an exact check of the
   denominator type  den(coeff_n B^j) | prod_{i=1}^{j} [1, ..., floor(n/i)].
2. ``psi_general``/``phi_general``: the two uniformizing maps of Lemma 3.2 for a
   (2,2,*) local system on P^1 - {alpha, beta, oo}; and their closed forms at
   (alpha, beta) = (-1/2, 1/2):
       psi(z) = sin(2z)/2,         phi(z) = -cos( sqrt(pi^2/4 + 2*pi*z) )/2,
   both z + O(z^2).  Pullbacks: with v = sqrt(pi^2/4 + 2 pi z),
       H(phi(z)) = -2 v / sin v   (even in v => meromorphic in z on all of C),
       H(psi(z)) = -(4z + pi)/cos(2z).
3. ``energy_psi``/``energy_phi``: the numerator of the holonomy bound (Eq. 2.2)
       I(f) = \\iint_{T^2} log|f(z) - f(w)| dmu(z) dmu(w)
   for f = psi(R z) and f = phi(R^2 z), computed by Jensen's formula in w with the
   *exact* closed-form preimage sets  (inner integral is exact; outer integral is a
   periodic trapezoid rule in theta).
4. ``tau_b`` (exact ``Fraction``) for a denominator-capping matrix (Thm 2.1) and
   the system {1, H, ..., H^k} of type [1..n][1..n/2]...[1..n/k].
5. ``holonomy_quotient`` / ``contradiction_certificate``: the §3.3 number-field
   holonomy quotient  (k+1)  vs
       Q(d,k,R) = (1/d)[ I(phi_{R^2}) + (d-1) I(psi_R) ] / ( ((d+1)/d) log R - tau ),
   and a search for (k, R) with Q < k+1 (contradiction with pi in a degree-d field,
   *conditional on the imported Theorems 2.1/2.6*).
6. ``mu_bound_eq24``: solver for the explicit irrationality measure in Prop. 2.4.

Scope / honesty
---------------
Everything numerical here is a *calculator* for the published argument.  The
analytic holonomy bound (Thm 2.1 / 2.6) itself is imported, not re-proved.  The
paper's explicit constant mu(pi) <= 15.086 is quoted, not reproduced (its gamma,
rho and Remark 2.7 constants are not printed in the ICM text).
"""
from __future__ import annotations

from fractions import Fraction
from math import comb, gcd
from typing import Dict, List, Sequence, Tuple

import mpmath
import numpy as np

PI = float(np.pi)

# --------------------------------------------------------------------------
# 1. Exact series of A, B, H (Eq. 3.13) and the denominator type
# --------------------------------------------------------------------------


def lcm_upto(m: int) -> int:
    """[1, ..., m] = lcm(1..m) (=1 for m <= 0)."""
    r = 1
    for i in range(2, m + 1):
        r = r * i // gcd(r, i)
    return r


def A_coeffs(N: int) -> List[Fraction]:
    """(1-4z^2)^{-1/2} = sum_m C(2m,m) z^{2m}  (integer coefficients)."""
    return [Fraction(comb(n, n // 2)) if n % 2 == 0 else Fraction(0) for n in range(N)]


def arcsin2z_coeffs(N: int) -> List[Fraction]:
    """arcsin(2z) = sum_m 2 C(2m,m) z^{2m+1}/(2m+1)."""
    c = [Fraction(0)] * N
    for m in range(N):
        if 2 * m + 1 < N:
            c[2 * m + 1] = Fraction(2 * comb(2 * m, m), 2 * m + 1)
    return c


def series_mul(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    N = min(len(a), len(b))
    c = [Fraction(0)] * N
    for i in range(N):
        if a[i]:
            ai = a[i]
            for j in range(N - i):
                if b[j]:
                    c[i + j] += ai * b[j]
    return c


def B_coeffs(N: int) -> List[Fraction]:
    """B(z) = -2 A(z) arcsin(2z)."""
    return [-2 * x for x in series_mul(A_coeffs(N), arcsin2z_coeffs(N))]


def denominator_type_ok(N: int, kmax: int) -> Dict[int, List[int]]:
    """For j=1..kmax return the list of n<N violating
    den(coeff_n B^j) | prod_{i=1}^{j} [1..floor(n/i)]   (empty list = verified)."""
    B = B_coeffs(N)
    P = [Fraction(1)] + [Fraction(0)] * (N - 1)
    out: Dict[int, List[int]] = {}
    for j in range(1, kmax + 1):
        P = series_mul(P, B)
        bad = []
        for n in range(N):
            D = 1
            for i in range(1, j + 1):
                D *= lcm_upto(n // i)
            if (P[n] * D).denominator != 1:
                bad.append(n)
        out[j] = bad
    return out


def H_eval_series(z: complex, N: int = 400) -> complex:
    """Evaluate H(z) = B(z) - pi A(z) by its Taylor series (|z| < 1/2)."""
    A = A_coeffs(N)
    B = B_coeffs(N)
    s = 0j
    zp = 1 + 0j
    for n in range(N):
        s += (float(B[n]) - PI * float(A[n])) * zp
        zp *= z
    return s


def H_closed(z: complex) -> complex:
    """H(z) = -(1-4z^2)^{-1/2} (2 arcsin(2z) + pi), principal branches."""
    z = mpmath.mpc(z)
    return complex(-(2 * mpmath.asin(2 * z) + mpmath.pi) / mpmath.sqrt(1 - 4 * z * z))


# --------------------------------------------------------------------------
# 2. Uniformizing maps of Lemma 3.2
# --------------------------------------------------------------------------


def psi_general(alpha: complex, beta: complex, z: complex) -> complex:
    """psi_{a,b}(z) = (a+b)/2 (1 - cosh(z/s)) + s sinh(z/s),  s = sqrt(a b)."""
    a, b, z = mpmath.mpc(alpha), mpmath.mpc(beta), mpmath.mpc(z)
    s = mpmath.sqrt(a * b)
    return complex((a + b) / 2 * (1 - mpmath.cosh(z / s)) + s * mpmath.sinh(z / s))


def phi_general(alpha: complex, beta: complex, z: complex, u: complex | None = None) -> complex:
    """Eq. (3.5): phi_{a,b}(z) = a (1 - sinh(sqrt(u (u - z tanh(u)/a)))^2 / sinh(u)^2),
    with u = (1/2) log((sqrt b + sqrt a)/(sqrt b - sqrt a)) unless given."""
    a, b, z = mpmath.mpc(alpha), mpmath.mpc(beta), mpmath.mpc(z)
    if u is None:
        u = mpmath.log((mpmath.sqrt(b) + mpmath.sqrt(a)) / (mpmath.sqrt(b) - mpmath.sqrt(a))) / 2
    u = mpmath.mpc(u)
    w = mpmath.sqrt(u * (u - z * mpmath.tanh(u) / a))
    return complex(a * (1 - mpmath.sinh(w) ** 2 / mpmath.sinh(u) ** 2))


def psi_pi(z):
    """Closed form of psi_{-1/2,1/2}: sin(2z)/2 (numpy-vectorized)."""
    return np.sin(2 * np.asarray(z, dtype=complex)) / 2


def phi_pi(z):
    """Closed form of phi_{-1/2,1/2} (u = i pi/4): -cos(sqrt(pi^2/4 + 2 pi z))/2."""
    z = np.asarray(z, dtype=complex)
    return -np.cos(np.sqrt(PI ** 2 / 4 + 2 * PI * z)) / 2


def pullback_H_phi(z: complex) -> complex:
    """Closed form of H(phi(z)) = -2v/sin v, v = sqrt(pi^2/4 + 2 pi z)."""
    v = mpmath.sqrt(mpmath.pi ** 2 / 4 + 2 * mpmath.pi * mpmath.mpc(z))
    return complex(-2 * v / mpmath.sin(v))


def pullback_H_psi(z: complex) -> complex:
    """Closed form of H(psi(z)) = -(4z + pi)/cos(2z)."""
    z = mpmath.mpc(z)
    return complex(-(4 * z + mpmath.pi) / mpmath.cos(2 * z))


def critical_values_phi(nmax: int = 6) -> List[complex]:
    """Critical points of phi_pi: v = n pi (n != 0), critical values -cos(n pi)/2 = +-1/2."""
    return [complex(-np.cos(n * PI) / 2) for n in range(1, nmax + 1)]


# --------------------------------------------------------------------------
# 3. Jensen-exact energy I(f) = iint log|f(z)-f(w)|
# --------------------------------------------------------------------------


def _jensen_sum(roots: np.ndarray) -> np.ndarray:
    """sum over roots a with |a|<1 of log(1/|a|), along last axis."""
    r = np.abs(roots)
    with np.errstate(divide="ignore"):
        contrib = np.where(r < 1.0, -np.log(np.maximum(r, 1e-300)), 0.0)
    return contrib.sum(axis=-1)


def log_abs_sin(w: np.ndarray) -> np.ndarray:
    """Overflow-free log|sin w| = |Im w| - log 2 + log|1 - exp(2 i s w)|, s = sign(Im w)."""
    w = np.asarray(w, dtype=complex)
    s = np.where(w.imag >= 0, 1.0, -1.0)
    with np.errstate(divide="ignore"):
        return np.abs(w.imag) - np.log(2.0) + np.log(np.abs(1 - np.exp(2j * s * w)))


def energy_psi(R: float, n_theta: int = 8192) -> float:
    """I(psi(R .)) with psi(z) = sin(2z)/2.

    Inner w-integral by Jensen: log|f(z)-f(0)| + sum_{|a|<1, f(a)=f(z)} log 1/|a|,
    with preimages a = z + pi n/R  and  a = pi/(2R) - z + pi n/R."""
    th = (np.arange(n_theta) + 0.5) * 2 * PI / n_theta
    z = np.exp(1j * th)
    logfz = log_abs_sin(2 * R * z) - np.log(2.0)
    nmax = int(np.ceil(2 * R / PI)) + 3
    n = np.arange(-nmax, nmax + 1)
    a1 = z[:, None] + PI * n[None, :] / R
    a2 = PI / (2 * R) - z[:, None] + PI * n[None, :] / R
    inner = logfz + _jensen_sum(a1) + _jensen_sum(a2)
    return float(inner.mean())


def energy_phi(R: float, n_theta: int = 8192) -> float:
    """I(phi(R^2 .)) with phi(t) = -cos(sqrt(pi^2/4 + 2 pi t))/2.

    Preimages of phi(R^2 z): R^2 a = ((v + 2 pi n)^2 - pi^2/4)/(2 pi), v^2 = pi^2/4 + 2 pi R^2 z."""
    th = (np.arange(n_theta) + 0.5) * 2 * PI / n_theta
    z = np.exp(1j * th)
    v = np.sqrt(PI ** 2 / 4 + 2 * PI * R * R * z)
    logfz = log_abs_sin(v + PI / 2) - np.log(2.0)
    nmax = int(np.ceil((np.abs(v).max() + np.sqrt(2 * PI * R * R + PI ** 2)) / (2 * PI))) + 3
    n = np.arange(-nmax, nmax + 1)
    a = ((v[:, None] + 2 * PI * n[None, :]) ** 2 - PI ** 2 / 4) / (2 * PI * R * R)
    inner = logfz + _jensen_sum(a)
    return float(inner.mean())


def energy_bruteforce(f, n: int = 600) -> float:
    """Brute-force 2D midpoint estimate of iint log|f(z)-f(w)| (for cross-checks only)."""
    th = (np.arange(n) + 0.5) * 2 * PI / n
    tw = (np.arange(n) + 0.25) * 2 * PI / n  # offset grid avoids the diagonal
    fz = f(np.exp(1j * th))
    fw = f(np.exp(1j * tw))
    return float(np.log(np.abs(fz[:, None] - fw[None, :])).mean())


# --------------------------------------------------------------------------
# 4. Denominator cap tau(b) of Theorem 2.1
# --------------------------------------------------------------------------


def tau_b(b: Sequence[Sequence[Fraction]]) -> Fraction:
    """tau(b) = (1/m^2) sum_i (2i-1) sigma_i (Thm 2.1); validates column shape."""
    m = len(b)
    r = len(b[0])
    for j in range(r):
        col = [Fraction(b[i][j]) for i in range(m)]
        bj = col[-1]
        if any(x < 0 for x in col) or any(x not in (0, bj) for x in col) or col != sorted(col):
            raise ValueError("column %d not of form 0=..=0<b_j=..=b_j" % j)
    sig = [sum(Fraction(x) for x in row) for row in b]
    return sum((2 * i + 1) * sig[i] for i in range(m)) / Fraction(m * m)


def b_matrix_powers(k: int) -> List[List[Fraction]]:
    """Cap matrix for (1, H, ..., H^k): row i (function H^i) has b_{i,j} = 1/j for j <= i."""
    return [[Fraction(1, j) if j <= i else Fraction(0) for j in range(1, k + 1)] for i in range(k + 1)]


def tau_powers(k: int) -> Fraction:
    """Exact tau for {1,H,..,H^k} = H_k - k/(2(k+1))  (<= H_k = sum 1/j used in the paper)."""
    if k == 0:
        return Fraction(0)
    return harmonic(k) - Fraction(k, 2 * (k + 1))


def tau_powers_matrix(k: int) -> Fraction:
    """Same quantity computed directly from the Thm 2.1 definition (for verification)."""
    return tau_b(b_matrix_powers(k)) if k else Fraction(0)


def harmonic(k: int) -> Fraction:
    return sum((Fraction(1, j) for j in range(1, k + 1)), Fraction(0))


# --------------------------------------------------------------------------
# 5. Holonomy quotient of §3.3 and contradiction certificates
# --------------------------------------------------------------------------


def holonomy_quotient(d: int, k: int, R: float, sharp_tau: bool = True,
                      n_theta: int = 8192) -> Dict[str, float]:
    """§3.3 quotient with phi_{-1/2,1/2}(R^2 z) at the overconvergent embedding and
    psi_{-1/2,1/2}(R z) at the other d-1 embeddings (each weight 1/d)."""
    Iphi = energy_phi(R, n_theta)
    Ipsi = energy_psi(R, n_theta) if d > 1 else 0.0
    num = (Iphi + (d - 1) * Ipsi) / d
    tau = float(tau_powers(k) if sharp_tau else harmonic(k))
    den = (d + 1) / d * float(np.log(R)) - tau
    Q = num / den if den > 0 else float("inf")
    return {"d": d, "k": k, "R": R, "I_phi": Iphi, "I_psi": Ipsi, "numerator": num,
            "tau": tau, "slope": den, "quotient": Q, "m": k + 1,
            "contradiction": bool(den > 0 and Q < k + 1)}


def contradiction_certificate(d: int, kmax: int = 400, sharp_tau: bool = True,
                              R_grid: Sequence[float] | None = None) -> Dict[str, float] | None:
    """Smallest k <= kmax for which some R on the grid gives Q(d,k,R) < k+1."""
    if R_grid is None:
        R_grid = list(np.geomspace(1.5, 80.0, 60))
    cache = {R: (energy_phi(R, 4096), energy_psi(R, 4096) if d > 1 else 0.0) for R in R_grid}
    for k in range(1, kmax + 1):
        tau = float(tau_powers(k) if sharp_tau else harmonic(k))
        best = None
        for R in R_grid:
            den = (d + 1) / d * float(np.log(R)) - tau
            if den <= 0:
                continue
            Iphi, Ipsi = cache[R]
            Q = (Iphi + (d - 1) * Ipsi) / d / den
            if best is None or Q < best[0]:
                best = (Q, R)
        if best is not None and best[0] < k + 1:
            out = holonomy_quotient(d, k, best[1], sharp_tau)
            if out["contradiction"]:
                return out
    return None


# --------------------------------------------------------------------------
# 6. Explicit irrationality measure from Prop. 2.4 (Eq. 2.4)
# --------------------------------------------------------------------------


def mu_bound_eq24(m: int, energy: float, log_phi_prime: float, tau: float,
                  gamma: float, rho: float) -> float:
    """Prop. 2.4: m <= I / (L - tau - (1-g)(2/mu - (1-g)/mu^2) log(1/rho)).

    If eta were approximable with exponent mu, the inequality must hold; solve for the
    largest mu at which it *fails*, i.e. the returned value mu* is an upper bound for
    mu(eta) (requires m*(L - tau) > I, i.e. the qualitative contradiction).  Returns inf
    if no qualitative contradiction."""
    L = log_phi_prime
    if m * (L - tau) <= energy:
        return float("inf")
    if gamma >= 1 or rho >= 1:
        return 2.0  # no penalty term: contradiction for every mu
    c = (1 - gamma) * np.log(1 / rho)
    target = L - tau - energy / m  # need c*(2/mu - (1-g)/mu^2) < target for contradiction
    # g(mu) = c(2/mu - (1-g)/mu^2) is decreasing for mu >= 1-g; bisection on [1, 1e6]
    lo, hi = 1.0, 1e6
    g = lambda mu: c * (2 / mu - (1 - gamma) / mu ** 2)
    if g(hi) >= target:
        return float("inf")
    if g(lo) < target:
        return lo
    for _ in range(200):
        mid = (lo + hi) / 2
        if g(mid) < target:
            hi = mid
        else:
            lo = mid
    return hi


def summary(dmax: int = 3) -> Dict[str, object]:
    """Compact report used by the blueprint and by the board milestone."""
    rows = []
    for d in range(1, dmax + 1):
        cert = contradiction_certificate(d)
        rows.append(cert)
    return {"source": "arXiv:2510.04156 §3.3, Thm 2.1, Lemma 3.2, Eq. 3.13",
            "certificates": rows,
            "denominator_type_violations": denominator_type_ok(40, 4)}


if __name__ == "__main__":  # pragma: no cover
    import json
    print(json.dumps(summary(), indent=1, default=float))
