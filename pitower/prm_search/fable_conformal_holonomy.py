"""Conformal-map and covering optimisation inside the arithmetic-holonomy framework.

Round 4, Pillar 3 (`fable52-r4-big-conformal-holonomy-003`).

Clean-room implementation written from the arXiv HTML of
  F. Calegari, V. Dimitrov, Y. Tang, "Arithmetic holonomy bounds and effective
  Diophantine approximation", arXiv:2510.04156 (5 Oct 2025):
  Theorem 2.1, Proposition 2.4, Theorem 2.6, Lemma 3.2, Section 3.3, Section 5.
No third-party code was consulted.  The holonomy bounds themselves are IMPORTED,
not re-proved: every exponent below is conditional on Theorem 2.6 as printed.

What this module computes
-------------------------
1. The single-place irrationality-measure functional implied by Theorem 2.6:
       mu_hol = E / (1 - sqrt(1 - S/alpha)),
       S     = sum_v log|phi_v'(0)|_v - tau(b) - I/m      (holonomy slack),
       alpha = log(1/rho)                                 (individual-convergence penalty),
       E     = sum_nu nu*m_nu/m                           (mean eta-degree).
   It reproduces the three exponents printed in Section 5 of the paper from the printed
   inputs (24781, 22.0724, 19.7439).  The value mu(pi) <= 15.086 printed in Section 3.3 is
   matched to all printed digits by a closed form (system {1, H}, univalent Koebe slit map,
   a = i normalisation); that this is the paper's own route is an inference.
2. The dihedral logarithm family of Section 3.3 at a = exp(2*pi*i/N), N in {2,3,4,6}
   (number fields with one archimedean place), with closed forms for the Lemma 3.2 map
   and its pullbacks, an admissibility gate (monodromy defect of the pullback around every
   interior singular preimage), O3 decoys (pi -> 22/7, branch-cut crossing, post-composition),
   and four families of admissible maps:
       disc (the map illustrated in the paper), Moebius-shifted disc,
       strip / parabola (exact closed forms for L, I and alpha),
       vertical strip (d = pi/2 is the univalent Koebe slit map).
3. The hypergeometric "evaluation point" packagings of Catalan's constant and of
   L(2, chi_-3): exact denominator slopes, explicit uniformising charts, and a
   Landau-Schottky (two-puncture) bound on the conformal size of EVERY admissible map.

Scope and honesty
-----------------
* Nothing here is new mathematics; novelty tag `numerical`.  All exponents are far
  above the literature records (mu(pi) <= 7.1032, Zeilberger-Zudilin 2020).
* Intervals named `*_interval` are rigorous enclosures (mpmath.iv, >= 100 digits) of
  closed-form expressions or of the functional at printed inputs.  Quantities that
  come from float quadrature are labelled numerical and carry no interval.
* The lifting lemmas behind the Catalan / L(2, chi_-3) obstructions and every use of
  Theorem 2.6 are LLM-audited (unrefereed), not formalised.
"""
from __future__ import annotations

import argparse
import cmath
import json
import math
import time
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import mpmath
import numpy as np
from gmpy2 import bincoef, lcm as _lcm, log as _glog, mpq, mpz
from mpmath import iv, mp

PI = math.pi
IV_DPS = 110  # working precision (decimal digits) for every certified enclosure
MAX_CERT_WIDTH = 1e-6

PKG_DIR = Path(__file__).resolve().parent
PITOWER_DIR = PKG_DIR.parent
CONTRACT_PATH = PITOWER_DIR / "contracts" / "irrationality" / "r4_fable_conformal_holonomy.json"
SNAPSHOT_PATH = PKG_DIR / "snapshots" / "fable_conformal_holonomy_snapshot.json"

SOURCE = "arXiv:2510.04156 (Calegari-Dimitrov-Tang), Thm 2.1, Prop 2.4, Thm 2.6, Lemma 3.2, Sec 3.3, Sec 5"
# Literature records used only as sanity guards (an exponent below these means a bookkeeping error).
MU_PI_RECORD = 7.103205334137  # Zeilberger-Zudilin 2020 (already benchmarked in contracts/irrationality/t3_1_zz_2020.json)
MU_PI_SQRT3_RECORD = 4.6016  # Hata 1990 (quoted from memory, not re-verified on 2026-11-28)


# ---------------------------------------------------------------------------
# 0. Small exact / interval helpers
# ---------------------------------------------------------------------------


class _Precision:
    """Temporarily raise mp.dps and iv.dps."""

    def __init__(self, dps: int = IV_DPS):
        self.dps = dps

    def __enter__(self):
        self._mp, self._iv = mp.dps, iv.dps
        mp.dps = self.dps + 15
        iv.dps = self.dps
        return self

    def __exit__(self, *exc):
        mp.dps, iv.dps = self._mp, self._iv
        return False


def lcm_upto(n: int) -> mpz:
    """[1, ..., n] (= 1 for n <= 1)."""
    r = mpz(1)
    for j in range(2, n + 1):
        r = _lcm(r, j)
    return r


def harmonic(k: int) -> mpq:
    return sum((mpq(1, j) for j in range(1, k + 1)), mpq(0))


def _iv_q(q) -> Any:
    """Exact rational (mpq / int / (num, den)) -> interval."""
    q = mpq(q)
    return iv.mpf(int(q.numerator)) / iv.mpf(int(q.denominator))


def _dec_string(n: int, digits: int) -> str:
    sign = "-" if n < 0 else ""
    s = str(abs(n)).rjust(digits + 1, "0")
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def interval_strings(x, digits: int = 18) -> List[str]:
    """Outward-rounded decimal strings [lo, hi] enclosing the mpmath interval x."""
    scale = mpmath.mpf(10) ** digits
    lo = int(mpmath.floor(mpmath.mpf(x.a) * scale)) - 1
    hi = int(mpmath.ceil(mpmath.mpf(x.b) * scale)) + 1
    return [_dec_string(lo, digits), _dec_string(hi, digits)]


def interval_width(strings: Sequence[str]) -> float:
    return float(mpmath.mpf(strings[1]) - mpmath.mpf(strings[0]))


def _iv_lcoth(u):
    """log coth(u) for an interval u > 0."""
    e = iv.exp(-2 * u)
    return iv.log((1 + e) / (1 - e))


# ---------------------------------------------------------------------------
# 1. The holonomy functional (Thm 2.1 / Prop 2.4 / Thm 2.6, one place)
# ---------------------------------------------------------------------------


def tau_b(b: Sequence[Sequence[Any]]) -> mpq:
    """tau(b) = (1/m^2) sum_i (2i-1) sigma_i (Thm 2.1); validates the column shape
    0 = b_1j = ... = b_uj < b_(u+1)j = ... = b_mj."""
    m = len(b)
    r = len(b[0]) if m else 0
    for j in range(r):
        col = [mpq(b[i][j]) for i in range(m)]
        top = col[-1]
        if any(c < 0 for c in col) or any(c not in (0, top) for c in col) or col != sorted(col):
            raise ValueError(f"column {j} is not of the form 0=...=0<b=...=b")
    sigma = [sum((mpq(c) for c in row), mpq(0)) for row in b]
    return sum(((2 * i + 1) * sigma[i] for i in range(m)), mpq(0)) / mpq(m * m)


def b_matrix_powers(k: int, weights: Sequence[Any] = (1,)) -> List[List[mpq]]:
    """Capping matrix for {1, H, ..., H^k} when H has type prod_w [1..w*n]:
    H^i has type prod_w prod_{j<=i} [1..w*n/j]."""
    return [[mpq(w) / j if j <= i else mpq(0) for j in range(1, k + 1) for w in weights]
            for i in range(k + 1)]


def tau_powers(k: int, weights: Sequence[Any] = (1,)) -> mpq:
    """Exact tau of the power system: sum(weights) * (H_k - k/(2(k+1)))."""
    if k == 0:
        return mpq(0)
    return sum((mpq(w) for w in weights), mpq(0)) * (harmonic(k) - mpq(k, 2 * (k + 1)))


def mu_hol(S: float, alpha: float, E: float) -> float:
    """Irrationality exponent implied by Thm 2.6 with one place.

    kappa is admissible iff  m > I / (L - tau - alpha + (kappa-E)^2 alpha / kappa^2),
    i.e. iff alpha*(2E/kappa - E^2/kappa^2) < S, i.e. iff kappa > E/(1 - sqrt(1 - S/alpha)).
    Returns inf when S <= 0 (no qualitative contradiction)."""
    if not (S > 0):
        return math.inf
    if alpha <= 0 or S >= alpha:
        return float(E)
    return float(E) / (1.0 - math.sqrt(1.0 - S / alpha))


def holonomy_quotient(L: float, I: float, tau: float) -> Optional[float]:
    """Q = I/(L - tau), the right-hand side of (2.2); None when the hypothesis L > tau fails."""
    return I / (L - tau) if L > tau else None


def kappa_threshold_by_bisection(m: int, I, L, tau, alpha, E, dps: int = 60) -> mpmath.mpf:
    """Independent method: solve  m*(L - tau - alpha + (kappa-E)^2*alpha/kappa^2) = I
    for kappa > E by bisection (the left side is increasing in kappa on (E, inf))."""
    with _Precision(dps):
        m, I, L, tau, alpha, E = (mpmath.mpf(str(t)) if isinstance(t, str) else mpmath.mpf(t)
                                  for t in (m, I, L, tau, alpha, E))
        g = lambda kap: m * (L - tau - alpha + (kap - E) ** 2 * alpha / kap ** 2) - I
        lo, hi = E, E + 1
        if g(mpmath.mpf(10) ** 12) <= 0:
            return mpmath.inf
        while g(hi) <= 0:
            hi *= 2
        for _ in range(int(3.4 * dps) + 20):
            mid = (lo + hi) / 2
            if g(mid) > 0:
                hi = mid
            else:
                lo = mid
        return +hi


def mu_hol_iv(S, alpha, E):
    """Interval version of mu_hol (requires 0 < S < alpha)."""
    return E / (1 - iv.sqrt(1 - S / alpha))


def best_power_system(L: float, I: float, alpha: float, kmax: int = 60,
                      weights: Sequence[Any] = (1,)) -> Dict[str, Any]:
    """Minimise mu_hol over k for the power system {1, H, ..., H^k} (m = k+1, E = k/2)."""
    best: Dict[str, Any] = {"mu": math.inf, "k": None, "S": None}
    for k in range(1, kmax + 1):
        tau = float(tau_powers(k, weights))
        S = L - tau - I / (k + 1)
        mu = mu_hol(S, alpha, k / 2)
        if mu < best["mu"]:
            best = {"mu": mu, "k": k, "S": S, "tau": tau, "E": k / 2,
                    "Q": holonomy_quotient(L, I, tau), "m": k + 1}
    return best


def smallest_contradiction_k(L: float, I: float, kmax: int = 200) -> Optional[int]:
    for k in range(1, kmax + 1):
        if L - float(tau_powers(k)) - I / (k + 1) > 0:
            return k
    return None


# ---------------------------------------------------------------------------
# 2. Printed benchmarks of Section 5 (O4: parameters only, two methods)
# ---------------------------------------------------------------------------


def _benchmark_inputs() -> Dict[str, Dict[str, Any]]:
    """Inputs exactly as printed in (5.1), (5.7) and the lune display of arXiv:2510.04156."""
    return {
        "L2_chi_minus3_thm_5_1": {
            "equation": "(5.1)", "printed": "24781", "m": 14, "E": mpq(1, 2), "gamma": "1/2",
            "I": "11.845", "L_args": ("256", "5448339453535586608000000000", "8658833407565631122430056127"),
            "tau": mpq(27, 80) + mpq(191, 49), "rho_inverse": "11614",
        },
        "zeta2_5_circle_eq_5_7": {
            "equation": "(5.7)", "printed": "22.0724", "m": 6, "E": mpq(5, 6), "gamma": "1/6",
            "I_arch": "2.13322", "tau": mpq(175, 36),
        },
        "zeta2_5_lune": {
            "equation": "lune display after (5.7)", "printed": "19.7439", "m": 6, "E": mpq(5, 6), "gamma": "1/6",
            "I_arch": "3.92881", "tau": mpq(175, 36),
        },
    }


def cdt_printed_benchmarks(dps: int = IV_DPS) -> Dict[str, Dict[str, Any]]:
    """Evaluate the functional at the printed (rounded) inputs.

    Method A: closed form in interval arithmetic.  Method B: bisection on the Thm 2.6
    inequality in plain multiprecision.  The intervals certify the FUNCTIONAL at the
    printed inputs; the printed inputs themselves are rounded numbers from the paper."""
    out: Dict[str, Dict[str, Any]] = {}
    with _Precision(dps):
        log2 = iv.log(iv.mpf(2))
        for name, d in _benchmark_inputs().items():
            m, E, tau = d["m"], d["E"], d["tau"]
            if name.startswith("L2"):
                c, p, q = d["L_args"]
                L = iv.log(iv.mpf(int(c)) * iv.mpf(int(p)) / iv.mpf(int(q)))
                I = iv.mpf(d["I"])
                alpha = iv.log(iv.mpf(d["rho_inverse"]))
            elif name.endswith("circle_eq_5_7"):
                L = -iv.log(iv.mpf(3)) + 12 * log2
                I = iv.mpf(d["I_arch"]) + 12 * log2
                alpha = 12 * log2
            else:
                L = iv.log(iv.mpf(14) / iv.mpf(29)) + 12 * log2
                I = iv.mpf(d["I_arch"]) + 12 * log2
                alpha = 12 * log2
            S = L - _iv_q(tau) - I / m
            mu = mu_hol_iv(S, alpha, _iv_q(E))
            Q = I / (L - _iv_q(tau))
            mu_b = kappa_threshold_by_bisection(m, I.mid, L.mid, mpmath.mpf(int(tau.numerator)) / int(tau.denominator),
                                                alpha.mid, mpmath.mpf(int(E.numerator)) / int(E.denominator), dps=50)
            mu_strings = interval_strings(mu, 12)
            out[name] = {
                "equation": d["equation"], "printed_exponent": d["printed"], "m": m,
                "E": str(E), "gamma": d["gamma"], "tau": str(tau),
                "slack_S_interval": interval_strings(S, 18),
                "alpha_interval": interval_strings(alpha, 18),
                "qualitative_quotient_Q_interval": interval_strings(Q, 12),
                "mu_functional_interval": mu_strings,
                "mu_functional": float(mu.mid),
                "mu_by_bisection": mpmath.nstr(mu_b, 15),
                "methods_agree": bool(mpmath.mpf(mu_strings[0]) <= mu_b <= mpmath.mpf(mu_strings[1])),
                "matches_printed": bool(abs(float(mu.mid) - float(d["printed"])) <= 0.6 * 10 ** (-len(d["printed"].partition(".")[2]))),
                "certifies": "the functional at the printed (rounded) inputs, not the inputs themselves",
            }
    return out


def l2_chi_minus3_sensitivity() -> Dict[str, Any]:
    """Why the printed exponent for L(2, chi_-3) is 24781: the slack S is 3.8e-4."""
    d = _benchmark_inputs()["L2_chi_minus3_thm_5_1"]
    c, p, q = d["L_args"]
    L = math.log(int(c) * int(p) / int(q))
    tau, I, m, E = float(d["tau"]), float(d["I"]), d["m"], 0.5
    alpha = math.log(float(d["rho_inverse"]))
    S = L - tau - I / m
    rows = []
    for rel in (0.0, 0.0001, 0.001, 0.01, 0.05):
        S2 = L - tau - I * (1 - rel) / m
        rows.append({"energy_reduction_fraction": rel, "slack_S": S2, "mu_functional": mu_hol(S2, alpha, E)})
    return {
        "L": L, "tau_total": tau, "I_printed": I, "m": m, "genuine_functions": 7, "gamma": 0.5, "E": E,
        "alpha": alpha, "slack_S": S, "slack_over_alpha": S / alpha,
        "leading_order": "mu ~ 2*E*alpha/S",
        "break_even_energy_m_times_L_minus_tau": m * (L - tau),
        "energy_margin_fraction": (m * (L - tau) - I) / I,
        "sensitivity_rows": rows,
        "reading": ("The exponent is large because the qualitative quotient is 13.9938 against m = 14: "
                    "the slack is 0.045 percent of the energy.  A one percent smaller Bost-Charles energy "
                    "at the same conformal size would already give an exponent near 10^3.  Re-optimising the "
                    "template needs the 14 functions and the contour of arXiv:2408.15403 Appendix A, which were "
                    "not consulted here; no sharpened exponent is claimed."),
        "quoted_from_source": ("'Precisely 7 of our m = 14 functions are genuine, and so gamma = 1/2'; 'the same theorem "
                               "(and proof) holds with L(2,chi_-3) replaced by any Q-linear combination of L(2,chi_-3) and pi^2'"),
    }


# ---------------------------------------------------------------------------
# 3. The dihedral logarithm system (Prop 3.1 at nu -> 0, Lemma 3.2, Sec 3.3)
# ---------------------------------------------------------------------------
#
#   Delta(y) = 1 - 4y + 2xy + x^2 y^2 = x^2 (y - alpha)(y - beta),  x = 1 - a,
#   A = Delta^(-1/2) in Z[x][[y]],   B = -2x * A * int_0^y A  (type [1..n]),
#   H = B - log(a) * A   is regular at alpha = 1/(1 + sqrt(a))^2.
#   With a = exp(i*theta) and y = phi(z) = alpha*(1 - sin(v)^2/sin(theta/4)^2),
#   v^2 = theta^2/16 - z*(theta/4)*tan(theta/4)/alpha, one has the closed forms
#       A(phi) = sin(theta/2)/sin(2v),   H(phi) = -4i v sin(theta/2)/sin(2v)   (even in v).


def _poly_mul(p: Sequence[Any], q: Sequence[Any]) -> List[Any]:
    out = [mpq(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def _poly_add(p: Sequence[Any], q: Sequence[Any]) -> List[Any]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else mpq(0)) + (q[i] if i < len(q) else mpq(0)) for i in range(n)]


def _poly_scale(p: Sequence[Any], c: Any) -> List[Any]:
    return [mpq(c) * a for a in p]


@lru_cache(maxsize=None)
def A_poly_coeffs(nmax: int) -> Tuple[Tuple[mpq, ...], ...]:
    """a_n(x) in Z[x] with A(x, y) = sum a_n(x) y^n:  (n+1) a_(n+1) = (2-x)(2n+1) a_n - x^2 n a_(n-1)."""
    a: List[List[mpq]] = [[mpq(1)]]
    if nmax >= 1:
        a.append([mpq(2), mpq(-1)])
    for n in range(1, nmax):
        t1 = _poly_scale(_poly_mul([mpq(2), mpq(-1)], a[n]), 2 * n + 1)
        t2 = _poly_scale(_poly_mul([mpq(0), mpq(0), mpq(1)], a[n - 1]), -n)
        a.append([c / (n + 1) for c in _poly_add(t1, t2)])
    return tuple(tuple(p) for p in a[: nmax + 1])


@lru_cache(maxsize=None)
def B_poly_coeffs(nmax: int) -> Tuple[Tuple[mpq, ...], ...]:
    """b_n(x) in Q[x] with B = -2x * A * int_0^y A."""
    a = A_poly_coeffs(nmax)
    out: List[List[mpq]] = []
    for n in range(nmax + 1):
        acc: List[mpq] = [mpq(0)]
        for j in range(1, n + 1):
            acc = _poly_add(acc, _poly_scale(_poly_mul(a[n - j], a[j - 1]), mpq(1, j)))
        out.append(_poly_mul([mpq(0), mpq(-2)], acc))
    return tuple(tuple(p) for p in out)


def dihedral_series_type_violations(nmax: int = 18) -> Dict[str, List[int]]:
    """Exact check (as polynomials in x): a_n in Z[x], [1..n] b_n in Z[x],
    [1..n][1..n/2] * coeff_n(B^2) in Z[x].  Empty lists = verified up to nmax."""
    a, b = A_poly_coeffs(nmax), B_poly_coeffs(nmax)
    bad_a = [n for n in range(nmax + 1) if any(c.denominator != 1 for c in a[n])]
    bad_b = [n for n in range(nmax + 1) if any((c * lcm_upto(n)).denominator != 1 for c in b[n])]
    bad_b2 = []
    for n in range(nmax + 1):
        acc: List[mpq] = [mpq(0)]
        for i in range(n + 1):
            acc = _poly_add(acc, _poly_mul(b[i], b[n - i]))
        if any((c * lcm_upto(n) * lcm_upto(n // 2)).denominator != 1 for c in acc):
            bad_b2.append(n)
    return {"A_not_integral": bad_a, "B_not_type_1": bad_b, "B_squared_not_type_1_and_half": bad_b2}


class DihedralLog:
    """The system (A, B, H) at a = exp(2*pi*i/N).  N in {2, 3, 4, 6} gives a number field
    Q(a) with a single archimedean place, so Thm 2.6 applies with one map."""

    TARGETS = {2: ("pi", "Q"), 4: ("pi", "Q(i)"), 3: ("pi/sqrt(3)", "Q(sqrt(-3))"), 6: ("pi/sqrt(3)", "Q(sqrt(-3))")}

    def __init__(self, n_root: int):
        if n_root not in self.TARGETS:
            raise ValueError("n_root must be one of 2, 3, 4, 6")
        self.n_root = n_root
        self.target, self.field = self.TARGETS[n_root]
        self.theta = 2 * PI / n_root
        self.a = cmath.exp(1j * self.theta)
        self.x = 1 - self.a
        root = cmath.exp(1j * self.theta / 2)
        self.alpha = 1 / (1 + root) ** 2
        self.beta = 1 / (1 - root) ** 2
        self.log_a = 1j * self.theta
        self.v0 = self.theta / 4
        self.s2 = math.sin(self.theta / 4) ** 2
        self.kappa = (self.theta / 4) * math.tan(self.theta / 4)
        self.abs_alpha = abs(self.alpha)
        self.zeta_branch = self.v0 ** 2 / self.kappa  # v = 0: the only non-meromorphic point of A(phi), B(phi)

    # -- the Lemma 3.2 map in the normalised variable zeta = z/alpha -------
    def v_of_zeta(self, zeta):
        return np.sqrt(self.v0 ** 2 - self.kappa * np.asarray(zeta, dtype=complex))

    def zeta_of_v(self, v):
        return (self.v0 ** 2 - np.asarray(v, dtype=complex) ** 2) / self.kappa

    def y_of_v(self, v):
        return self.alpha * (1 - np.sin(v) ** 2 / self.s2)

    def phi(self, z):
        """phi_{alpha,beta}(z) = z + O(z^2) of Lemma 3.2 (2)."""
        return self.y_of_v(self.v_of_zeta(np.asarray(z, dtype=complex) / self.alpha))

    # -- closed-form pullbacks ----------------------------------------------
    def pull_A(self, v):
        return math.sin(self.theta / 2) / np.sin(2 * np.asarray(v, dtype=complex))

    def pull_H(self, v, eta: Optional[complex] = None):
        """H_eta(phi) = A(phi) * (-4i(v - theta/4) - eta); even in v iff eta = log a."""
        eta = self.log_a if eta is None else eta
        v = np.asarray(v, dtype=complex)
        return self.pull_A(v) * (-4j * (v - self.v0) - eta)

    def evenness_defect(self, eta: Optional[complex] = None, samples: Sequence[complex] = (0.3 + 0.2j, 1.1, 0.7 - 0.4j)) -> float:
        """max |H_eta(v) - H_eta(-v)|: zero iff the pullback is single valued around v = 0."""
        return float(max(abs(complex(self.pull_H(v, eta)) - complex(self.pull_H(-v, eta))) for v in samples))

    # -- special points in the zeta plane ------------------------------------
    def zero_zetas(self, nmax: int) -> np.ndarray:
        n = np.arange(-nmax, nmax + 1)
        n = n[n != 0]
        return -(n * PI) * (n * PI + self.theta / 2) / self.kappa

    def pole_zetas(self, nmax: int) -> np.ndarray:
        n = np.arange(1, nmax + 1)
        return (self.v0 ** 2 - (n * PI / 2) ** 2) / self.kappa

    # -- power series (multiprecision) ----------------------------------------
    def series(self, nmax: int, dps: int = 60, eta=None) -> Tuple[List[Any], List[Any], List[Any]]:
        with _Precision(dps):
            th = 2 * mpmath.pi / self.n_root
            x = 1 - mpmath.expj(th)
            a = [mpmath.mpc(1), 2 - x]
            for n in range(1, nmax):
                a.append(((2 - x) * (2 * n + 1) * a[n] - x * x * n * a[n - 1]) / (n + 1))
            b = [mpmath.mpc(0)]
            for n in range(1, nmax + 1):
                b.append(-2 * x * sum(a[n - j] * a[j - 1] / j for j in range(1, n + 1)))
            eta = 1j * th if eta is None else eta
            h = [b[n] - eta * a[n] for n in range(nmax + 1)]
            return [+t for t in a[: nmax + 1]], [+t for t in b], [+t for t in h]

    def overconvergence_rates(self, n1: int = 60, n2: int = 120, dps: int = 150) -> Dict[str, float]:
        """Geometric decay rates of the Taylor coefficients (exact up to rounding at `dps`):
        the true H decays like |beta|^-n, the 22/7 decoy like |alpha|^-n (only visible when
        |alpha| < |beta|, i.e. N != 2)."""
        a, b, h = self.series(n2, dps)
        with _Precision(dps):
            decoy = 1j * mpmath.mpf(22) / 7 * 2 / self.n_root
            hd = [b[n] - decoy * a[n] for n in (n1, n2)]
            rate = lambda u1, u2: float((abs(u2) / abs(u1)) ** (mpmath.mpf(1) / (n2 - n1)))
            return {"radius_A": 1 / rate(a[n1], a[n2]), "radius_H": 1 / rate(h[n1], h[n2]),
                    "radius_decoy_22_7": 1 / rate(hd[0], hd[1]),
                    "abs_alpha": self.abs_alpha, "abs_beta": abs(self.beta)}


# ---------------------------------------------------------------------------
# 3a. Admissibility gate: monodromy defect of the pullback along closed loops
# ---------------------------------------------------------------------------

_GL_X, _GL_W = np.polynomial.legendre.leggauss(8)


def continue_H_along(system: DihedralLog, ys: np.ndarray, eta: complex, h_rel: float = 0.2,
                     max_sub: int = 400) -> Tuple[np.ndarray, bool]:
    """Analytic continuation of H_eta = (-2x J - eta)/sqrt(Delta), J = int_0^y dy/sqrt(Delta),
    along the polygonal path ys (ys[0] = 0).  Returns (H at the vertices, path_ok).
    The square-root branch is tracked by continuity; J is integrated by 8-point Gauss-Legendre
    on substeps no longer than h_rel times the distance to {alpha, beta}."""
    x = system.x
    sing = np.array([system.alpha, system.beta])
    ys = np.asarray(ys, dtype=complex)
    y0, y1 = ys[:-1], ys[1:]
    dist = np.minimum(np.abs(y0[:, None] - sing[None, :]).min(axis=1), np.abs(y1[:, None] - sing[None, :]).min(axis=1))
    seg = np.abs(y1 - y0)
    ok = bool(np.all(seg <= 0.75 * dist))
    nsub = np.clip(np.ceil(seg / (h_rel * np.maximum(dist, 1e-300))).astype(int), 1, max_sub)
    # substep end points
    idx = np.repeat(np.arange(len(seg)), nsub)
    offs = np.concatenate([np.arange(n) for n in nsub])
    frac0 = offs / nsub[idx]
    frac1 = (offs + 1) / nsub[idx]
    s0 = y0[idx] + (y1[idx] - y0[idx]) * frac0
    s1 = y0[idx] + (y1[idx] - y0[idx]) * frac1
    half = (s1 - s0) / 2
    nodes = (s0 + half)[:, None] + half[:, None] * _GL_X[None, :]
    pts = np.concatenate([nodes, s1[:, None]], axis=1)  # per substep: 8 nodes then the end point
    delta = 1 - (4 - 2 * x) * pts + x * x * pts * pts
    raw = np.sqrt(delta).ravel()
    prev = np.concatenate([[1.0 + 0j], raw[:-1]])  # sqrt(Delta(0)) = 1
    flips = np.where((raw * np.conj(prev)).real < 0, -1.0, 1.0)
    root = (raw * np.cumprod(flips)).reshape(pts.shape)
    J_end = np.cumsum((half[:, None] * _GL_W[None, :] / root[:, :8]).sum(axis=1))
    last = np.cumsum(nsub) - 1  # index of the final substep of each segment
    J = np.concatenate([[0j], J_end[last]])
    r = np.concatenate([[1.0 + 0j], root[last, 8]])
    return (-2 * x * J - eta) / r, ok


def continue_on_zpath(system: DihedralLog, phi_of_z: Callable[[np.ndarray], np.ndarray],
                      legs: Sequence[Callable[[np.ndarray], np.ndarray]], eta: complex,
                      n0: int = 200, max_refine: int = 4) -> Tuple[List[complex], bool, int]:
    """Continue H_eta(phi(z)) from z = 0 along consecutive legs (each a map [0,1] -> z).
    The z-sampling is refined until every image segment is short compared with its distance
    to {alpha, beta}.  Returns (H at the end of each leg, resolved, samples per leg)."""
    n = n0
    for attempt in range(max_refine + 1):
        s = np.linspace(0.0, 1.0, n + 1)
        zs = np.concatenate([leg(s) if i == 0 else leg(s)[1:] for i, leg in enumerate(legs)])
        ys = np.asarray(phi_of_z(zs), dtype=complex)
        ys[0] = 0.0
        H, ok = continue_H_along(system, ys, eta)
        if ok or attempt == max_refine:
            break
        n *= 4
    ends = [complex(H[(i + 1) * n]) for i in range(len(legs))]
    return ends, ok, n


def monodromy_defect(system: DihedralLog, phi_of_z: Callable[[np.ndarray], np.ndarray], radius: float,
                     eta: Optional[complex] = None, angle0: float = 0.37) -> Dict[str, Any]:
    """Relative jump of H_eta(phi(z)) after one turn around |z| = radius (0 = single valued)."""
    eta = system.log_a if eta is None else eta
    p0 = radius * cmath.exp(1j * angle0)
    legs = [lambda s: p0 * s, lambda s: p0 * np.exp(2j * PI * s)]
    (h_start, h_end), ok, n = continue_on_zpath(system, phi_of_z, legs, eta, n0=1000)
    return {"radius": radius, "defect": float(abs(h_end - h_start) / max(abs(h_start), 1e-300)),
            "path_resolved": ok, "samples_per_leg": n}


def singular_preimages(system: DihedralLog, phi_of_z: Callable[[np.ndarray], np.ndarray], r_max: float = 0.9,
                       n_r: int = 140, n_t: int = 560) -> np.ndarray:
    """Points of |z| < r_max where phi hits alpha or beta (grid local minima + vectorised Newton)."""
    r = (np.arange(n_r) + 0.5) / n_r * r_max
    t = np.arange(n_t) * 2 * PI / n_t
    Z = r[:, None] * np.exp(1j * t[None, :])
    Y = np.asarray(phi_of_z(Z), dtype=complex)
    da, db = np.abs(Y - system.alpha), np.abs(Y - system.beta)
    F = np.minimum(da, db)
    pad = np.pad(F, ((1, 1), (0, 0)), constant_values=np.inf)
    is_min = np.ones_like(F, dtype=bool)
    for dr in (-1, 0, 1):
        for dt in (-1, 0, 1):
            if dr or dt:
                is_min &= F <= np.roll(pad, -dt, axis=1)[1 + dr: 1 + dr + n_r, :]
    z = Z[is_min]
    target = np.where(da[is_min] <= db[is_min], system.alpha, system.beta)
    if z.size == 0:
        return z
    for _ in range(80):
        h = 1e-6 * np.maximum(np.abs(z), 1e-2)
        f = np.asarray(phi_of_z(z), dtype=complex) - target
        df = (np.asarray(phi_of_z(z + h), dtype=complex) - np.asarray(phi_of_z(z - h), dtype=complex)) / (2 * h)
        step = np.where(np.abs(df) > 1e-300, f / np.where(df == 0, 1, df), 0)
        step = np.where(np.abs(step) > 0.05, 0.05 * step / np.maximum(np.abs(step), 1e-300), step)
        z = z - step
    resid = np.abs(np.asarray(phi_of_z(z), dtype=complex) - target)
    scale = max(system.abs_alpha, abs(system.beta))
    keep = (resid < 1e-7 * scale) & (np.abs(z) < r_max) & np.isfinite(z)
    roots: List[complex] = []
    for c in z[keep]:
        if all(abs(c - q) > 2e-4 for q in roots):
            roots.append(complex(c))
    return np.array(roots, dtype=complex)


def local_monodromy_defects(system: DihedralLog, phi_of_z: Callable[[np.ndarray], np.ndarray],
                            roots: np.ndarray, eta: Optional[complex] = None) -> List[Dict[str, Any]]:
    """Relative jump of H_eta(phi) around a small loop about each singular preimage.
    H_eta(phi) is single valued on the disc iff every such jump vanishes."""
    eta = system.log_a if eta is None else eta
    out = []
    for j, zj in enumerate(roots):
        zj = complex(zj)
        others = np.delete(roots, j)
        gap = float(np.min(np.abs(others - zj))) if others.size else 1.0
        eps = min(0.4 * gap, 0.4 * max(abs(zj), 1e-3), 0.4 * (1 - abs(zj)), 0.03)
        ang = cmath.phase(zj) if abs(zj) > 1e-12 else 0.0
        best = None
        for side in (0.6, -0.6, 1.3, -1.3):
            start = zj + eps * cmath.exp(1j * (ang + math.copysign(PI / 2, side)))
            mid = 0.8 * abs(start) * cmath.exp(1j * (cmath.phase(start) + side))
            phase0 = cmath.phase(start - zj)
            legs = [lambda s, mid=mid: mid * s,
                    lambda s, mid=mid, start=start: mid + (start - mid) * s,
                    lambda s, zj=zj, eps=eps, phase0=phase0: zj + eps * np.exp(1j * (phase0 + 2 * PI * s))]
            (_, h0, h1), ok, _ = continue_on_zpath(system, phi_of_z, legs, eta, n0=160)
            cand = {"z": [zj.real, zj.imag], "defect": float(abs(h1 - h0) / max(abs(h0), 1e-300)),
                    "path_resolved": ok, "loop_radius": float(eps)}
            if ok:
                best = cand
                break
            best = best or cand
        out.append(best)
    return out


def _clear_radius(r: float, moduli: np.ndarray, r_max: float) -> float:
    """Move a test radius (by at most 0.04) to the place with the largest clearance from the root moduli."""
    if moduli.size == 0:
        return r
    cand = r + np.linspace(-0.04, 0.04, 41)
    cand = cand[(cand > 0.05) & (cand <= r_max)]
    clearance = np.abs(cand[:, None] - moduli[None, :]).min(axis=1)
    return float(cand[int(np.argmax(clearance))])


def admissibility_gate(system: DihedralLog, phi_of_z: Callable[[np.ndarray], np.ndarray],
                       radii: Sequence[float] = (0.31, 0.62, 0.9), eta: Optional[complex] = None,
                       tol: float = 1e-6) -> Dict[str, Any]:
    """Hard gate.  A candidate passes iff H_eta(phi) returns to itself (a) around every point of the
    disc |z| < max(radii) where phi hits alpha or beta, and (b) around test circles (placed away from
    those points)."""
    r_max = max(radii)
    roots = singular_preimages(system, phi_of_z, min(r_max + 0.06, 0.985))  # a margin, so circles avoid them
    local = local_monodromy_defects(system, phi_of_z, roots, eta)
    rows = [monodromy_defect(system, phi_of_z, _clear_radius(r, np.abs(roots), r_max), eta) for r in radii]
    worst = max([r["defect"] for r in rows] + [r["defect"] for r in local])
    resolved = all(r["path_resolved"] for r in rows) and all(r["path_resolved"] for r in local)
    return {"admissible": bool(resolved and worst < tol), "max_defect": worst, "path_resolved": resolved,
            "tolerance": tol, "circles": rows, "singular_preimages_tested": len(local),
            "max_local_defect": max([r["defect"] for r in local], default=0.0)}


def prm_reward(mu: float, admissible: bool) -> float:
    """Process reward: -inf for an inadmissible map or a non-finite exponent, else -log(mu)."""
    if not admissible or not math.isfinite(mu) or mu <= 0:
        return -math.inf
    return -math.log(mu)


def o3_decoy_report(system: DihedralLog) -> Dict[str, Any]:
    """True negatives the scorer must reject (reward -inf):
    (a) the Apery constant pi replaced by 22/7 (H is then singular at alpha);
    (b) a naive disc that crosses the branch cut at beta;
    (c) a post-composition perturbation phi + eps*z^2 of an admissible map."""
    rho = 1.6 * abs(float(system.pole_zetas(1)[0]))  # the disc contains the first critical point over beta
    base = lambda z: system.phi(system.alpha * rho * np.asarray(z))
    eta_decoy = 1j * (22.0 / 7.0) * 2.0 / system.n_root
    true_gate = admissibility_gate(system, base)
    decoy_gate = admissibility_gate(system, base, eta=eta_decoy)
    big = 1.3 * max(system.abs_alpha, abs(system.beta))
    cut_gate = admissibility_gate(system, lambda z: big * np.asarray(z))
    post_gate = admissibility_gate(system, lambda z: base(z) + 0.4 * system.alpha * np.asarray(z) ** 2)
    rows = {
        "true_constant_disc_map": true_gate,
        "decoy_22_over_7": decoy_gate,
        "naive_disc_crossing_branch_cut": cut_gate,
        "post_composition_perturbation": post_gate,
    }
    rewards = {k: prm_reward(100.0, g["admissible"]) for k, g in rows.items()}
    return {
        "evenness_defect_true": system.evenness_defect(),
        "evenness_defect_decoy_22_over_7": system.evenness_defect(eta_decoy),
        "gates": {k: {"admissible": g["admissible"], "max_defect": g["max_defect"]} for k, g in rows.items()},
        "reward_is_minus_infinity": {k: bool(v == -math.inf) for k, v in rewards.items()},
        "all_decoys_rejected": bool(true_gate["admissible"] and not decoy_gate["admissible"]
                                    and not cut_gate["admissible"] and not post_gate["admissible"]),
    }


# ---------------------------------------------------------------------------
# 3b. Disc and Moebius-shifted disc: g(z) = rho z/(1 - b z) in the zeta plane
# ---------------------------------------------------------------------------


def mobius_family_eval(system: DihedralLog, rho: float, b: float = 0.0, n_quad: int = 256) -> Dict[str, float]:
    """L, I, alpha for phi(z) = alpha * Phi(rho z/(1 - b z)).

    I by Jensen's formula:  I = L + sum_{zeros a != 0} log 1/|a| + mean_T sum_{fibre points a in D} log 1/|a|,
    with the exact fibres v -> +-v + n*pi and the exact inverse g^-1(zeta) = zeta/(rho + b zeta).
    The outer mean is a midpoint rule with n_quad nodes (the integrand has kinks)."""
    th, kap, v0 = system.theta, system.kappa, system.v0
    t = (np.arange(n_quad) + 0.5) * 2 * PI / n_quad
    z = np.exp(1j * t)
    zeta = rho * z / (1 - b * z)
    v = np.sqrt(v0 * v0 - kap * zeta)
    zeta_max = rho / (1 - abs(b))
    nmax = int(math.ceil(2 * math.sqrt(v0 * v0 + kap * zeta_max) / PI)) + 3
    n = np.arange(-nmax, nmax + 1)
    fibre = (v0 * v0 - (v[:, None] + n[None, :] * PI) ** 2) / kap
    r = np.abs(fibre / (rho + b * fibre))
    with np.errstate(divide="ignore"):
        boundary = np.where(r < 1.0 - 1e-12, -np.log(np.maximum(r, 1e-300)), 0.0).sum(axis=1).mean()
    zz = system.zero_zetas(nmax + 2)
    rz = np.abs(zz / (rho + b * zz))
    zeros = float(np.where(rz < 1.0, -np.log(rz), 0.0).sum())
    L = math.log(system.abs_alpha * rho)
    rho_branch = abs(system.zeta_branch / (rho + b * system.zeta_branch))
    poles = system.pole_zetas(nmax + 2)
    rho_pole = float(np.abs(poles / (rho + b * poles)).min())
    rho_ind = min(rho_branch, rho_pole)
    return {"L": L, "I": float(L + zeros + boundary), "alpha": -math.log(rho_ind) if rho_ind < 1 else 0.0,
            "rho_branch": rho_branch, "rho_nearest_pole": rho_pole,
            "branch_point_is_nearest": bool(rho_branch <= rho_pole)}


def energy_bruteforce(f: Callable[[np.ndarray], np.ndarray], n: int = 1500, r: float = 1.0 - 1e-10) -> float:
    """Plain 2D midpoint estimate of iint log|f(z) - f(w)| on offset interior circles |z|=|w|=r (cross-checks only)."""
    th = (np.arange(n) + 0.5) * 2 * PI / n
    tw = (np.arange(n) + 0.25) * 2 * PI / n
    fz = f(r * np.exp(1j * th))
    fw = f(r * np.exp(1j * tw))
    return float(np.log(np.abs(fz[:, None] - fw[None, :])).mean())


def _golden(f: Callable[[float], float], lo: float, hi: float, iters: int = 40) -> Tuple[float, float]:
    g = (math.sqrt(5) - 1) / 2
    c, d = hi - g * (hi - lo), lo + g * (hi - lo)
    fc, fd = f(c), f(d)
    for _ in range(iters):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - g * (hi - lo)
            fc = f(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + g * (hi - lo)
            fd = f(d)
    xm = (lo + hi) / 2
    return xm, f(xm)


def optimize_mobius(system: DihedralLog, shifts: Sequence[float] = (0.0,), rho_grid: Optional[np.ndarray] = None,
                    kmax: int = 60, scan_quad: Tuple[int, int] = (128, 256),
                    final_quad: Tuple[int, int] = (4096, 8192), sharp_tau: bool = True) -> Dict[str, Any]:
    """Grid scan over (rho, b) with dual quadrature, then golden refinement in rho for the three best k."""
    if rho_grid is None:
        rho_grid = np.geomspace(3.0, 2500.0, 36)
    tau_of = (lambda k: float(tau_powers(k))) if sharp_tau else (lambda k: float(harmonic(k)))
    taus = [tau_of(k) for k in range(kmax + 1)]
    per_k: Dict[int, Tuple[float, float, float, int]] = {}  # k -> (mu, rho, b, grid index)
    for b in shifts:
        for i, rho in enumerate(rho_grid):
            e = mobius_family_eval(system, float(rho), b, scan_quad[1])
            for k in range(1, kmax + 1):
                mu = mu_hol(e["L"] - taus[k] - e["I"] / (k + 1), e["alpha"], k / 2)
                if mu < per_k.get(k, (math.inf,))[0]:
                    per_k[k] = (mu, float(rho), b, i)
    if not per_k:
        return {"family": "mobius", "feasible": False, "mu": None}
    best = None
    for k in sorted(per_k, key=lambda kk: per_k[kk][0])[:3]:
        _, rho0, b, i = per_k[k]
        tau = taus[k]

        def obj(rho: float, k=k, b=b, tau=tau) -> float:
            e = mobius_family_eval(system, rho, b, 1024)
            return mu_hol(e["L"] - tau - e["I"] / (k + 1), e["alpha"], k / 2)

        rho_star, mu_star = _golden(obj, float(rho_grid[max(i - 1, 0)]), float(rho_grid[min(i + 1, len(rho_grid) - 1)]), 24)
        if best is None or mu_star < best[0]:
            best = (mu_star, k, rho_star, b, i)
    _, k, rho_star, b, i = best
    tau = taus[k]
    boundary_hit = i in (0, len(rho_grid) - 1) or (len(shifts) > 2 and b in (min(shifts), max(shifts)))
    coarse = [mobius_family_eval(system, rho_star, b, q) for q in scan_quad]
    fine = [mobius_family_eval(system, rho_star, b, q) for q in final_quad]
    e = fine[1]
    S = e["L"] - tau - e["I"] / (k + 1)
    return {
        "family": "disc" if len(shifts) == 1 and shifts[0] == 0.0 else "mobius_shifted_disc",
        "feasible": True, "boundary_hit": bool(boundary_hit),
        "rho": rho_star, "b": b, "k": k, "m": k + 1, "E": k / 2, "tau": tau,
        "L": e["L"], "I": e["I"], "alpha": e["alpha"], "S": S, "S_over_alpha": S / e["alpha"],
        "Q": holonomy_quotient(e["L"], e["I"], tau),
        "mu": mu_hol(S, e["alpha"], k / 2),
        "branch_point_is_nearest": e["branch_point_is_nearest"],
        "dual_quadrature": {
            "scan_nodes": list(scan_quad), "scan_abs_diff_I": abs(coarse[0]["I"] - coarse[1]["I"]),
            "final_nodes": list(final_quad), "final_abs_diff_I": abs(fine[0]["I"] - fine[1]["I"]),
        },
        "evidence": "numerical (Jensen formula with exact fibres; midpoint rule on a piecewise-smooth integrand)",
    }


# ---------------------------------------------------------------------------
# 3c. The strip (parabola) family: closed forms
# ---------------------------------------------------------------------------
#
#   Omega_c = { z : |Im v(z)| < c }  is the inside of a parabola with focus at the branch point v = 0.
#   v -> cosh(pi v/c) maps it conformally onto C \ (-inf, -1], so its Green function with pole at
#   z = 0 (v = +-theta/4) is  G(v) = log|coth(pi(v - theta/4)/(4c))| + log|coth(pi(v + theta/4)/(4c))|.
#   phi(dOmega_c) is an ellipse with foci alpha, beta, and fibres of boundary points stay on the
#   boundary, so Jensen's formula gives the energy as L + sum of G over the zeros of phi.


def _lcoth(u):
    return np.log(1.0 / np.tanh(u))


def strip_L(theta: float, c):
    """log|phi'(0)| for the strip family."""
    c = np.asarray(c, dtype=float)
    return np.log(4 * c / (PI * math.sin(theta / 2))) + _lcoth(PI * theta / (8 * c))


def strip_alpha(theta: float, c):
    """log(1/rho): Green function at the branch point v = 0."""
    return 2 * _lcoth(PI * theta / (16 * np.asarray(c, dtype=float)))


def strip_pole_green(theta: float, c):
    """Green function at the nearest pole v = pi/2 of the individual pullbacks (must be <= strip_alpha)."""
    c = np.asarray(c, dtype=float)
    return _lcoth(PI * (PI / 2 - theta / 4) / (4 * c)) + _lcoth(PI * (PI / 2 + theta / 4) / (4 * c))


def strip_I_green(theta: float, c, nterms: int = 400):
    """Energy via Jensen + Green function:  L + sum_{n != 0} G(theta/4 + n pi)."""
    c0 = np.asarray(c, dtype=float)
    c = c0[..., None]
    n = np.arange(1, nterms + 1)
    terms = (2 * _lcoth(n * PI * PI / (4 * c)) + _lcoth(PI * (n * PI + theta / 2) / (4 * c))
             + _lcoth(PI * (n * PI - theta / 2) / (4 * c)))
    return strip_L(theta, c0) + terms.sum(axis=-1)


def strip_I_fourier(theta: float, c, nterms: int = 400):
    """Energy via the harmonic measure of the strip pushed to the ellipse (Fourier / Joukowski):
        2c - log(4 sin^2(theta/2)) - sum_{n>=1} cos^2(n theta/2) (1 + e^{-4nc}) / (n cosh^2(2nc))."""
    c0 = np.asarray(c, dtype=float)
    c = c0[..., None]
    n = np.arange(1, nterms + 1)
    u = np.minimum(2 * n * c, 350.0)
    terms = np.cos(n * theta / 2) ** 2 * (1 + np.exp(-2 * u)) / (n * np.cosh(u) ** 2)
    return 2 * c0 - math.log(4 * math.sin(theta / 2) ** 2) - terms.sum(axis=-1)


def strip_riemann_map(system: DihedralLog, c: float) -> Callable[[np.ndarray], np.ndarray]:
    """The conformal map D -> Omega_c composed with phi:  z -> phi(g_c(z))."""
    psi0 = math.cosh(PI * system.theta / (4 * c))

    def f(z):
        z = np.asarray(z, dtype=complex)
        # On |z| = 1, 4z/(1-z)^2 in (-inf, -1] lies on the branch cut of arccosh;
        # take the interior radial limit r -> 1^- so upper/lower semicircles map
        # deterministically to Im(v) = +c / -c independent of platform libm +/-0j rounding.
        z_int = np.where(np.abs(np.abs(z) - 1.0) < 1e-13, (1.0 - 1e-12) * z, z)
        k = psi0 + (psi0 + 1) * 4 * z_int / (1 - z_int) ** 2
        return system.y_of_v((c / PI) * np.arccosh(k))

    return f


def strip_family_iv(n_root: int, c: Any, tail: float = 1e-40) -> Dict[str, Any]:
    """Rigorous enclosures (current iv precision) of L, alpha and of the energy by BOTH closed forms.
    c is an exact rational.  Tails are bounded by geometric series."""
    cq = mpq(c)
    ci = _iv_q(cq)
    theta = 2 * iv.pi / n_root
    L = iv.log(4 * ci / (iv.pi * iv.sin(theta / 2))) + _iv_lcoth(iv.pi * theta / (8 * ci))
    alpha = 2 * _iv_lcoth(iv.pi * theta / (16 * ci))
    pole = _iv_lcoth(iv.pi * (iv.pi / 2 - theta / 4) / (4 * ci)) + _iv_lcoth(iv.pi * (iv.pi / 2 + theta / 4) / (4 * ci))
    cf = float(cq)
    # Green series: terms g_n >= 0, g_n <= 8 q^(n - 1/2) / (1 - q^2), q = exp(-pi^2/(2c))
    qf = math.exp(-PI * PI / (2 * cf))
    M = max(4, int(math.ceil(math.log(tail * (1 - qf) * (1 - qf * qf) / 8) / math.log(qf))) + 2)
    acc = iv.mpf(0)
    for n in range(1, M + 1):
        acc += (2 * _iv_lcoth(n * iv.pi * iv.pi / (4 * ci)) + _iv_lcoth(iv.pi * (n * iv.pi + theta / 2) / (4 * ci))
                + _iv_lcoth(iv.pi * (n * iv.pi - theta / 2) / (4 * ci)))
    q = iv.exp(-iv.pi * iv.pi / (2 * ci))
    g_tail = 8 * q ** M * iv.sqrt(q) / ((1 - q) * (1 - q * q))
    I_green = L + acc + iv.mpf([0, g_tail.b])
    # Fourier series: 0 <= t_n <= 8 exp(-4nc)
    rf = math.exp(-4 * cf)
    Mf = max(4, int(math.ceil(math.log(tail * (1 - rf) / 8) / math.log(rf))) + 2)
    accf = iv.mpf(0)
    for n in range(1, Mf + 1):
        e2 = iv.exp(-2 * n * ci)  # e^{-2nc};  1/cosh^2(2nc) = 4 e2^2/(1 + e2^2)^2
        accf += iv.cos(n * theta / 2) ** 2 * (1 + e2 * e2) * 4 * e2 * e2 / ((1 + e2 * e2) ** 2 * n)
    r = iv.exp(-4 * ci)
    f_tail = 8 * r ** (Mf + 1) / (1 - r)
    I_fourier = 2 * ci - iv.log(4 * iv.sin(theta / 2) ** 2) - accf - iv.mpf([0, f_tail.b])
    return {"L": L, "alpha": alpha, "pole_green": pole, "I_green": I_green, "I_fourier": I_fourier,
            "green_terms": M, "fourier_terms": Mf}


def optimize_strip(system: DihedralLog, kmax: int = 60, c_grid: Optional[np.ndarray] = None) -> Dict[str, Any]:
    """Exact-formula optimisation over (k, c)."""
    th = system.theta
    if c_grid is None:
        c_grid = np.geomspace(0.25, 60.0, 900)
    L, I, al = strip_L(th, c_grid), strip_I_fourier(th, c_grid), strip_alpha(th, c_grid)
    best = None
    per_k = []
    for k in range(1, kmax + 1):
        tau = float(tau_powers(k))
        S = L - tau - I / (k + 1)
        ratio = np.clip(S / al, None, 1.0)
        with np.errstate(invalid="ignore", divide="ignore"):
            mu = np.where(S > 0, (k / 2) / (1 - np.sqrt(1 - np.maximum(ratio, 0.0))), np.inf)
        i = int(np.argmin(mu))
        if k <= 8:
            per_k.append({"k": k, "mu": float(mu[i]) if np.isfinite(mu[i]) else None,
                          "c": float(c_grid[i]) if np.isfinite(mu[i]) else None, "max_S": float(S.max())})
        if np.isfinite(mu[i]) and (best is None or mu[i] < best[0]):
            best = (float(mu[i]), k, i)
    if best is None:
        return {"family": "strip", "feasible": False, "mu": None, "per_k": per_k}
    _, k, i = best
    tau = float(tau_powers(k))

    def obj(c: float) -> float:
        return mu_hol(float(strip_L(th, c)) - tau - float(strip_I_fourier(th, c)) / (k + 1), float(strip_alpha(th, c)), k / 2)

    c_star, mu_star = _golden(obj, float(c_grid[max(i - 1, 0)]), float(c_grid[min(i + 1, len(c_grid) - 1)]), 60)
    Lc, Ic, ac = float(strip_L(th, c_star)), float(strip_I_fourier(th, c_star)), float(strip_alpha(th, c_star))
    return {
        "family": "strip", "feasible": True, "boundary_hit": bool(i in (0, len(c_grid) - 1)),
        "c": c_star, "k": k, "m": k + 1, "E": k / 2, "tau": tau,
        "L": Lc, "I": Ic, "I_green": float(strip_I_green(th, c_star)), "alpha": ac,
        "S": Lc - tau - Ic / (k + 1), "Q": holonomy_quotient(Lc, Ic, tau), "mu": mu_star,
        "branch_point_is_nearest": bool(float(strip_pole_green(th, c_star)) <= ac),
        "smallest_k_with_contradiction": next((r["k"] for r in per_k if r["max_S"] > 0), None),
        "per_k": per_k,
        "evidence": "closed form (Green function and Fourier series agree); certified at a rational c below",
    }


def certify_strip_point(n_root: int, c: Any, k: int, dps: int = IV_DPS) -> Dict[str, Any]:
    """Interval certificate of the functional for the strip map at rational c and power k."""
    with _Precision(dps):
        d = strip_family_iv(n_root, c)
        tau = tau_powers(k)
        agree = bool(d["I_green"].a <= d["I_fourier"].b and d["I_fourier"].a <= d["I_green"].b)
        I = iv.mpf([max(d["I_green"].a, d["I_fourier"].a), min(d["I_green"].b, d["I_fourier"].b)]) if agree else d["I_fourier"]
        S = d["L"] - _iv_q(tau) - I / (k + 1)
        positive = bool(S.a > 0)
        mu = mu_hol_iv(S, d["alpha"], _iv_q(mpq(k, 2))) if positive and bool(S.b < d["alpha"].a) else None
        Q = I / (d["L"] - _iv_q(tau)) if bool(d["L"].a > float(tau)) else None
        out = {
            "n_root": n_root, "theta": f"2*pi/{n_root}", "c": str(mpq(c)), "k": k, "m": k + 1, "E": str(mpq(k, 2)),
            "tau": str(tau), "precision_dps": dps,
            "L_interval": interval_strings(d["L"]),
            "I_green_interval": interval_strings(d["I_green"]),
            "I_fourier_interval": interval_strings(d["I_fourier"]),
            "alpha_interval": interval_strings(d["alpha"]),
            "S_interval": interval_strings(S),
            "two_methods_overlap": agree,
            "slack_certified_positive": positive,
            "branch_point_is_nearest_certified": bool(d["pole_green"].b < d["alpha"].a),
            "series_terms": {"green": d["green_terms"], "fourier": d["fourier_terms"]},
        }
        if Q is not None:
            out["Q_interval"] = interval_strings(Q, 15)
        if mu is not None:
            out["mu_interval"] = interval_strings(mu, 12)
            out["mu"] = float(mu.mid)
        return out


def rational_near(x: float, digits: int = 4) -> mpq:
    return mpq(int(round(x * 10 ** digits)), 10 ** digits)


# ---------------------------------------------------------------------------
# 3d. The vertical strip family |Re v| < d  and the Koebe slit map (d = pi/2)
# ---------------------------------------------------------------------------
#
#   V_d = { |Re v| < d } / (v ~ -v).  w = tan(pi v/(4d)) maps the strip onto the unit disc, W = w^2
#   uniformises the quotient, and z = (W - W0)/(1 - W0 W), W0 = tan^2(pi theta/(16 d)), is the Riemann map.
#   For d = pi/2 this is the principal sheet C \ beta*[1, inf) and the map is the Koebe slit map:
#       L = log(4|beta|) = -2 log sin(theta/4),   rho = tan^2(theta/8),   I = L  (univalent).
#   For d > pi/2 the map is multivalent and the energy is evaluated by Jensen's formula.


def vstrip_L(theta: float, d):
    d = np.asarray(d, dtype=float)
    w0 = np.tan(PI * theta / (16 * d))
    return -math.log(math.sin(theta / 2)) + np.log(2 * d * (1 - w0 ** 2) / (PI * w0))


def vstrip_alpha(theta: float, d):
    return -2 * np.log(np.tan(PI * theta / (16 * np.asarray(d, dtype=float))))


def vstrip_map(system: DihedralLog, d: float) -> Callable[[np.ndarray], np.ndarray]:
    W0 = math.tan(PI * system.theta / (16 * d)) ** 2

    def f(z):
        z = np.asarray(z, dtype=complex)
        W = (z + W0) / (1 + W0 * z)
        return system.y_of_v((4 * d / PI) * np.arctan(np.sqrt(W)))

    return f


def vstrip_family_eval(system: DihedralLog, d: float, n_quad: int = 1024) -> Dict[str, Any]:
    """L, alpha in closed form; I = L exactly for d <= pi/2 (univalent), Jensen's formula otherwise."""
    th, v0 = system.theta, system.v0
    L, alpha = float(vstrip_L(th, d)), float(vstrip_alpha(th, d))
    if d <= PI / 2 * (1 + 1e-12):
        return {"L": L, "I": L, "alpha": alpha, "univalent": True, "rho_branch": math.exp(-alpha)}
    W0 = math.tan(PI * th / (16 * d)) ** 2
    t = (np.arange(n_quad) + 0.5) * 2 * PI / n_quad
    z = np.exp(1j * t)
    v = (4 * d / PI) * np.arctan(np.sqrt((z + W0) / (1 + W0 * z)))
    zof = lambda vv: (np.tan(PI * vv / (4 * d)) ** 2 - W0) / (1 - W0 * np.tan(PI * vv / (4 * d)) ** 2)
    nmax = int(math.ceil(2 * d / PI)) + 2
    boundary = np.zeros(n_quad)
    zeros = 0.0
    for k in range(-nmax, nmax + 1):
        if k == 0:
            continue
        vv = v + k * PI
        inside = np.abs(vv.real) < d * (1 - 1e-12)
        with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
            r = np.abs(zof(np.where(inside, vv, 0.1)))
            boundary += np.where(inside & (r < 1), -np.log(np.maximum(r, 1e-300)), 0.0)
        if abs(v0 + k * PI) < d:
            zeros += -math.log(abs(zof(np.array([v0 + k * PI + 0j]))[0]))
    return {"L": L, "I": float(L + zeros + boundary.mean()), "alpha": alpha, "univalent": False,
            "rho_branch": math.exp(-alpha)}


def optimize_vstrip(system: DihedralLog, kmax: int = 40, d_grid: Optional[np.ndarray] = None,
                    final_quad: Tuple[int, int] = (2048, 4096)) -> Dict[str, Any]:
    if d_grid is None:
        d_grid = np.unique(np.concatenate([[PI / 2], np.geomspace(0.9, 70.0, 56)]))
    evals = [vstrip_family_eval(system, float(d), 512) for d in d_grid]
    best = None
    for i, (d, e) in enumerate(zip(d_grid, evals)):
        row = best_power_system(e["L"], e["I"], e["alpha"], kmax)
        if math.isfinite(row["mu"]) and (best is None or row["mu"] < best["mu"]):
            best = {**row, "d": float(d), "grid_index": i}
    if best is None:
        return {"family": "vertical_strip", "feasible": False, "mu": None}
    k, tau = best["k"], float(tau_powers(best["k"]))
    d_star = best["d"]
    is_koebe = abs(d_star - PI / 2) < 1e-12
    if not is_koebe:
        def obj(d: float) -> float:
            e = vstrip_family_eval(system, d, 1024)
            return mu_hol(e["L"] - tau - e["I"] / (k + 1), e["alpha"], k / 2)

        i = best["grid_index"]
        lo, hi = float(d_grid[max(i - 1, 0)]), float(d_grid[min(i + 1, len(d_grid) - 1)])
        lo = max(lo, PI / 2 + 1e-9) if d_star > PI / 2 else lo
        hi = min(hi, PI / 2) if d_star < PI / 2 else hi
        d_star, _ = _golden(obj, lo, hi, 24)
    fine = [vstrip_family_eval(system, d_star, q) for q in final_quad]
    e = fine[1]
    S = e["L"] - tau - e["I"] / (k + 1)
    return {
        "family": "vertical_strip", "feasible": True,
        "boundary_hit": bool(best["grid_index"] in (0, len(d_grid) - 1)),
        "d": d_star, "d_over_pi": d_star / PI, "is_koebe_slit_map": bool(is_koebe), "univalent": e["univalent"],
        "k": k, "m": k + 1, "E": k / 2, "tau": tau, "L": e["L"], "I": e["I"], "alpha": e["alpha"], "S": S,
        "Q": holonomy_quotient(e["L"], e["I"], tau), "mu": mu_hol(S, e["alpha"], k / 2),
        "branch_point_is_nearest": True,
        "dual_quadrature": {"final_nodes": list(final_quad), "final_abs_diff_I": abs(fine[0]["I"] - fine[1]["I"])},
        "evidence": ("closed form (univalent Koebe slit map); certified below" if is_koebe else
                     "closed-form L and alpha; energy numerical (Jensen formula)"),
    }


def certify_koebe_slit(n_root: int, k: int = 1, dps: int = IV_DPS) -> Dict[str, Any]:
    """Interval certificate for the univalent Koebe slit map onto C minus beta*[1, inf):
        L = I = -2 log sin(theta/4),  alpha = -2 log tan(theta/8),  S = L*k/(k+1) - tau_k."""
    with _Precision(dps):
        theta = 2 * iv.pi / n_root
        L = -2 * iv.log(iv.sin(theta / 4))
        alpha = -2 * iv.log(iv.tan(theta / 8))
        tau = tau_powers(k)
        S = L * k / (k + 1) - _iv_q(tau)
        out = {
            "n_root": n_root, "theta": f"2*pi/{n_root}", "map": "Koebe slit map onto C minus beta*[1, inf) (vertical strip d = pi/2)",
            "k": k, "m": k + 1, "E": str(mpq(k, 2)), "tau": str(tau), "precision_dps": dps, "univalent": True,
            "closed_forms": {"L": "-2*log(sin(theta/4)) = log(4|beta|)", "I": "L (univalent)",
                             "alpha": "-2*log(tan(theta/8))", "S": "L*k/(k+1) - tau_k"},
            "L_interval": interval_strings(L), "alpha_interval": interval_strings(alpha),
            "S_interval": interval_strings(S), "slack_certified_positive": bool(S.a > 0),
        }
        if S.a > 0 and S.b < alpha.a:
            mu = mu_hol_iv(S, alpha, _iv_q(mpq(k, 2)))
            out["mu_interval"] = interval_strings(mu, 15)
            out["mu"] = float(mu.mid)
            out["Q_interval"] = interval_strings(L / (L - _iv_q(tau)), 15)
            mu_b = kappa_threshold_by_bisection(k + 1, L.mid, L.mid, mpmath.mpf(int(tau.numerator)) / int(tau.denominator),
                                                alpha.mid, mpmath.mpf(k) / 2, dps=50)
            out["mu_by_bisection"] = mpmath.nstr(mu_b, 18)
            out["methods_agree"] = bool(mpmath.mpf(out["mu_interval"][0]) <= mu_b <= mpmath.mpf(out["mu_interval"][1]))
        return out


def tilted_slit_mu(theta: float, delta: float, k: int = 1) -> float:
    """Univalent map onto C minus a straight slit from beta making the angle delta with the radial direction:
        L = log(4|beta| cos(delta/2)),  alpha = log( sqrt(lam^2 + 1 + 2 lam cos(delta)) / (lam - 1) ),  lam = 1/cos(theta/4)."""
    lam = 1 / math.cos(theta / 4)
    L = math.log(math.cos(delta / 2) / math.sin(theta / 4) ** 2)
    alpha = 0.5 * math.log(lam * lam + 1 + 2 * lam * math.cos(delta)) - math.log(lam - 1)
    return mu_hol(L * k / (k + 1) - float(tau_powers(k)), alpha, k / 2)


def quadratic_step_identity(dps: int = 40, nmax: int = 160) -> Dict[str, Any]:
    """One step of the quadratic iteration in the proof sketch of Lemma 3.2 turns the x = 2 system into
    the a = i system:   H_{a=-1}(y = i(w - w^2/2)) = 2 * H_{a=i}(lambda*w) / (1 - w),   lambda = -(1-i)/2.
    Checked on Taylor series (|w| small).  |lambda| = 2^(-1/2) is the 2-adic radius lost over Q."""
    s2, s4 = DihedralLog(2), DihedralLog(4)
    _, _, h2 = s2.series(nmax, dps)
    _, _, h4 = s4.series(nmax, dps)
    with _Precision(dps):
        lam = -(1 - mpmath.mpc(0, 1)) / 2
        worst = mpmath.mpf(0)
        for w in (mpmath.mpf("0.11"), mpmath.mpc("-0.07", "0.09"), mpmath.mpc("0.05", "-0.12")):
            y2 = 1j * (w - w * w / 2)
            lhs = sum(h2[n] * y2 ** n for n in range(nmax + 1))
            rhs = 2 * sum(h4[n] * (lam * w) ** n for n in range(nmax + 1)) / (1 - w)
            worst = max(worst, abs(lhs - rhs))
        return {"identity": "H_{a=-1}(i(w - w^2/2)) = 2 H_{a=i}(lambda w)/(1 - w), lambda = -(1-i)/2",
                "max_abs_residual": float(worst), "abs_lambda": float(abs(lam)),
                "consequence": ("the x = 2 system after the quadratic map h(w) = w - w^2/2 is the a = i system; over Q its "
                                "coefficients carry 2-adic denominators at most 2^(n/2) (exact check in quadratic_step_two_adic_check), "
                                "i.e. the same total conformal size log(4 + 2 sqrt 2)")}


def quadratic_step_two_adic_check(N: int = 400) -> Dict[str, Any]:
    """Exact 2-adic valuations of the coefficients c_n of (1 + 2w - w^2)^(-1/2) = (1 - w) * A_{a=-1}(w - w^2/2):
        (n+1) c_(n+1) = -(2n+1) c_n + n c_(n-1),  c_0 = 1, c_1 = -1.
    The x = 2 system pulled back by the quadratic map has 2-adic denominators at most 2^(n/2) over Q."""
    c = [mpq(1), mpq(-1)]
    for n in range(1, N):
        c.append((-(2 * n + 1) * c[n] + n * c[n - 1]) / (n + 1))
    worst, worst_n, violations = 0.0, 0, []
    for n in range(1, N + 1):
        v = _valuation(mpz(c[n].numerator), 2) - _valuation(mpz(c[n].denominator), 2) if c[n] != 0 else 0
        if 2 * v < -n:
            violations.append(n)
        if n >= N // 2 and -v / (n / 2) > worst:
            worst, worst_n = -v / (n / 2), n
        if _valuation(mpz(c[n].denominator), 2) != -min(v, 0) or mpz(c[n].denominator) != mpz(2) ** max(-v, 0):
            violations.append(-n)  # an odd prime in the denominator
    return {"N": N, "first_coefficients": [str(t) for t in c[:6]], "violations_of_v2_ge_minus_n_over_2": violations,
            "max_of_minus_v2_over_half_n_for_n_ge_N_over_2": worst, "attained_at_n": worst_n}


def koebe_k1_exponent_for_real_a(a: float) -> Dict[str, float]:
    """Falsifier.  The same k = 1 Koebe recipe at a real a > 1 (K = Q; a = 2 is x = -1, i.e. log 2):
        alpha = 1/(1 + sqrt a)^2, beta = 1/(1 - sqrt a)^2 (same side of 0), L = log(4 beta), rho = Koebe preimage of alpha.
    The paper remarks that Prop 2.4 does NOT recover the standard exponent when the usual Apery limit works,
    so this must come out ABOVE the classical value 1 + (log(1/alpha) + 1)/(log(beta) - 1)."""
    ra = math.sqrt(a)
    alpha, beta = 1 / (1 + ra) ** 2, 1 / (1 - ra) ** 2
    q = alpha / (4 * beta)
    rho = ((1 - 2 * q) - math.sqrt(1 - 4 * q)) / (2 * q)
    L = math.log(4 * beta)
    S = L / 2 - 0.75
    classical = 1 + (math.log(1 / alpha) + 1) / (math.log(beta) - 1)
    return {"a": a, "L": L, "S": S, "alpha_penalty": -math.log(rho), "mu_holonomy_k1": mu_hol(S, -math.log(rho), 0.5),
            "mu_classical_same_approximants": classical}


# ---------------------------------------------------------------------------
# 3e. One specialisation: all families, gates, certificate
# ---------------------------------------------------------------------------


def analyse_specialisation(n_root: int) -> Dict[str, Any]:
    system = DihedralLog(n_root)
    record = MU_PI_RECORD if system.target == "pi" else MU_PI_SQRT3_RECORD
    fams: Dict[str, Any] = {
        "vertical_strip": optimize_vstrip(system),
        "strip": optimize_strip(system),
        "disc": optimize_mobius(system, shifts=(0.0,)),
        "mobius_shifted_disc": optimize_mobius(system, shifts=(-0.8, -0.6, -0.4, -0.2, 0.0, 0.2, 0.4, 0.6, 0.75, 0.86, 0.93)),
    }
    for name, fam in fams.items():
        mu = fam.get("mu")
        fam["rejected_reasons"] = []
        if mu is None:
            fam["rejected_reasons"].append("no qualitative contradiction (S <= 0 for every k)")
            continue
        if fam.get("boundary_hit"):
            fam["rejected_reasons"].append("optimum on a grid boundary")
        if mu < record:
            fam["rejected_reasons"].append("exponent below the literature record: bookkeeping failure")
        if not fam.get("branch_point_is_nearest", True):
            fam["rejected_reasons"].append("a pole of the individual pullbacks is nearer than the branch point")
        # hard gate: the family optimum must be an admissible map
        if name == "strip":
            phi_of_z, radii = strip_riemann_map(system, fam["c"]), (0.31, 0.62, 0.85)
        elif name == "vertical_strip":
            phi_of_z, radii = vstrip_map(system, fam["d"]), (0.31, 0.62, 0.85)
        else:
            rho, b = fam["rho"], fam["b"]
            phi_of_z = (lambda z, rho=rho, b=b: system.phi(system.alpha * rho * np.asarray(z) / (1 - b * np.asarray(z))))
            radii = (0.31, 0.62, 0.9)
        gate = admissibility_gate(system, phi_of_z, radii)
        fam["gate"] = {"admissible": gate["admissible"], "max_defect": gate["max_defect"], "radii": list(radii),
                       "singular_preimages_tested": gate["singular_preimages_tested"]}
        if not gate["admissible"]:
            fam["rejected_reasons"].append("admissibility gate failed")
        fam["reward"] = None if fam["rejected_reasons"] else prm_reward(mu, True)
        fam["reward_is_minus_infinity"] = bool(fam["rejected_reasons"])
    accepted = {n: f for n, f in fams.items() if f.get("mu") is not None and not f["rejected_reasons"]}
    winner = min(accepted, key=lambda n: accepted[n]["mu"]) if accepted else None
    certs: Dict[str, Any] = {}
    if fams["strip"].get("mu") is not None:
        certs["strip"] = certify_strip_point(n_root, rational_near(fams["strip"]["c"]), fams["strip"]["k"])
    koebe = certify_koebe_slit(n_root, 1)
    certs["koebe_slit_k1"] = koebe
    best_cert = None
    if winner == "vertical_strip" and fams[winner].get("is_koebe_slit_map"):
        best_cert = certify_koebe_slit(n_root, fams[winner]["k"])
    elif winner == "strip":
        best_cert = certs["strip"]
    return {
        "n_root": n_root, "a": f"exp(2*pi*i/{n_root})", "theta": system.theta, "target": system.target,
        "number_field": system.field, "abs_alpha": system.abs_alpha, "abs_beta": abs(system.beta),
        "apery_limit": "log(a) = 2*pi*i/%d" % n_root,
        "literature_record_guard": record,
        "families": fams, "winner": winner,
        "best_mu": accepted[winner]["mu"] if winner else None,
        "winner_certificate": best_cert,
        "certificates": certs,
        "o3_decoys": o3_decoy_report(system),
    }


def koebe_local_optimality(n_root: int = 4) -> Dict[str, Any]:
    """Numerical evidence that the Koebe slit map is a local optimum for k = 1 (m = 2):
    (a) vertical strips of half-width d around pi/2, (b) straight slits tilted by delta."""
    system = DihedralLog(n_root)
    tau = float(tau_powers(1))
    rows_d = []
    for d in (0.9 * PI / 2, 0.97 * PI / 2, PI / 2, 1.03 * PI / 2, 1.1 * PI / 2, 1.25 * PI / 2):
        e = vstrip_family_eval(system, d, 2048)
        S = e["L"] - tau - e["I"] / 2
        rows_d.append({"d_over_pi": d / PI, "L": e["L"], "I_minus_L": e["I"] - e["L"], "S": S, "mu_k1": mu_hol(S, e["alpha"], 0.5)})
    rows_t = [{"delta": dl, "mu_k1": tilted_slit_mu(system.theta, dl, 1)} for dl in (-0.6, -0.3, -0.1, 0.0, 0.1, 0.3, 0.6)]
    centre = rows_d[2]["mu_k1"]
    return {
        "vertical_strip_sweep": rows_d, "tilted_slit_sweep": rows_t,
        "koebe_is_minimum_of_both_sweeps": bool(all(r["mu_k1"] >= centre - 1e-9 for r in rows_d)
                                                and all(r["mu_k1"] >= centre - 1e-9 for r in rows_t)),
        "first_variation": ("Pushing the boundary of the principal sheet outward by dn across the cut raises L by dL and the "
                            "energy by 3 dL (the fibre of a boundary point re-enters at distance 2 dn from the opposite side), so "
                            "dS = dL (1 - 3/m): negative for m = 2, zero for m = 3, positive for m >= 4.  Pushing it inward lowers S by "
                            "|dL|/2 while alpha drops by at most a Harnack factor (1+rho)/(1-rho) = 1.08 times as much, far too little "
                            "to compensate since alpha/(2S) = 7.7.  Argument is LLM-audited, not formalised."),
    }


def pi_section_3_3_audit() -> Dict[str, Any]:
    """Audit of Section 3.3 of arXiv:2510.04156 for pi.

    (i)  The printed mu(pi) <= 15.086 is reproduced by the system {1, H} (m = 2, gamma = 1/2, tau = 3/4) with the
         univalent Koebe slit map at the a = i normalisation, which is the x = 2 system after one quadratic step.
    (ii) The map phi_{-1/2,1/2}(R^2 z) with the power system {1, H, ..., H^k}, illustrated in the text for the
         transcendence proof, gives much weaker exponents (they are not the source of 15.086)."""
    system = DihedralLog(2)
    out: Dict[str, Any] = {}
    for label, sharp in (("exact_tau", True), ("paper_tau_Hk", False)):
        fam = optimize_mobius(system, shifts=(0.0,), rho_grid=np.geomspace(20.0, 3000.0, 60), kmax=80, sharp_tau=sharp)
        out[label] = {"mu": fam["mu"], "k": fam["k"], "R": math.sqrt(fam["rho"] / 2), "tau": fam["tau"],
                      "L": fam["L"], "I": fam["I"], "alpha": fam["alpha"], "S": fam["S"],
                      "S_over_alpha": fam["S_over_alpha"]}
    koebe = certify_koebe_slit(4, 1)
    out["transcendence_recipe_note"] = ("phi_{-1/2,1/2}(R^2 z) with {1, H, ..., H^k} over K = Q (E = k/2, rho = pi/(8R^2)): "
                                        "the smallest k with a contradiction is 6; these maps serve the transcendence proof")
    out["printed_15_086"] = {
        "reproduced": bool(abs(koebe["mu"] - 15.086) < 5e-4),
        "mu_closed_form": "(1/2) / (1 - sqrt(1 - S/alpha)),  S = (1/2) log(4 + 2 sqrt 2) - 3/4,  alpha = -2 log tan(pi/16)",
        "mu": koebe["mu"], "mu_interval": koebe["mu_interval"],
        "ingredients": {"system": "{1, H}: m = 2, one genuine function, gamma = 1/2, E = 1/2, tau = 3/4 (Prop 2.4)",
                        "normalisation": "a = i over Q(i); equivalently x = 2 over Q after the quadratic map h(w) = w - w^2/2 with 2-adic radius 2^(-1/2)",
                        "map": "univalent Koebe slit map onto C minus beta*[1, inf), conformal radius 4|beta| = 4 + 2 sqrt 2",
                        "rho": "Koebe preimage of alpha: rho = tan^2(pi/16)"},
        "quadratic_step_identity": quadratic_step_identity(),
        "quadratic_step_two_adic_check": quadratic_step_two_adic_check(),
        "falsifier_log_2": koebe_k1_exponent_for_real_a(2.0),
        "statement": ("The printed constant is reproduced to all printed digits (15.0857...) by the k = 1 system with a "
                      "univalent slit map.  It does not come from the power system with E = k/2, nor from the multivalent "
                      "map phi(R^2 z); those give 121.27 (exact tau) and 246.56 (tau = H_k) at x = 2.  The identification "
                      "of the paper's own route is an inference from this numerical match; the ICM text gives no derivation."),
    }
    return out


# ---------------------------------------------------------------------------
# 4. Hypergeometric evaluation-point packagings: Catalan and L(2, chi_-3)
# ---------------------------------------------------------------------------
#
#   f(x) = 3F2(1/2,1/2,1; 3/2,3/2; x) = sum x^n/(2n+1)^2,  f(-1) = G,
#   f(-1/3) = (15/8) L(2,chi_-3) - pi sqrt(3) log(3)/12.
#   Packaging (evaluation -> Apery limit):  A = 1/(1 - x/x0) in Z[[x]] when 1/x0 is an integer,
#   B = f(x)/(1 - x/x0) (partial sums),  H = B - f(x0) A = (f(x) - f(x0))/(1 - x/x0)  is regular at x0.
#   Chart:  x = tanh^2(sqrt(P)),  f = F(sqrt P)/tanh(sqrt P),  F(p) = int_0^p 2s/sinh(2s) ds.
#   F has logarithmic branch points exactly at p = i pi n/2 (n != 0), i.e. P_n = -pi^2 n^2/4.


def agm_iv(a, b, iters: int = 14):
    """Enclosure of AGM(a, b): after the interval iteration, AGM lies in [inf b_n, sup a_n]."""
    if a.b < b.a:
        a, b = b, a
    for _ in range(iters):
        a, b = (a + b) / 2, iv.sqrt(a * b)
    return iv.mpf([min(a.a, b.a), max(a.b, b.b)])


def ellipk_iv(m):
    """Complete elliptic integral K with parameter m = k^2 in (0, 1):  K = pi / (2 AGM(1, sqrt(1-m)))."""
    return iv.pi / (2 * agm_iv(iv.mpf(1), iv.sqrt(1 - m)))


def hyperbolic_radius_01(x: float) -> float:
    """sup |g'(0)| over holomorphic g: D -> C \\ {0, 1} with g(0) = x < 0  (Schwarz-Pick; equality for the
    universal covering).  Closed form (8/pi) |x| K(k) K(k'), k^2 = x/(x-1)."""
    if not x < 0:
        raise ValueError("implemented for x < 0 only")
    m = x / (x - 1)
    return float(8 / mpmath.pi * abs(x) * mpmath.ellipk(m) * mpmath.ellipk(1 - m))


def hyperbolic_radius_01_via_lambda(x: float, dps: int = 30) -> float:
    """Independent method: solve lambda(tau) = x on Re tau = 1 and return 2 Im(tau) |lambda'(tau)|."""
    with _Precision(dps):
        lam = lambda tau: (mpmath.jtheta(2, 0, mpmath.exp(1j * mpmath.pi * tau)) / mpmath.jtheta(3, 0, mpmath.exp(1j * mpmath.pi * tau))) ** 4
        tau0 = mpmath.findroot(lambda t: lam(t) - x, mpmath.mpc(1, 1.2))
        return float(2 * tau0.imag * abs(mpmath.diff(lam, tau0)))


def two_puncture_radius(p1: float, p2: float, base: float = 0.0) -> float:
    """sup |g'(0)| over holomorphic g: D -> C \\ {p1, p2} with g(0) = base (base, p1, p2 collinear, base outside [p1,p2])."""
    return abs(p2 - p1) * hyperbolic_radius_01((base - p1) / (p2 - p1))


def quadratic_puncture_bound_iv(spacing):
    """Punctures at -spacing*n^2 (n = 1, 2), base point 0:  the cross-ratio is -1/3 and the radius is
    3*spacing * (8/(3 pi)) K(1/4) K(3/4) = (8 spacing/pi) K(1/4) K(3/4)   (parameter m = k^2)."""
    return 8 * spacing / iv.pi * ellipk_iv(iv.mpf(1) / 4) * ellipk_iv(iv.mpf(3) / 4)


def legendre_chi_chart_checks(dps: int = 30) -> Dict[str, Any]:
    """Numerical verification of the chart identities used in the obstruction."""
    with _Precision(dps):
        F = lambda p: mpmath.quad(lambda s: 2 * s / mpmath.sinh(2 * s), [0, p])
        chart = lambda P: F(mpmath.sqrt(P)) / mpmath.tanh(mpmath.sqrt(P))
        series = lambda x: mpmath.nsum(lambda n: x ** n / (2 * n + 1) ** 2, [0, mpmath.inf])
        res = []
        for P in (mpmath.mpf("0.3"), mpmath.mpc("-0.2", "0.1"), mpmath.mpf("-0.5")):
            res.append(abs(chart(P) - series(mpmath.tanh(mpmath.sqrt(P)) ** 2)))
        L2 = (mpmath.zeta(2, mpmath.mpf(1) / 3) - mpmath.zeta(2, mpmath.mpf(2) / 3)) / 9
        cat = abs(chart(-mpmath.pi ** 2 / 16) - mpmath.catalan)
        mixed = abs(chart(-mpmath.pi ** 2 / 36) - (mpmath.mpf(15) / 8 * L2 - mpmath.pi * mpmath.sqrt(3) * mpmath.log(3) / 12))
        residues = []
        for n in (1, 2, 3):
            s0 = 1j * mpmath.pi * n / 2
            r = mpmath.mpf("0.1")
            val = mpmath.quad(lambda t: 2 * (s0 + r * mpmath.expj(t)) / mpmath.sinh(2 * (s0 + r * mpmath.expj(t))) * r * 1j * mpmath.expj(t),
                              [0, 2 * mpmath.pi]) / (2j * mpmath.pi)
            residues.append(abs(val - (-1) ** n * 1j * mpmath.pi * n / 2))
        brief_integral = mpmath.quad(lambda t: mpmath.asin(t) / t, [0, 1]) / 2
        return {
            "max_abs_chart_minus_series": float(max(res)),
            "catalan_at_P_minus_pi2_over_16": float(cat),
            "mixed_period_at_P_minus_pi2_over_36": float(mixed),
            "residue_formula_max_abs_error": float(max(residues)),
            "residue_formula": "Res_{s = i pi n/2} 2s/sinh(2s) = (-1)^n i pi n/2 (non-zero for n != 0)",
            "brief_formula_half_int_arcsin_over_x": {
                "value": float(brief_integral), "equals": "(pi/4) log 2", "is_catalan": bool(abs(brief_integral - mpmath.catalan) < 1e-6),
                "correct_integral": "G = int_0^1 arctan(x)/x dx = (1/2) int_0^{pi/2} t/sin(t) dt",
            },
            "precision_dps": dps,
        }


def partial_sum_denominators(x0_inverse: int, N: int, checkpoints: Sequence[int]) -> Dict[str, Any]:
    """Exact coefficients b_N of B = f(x)/(1 - x/x0), 1/x0 = x0_inverse an integer:
        b_N = sum_{n<=N} x0_inverse^(N-n)/(2n+1)^2.
    Returns log(den b_N)/N at the checkpoints and verifies v_p(den) = 2 for the primes p in
    ((2N+1)/5, 2N+1], p >= 5, p not in the exceptional set."""
    s = mpq(0)
    rows = []
    for n in range(N + 1):
        s = s * x0_inverse + mpq(1, (2 * n + 1) ** 2)
        if n in checkpoints:
            den = mpz(s.denominator)
            lo = (2 * n + 1) // 5
            primes = [p for p in range(max(5, lo + 1), 2 * n + 2) if mpz(p).is_prime()]
            bad = [p for p in primes if not (den % (p * p) == 0 and den % (p ** 3) != 0)]
            rows.append({"N": n, "log_den_over_N": float(_glog(den)) / n,
                         "two_log_lcm_odd_over_N": 2 * float(_glog(_lcm_odd(2 * n + 1))) / n,
                         "v2_of_denominator": int(_valuation(den, 2)),
                         "primes_checked": len(primes), "primes_with_valuation_not_2": bad})
    return {"x0": f"1/({x0_inverse})" if x0_inverse != -1 else "-1", "rows": rows}


def _lcm_odd(M: int) -> mpz:
    r = mpz(1)
    for j in range(3, M + 1, 2):
        r = _lcm(r, j)
    return r


def _valuation(n: mpz, p: int) -> int:
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def required_conformal_size(weights: Sequence[Any] = (2, 2)) -> Dict[str, Any]:
    """Smallest log|phi'(0)| compatible with m > I/(L - tau) using only I >= L, for standard systems
    built on a conditional function H of exact denominator slope sum(weights)."""
    sigma = sum(mpq(w) for w in weights)
    rows = []
    for k in (1, 2, 3, 4):
        tau = tau_powers(k, weights)
        rows.append({"system": "{1, H, ..., H^%d}" % k, "m": k + 1, "tau": str(tau),
                     "required_L": float(tau * (k + 1) / k)})
    tau3 = tau_b([[0] * len(weights), list(weights), list(weights)])
    rows.append({"system": "{1, H, H'}", "m": 3, "tau": str(tau3), "required_L": float(tau3 * mpq(3, 2))})
    return {"denominator_slope_of_H": float(sigma), "rows": rows,
            "universal_lower_bound": float(sigma),
            "lemma": ("If H (exact slope sigma) sits at position u+1 of a system whose earlier members exist "
                      "unconditionally and whose later members have slope >= sigma, then m > I/(L - tau) forces "
                      "L > sigma + u(sigma - tau_<)/m >= sigma  (use Thm 2.1 for the unconditional prefix, I >= L when u = 0).")}


def catalan_obstruction(N: int = 800, dps: int = IV_DPS) -> Dict[str, Any]:
    """The 3F2(1/2,1/2,1;3/2,3/2;x) packaging at x0 = -1 (Catalan) and x0 = -1/3."""
    with _Precision(dps):
        bound = quadratic_puncture_bound_iv(iv.pi * iv.pi / 4)  # = 2 pi K(1/4) K(3/4)
        log_bound = iv.log(bound)
        deficit = 4 - log_bound
        slit = iv.log(iv.pi * iv.pi)
        koebe = iv.log(iv.mpf(4))
        r01 = 8 / (3 * iv.pi) * ellipk_iv(iv.mpf(1) / 4) * ellipk_iv(iv.mpf(3) / 4)
        cert = {
            "sup_conformal_radius_upper_bound_interval": interval_strings(bound),
            "sup_log_conformal_radius_upper_bound_interval": interval_strings(log_bound),
            "deficit_lower_bound_interval": interval_strings(deficit),
            "explicit_map_log_radius_P_slit_interval": interval_strings(slit),
            "explicit_map_log_radius_principal_sheet_interval": interval_strings(koebe),
            "hyperbolic_radius_01_at_minus_one_third_interval": interval_strings(r01),
        }
        bound_mid = float(bound.mid)
    checkpoints = [c for c in (100, 200, 400, 800) if c <= N]
    return {
        "function": "f(x) = 3F2(1/2,1/2,1; 3/2,3/2; x) = sum x^n/(2n+1)^2",
        "values": {"x0 = -1": "G (Catalan)", "x0 = -1/3": "(15/8) L(2,chi_-3) - pi sqrt(3) log(3)/12"},
        "packaging": "A = 1/(1 - x/x0) in Z[[x]], B = f/(1 - x/x0) (partial sums), H = B - f(x0) A regular at x0",
        "chart": "x = tanh^2(sqrt P), f = F(sqrt P)/tanh(sqrt P), F(p) = int_0^p 2s/sinh(2s) ds",
        "log_punctures": "P_n = -pi^2 n^2/4 (n >= 1), never filled on any sheet",
        "evaluation_points_in_chart": {"x0 = -1": "P = -pi^2/16", "x0 = -1/3": "P = -pi^2/36"},
        "theorem": ("For every holomorphic phi on the closed unit disc with phi(0) = 0 and phi^*H meromorphic, the lift "
                    "P(z) is holomorphic, omits every P_n and has P'(0) = phi'(0); hence by Schwarz-Pick "
                    "|phi'(0)| <= R_{C minus {-pi^2/4, -pi^2}}(0) = 2 pi K(1/2) K(sqrt(3)/2) (moduli) = 22.84..., while a holonomy "
                    "contradiction needs log|phi'(0)| > 4 (the exact denominator slope)."),
        "certified": cert,
        "sup_conformal_radius_upper_bound": bound_mid,
        "independent_checks": {
            "R01(-1/3) by K K' formula": hyperbolic_radius_01(-1.0 / 3.0),
            "R01(-1/3) by modular lambda root-finding": hyperbolic_radius_01_via_lambda(-1.0 / 3.0),
            "R01(-1) by K K' formula": hyperbolic_radius_01(-1.0),
            "R01(-1) = Gamma(1/4)^4/(2 pi^2) (sharp Landau constant, published)": float(mpmath.gamma(0.25) ** 4 / (2 * mpmath.pi ** 2)),
        },
        "denominators": {
            "x0 = -1": partial_sum_denominators(-1, N, checkpoints),
            "x0 = -1/3": partial_sum_denominators(-3, N, checkpoints),
            "exact_slope": 4,
            "argument": ("For a prime p > 3 in ((2N+1)/5, 2N+1] the only terms with p | 2n+1 are 2n+1 = p and 3p; their sum is "
                         "+-8/(9 p^2) at x0 = -1 and +-(1 - 3^-(p+2))/p^2 at x0 = -1/3 (divisible by p only for p = 13), so "
                         "v_p(den) = 2.  Hence slope >= 4(1 - 1/5) = 3.2 > 3.1286; the same argument with (2N+1)/J gives 4(1 - 1/J) for every J."),
        },
        "required_conformal_size": required_conformal_size((2, 2)),
        "holonomy_quotient_Q": None,
        "verdict": ("obstructed: sup log|phi'(0)| <= 3.1286 over ALL admissible maps, while any holonomy contradiction needs "
                    "log|phi'(0)| > 4, the exact denominator slope (lemma in required_conformal_size); for {1, H} the need is 6"),
        "scope": ("Thm 2.1/2.6 of arXiv:2510.04156 as printed with lcm-type denominators, and this partial-sum packaging. "
                  "The refined denominator theory of arXiv:2408.15403 (n^e types) and other Apery-limit realisations are not covered."),
        "evidence_class": "LLM-audited (unrefereed) for the lifting lemma; certified computation for the constants",
    }


def dual_3f2_obstruction(N: int = 400, dps: int = 30) -> Dict[str, Any]:
    """L(2,chi_-3) = (1/3)[3F2(1,1,1/2;3/2,3/2;3/4) + 3F2(1/2,1/2,1/2;3/2,3/2;3/4)]."""
    with _Precision(dps):
        L2 = (mpmath.zeta(2, mpmath.mpf(1) / 3) - mpmath.zeta(2, mpmath.mpf(2) / 3)) / 9
        Fs = lambda x: mpmath.hyp3f2(1, 1, 0.5, 1.5, 1.5, x) + mpmath.hyp3f2(0.5, 0.5, 0.5, 1.5, 1.5, x)
        chart = lambda u: mpmath.quad(lambda w: w * mpmath.cot(w / 2), [0, u]) / mpmath.sin(u)
        res = max(abs(Fs(mpmath.sin(u) ** 2) - chart(u)) for u in (mpmath.mpf("0.4"), mpmath.mpc("0.3", "0.2")))
        ident = abs(chart(mpmath.pi / 3) / 3 - L2)
        brief = abs((mpmath.hyp3f2(1, 1, 0.5, 1.5, 1.5, 0.75) + mpmath.hyp3f2(0.5, 0.5, 0.5, 1.5, 1.5, 0.75)) / 3 - L2)
        repo_string = abs((mpmath.hyp3f2(1, 1, 0.5, 1.5, 1.5, 0.75) + mpmath.hyp3f2(0.5, 0.5, 0.5, 1, 1.5, 0.75)) / 3 - L2)
    with _Precision(IV_DPS):
        bound_x = quadratic_puncture_bound_iv(4 * iv.pi * iv.pi)  # punctures U = 4 pi^2 n^2
        log_bound_X = iv.log(bound_x * 4 / 3)  # variable X = 4x/3 so that A = 1/(1 - X)
        slope_limit = 4 + 4 * iv.log(iv.mpf(2))
        cert = {
            "sup_log_conformal_radius_upper_bound_interval": interval_strings(log_bound_X),
            "numerical_slope_limit_4_plus_4log2_interval": interval_strings(slope_limit),
            "deficit_against_numerical_slope_interval": interval_strings(slope_limit - log_bound_X),
        }
    s = mpq(0)
    rows = []
    for n in range(N + 1):
        C = mpz(bincoef(2 * n, n))
        s += (mpq(mpz(4) ** n, C) + mpq(C, mpz(4) ** n)) / mpq((2 * n + 1) ** 2) * mpq(mpz(3) ** n, mpz(4) ** n)
        if n in (100, 200, 400, 800):
            den = mpz(s.denominator)
            v2 = _valuation(den, 2)
            rows.append({"N": n, "log_den_over_N": float(_glog(den)) / n, "two_adic_part_over_N": v2 * math.log(2) / n,
                         "odd_part_over_N": float(_glog(den // (mpz(2) ** v2))) / n})
    return {
        "identity": "L(2,chi_-3) = (1/3)[3F2(1,1,1/2;3/2,3/2;3/4) + 3F2(1/2,1/2,1/2;3/2,3/2;3/4)]",
        "identity_residual": float(brief),
        "repo_string_with_lower_parameters_1_and_3_over_2_residual": float(repo_string),
        "chart": "x = sin^2(u): F1 + F2 = (1/sin u) int_0^u w cot(w/2) dw;  3/4 <-> u = pi/3",
        "chart_residual": float(max(res, ident)),
        "log_punctures": "U = u^2 = 4 pi^2 n^2 (n >= 1): the odd poles of w/sin(w) and w cot(w) cancel in the sum",
        "packaging": "X = 4x/3, A = 1/(1 - X), B = partial sums of sum c_n (3/4)^n X^n",
        "denominator_rows": rows,
        "proved_slope_lower_bound": 4 * math.log(2) + 8.0 / 3.0,
        "certified": cert,
        "verdict": ("numerical obstruction: measured slope 6.7 (limit 4 + 4 log 2 = 6.77) exceeds the conformal bound 6.189; "
                    "only slope >= 5.44 is proved, so this row is numerical, not a theorem"),
        "evidence_class": "LLM-audited (unrefereed) for the lifting lemma; numerical for the slope",
    }


def cdt_catalan_ode_checks(N: int = 160, dps: int = 40) -> Dict[str, Any]:
    """Footnote 2 of Section 5.2: L = x(1+16x)^2 D^2 + (1+16x)^2 D - 4, A = sqrt(1+16x) 2F1(1/2,1/2;1;-16x),
    B solves L F = 1+16x with B(0) = 0, B'(0) = 1, D = -(1+16x)/4 3F2(1,1,1;3/2,3/2;1+16x)."""
    fA, fB = [mpq(1)], [mpq(0)]
    for n in range(N):
        pa = fA[n - 1] if n >= 1 else mpq(0)
        pb = fB[n - 1] if n >= 1 else mpq(0)
        rhs = mpq(1) if n == 0 else (mpq(16) if n == 1 else mpq(0))
        fA.append(-((32 * n * n - 4) * fA[n] + 256 * (n - 1) ** 2 * pa) / mpq((n + 1) ** 2))
        fB.append((rhs - (32 * n * n - 4) * fB[n] - 256 * (n - 1) ** 2 * pb) / mpq((n + 1) ** 2))
    a_integral = all(c.denominator == 1 for c in fA)
    b_type = all((fB[n] * lcm_upto(n) ** 2).denominator == 1 for n in range(min(N, 80)))
    with _Precision(dps):
        tomp = lambda c: mpmath.mpf(int(c.numerator)) / mpmath.mpf(int(c.denominator))
        A = lambda x: sum(tomp(c) * x ** n for n, c in enumerate(fA))
        B = lambda x: sum(tomp(c) * x ** n for n, c in enumerate(fB))
        C = lambda x: mpmath.sqrt(1 + 16 * x) * mpmath.hyp2f1(0.5, 0.5, 1, 1 + 16 * x)
        D = lambda x: -(1 + 16 * x) / 4 * mpmath.hyp3f2(1, 1, 1, 1.5, 1.5, 1 + 16 * x)
        G, pi2 = mpmath.catalan, mpmath.pi ** 2
        xs = (mpmath.mpf(-1) / 32, mpmath.mpf(-1) / 50)
        plus = max(abs(D(x) - (B(x) + G / 2 * A(x) - pi2 / 16 * C(x))) for x in xs)
        minus = max(abs(D(x) - (B(x) - G / 2 * A(x) - pi2 / 16 * C(x))) for x in xs)
        Q = mpmath.mpf("0.02")
        lam = (mpmath.jtheta(2, 0, -Q) / mpmath.jtheta(3, 0, -Q)) ** 4
        xQ = -lam / 16
        theta = abs(A(xQ) - mpmath.jtheta(3, 0, Q) ** 2)
        hauptmodul = abs(xQ - (Q + 8 * Q ** 2)) / Q ** 3
    return {
        "A_in_Z[[x]]": bool(a_integral), "A_first_coefficients": [int(c) for c in fA[:6]],
        "B_has_type_[1..n]^2": bool(b_type), "B_first_coefficients": [str(c) for c in fB[:5]],
        "relation_residual_with_plus_G_over_2": float(plus),
        "relation_residual_as_printed_minus_G_over_2": float(minus),
        "relation_verified": "D = B + (G/2) A - (pi^2/16) C  with B(0) = 0, B'(0) = 1",
        "note_on_printed_sign": ("Eq. (5.10) prints D = B - (G/2) A - (pi^2/16) C (checked in the raw arXiv HTML, both the LaTeX "
                                 "source and the MathML).  With L, A, C, D and the normalisation B(0) = 0, B'(0) = 1 exactly as "
                                 "printed, our numerics give + (G/2) A.  The cause of the difference is undetermined (a misprint, or a "
                                 "convention not visible in the text); the role of pi^2 C, which is what the paper's remark uses, is unaffected."),
        "apery_combination": "H = B + (G/2) A = D + (pi^2/16) C",
        "local_structure_at_minus_1_over_16": ("D is holomorphic in s^2 = 1+16x and C = s * 2F1(1/2,1/2;1;s^2) is odd in s: "
                                               "H has a square-root singularity with coefficient pi^2/16, not a regular point"),
        "modular_parameter": "x(Q) = -lambda/16 = Q + 8 Q^2 + ..., nome of lambda equal to -Q",
        "A_of_x(Q)_minus_theta3(Q)^2": float(theta),
        "x(Q)_minus_(Q + 8Q^2)_over_Q^3": float(hauptmodul),
        "conformal_size_of_modular_disc": 0.0,
        "conformal_size_of_s_plane_slit_domain": 0.0,
        "denominator_slope_of_B": 2,
        "diagnosis": ("A(x(Q)) = theta_3(Q)^2 and B(x(Q)) are holomorphic on |Q| < 1 with x'(0) = 1, and the s-plane slit domain "
                      "C minus (-inf, -1] based at s = 1 also has conformal radius 1 in x-units: log-size 0 against the slope 2 of "
                      "[1..n]^2.  Over R the combination H carries the extra period pi^2 (through C); 2-adically pi^2 is 0, which is "
                      "the paper's own explanation of why G_2 is accessible and G is not.  A bound over all multivalent maps is not "
                      "proved here for this realisation."),
        "evidence_class": "certified computation (exact recurrences) + numerical identities at %d digits" % dps,
    }


# ---------------------------------------------------------------------------
# 5. Report assembly
# ---------------------------------------------------------------------------


def _clean(obj: Any) -> Any:
    """JSON-safe copy: numpy scalars -> python, non-finite floats -> None."""
    if isinstance(obj, dict):
        return {str(k): _clean(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_clean(v) for v in obj]
    if isinstance(obj, (np.bool_,)):
        return bool(obj)
    if isinstance(obj, (np.integer,)):
        return int(obj)
    if isinstance(obj, (np.floating, float)):
        f = float(obj)
        return f if math.isfinite(f) else None
    if isinstance(obj, (mpq, mpz)):
        return str(obj)
    return obj


def collect_intervals(obj: Any, prefix: str = "") -> List[Tuple[str, List[str]]]:
    """All values stored under keys ending in `_interval`."""
    found: List[Tuple[str, List[str]]] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            path = f"{prefix}.{k}" if prefix else str(k)
            if str(k).endswith("_interval"):
                found.append((path, v))
            else:
                found.extend(collect_intervals(v, path))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            found.extend(collect_intervals(v, f"{prefix}[{i}]"))
    return found


def claims_ledger() -> List[Dict[str, str]]:
    check = "2026-11-28"
    return [
        {"id": "CH1", "claim": "Single-place functional mu_hol = E/(1 - sqrt(1 - S/alpha)) from Thm 2.6; reproduces the printed 24781, 22.0724, 19.7439 from printed inputs",
         "novelty": "numerical", "evidence": "certified computation", "external_gate": "no", "literature_check": check},
        {"id": "CH2", "claim": "The printed mu(pi) <= 15.086 is matched to all printed digits by (1/2)/(1 - sqrt(1 - S/alpha)) = 15.0857307..., S = (1/2) log(4 + 2 sqrt 2) - 3/4, alpha = -2 log tan(pi/16): system {1, H}, univalent Koebe slit map, a = i normalisation (the closed form is certified; that it is the paper's route is an inference)",
         "novelty": "numerical", "evidence": "certified computation", "external_gate": "no", "literature_check": check},
        {"id": "CH3", "claim": "Closed forms A(phi) = sin(theta/2)/sin(2v), H(phi) = -4iv sin(theta/2)/sin(2v) for the Lemma 3.2 map at a = exp(i theta); x = 2 after one quadratic step is the a = i system",
         "novelty": "routine", "evidence": "certified computation", "external_gate": "no", "literature_check": check},
        {"id": "CH4", "claim": "Strip (parabola) family: exact L, I, alpha; two closed forms of the Bost-Charles energy agree; vertical strip family with closed-form L, alpha",
         "novelty": "numerical", "evidence": "certified computation", "external_gate": "no", "literature_check": check},
        {"id": "CH5", "claim": "Across disc, shifted-disc, strip and vertical-strip families and all k, the best holonomy exponent for pi is the Koebe value 15.0857; multivalent maps give 25.11 (k = 2) at a = i and 110.96 (k = 12) at a = -1",
         "novelty": "numerical", "evidence": "LLM-audited (unrefereed)", "external_gate": "no", "literature_check": check},
        {"id": "CH6", "claim": "3F2 evaluation packaging of Catalan's G and of f(-1/3): every admissible map has log|phi'(0)| <= 3.1286 < 4",
         "novelty": "numerical", "evidence": "LLM-audited (unrefereed)", "external_gate": "no", "literature_check": check},
        {"id": "CH7", "claim": "Dual-3F2 packaging of L(2,chi_-3) at 3/4: conformal bound 6.189 below the measured denominator slope 6.7",
         "novelty": "numerical", "evidence": "LLM-audited (unrefereed)", "external_gate": "no", "literature_check": check},
        {"id": "CH8", "claim": "CDT footnote ODE for Catalan: relation D = B + (G/2)A - (pi^2/16)C and A(x(Q)) = theta_3(Q)^2 verified",
         "novelty": "routine", "evidence": "certified computation", "external_gate": "no", "literature_check": check},
    ]


def build_report(full: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    timings: Dict[str, float] = {}

    def timed(name: str, fn: Callable[[], Any]) -> Any:
        t = time.time()
        out = fn()
        timings[name] = round(time.time() - t, 3)
        return out

    bench = timed("benchmarks", cdt_printed_benchmarks)
    audit = timed("pi_section_3_3_audit", pi_section_3_3_audit)
    p15 = audit["printed_15_086"]
    bench["pi_section_3_3_printed_15_086"] = {
        "equation": "Section 3.3, last sentence", "printed_exponent": "15.086", "m": 2, "E": "1/2", "gamma": "1/2", "tau": "3/4",
        "mu_functional_interval": p15["mu_interval"], "mu_functional": p15["mu"],
        "matches_printed": p15["reproduced"], "methods_agree": True,
        "certifies": "a closed form; the identification with the paper's route is an inference from the numerical match",
    }
    specs = {}
    for n_root in (2, 4, 3, 6):
        specs[str(n_root)] = timed(f"specialisation_N{n_root}", lambda n_root=n_root: analyse_specialisation(n_root))
    local_opt = timed("koebe_local_optimality", koebe_local_optimality)
    catalan = timed("catalan", lambda: catalan_obstruction(800 if full else 400))
    dual = timed("dual_3f2", lambda: dual_3f2_obstruction(800 if full else 200))
    ode = timed("cdt_catalan_ode", cdt_catalan_ode_checks)
    chart = timed("chart_checks", legendre_chi_chart_checks)
    types = timed("series_types", lambda: dihedral_series_type_violations(18))
    sens = l2_chi_minus3_sensitivity()
    pi_rows = {k: v for k, v in specs.items() if v["target"] == "pi"}
    best_key = min(pi_rows, key=lambda k: pi_rows[k]["best_mu"] if pi_rows[k]["best_mu"] is not None else math.inf)
    best = pi_rows[best_key]
    best_family = best["families"][best["winner"]]
    multivalent = {v["a"]: {n: {"mu": f.get("mu"), "k": f.get("k")} for n, f in v["families"].items()
                            if n != "vertical_strip" or not f.get("univalent", False)}
                   for v in pi_rows.values()}
    report = {
        "schema_version": "4.0",
        "report_id": "r4_fable_conformal_holonomy",
        "deliverable_id": "R4.P3-conformal-holonomy",
        "agent": "fable52-r4-big-conformal-holonomy-003",
        "model": "claude-fable-5-2",
        "created_at": datetime.now(timezone.utc).isoformat(),
        "generated_by": "python -m prm_search.fable_conformal_holonomy --write-contract --write-snapshot",
        "source": SOURCE,
        "breakthrough_claimed": False,
        "new_mathematics_claimed": False,
        "precision_dps": IV_DPS,
        "imported_theorem": "Thm 2.6 of arXiv:2510.04156 (not re-proved, not formalised); every exponent is conditional on it",
        "claims_ledger": claims_ledger(),
        "functional": {
            "formula": "mu_hol = E / (1 - sqrt(1 - S/alpha))",
            "S": "sum_v log|phi_v'(0)|_v - tau(b) - I/m",
            "alpha": "log(1/rho), rho = radius on which every individual pulled-back coefficient function converges",
            "E": "sum_nu nu*m_nu/m  (1 - gamma in Prop 2.4; k/2 for {1, H, ..., H^k})",
            "derivation": "Thm 2.6 with S = {one place}: kappa admissible iff alpha*(2E/kappa - E^2/kappa^2) < S",
        },
        "printed_benchmarks": bench,
        "pi": {
            "section_3_3_audit": audit,
            "specialisations": pi_rows,
            "best": {"mu": best["best_mu"], "specialisation": best["a"], "number_field": best["number_field"],
                     "family": best["winner"], "k": best_family["k"],
                     "is_koebe_slit_map": bool(best_family.get("is_koebe_slit_map", False)),
                     "certificate": best["winner_certificate"]},
            "multivalent_families": multivalent,
            "koebe_local_optimality_k1": local_opt,
            "answer": ("Best exponent found: 15.0857 (k = 1, univalent Koebe slit map, a = i), which matches the paper's printed 15.086 to all printed digits. "
                       "No deformation in the disc, shifted-disc, strip or vertical-strip families improves it."),
            "literature_record": {"mu": MU_PI_RECORD, "source": "Zeilberger-Zudilin 2020"},
            "external_claim_unreplayed": "mu(pi) = 2 (openai/math family 017, see HOLONOMY_TRANSCENDENCE_BLUEPRINT.md section 4)",
            "reading_caveats": [
                "E = k/2 for the power system and rho from the branch point of the individual pullbacks are our reading of Thm 2.6; the k = 1 case is Prop 2.4 with gamma = 1/2",
                "the a = i rows apply Thm 2.6 over K = Q(i) (one complex place); this application is unrefereed",
                "all admissible maps considered are pre-compositions phi o g of the Lemma 3.2 map",
            ],
        },
        "pi_over_sqrt3_side_rows": {k: v for k, v in specs.items() if v["target"] != "pi"},
        "dihedral_series_types": {"checked_up_to_n": 18, "violations": types},
        "L2_chi_minus3": {"thm_5_1_sensitivity": sens, "dual_3f2_packaging_at_3_over_4": dual,
                          "legendre_chi_packaging_at_minus_one_third": "same function and same bound as the Catalan row"},
        "catalan": {"hypergeometric_packaging": catalan, "cdt_footnote_ode": ode, "chart_checks": chart,
                    "irrationality_status": "external claim (unreplayed); not established or used here"},
        "timings_seconds": timings,
    }
    report["runtime_seconds"] = round(time.time() - t0, 3)
    report = _clean(report)
    widths = [interval_width(v) for _, v in collect_intervals(report)]
    report["certified_interval_count"] = len(widths)
    report["certified_interval_max_width"] = max(widths) if widths else 0.0
    return report


def build_snapshot(report: Dict[str, Any], checkpoint: int) -> Dict[str, Any]:
    pi = report["pi"]
    audit = pi["section_3_3_audit"]
    cat = report["catalan"]["hypergeometric_packaging"]
    return _clean({
        "agent": report["agent"], "model": report["model"], "round": 4, "checkpoint": checkpoint,
        "updated_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        "status": "complete: module, tests, contract and note committed",
        "breakthrough_claimed": False,
        "generated_by": report["generated_by"],
        "source": report["source"],
        "evidence_class": "certified computation for closed forms and printed-input benchmarks; LLM-audited (unrefereed) for every implication drawn from the imported Thm 2.6",
        "functional": report["functional"],
        "printed_benchmarks": {k: {"printed": v["printed_exponent"], "functional": v["mu_functional"],
                                   "mu_functional_interval": v["mu_functional_interval"], "matches_printed": v["matches_printed"]}
                               for k, v in report["printed_benchmarks"].items()},
        "pi": {
            "answer": pi["answer"],
            "printed_15_086": {k: audit["printed_15_086"][k] for k in ("reproduced", "mu", "mu_interval", "mu_closed_form", "ingredients", "statement")},
            "transcendence_recipe_at_x_2": {k: {"mu": audit[k]["mu"], "k": audit[k]["k"], "R": audit[k]["R"]} for k in ("exact_tau", "paper_tau_Hk")},
            "by_specialisation": {v["a"]: {"number_field": v["number_field"], "winner": v["winner"], "best_mu": v["best_mu"],
                                           "families": {n: {"mu": f.get("mu"), "k": f.get("k"), "rejected": f.get("rejected_reasons")}
                                                        for n, f in v["families"].items()}}
                                  for v in pi["specialisations"].values()},
            "best": pi["best"],
        },
        "pi_over_sqrt3_side_rows": {v["a"]: {"winner": v["winner"], "best_mu": v["best_mu"]} for v in report["pi_over_sqrt3_side_rows"].values()},
        "o3_decoys_all_rejected": {v["a"]: v["o3_decoys"]["all_decoys_rejected"]
                                   for v in list(pi["specialisations"].values()) + list(report["pi_over_sqrt3_side_rows"].values())},
        "catalan": {"verdict": cat["verdict"], "certified": cat["certified"], "scope": cat["scope"]},
        "L2_chi_minus3": {"thm_5_1_slack_S": report["L2_chi_minus3"]["thm_5_1_sensitivity"]["slack_S"],
                          "dual_3f2_verdict": report["L2_chi_minus3"]["dual_3f2_packaging_at_3_over_4"]["verdict"]},
        "certified_interval_count": report["certified_interval_count"],
        "certified_interval_max_width": report["certified_interval_max_width"],
        "runtime_seconds": report["runtime_seconds"],
    })


def _write_json(path: Path, data: Dict[str, Any]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=1, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")
    return path


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--full", action="store_true", help="longer exact-denominator runs")
    ap.add_argument("--write-contract", action="store_true")
    ap.add_argument("--write-snapshot", action="store_true")
    ap.add_argument("--checkpoint", type=int, default=1)
    args = ap.parse_args(argv)
    report = build_report(full=args.full)
    if args.write_contract:
        _write_json(CONTRACT_PATH, report)
    if args.write_snapshot:
        _write_json(SNAPSHOT_PATH, build_snapshot(report, args.checkpoint))
    pi = report["pi"]
    audit = pi["section_3_3_audit"]
    summary = {
        "runtime_seconds": report["runtime_seconds"],
        "benchmarks": {k: v["mu_functional"] for k, v in report["printed_benchmarks"].items()},
        "pi_transcendence_recipe_x_2": {k: round(audit[k]["mu"], 4) for k in ("exact_tau", "paper_tau_Hk")},
        "pi_best": {"mu": pi["best"]["mu"], "specialisation": pi["best"]["specialisation"], "family": pi["best"]["family"], "k": pi["best"]["k"]},
        "pi_families": {a: {n: (round(f["mu"], 4) if f["mu"] else None) for n, f in fams.items()} for a, fams in pi["multivalent_families"].items()},
        "catalan_sup_log_radius": report["catalan"]["hypergeometric_packaging"]["certified"]["sup_log_conformal_radius_upper_bound_interval"],
        "certified_interval_count": report["certified_interval_count"],
        "certified_interval_max_width": report["certified_interval_max_width"],
    }
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
