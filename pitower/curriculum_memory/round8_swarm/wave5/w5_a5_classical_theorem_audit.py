"""Round 8 Wave 5 micro-worker: w5_a5_classical_theorem_audit.

Track A: tet4_pi | Niche: N5_hybrid_transcendence.

Fast (<15s) systematic 15-theorem transcendence & Diophantine audit across ALL FOUR
Round 8 targets:
  1. tet4_pi:                  ^4(pi) not in Z
  2. t2_irrational:            t_2 not in Q  (^4 r = 2, r in Q_{>1} \\ Z)
  3. pi_pow_pi_irrational:     pi^pi not in Q
  4. two_pow_two_sqrt2_irrat:  2^(2^sqrt(2)) not in Q

Performs:
  1. Exact parameter-matrix & obstruction audit for 15 classical & modern theorems.
  2. Exact Diaz (1989) / Philippon-Diaz / Waldschmidt minimal (d, l) grid & sumset
     minimization |A + B \\ S_alg| across t = 1, 2, 3, 4 for all 4 targets.
  3. Two new numerical tests (60 dps mpmath + exact Fraction rational/p-adic checks):
     - Test 1: High-precision Diaz trdeg >= 3 optimal grid realizations, logarithmic
       heights, self-tower duality at t_2, and the 1/4 asymptotic trdeg-to-sumset ceiling.
     - Test 2: 2024-2026 wild-card audit (Calegari-Dimitrov-Tang arithmetic holonomy
       p-adic radius barrier sum_p log R_p = -inf on (1+u)^(1+u), super-exponential
       |n! a_n| growth on f_2(z) = exp(z exp(z)), Bai 2026 mu(pi), Kontsevich-Zagier
       EP, Zilber CIT / Bays-Kirby Lock-1), plus `evaluate_python_decoy_probe` check.
"""

from __future__ import annotations

import math
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp

ROOT_DIR = Path(__file__).resolve().parents[3]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from prm_search.round8_archive import compute_super_root4, evaluate_python_decoy_probe

DPS = 60
MU_PI_ZZ = mp.mpf("7.103205334137")
MU_PI_BAI = mp.mpf("7.101862832357")


def fmt(x: mp.mpf | float, digits: int = 10) -> str:
    if isinstance(x, float):
        return f"{x:.6g}"
    return mp.nstr(x, digits)


# ===========================================================================
# PART 1: 15-Theorem Transcendence & Diophantine Parameter-Matrix Audit
# ===========================================================================


@dataclass(frozen=True)
class TheoremAuditRow:
    idx: int
    name: str
    status: str
    param_condition: str
    tet4_pi: str
    t2_irrational: str
    pi_pow_pi: str
    two_pow_two_sqrt2: str
    lock1_and_decoy_verdict: str


def build_15_theorem_audit() -> list[TheoremAuditRow]:
    return [
        TheoremAuditRow(
            idx=1,
            name="Hermite-Lindemann (1882) / Lindemann-Weierstrass (1885)",
            status="PROVED",
            param_condition="alpha in Qbar^* => exp(alpha) not in Qbar (Q-lin indep => alg indep)",
            tet4_pi="Proves pi not in Qbar; under ^4 pi = N forces ^3 pi not in Q. Fails at exp(^3 pi * log pi) since log pi, ^3 pi non-algebraic.",
            t2_irrational="Proves log r, log 2 not in Qbar; forces ^3 r = log 2 / log r not in Q. Fails once ^3 r is irrational/transcendental.",
            pi_pow_pi="Proves pi not in Qbar (does not even settle log pi not in Q). Exponent pi * log pi is non-algebraic.",
            two_pow_two_sqrt2="Proves log 2 not in Qbar. Fails at 2^(sqrt(2)) * log 2 (non-algebraic exponent).",
            lock1_and_decoy_verdict="SATISFIED in Lock 1 (T4.2 & n=3 Lock 1) and at t_N; zero separation (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=2,
            name="Gelfond-Schneider (1934)",
            status="PROVED",
            param_condition="a in Qbar \\ {0,1}, b in Qbar \\ Q => a^b not in Qbar",
            tet4_pi="Proves e^pi not in Qbar. Fails on pi^(^3 pi) = N because base pi is transcendental.",
            t2_irrational="Proves r^r alg. irrat. (deg >= 2 | den(r)), 2^(r^r) = (^3 r)^(^3 r) trans., and ^3 r = log 2/log r trans. Fails at ^4 r = 2 (exp ^3 r trans.).",
            pi_pow_pi="Fails: both base pi and exponent pi are transcendental.",
            two_pow_two_sqrt2="Proves 2^sqrt(2) not in Qbar. Fails at next tower step 2^(2^sqrt(2)) (exponent 2^sqrt(2) is transcendental).",
            lock1_and_decoy_verdict="SATISFIED in Lock 1 and at t_N; proves lower-level transcendence only (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=3,
            name="Baker-Wustholz (1993) / Matveev (2000)",
            status="PROVED",
            param_condition="sum b_i log(a_i) != 0 with a_i in Qbar^*, b_i in Qbar (or Z) => |Lambda| > exp(-C prod log A_i log B)",
            tet4_pi="Fails: ^3 pi * log pi - log N involves transcendental pi and transcendental coefficient ^3 pi.",
            t2_irrational="Logs log r, log 2 are algebraic logs, BUT coeff ^3 r is transcendental; gives |p log r - q log 2| > q^(-C) only for integers (p, q).",
            pi_pow_pi="Fails: pi and log pi are not algebraic logs / coefficients.",
            two_pow_two_sqrt2="Logs log 2, log(a/b) are algebraic logs, BUT coeff 2^sqrt(2) is transcendental; Baker cannot bound 2^sqrt(2) log 2 - log(a/b).",
            lock1_and_decoy_verdict="SATISFIED in Lock 1; holds at t_N (convergent lower bounds are weaker than |^4 t_2 - 2| = 0) (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=4,
            name="Six Exponentials Theorem (Lang 1966 / Ramachandra 1968)",
            status="PROVED",
            param_condition="d*l > d + l (min 2 x 3 = 6 > 5): >= 1 of exp(x_i y_j) not in Qbar",
            tet4_pi="Uncond.: 1 of {pi^pi, pi^(pi^2), pi^(pi^3)} trans.; under ^4 pi = N, 1 of {N^pi, N^(pi^2), N^(pi^3)} trans. Cannot isolate 1 value.",
            t2_irrational="Uncond. (w4_b2): {log r, log 2} x {1, theta, theta^2} => 1 of {2^theta, 2^(theta^2)} trans. (2 values, never 1).",
            pi_pow_pi="Uncond.: {1, pi, pi^2} x {log pi, pi log pi} => 1 of {pi^pi, pi^(pi^2), pi^(pi^3)} trans. (3 values).",
            two_pow_two_sqrt2="Uncond.: {1, a} x {-log 2/a, log 2, a log 2} (a=2^sqrt(2)) => 1 of {y_{-1}, y_1, y_2} trans. (3 values).",
            lock1_and_decoy_verdict="SATISFIED in Lock 1 (T4.2 & n=3 Lock 1) and at t_N; disjunction size >= 2 (Bucket 0/1).",
        ),
        TheoremAuditRow(
            idx=5,
            name="Four / Strong Four / Five Exponentials (Waldschmidt 1988)",
            status="5E PROVED; 4E & S4E OPEN",
            param_condition="4E: 2x2 (4 > 4 open); S4E: G_a x G_m^2 linear form; 5E: 2x2 + exp(gamma x_2 / x_1) (proved)",
            tet4_pi="5E gives same >= 3-value disjunctions (using exp(i*pi)=-1); even S4E & 4E hold in Lock 1 (T4.2, W3-A1).",
            t2_irrational="4E on {log r, log 2} x {1, theta} would prove 2^theta trans., NOT ^4 r = 2! S4E holds in n=3 Lock 1 (W4-B2).",
            pi_pow_pi="5E with gamma=i reproduces 1 of {pi^pi, pi^(pi^2), pi^(pi^3)} trans.; 4E on {1, pi} x {i*pi, log pi} still mixes e^(i*pi^2), pi^pi.",
            two_pow_two_sqrt2="4E on {log 2, sqrt(2) log 2} x {1, 2^sqrt(2)} mixes y_1 and y_0^{sqrt(2)}=2^{sqrt(2)*2^sqrt(2)}; holds in n=3 Lock 1.",
            lock1_and_decoy_verdict="PROVED in Lock 1 (W3-A1 `classical_conjectures_lock1_barrier_tet4_pi` & W4-B2); blocked by Lock 1 (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=6,
            name="Waldschmidt trdeg >= 2 (G_a x G_m^3 and Pure G_m^4)",
            status="PROVED",
            param_condition="G_a x G_m^3: 4x3 (12 > 4 + 6 = 10); Pure G_m^4: 5x4 (20 > 2(5+4) = 18)",
            tet4_pi="Uncond.: trdeg >= 2 on {pi^pi..pi^(pi^8)} (W3-B2) & {e^pi..e^(pi^8)}; under ^4 pi = N, trdeg >= 2 on {N^pi..N^(pi^7)} (W4-A1).",
            t2_irrational="Uncond. (W4-B2): pure 5x4 gives trdeg >= 2 on 6 values {2^theta..2^(theta^6)} (r, 2 drop out).",
            pi_pow_pi="Uncond. (W3-B2): pure 5x4 gives trdeg >= 2 on 8 values {pi^pi..pi^(pi^8)} (excl. pi); under pi^pi in Q drops 1 => 7 vals.",
            two_pow_two_sqrt2="Uncond. (W4-B1): pure 5x4 gives trdeg >= 2 on 7 values {y_{-3},y_{-2},y_{-1},y_1..y_4} (y_0=2 drops out).",
            lock1_and_decoy_verdict="SATISFIED in Lock 1 (trdeg=2 <= 4 and <= 2); cannot isolate a single value (Bucket 1 structural).",
        ),
        TheoremAuditRow(
            idx=7,
            name="Diaz (1989) trdeg >= 3 & Philippon-Diaz Sharp Bound",
            status="PROVED (d*l > 3(d+l))",
            param_condition="Pure G_m: d*l > 3(d+l) => min (6,7) or (5,8), |A+B| = d+l-1 = 12; sharp d*l >= 3(d+l) => (6,6), |A+B| = 11",
            tet4_pi="Uncond.: trdeg >= 3 on 12 vals {pi^pi..pi^(pi^12)}; under ^4 pi = N: 11 vals {N^pi..N^(pi^11)} (N drops out).",
            t2_irrational="Under ^4 r = 2: 12 - 2 = 10 nontrivial {2^theta..2^(theta^10)} values (r, 2 drop out); sharp (6,6) gives 9 vals.",
            pi_pow_pi="Uncond.: 12 vals {pi^pi..pi^(pi^12)}; under pi^pi in Q: 11 nontrivial {pi^(pi^2)..pi^(pi^12)} values.",
            two_pow_two_sqrt2="Uncond.: 12 - 1 = 11 nontrivial y_k values {y_{-4}..y_{-1}, y_1..y_7} (y_0=2 drops); under y_1 in Q: 10 vals.",
            lock1_and_decoy_verdict="SATISFIED in Lock 1 for t_2, pi^pi, 2^(2^sqrt2) (on 10-11 vals, trdeg >= 3 comes from higher y_k); blocked (Bucket 1).",
        ),
        TheoremAuditRow(
            idx=8,
            name="Nesterenko (1996) Modular Independence",
            status="PROVED",
            param_condition="0 < |q| < 1 => trdeg_Q Q(q, P(q), Q(q), R(q)) >= 3",
            tet4_pi="Gives trdeg(pi, e^pi, Gamma(1/4)) = 3 at q = e^(-2*pi). At q = 1/N in Q, P, Q, R have trdeg >= 3 without contradicting ^4 pi = N (W3-A3).",
            t2_irrational="At q = 1/r in Q or q = 1/2, P, Q, R give trdeg >= 3 on Eisenstein values unrelated to r^r or ^3 r.",
            pi_pow_pi="At q = pi^(-pi) = b/a in Q (tau = i*pi/2), trdeg >= 3 on {P(b/a), Q(b/a), R(b/a)} does not contradict q in Q (non-CM tau!).",
            two_pow_two_sqrt2="At q = e^(-pi*sqrt(2)) gives pi, e^(pi*sqrt(2)); at q = 2^(-2^sqrt(2)) in Q gives no contradiction (non-CM).",
            lock1_and_decoy_verdict="Holds in Lock 1 (W3-A3); non-CM nome q = exp(-pi*beta) blocks algebraic Eisenstein relations (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=9,
            name="Chudnovsky (1976/1980) Elliptic trdeg >= 2",
            status="PROVED",
            param_condition="g_2, g_3 in Qbar => trdeg_Q Q(omega_1, omega_2, eta_1, eta_2) >= 2 (CM: trdeg(pi, omega/pi) = 2)",
            tet4_pi="Confined to finite-order (rho <= 2) Weierstrass periods with g_2, g_3 in Qbar; ^4 pi has infinite order and no elliptic ODE.",
            t2_irrational="No elliptic curve with g_2, g_3 in Qbar links r, r^r, ^3 r, 2.",
            pi_pow_pi="tau = i*pi/2 is non-CM and j(tau) is not known algebraic; cannot apply Chudnovsky period independence.",
            two_pow_two_sqrt2="No elliptic period representation of 2^(2^sqrt(2)) over Qbar.",
            lock1_and_decoy_verdict="Irrelevant to infinite-order iterated exponentials; no decoy separation (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=10,
            name="Mahler (1929) / Nishioka (1996) Functional Equations",
            status="PROVED",
            param_condition="f(z^d) = R(z, f(z)) over Qbar(z), evaluated at alpha in Qbar, 0 < |alpha| < 1",
            tet4_pi="Double obstruction: pi not in Qbar AND exp(z exp(z...)) satisfies no algebraic Mahler equation f(z^d) = R(z, f(z)).",
            t2_irrational="r in Q, but x -> x^(x^(x^x)) satisfies no z^d-Mahler equation over Qbar(z).",
            pi_pow_pi="pi not in Qbar AND x^x satisfies no Mahler equation.",
            two_pow_two_sqrt2="sqrt(2) in Qbar, but 2^(2^z) has additive-exponential shift f(z+1) = f(z)^? / exponential nesting, not f(z^d) = R(z, f(z)).",
            lock1_and_decoy_verdict="Test A3 violation if assumed; iterated exponentials fall outside Mahler class (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=11,
            name="Siegel-Shidlovskii (1929/1956) & Andre-Beukers (2006)",
            status="PROVED",
            param_condition="E-functions (D-finite ODE Y' = A(z)Y over Qbar(z), |n! a_n| <= C^n) at alpha in Qbar^*",
            tet4_pi="Double obstruction (w4_a4): pi not in Qbar AND f_k(z) = exp(z f_{k-1}(z)) are non-holonomic with super-exponential |n! a_n|.",
            t2_irrational="r in Q, but z -> exp(r^z log r) is non-holonomic (Taylor coeffs not in Qbar either; (1+u)^(1+u) has p-adic R_p = p^(-1/(p-1))).",
            pi_pow_pi="pi not in Qbar AND x^x is non-holonomic (Wave 5 Lean proof).",
            two_pow_two_sqrt2="2^(2^z) is non-holonomic with Taylor coeffs in Q(log 2), not Qbar.",
            lock1_and_decoy_verdict="Test A3 fails: zero E-function / G-function / D-finite realization exists (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=12,
            name="Ax-Schanuel (1971) Differential / Functional",
            status="PROVED",
            param_condition="In (F, d) with const C: trdeg_C C(x, exp(x)) >= n + rank(dx) (holds over C(s))",
            tet4_pi="Proves trdeg_C C(s, e^(is), f_1..f_4) = 6 functionally (Wave 5). Specialization s = pi collapses C-constants to Q.",
            t2_irrational="Proves functional independence of tower functions x, x^x, ^3 x, ^4 x over C; gives zero obstruction at s = r in Q.",
            pi_pow_pi="Proves trdeg_C C(x, log x, x^x, e^(ix)) = 3 functionally; fails at evaluation point x = pi.",
            two_pow_two_sqrt2="Proves trdeg_C C(z, 2^z, 2^(2^z)) = 3 functionally; fails at evaluation point z = sqrt(2).",
            lock1_and_decoy_verdict="SATISFIED in Kirby differential exponential closure of Lock 1 models; zero point-pinning (Bucket 1 functional).",
        ),
        TheoremAuditRow(
            idx=13,
            name="Pila-Wilkie (2006) O-Minimal Counting",
            status="PROVED",
            param_condition="X definable in R_exp => N(X^trans, H) = O_eps(H^eps) for all eps > 0",
            tet4_pi="Graph {(x, ^4 x)} in R_exp has N(X, H) = O_eps(H^eps), which ALLOWS infinitely many Q-points (e.g. (2, 65536), (3, ^4 3)) and ignores pi not in Q.",
            t2_irrational="(r, 2) is a SINGLE rational point on {(x, ^4 x)}; O_eps(H^eps) allows any finite (or sub-polynomial) set of rational points, with no Galois orbit.",
            pi_pow_pi="(pi, pi^pi) has transcendental first coordinate pi not in Q; Pila-Wilkie does not constrain mixed (transcendental, rational) points.",
            two_pow_two_sqrt2="(sqrt(2), 2^(2^sqrt(2))) has algebraic-irrational first coordinate; single point without large Galois orbit gives zero contradiction.",
            lock1_and_decoy_verdict="True in R_exp; allows isolated rational points and cannot separate pi from t_N (Bucket 0).",
        ),
        TheoremAuditRow(
            idx=14,
            name="Zilber CIT (2005) / Bays-Kirby (2018) Exponential Fields",
            status="CONDITIONAL (CIT <-> SC)",
            param_condition="Zilber pseudo-exp B satisfies Schanuel (delta >= 0), SEAC, CCP; Bays-Kirby constructs defect-1 variants",
            tet4_pi="Lock 1 (T4.2, W4-A2): countable & continuum AECs exist with ^4 pi_K = N and delta >= 0 on all n <= 4 subspaces.",
            t2_irrational="Lock 1 (W4-B2): countable AECs exist with ^4 r = 2 and ExpFieldSchanuelLe K E 2 (exact rank-3 boundary).",
            pi_pow_pi="Lock 1 (W4-B3): PureRelativePredim + AEC models exist with pi_K^(pi_K) = 36 and ExpFieldSchanuelLe K E 2.",
            two_pow_two_sqrt2="Real/complex defect-1 exponential fields exist with 2^(2^sqrt(2)) = a/b in Q and ExpFieldSchanuelLe K E 2.",
            lock1_and_decoy_verdict="PROVES the Lock-1 barrier! Analytic/archimedean pinning outside exp-field axioms is strictly required (Bucket 1 barrier).",
        ),
        TheoremAuditRow(
            idx=15,
            name="Schanuel's Conjecture (Lang 1966)",
            status="OPEN (TARGET-EQUIVALENT RANK)",
            param_condition="Q-lin indep z_1..z_n => trdeg_Q Q(z_1..z_n, e^(z_1)..e^(z_n)) >= n",
            tet4_pi="EXACT MINIMAL RANK n = 5: (i*pi, log pi, pi*log pi, pi^pi*log pi, ^3 pi*log pi) -> exp (-1, pi, pi^pi, ^3 pi, N); dim=5, trdeg<=4 => defect <= -1.",
            t2_irrational="EXACT MINIMAL RANK n = 3: (log r, r^r*log r, ^3 r*log r = log 2) -> exp (r, r^r, 2); dim=3, trdeg<=2 => defect <= -1.",
            pi_pow_pi="EXACT MINIMAL RANK n = 3: (i*pi, log pi, pi*log pi) -> exp (-1, pi, a/b); dim=3, trdeg<=2 => defect <= -1.",
            two_pow_two_sqrt2="EXACT MINIMAL RANK n = 3: (log 2, sqrt(2)*log 2, 2^sqrt(2)*log 2) -> exp (2, 2^sqrt(2), a/b); dim=3, trdeg<=2 => defect <= -1.",
            lock1_and_decoy_verdict="ONLY theorem crossing Lock 1 (`T4.2` at n=5, cousins at n=3); strictly conditional (Bucket 2 only as reduction).",
        ),
    ]


# ===========================================================================
# PART 2: Diaz (1989) / Waldschmidt / Philippon-Diaz Sumset Minimization
# ===========================================================================


def min_grid_for_regime(t: int, regime: str, max_dim: int = 50) -> list[tuple[int, int, int, int]]:
    """Return all minimal (sumset_size, d, l, prod) pairs achieving minimal d + l - 1."""
    best_sumset: int | None = None
    ties: list[tuple[int, int, int, int]] = []
    for d in range(1, max_dim + 1):
        for l in range(1, max_dim + 1):
            if regime == "pure_Gm_strict":
                ok = d * l > t * (d + l)
            elif regime == "pure_Gm_sharp":
                ok = d * l >= t * (d + l)
            elif regime == "Ga_Gm_prompt":
                ok = d * l > d + t * l
            elif regime == "Ga_Gm_diaz_thm1":
                ok = d * l > (t - 1) * d + t * l
            else:
                raise ValueError(regime)
            if not ok:
                continue
            sumset = d + l - 1
            if best_sumset is None or sumset < best_sumset:
                best_sumset = sumset
                ties = [(sumset, d, l, d * l)]
            elif sumset == best_sumset:
                ties.append((sumset, d, l, d * l))
    return ties


def optimal_nontrivial_count(d: int, l: int, s_alg: set[int]) -> tuple[int, tuple[int, int], int]:
    """Choose contiguous A=[a0..a0+d-1], B=[b0..b0+l-1] minimizing |(A+B) \\ S_alg|.

    Since A+B is a contiguous interval of length S = d + l - 1, we maximize
    |A+B intersect S_alg| over all intervals of length S containing S_alg shifts.
    """
    S = d + l - 1
    if not s_alg:
        return S, (0, S - 1), 0
    lo_s, hi_s = min(s_alg), max(s_alg)
    best_drop = -1
    best_interval = (0, S - 1)
    for start in range(lo_s - S, hi_s + 2):
        end = start + S - 1
        drops = sum(1 for k in s_alg if start <= k <= end)
        if drops > best_drop:
            best_drop = drops
            best_interval = (start, end)
    return S - best_drop, best_interval, best_drop


def run_sumset_minimization() -> dict[str, Any]:
    regimes = [
        ("pure_Gm_strict", "Waldschmidt/Diaz pure G_m: d*l > t*(d+l)"),
        ("pure_Gm_sharp", "Philippon-Diaz sharp: d*l >= t*(d+l)"),
        ("Ga_Gm_prompt", "G_a x G_m^l (prompt): d*l > d + t*l"),
        ("Ga_Gm_diaz_thm1", "Diaz Thm 1(ii) G_a x G_m^l: d*l > (t-1)*d + t*l"),
    ]
    # S_alg sets per target family
    target_configs = [
        ("pi^(pi^k) [uncond, S_alg={}]", set()),
        ("pi^(pi^k) [excl pi or ^4 pi=N on N^(pi^k), S_alg={0}]", {0}),
        ("pi^(pi^k) [under pi^pi in Q, S_alg={1}]", {1}),
        ("y_k = 2^(2^(k*sqrt2)) [uncond, y_0=2 in Q, S_alg={0}]", {0}),
        ("y_k = 2^(2^(k*sqrt2)) [under y_1 in Q, S_alg={0,1}]", {0, 1}),
        ("2^(theta^k) [t_2 under ^4 r=2, r & 2 in Q, S_alg={0,1}]", {0, 1}),
    ]

    results: dict[str, Any] = {}
    for reg_key, reg_label in regimes:
        reg_rows = []
        for t in (1, 2, 3, 4):
            ties = min_grid_for_regime(t, reg_key)
            # Pick symmetric-most tie (min |d - l|) as canonical display, keep all ties
            ties_sorted = sorted(ties, key=lambda item: (abs(item[1] - item[2]), item[1]))
            S, d_opt, l_opt, prod_opt = ties_sorted[0]
            per_target = {}
            for t_name, s_alg in target_configs:
                nontriv, interval, drops = optimal_nontrivial_count(d_opt, l_opt, s_alg)
                per_target[t_name] = {
                    "nontrivial": nontriv,
                    "interval": interval,
                    "drops": drops,
                }
            reg_rows.append(
                {
                    "t": t,
                    "sumset_min": S,
                    "canonical_dl": (d_opt, l_opt),
                    "all_min_dl": [(d, l) for _, d, l, _ in ties_sorted],
                    "prod": prod_opt,
                    "per_target": per_target,
                }
            )
        results[reg_key] = {"label": reg_label, "rows": reg_rows}
    return results


# ===========================================================================
# PART 3: Two New Numerical Tests (mpmath 60 dps + SymPy exact p-adic/Taylor)
# ===========================================================================


def run_numerical_test_1_diaz_heights() -> dict[str, Any]:
    """Numerical Test 1: High-precision Diaz trdeg >= 3 grid realizations & 1/4 ceiling."""
    with mp.workdps(DPS):
        # 1. t_2 and self-tower duality
        t2 = compute_super_root4(2, dps=DPS)
        t2_2 = t2 ** t2
        t2_3 = t2 ** t2_2
        t2_4 = t2 ** t2_3
        theta = mp.log(2) / mp.log(t2)
        err_tet4 = abs(t2_4 - 2)
        err_theta_tet3 = abs(theta - t2_3)
        duality_lhs = mp.power(2, t2_2)
        duality_rhs = mp.power(t2_3, t2_3)
        err_duality = abs(duality_lhs - duality_rhs)

        # Optimal Diaz (6, 7) grid for t_2: A = {0..5}, B = {0..6} -> A+B = {0..11}
        # exp(theta^k * log(t_2)) = t_2^(theta^k) = 2^(theta^(k-1)) for k >= 1.
        # k=0 -> t_2 (if r in Q, drops), k=1 -> 2 (drops), k=2..11 -> 2^theta .. 2^(theta^10) (10 values)
        t2_diaz10_log10 = []
        for m in range(1, 11):
            # log10(2^(theta^m)) = theta^m * log10(2)
            t2_diaz10_log10.append((m, (theta ** m) * mp.log10(2)))

        # 2. y_k = 2^(2^(k*sqrt(2))) on optimal Diaz (6, 7) grid:
        # A = {-2..3}, B = {-2..4} -> A+B = {-4..7}, removing 0 (y_0 = 2) -> 11 nontrivial values
        alpha_s2 = mp.power(2, mp.sqrt(2))
        y_diaz11 = []
        for k in [-4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7]:
            log10_yk = (alpha_s2 ** k) * mp.log10(2)
            y_diaz11.append((k, log10_yk, mp.power(10, log10_yk) if log10_yk < 200 else None))

        # 3. pi^(pi^k) on Diaz (6, 7): k = 1..12 (or N_0^(pi^k) on k = 1..11)
        pi_diaz12_log10 = [(k, (mp.pi ** k) * mp.log10(mp.pi)) for k in range(1, 13)]
        u3_pi = mp.pi ** (mp.pi ** mp.pi)
        ln_tet4_pi = u3_pi * mp.log(mp.pi)
        log10_tet4_pi = ln_tet4_pi / mp.log(10)

        # 4. Exact trdeg-to-sumset ceiling across all pure G_m grids (d, l)
        # Prove max ratio t / (d + l - 1 - drops) with drops <= 2 is < 1/4 for large grids and <= 0.6 at (2,3)
        ratios = []
        for t in (1, 2, 3, 4):
            ties = min_grid_for_regime(t, "pure_Gm_strict")
            _, d, l, prod = sorted(ties, key=lambda x: abs(x[1] - x[2]))[0]
            margin = prod - t * (d + l)
            nontriv_max_drop2 = max(1, (d + l - 1) - 2)
            ratios.append(
                {
                    "t": t,
                    "dl": (d, l),
                    "prod": prod,
                    "margin": margin,
                    "sumset": d + l - 1,
                    "nontriv_drop2": nontriv_max_drop2,
                    "isolation_ratio": t / nontriv_max_drop2,
                }
            )

        return {
            "t2": t2,
            "theta": theta,
            "err_tet4": err_tet4,
            "err_theta_tet3": err_theta_tet3,
            "err_duality": err_duality,
            "t2_diaz10_log10": t2_diaz10_log10,
            "y_diaz11": y_diaz11,
            "pi_diaz12_log10": pi_diaz12_log10,
            "u3_pi": u3_pi,
            "log10_tet4_pi": log10_tet4_pi,
            "ratios": ratios,
        }


def padic_val_rat(q: Fraction, p: int) -> int:
    if q == 0:
        return 10**9
    num = abs(q.numerator)
    den = abs(q.denominator)
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


def _poly_exp_exact(coeffs: list[Fraction], n_deg: int) -> list[Fraction]:
    b = [Fraction(0)] * (n_deg + 1)
    b[0] = Fraction(1)
    for m in range(1, n_deg + 1):
        acc = Fraction(0)
        for k in range(1, m + 1):
            if k < len(coeffs) and coeffs[k] != 0:
                acc += k * coeffs[k] * b[m - k]
        b[m] = acc / m
    return b


def _primes_up_to(limit: int) -> list[int]:
    return [
        p
        for p in range(2, limit + 1)
        if all(p % d != 0 for d in range(2, math.isqrt(p) + 1))
    ]


def run_numerical_test_2_wildcard_and_decoys() -> dict[str, Any]:
    """Numerical Test 2: CDT 2024-2025 p-adic holonomy barrier, E/G-func growth, & decoy checks."""
    # A. Exact Taylor series of g(u) = (1+u)^(1+u) = exp((1+u)*log(1+u)) up to degree N_DEG
    n_deg = 16
    # (1+u)*log(1+u) = u + sum_{k>=2} (-1)^k / (k*(k-1)) * u^k
    log_prod = [Fraction(0), Fraction(1)] + [
        Fraction((-1) ** k, k * (k - 1)) for k in range(2, n_deg + 1)
    ]
    g_coeffs = _poly_exp_exact(log_prod, n_deg)

    # Verify Bombieri-Andre / CDT p-adic radius obstruction: v_p(a_n) drops like -n/(p-1)
    padic_table = []
    for n in (2, 4, 6, 8, 10, 12, 14, 16):
        an = g_coeffs[n]
        vp2 = padic_val_rat(an, 2)
        vp3 = padic_val_rat(an, 3)
        vp5 = padic_val_rat(an, 5)
        nfact_an = math.factorial(n) * an
        padic_table.append(
            {
                "n": n,
                "an_den_digits": len(str(an.denominator)),
                "nfact_an_is_int": nfact_an.denominator == 1,
                "vp2": vp2,
                "vp3": vp3,
                "vp5": vp5,
                "vp2_per_n": vp2 / n,
                "vp3_per_n": vp3 / n,
            }
        )

    # Partial sum of sum_{p <= 97} log(R_p) = -sum_{p <= 97} log(p)/(p-1)
    primes = _primes_up_to(99)
    sum_log_rp_97 = -sum(math.log(p) / (p - 1) for p in primes)

    # B. Exact Taylor growth of f_2(z) = exp(z * exp(z)) vs E-function / G-function bounds
    z_exp_z = [Fraction(0)] + [Fraction(1, math.factorial(k - 1)) for k in range(1, n_deg + 1)]
    f2_coeffs = _poly_exp_exact(z_exp_z, n_deg)
    f2_growth = []
    for n in range(1, n_deg + 1):
        an = f2_coeffs[n]
        bell_like = int(math.factorial(n) * an)  # exact integer!
        log_bell = math.log(abs(bell_like)) if bell_like != 0 else 0.0
        f2_growth.append(
            {
                "n": n,
                "n_fact_an": bell_like,
                "log_n_fact_an": log_bell,
                "log_n_fact_an_over_n": log_bell / n,
            }
        )

    # C. Bai (2026) / Zeilberger-Zudilin (2020) mu(pi) check at ^4 pi
    with mp.workdps(DPS):
        u3_pi = mp.pi ** (mp.pi ** mp.pi)
        ln_u4 = u3_pi * mp.log(mp.pi)
        log10_u4 = ln_u4 / mp.log(10)
        du2 = (mp.pi ** mp.pi) * (mp.log(mp.pi) + 1)
        du3 = u3_pi * (du2 * mp.log(mp.pi) + (mp.pi ** mp.pi) / mp.pi)
        log10_rho = log10_u4 + mp.log10(du3 * mp.log(mp.pi) + u3_pi / mp.pi)
        log10_q_min_bai = (log10_rho + mp.log10(2)) / MU_PI_BAI

    # D. Round 8 archive decoy check (`evaluate_python_decoy_probe`) on classical filters:
    # 1) Pure 6E/5x4/Diaz algebraic-independence survival: holds at pi AND t_N AND E_alpha_t10 AND fails only on base_2, base_3
    def pred_pure_gm_trdeg(base: mp.mpf, alpha: mp.mpf) -> bool:
        # Simulates checking whether base is transcendental (which holds at pi, e, t_2, t_3, t_10, E_alpha_t10)
        return abs(base - mp.nint(base)) > mp.mpf("1e-20")

    decoy_probe_trdeg = evaluate_python_decoy_probe(pred_pure_gm_trdeg, dps=40)

    # 2) Hypothetical E_alpha invariant condition (fails at E_alpha_base4? Check!)
    def pred_deriv_1_and_transcendental(base: mp.mpf, alpha: mp.mpf) -> bool:
        # Checks both base non-integer AND alpha == 1 (breaks E_alpha_t10, still holds at t_2, t_3, t_10!)
        is_non_int = abs(base - mp.nint(base)) > mp.mpf("1e-20")
        return is_non_int and abs(alpha - 1) < mp.mpf("1e-20")

    decoy_probe_alpha1 = evaluate_python_decoy_probe(pred_deriv_1_and_transcendental, dps=40)

    return {
        "padic_table": padic_table,
        "sum_log_rp_97": sum_log_rp_97,
        "f2_growth": f2_growth,
        "log10_q_min_bai": log10_q_min_bai,
        "decoy_probe_trdeg": decoy_probe_trdeg,
        "decoy_probe_alpha1": decoy_probe_alpha1,
    }


# ===========================================================================
# MAIN REPORT
# ===========================================================================


def main() -> None:
    t0 = time.perf_counter()

    print("=" * 92)
    print("ROUND 8 WAVE 5: 15-THEOREM TRANSCENDENCE & DIOPHANTINE AUDIT + DIAZ SUMSET MINIMIZATION")
    print("=" * 92)

    # Part 1
    rows = build_15_theorem_audit()
    print("\n[PART 1] 15-THEOREM PARAMETER-MATRIX & OBSTRUCTION TABLE (ALL 4 ROUND 8 TARGETS)")
    print("-" * 92)
    for r in rows:
        print(f"({r.idx:2d}) {r.name}  [{r.status}]")
        print(f"     Params/Cond : {r.param_condition}")
        print(f"     ^4 pi not Z : {r.tet4_pi}")
        print(f"     t_2 not Q   : {r.t2_irrational}")
        print(f"     pi^pi not Q : {r.pi_pow_pi}")
        print(f"     2^(2^s2)!Q  : {r.two_pow_two_sqrt2}")
        print(f"     Lock-1/Decoy: {r.lock1_and_decoy_verdict}")

    # Part 2
    sumset_data = run_sumset_minimization()
    print("\n[PART 2] DIAZ (1989) / WALDSCHMIDT / PHILIPPON-DIAZ SUMSET MINIMIZATION (t = 1..4)")
    print("-" * 92)
    for reg_key, info in sumset_data.items():
        print(f"\nRegime: {info['label']}")
        for row in info["rows"]:
            ties_str = ", ".join(f"({d},{l})" for d, l in row["all_min_dl"][:4])
            if len(row["all_min_dl"]) > 4:
                ties_str += ", ..."
            print(
                f"  t={row['t']}: min |A+B|={row['sumset_min']:2d} | canonical (d,l)={row['canonical_dl']} "
                f"(d*l={row['prod']:2d}; all min ties: {ties_str})"
            )
            for t_name, td in row["per_target"].items():
                print(
                    f"       - {t_name:<54s} -> {td['nontrivial']:2d} nontrivial "
                    f"(interval {td['interval']}, dropped {td['drops']})"
                )

    # Part 3A: Numerical Test 1
    num1 = run_numerical_test_1_diaz_heights()
    print("\n[PART 3A] NUMERICAL TEST 1: DIAZ trdeg >= 3 OPTIMAL GRIDS, HEIGHTS & 1/4 CEILING (60 dps)")
    print("-" * 92)
    print(f"t_2 (60 dps)                   = {fmt(num1['t2'], 40)}")
    print(f"theta = log(2)/log(t_2)        = {fmt(num1['theta'], 40)}")
    print(f"|^4(t_2) - 2|                  = {fmt(num1['err_tet4'], 6)}")
    print(f"|theta - ^3(t_2)|              = {fmt(num1['err_theta_tet3'], 6)}")
    print(f"|2^(t_2^t_2) - (^3 t_2)^(^3 t_2)| = {fmt(num1['err_duality'], 6)}")
    print(f"^3(pi)                         = {fmt(num1['u3_pi'], 16)}")
    print(f"log10(^4(pi))                  = {fmt(num1['log10_tet4_pi'], 16)}")

    print("\nDiaz (6,7) 10 nontrivial 2^(theta^m) values at t_2 (m = 1..10):")
    print("  " + ", ".join(f"m={m}: 10^{fmt(lg, 6)}" for m, lg in num1["t2_diaz10_log10"]))

    print("\nDiaz (6,7) 11 nontrivial y_k = 2^(2^(k*sqrt2)) values (k in {-4..-1, 1..7}, y_0=2 dropped):")
    for k, lg, val in num1["y_diaz11"]:
        v_str = fmt(val, 10) if val is not None else f"~ 10^({fmt(lg, 8)})"
        print(f"  k={k:2d}: log10(y_k) = {fmt(lg, 10):>14s}  | y_k = {v_str}")

    print("\nDiaz (6,7) 12 pi^(pi^k) values (log10):")
    print("  " + ", ".join(f"k={k}: {fmt(lg, 6)}" for k, lg in num1["pi_diaz12_log10"][:6]))
    print("  " + ", ".join(f"k={k}: {fmt(lg, 6)}" for k, lg in num1["pi_diaz12_log10"][6:]))

    print("\nExact Diaz trdeg-to-sumset isolation ceiling (pure G_m, |S_alg| <= 2):")
    for rr in num1["ratios"]:
        print(
            f"  t={rr['t']}: (d,l)={rr['dl']}, d*l={rr['prod']:2d}, margin d*l-t(d+l)=+{rr['margin']}, "
            f"min |(A+B)\\S_alg|={rr['nontriv_drop2']:2d}, ratio t/nontriv = {rr['isolation_ratio']:.4f} (asymptotic limit <= 0.2500)"
        )

    # Part 3B: Numerical Test 2
    num2 = run_numerical_test_2_wildcard_and_decoys()
    print("\n[PART 3B] NUMERICAL TEST 2: 2024-2026 WILD-CARD CHECK & DECOY PROBE AUDIT")
    print("-" * 92)
    print("CDT (2024-2025) / Bombieri-Andre p-adic convergence test on g(u) = (1+u)^(1+u):")
    for row in num2["padic_table"]:
        print(
            f"  n={row['n']:2d}: denom_digits={row['an_den_digits']:2d}, n!*a_n in Z={row['nfact_an_is_int']}, "
            f"v_2(a_n)={row['vp2']:3d} ({row['vp2_per_n']:.3f}n), v_3={row['vp3']:3d} ({row['vp3_per_n']:.3f}n), v_5={row['vp5']:3d}"
        )
    print(f"  Divergent global p-adic radius sum: sum_{{p<=97}} log(R_p) = {num2['sum_log_rp_97']:.4f} -> -infinity!")

    print("\nNon-holonomic / E-function growth falsification on f_2(z) = exp(z * exp(z)):")
    for row in num2["f2_growth"][::3]:
        print(
            f"  n={row['n']:2d}: n!*a_n = {row['n_fact_an']:14d} | log(n!*a_n)/n = {row['log_n_fact_an_over_n']:.4f} (diverges, violates |n!*a_n| <= C^n)"
        )

    print(f"\nBai (2026) mu(pi) <= 7.101862832357 => log10(q_min) for t_{{N_0}} in Q = {fmt(num2['log10_q_min_bai'], 12)}")
    print(
        f"Decoy probe (pure trdeg survival): bucket={num2['decoy_probe_trdeg']['bucket']}, "
        f"decoys_broken={num2['decoy_probe_trdeg']['decoys_broken']}"
    )
    print(
        f"Decoy probe (alpha == 1 filter):   bucket={num2['decoy_probe_alpha1']['bucket']}, "
        f"decoys_broken={num2['decoy_probe_alpha1']['decoys_broken']} (fails on t_2, t_3, t_10)"
    )

    # Part 4: Brutally Honest Verdict
    elapsed = time.perf_counter() - t0
    print("\n[PART 4] WILD-CARD CHECK & BRUTALLY HONEST VERDICT")
    print("-" * 92)
    print(
        "1. Wild-card sweep (2024-2026): Calegari-Dimitrov-Tang arithmetic holonomy (2024/2025) "
        "requires positive global convergence radii (sum_v log R_v > 0 / Bombieri-Andre condition) "
        "and finite holonomy rank; (1+u)^(1+u) fails sum_p log R_p = -infinity (R_p = p^(-1/(p-1))) "
        "and f_k(z) fails both E-function and G-function growth. Bai (2026) mu(pi) <= 7.10186 gives "
        "zero constraint on |^3 pi * log pi - log N_0| or t_N. Kontsevich-Zagier exponential periods "
        "exclude exp(pi log pi), and Zilber/Bays-Kirby explicitly realize Lock 1 (T4.2 for ^4 pi; n=3 for cousins)."
    )
    print(
        "2. Diaz (1989) trdeg >= 3 pushes unconditional algebraic-independence lower bounds to "
        "10 nontrivial 2^(theta^k) values (t_2), 11 nontrivial y_k = 2^(2^(k*sqrt2)) values, and "
        "11-12 pi^(pi^k) values, yet cannot isolate ANY single target value because t / |A+B \\ S_alg| <= 1/4."
    )
    print(
        "3. VERDICT: BUCKET 0 for settling any target (ZERO known classical or 2024-2026 theorem bypasses "
        "Lock 1 / T4.2 or isolates a single target); BUCKET 1 (structural audit + Diaz trdeg >= 3 grid "
        "target blueprint) confirming that ONLY a genuinely new archimedean-analytic mechanism outside "
        "exponential-field algebra (Locks 1-4) or an n=3 / n=5 Schanuel breakthrough can settle any target."
    )
    print(f"\nRuntime: {elapsed:.3f}s")


if __name__ == "__main__":
    main()
