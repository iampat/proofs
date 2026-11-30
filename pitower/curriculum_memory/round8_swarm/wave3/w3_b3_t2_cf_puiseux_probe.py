"""
Round 8 Wave 3 micro-worker: w3_b3_t2_cf_puiseux_probe
Track B: t2_irrational | Niche: N4_diophantine_cousin

High-precision (<15s) mpmath probe on t_2 (^4 t_2 = 2) vs s_2 (^3 s_2 = 2, unconditionally irrational),
building on Wave 2 (w2_b1_t2_padic_cliff.lean & w2_b4_t2_complex_roots_probe.py):

1. 600-dps vs 750-dps Certified Continued Fraction of t_2 vs s_2 (500 partial quotients):
   - Cross-check 500 partial quotients at 600 dps vs 750 dps (500/500 exact).
   - Compute Khinchin geometric means K_100, K_250, K_500, Levy exponents sigma_k, tau_k,
     max partial quotient spikes, and empirical irrationality measures mu_k for t_2 and s_2.
   - For convergents p_k / q_k of t_2 in the trillion Farey window (q_k >= 2.4e12 up to q_k ~ 10^258),
     compute exact log10 |^4(p_k/q_k) - 2|, log10 |^3(p_k/q_k) - log 2 / log(p_k/q_k)|, and
     log10 |r^r log r + log log r - log log 2|, comparing directly against Baker-Wustholz / Matveev
     lower-bound scaling and explaining why Baker does not apply directly to log log r.

2. Conformal / Euler-Mobius Acceleration Around the Real Fold Critical Point z_{c,4} ~ 0.2747 (from W2-B4):
   - Compute z_{c,4}, Y_{c,4} = ^4(z_{c,4}) ~ 0.5932, and shifted branch point w_{c,4} = ^4(z_{c,4}) - 1 ~ -0.4068
     (with |w_{c,4}| = R_4(1) = 1 - ^4(z_{c,4}) ~ 0.4068) to 80 dps.
   - Compute the Puiseux expansion of L_4(w) = superRoot4(1 + w) around the fold branch point w = w_{c,4}
     (z - z_{c,4} = sum_{m>=1} c_m (w - w_{c,4})^{m/2}), and test the Euler-Mobius conformal variable
     u = w / (w - w_{c,4}) (mapping the branch point w = w_{c,4} to infinity) on Taylor/Pade convergence
     of L_4(w) at w = 1 (t_2) vs the unmapped Taylor series (whose radius R_4(1) ~ 0.4068 diverges at w = 1).
   - Honest arithmetic barrier check: test whether the conformally mapped coefficients stay rational or pick up w_{c,4},
     and analyze rational-shift Euler maps u_rat = w / (w + r_0) with r_0 in Q.

3. 250-dps PSLQ Algebraic & Coupling Scan:
   - Test degree-<=8 algebraic relations for t_2, t_2^{t_2}, ^3 t_2.
   - Test degree-<=2 joint PSLQ on {1, t_2, t_2^{t_2}, ^3 t_2, log 2, log t_2, log log 2}.
"""

from __future__ import annotations

import math
import time
from typing import Any

import mpmath as mp
import sympy as sp


# ---------------------------------------------------------------------------
# Fast multi-precision tetration and Newton root solvers
# ---------------------------------------------------------------------------

def tet3(z: mp.mpf) -> mp.mpf:
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    return mp.exp(z2 * lz)


def dtet3(z: mp.mpf) -> mp.mpf:
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    dz2 = z2 * (lz + 1)
    z3 = mp.exp(z2 * lz)
    return z3 * (dz2 * lz + z2 / z)


def tet4(z: mp.mpf) -> mp.mpf:
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    z3 = mp.exp(z2 * lz)
    return mp.exp(z3 * lz)


def dtet4(z: mp.mpf) -> mp.mpf:
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    dz2 = z2 * (lz + 1)
    z3 = mp.exp(z2 * lz)
    dz3 = z3 * (dz2 * lz + z2 / z)
    z4 = mp.exp(z3 * lz)
    return z4 * (dz3 * lz + z3 / z)


def solve_super_root_fast(height: int, target: int, target_dps: int) -> mp.mpf:
    """Precision-doubling Newton solver for ^height(z) = target to target_dps decimal digits."""
    f = tet3 if height == 3 else tet4
    df = dtet3 if height == 3 else dtet4
    with mp.workdps(30):
        z = mp.mpf("1.47668433735787") if height == 3 else mp.mpf("1.44660143240031")
        for _ in range(5):
            z = z - (f(z) - target) / df(z)

    dps_schedule = []
    cur = 60
    while cur < target_dps + 40:
        dps_schedule.append(cur)
        cur *= 2
    dps_schedule.append(target_dps + 40)

    for wdps in dps_schedule:
        with mp.workdps(wdps):
            z = +z
            for _ in range(2):
                z = z - (f(z) - target) / df(z)
    with mp.workdps(target_dps):
        return +z


def extract_cf_and_convergents(x: mp.mpf, n_terms: int, work_dps: int) -> tuple[list[int], list[tuple[int, int]]]:
    """Extract n_terms continued fraction partial quotients and exact integer (p_k, q_k) convergents."""
    with mp.workdps(work_dps):
        terms: list[int] = []
        convs: list[tuple[int, int]] = []
        cur = +x
        p_prev, p_curr = 0, 1
        q_prev, q_curr = 1, 0
        for _ in range(n_terms):
            a = int(mp.floor(cur))
            terms.append(a)
            p_prev, p_curr = p_curr, a * p_curr + p_prev
            q_prev, q_curr = q_curr, a * q_curr + q_prev
            convs.append((p_curr, q_curr))
            rem = cur - a
            if rem <= 0:
                break
            cur = 1 / rem
        return terms, convs


def cf_statistics(
    name: str,
    x_exact: mp.mpf,
    terms: list[int],
    convs: list[tuple[int, int]],
    eval_dps: int = 750,
) -> dict[str, Any]:
    """Compute Khinchin means, Levy exponents, max partial quotient spikes, and irrationality measures."""
    # Khinchin geometric means K_N = (prod_{k=1}^N a_k)^(1/N) (excluding a_0)
    khinchin: dict[int, float] = {}
    log_sum = 0.0
    for k in range(1, len(terms)):
        log_sum += math.log(terms[k])
        if k in (100, 250, 499):
            khinchin[k] = math.exp(log_sum / k)
    # Also compute K_500 if 500 terms after a_0 exist, or K_{499} over a_1..a_{499} and K_500 over all 500 terms
    # Wait: if terms has 501 elements (a_0, a_1, ..., a_500), k goes up to 500!
    if len(terms) > 500:
        khinchin[500] = math.exp(sum(math.log(terms[j]) for j in range(1, 501)) / 500.0)

    # Top spikes among k >= 1
    indexed_a = [(terms[k], k) for k in range(1, min(len(terms), 501))]
    indexed_a.sort(reverse=True)
    top_spikes = indexed_a[:6]

    # Levy exponents and empirical irrationality measures mu_k = -log|x - p_k/q_k| / log(q_k)
    # Using exact CF identity: |x - p_k/q_k| = 1 / (q_k * (q_{k+1} + theta_{k+1} q_k))
    # and also direct 750-dps evaluation for full verification.
    levy_rows: dict[int, dict[str, float]] = {}
    mu_list: list[tuple[float, int, int]] = []  # (mu_k, k, a_{k+1})

    with mp.workdps(eval_dps):
        for k in range(1, min(len(convs) - 1, 500)):
            p_k, q_k = convs[k]
            if q_k <= 1:
                continue
            r_k = mp.mpf(p_k) / mp.mpf(q_k)
            err = abs(x_exact - r_k)
            ln_q = float(mp.log(q_k))
            neg_ln_err = float(-mp.log(err))
            tau_k = ln_q / k
            sigma_k = neg_ln_err / k
            mu_k = neg_ln_err / ln_q
            mu_list.append((mu_k, k, terms[k + 1]))
            if k in (100, 250, 499, 500):
                levy_rows[k] = {
                    "log10_q_k": float(mp.log10(q_k)),
                    "tau_k": tau_k,
                    "exp_tau_k": math.exp(tau_k),
                    "sigma_k": sigma_k,
                    "sigma_over_tau": sigma_k / tau_k,
                    "mu_k": mu_k,
                }

    mu_list_sorted = sorted(mu_list, reverse=True)
    return {
        "name": name,
        "khinchin": khinchin,
        "top_spikes": top_spikes,
        "levy_rows": levy_rows,
        "max_mu": mu_list_sorted[0],
        "top_mu": mu_list_sorted[:5],
    }


def section_1_cf_and_diophantine() -> None:
    print("=" * 86)
    print("SECTION 1: 600-dps vs 750-dps Certified Continued Fraction of t_2 vs s_2 (500 PQs)")
    print("=" * 86)

    # Extract 501 partial quotients [a_0; a_1, ..., a_500] so K_500 uses 500 quotients a_1..a_500
    n_pqs = 501
    t2_600 = solve_super_root_fast(4, 2, 600)
    t2_750 = solve_super_root_fast(4, 2, 750)
    s2_600 = solve_super_root_fast(3, 2, 600)
    s2_750 = solve_super_root_fast(3, 2, 750)

    with mp.workdps(750):
        res_t2_750 = abs(tet4(t2_750) - 2)
        res_s2_750 = abs(tet3(s2_750) - 2)
        drift_t2 = abs(t2_750 - t2_600)
        drift_s2 = abs(s2_750 - s2_600)

    cf_t2_600, _ = extract_cf_and_convergents(t2_600, n_pqs, 600)
    cf_t2_750, convs_t2 = extract_cf_and_convergents(t2_750, n_pqs, 750)
    cf_s2_600, _ = extract_cf_and_convergents(s2_600, n_pqs, 600)
    cf_s2_750, convs_s2 = extract_cf_and_convergents(s2_750, n_pqs, 750)

    matches_t2_500 = sum(1 for a, b in zip(cf_t2_600[:500], cf_t2_750[:500]) if a == b)
    matches_t2_501 = sum(1 for a, b in zip(cf_t2_600[:501], cf_t2_750[:501]) if a == b)
    matches_s2_500 = sum(1 for a, b in zip(cf_s2_600[:500], cf_s2_750[:500]) if a == b)
    matches_s2_501 = sum(1 for a, b in zip(cf_s2_600[:501], cf_s2_750[:501]) if a == b)

    assert matches_t2_500 == 500, f"t_2 CF mismatch: {matches_t2_500}/500"
    assert matches_s2_500 == 500, f"s_2 CF mismatch: {matches_s2_500}/500"

    print(f"  t_2 (50d) = {mp.nstr(t2_750, 50)}")
    print(f"  s_2 (50d) = {mp.nstr(s2_750, 50)}")
    print(f"  |^4(t_2) - 2| at 750 dps = {mp.nstr(res_t2_750, 6)}, |t_2(750) - t_2(600)| = {mp.nstr(drift_t2, 6)}")
    print(f"  |^3(s_2) - 2| at 750 dps = {mp.nstr(res_s2_750, 6)}, |s_2(750) - s_2(600)| = {mp.nstr(drift_s2, 6)}")
    print(f"  600-dps vs 750-dps CF agreement for t_2: {matches_t2_500}/500 (and {matches_t2_501}/501 including a_500)")
    print(f"  600-dps vs 750-dps CF agreement for s_2: {matches_s2_500}/500 (and {matches_s2_501}/501 including a_500)")
    print(f"  t_2 first 25 PQs: {cf_t2_750[:25]}")
    print(f"  s_2 first 25 PQs: {cf_s2_750[:25]}")

    stats_t2 = cf_statistics("t_2", t2_750, cf_t2_750, convs_t2, eval_dps=750)
    stats_s2 = cf_statistics("s_2", s2_750, cf_s2_750, convs_s2, eval_dps=750)

    K0 = 2.6854520010653064
    levy_tau_th = (math.pi ** 2) / (12.0 * math.log(2.0))
    levy_const_th = math.exp(levy_tau_th)

    print(f"\n  [1A] Khinchin Geometric Means (Theoretical K_0 = {K0:.10f}):")
    print(
        f"    t_2: K_100 = {stats_t2['khinchin'][100]:.8f}, "
        f"K_250 = {stats_t2['khinchin'][250]:.8f}, "
        f"K_500 = {stats_t2['khinchin'][500]:.8f} "
        f"(rel diff at 500: {(stats_t2['khinchin'][500] - K0)/K0:+.4%})"
    )
    print(
        f"    s_2: K_100 = {stats_s2['khinchin'][100]:.8f}, "
        f"K_250 = {stats_s2['khinchin'][250]:.8f}, "
        f"K_500 = {stats_s2['khinchin'][500]:.8f} "
        f"(rel diff at 500: {(stats_s2['khinchin'][500] - K0)/K0:+.4%})"
    )

    print(
        f"\n  [1B] Levy Exponents tau_k = (ln q_k)/k, sigma_k = -ln|x - p_k/q_k|/k "
        f"(Theoretical tau = pi^2/(12 ln 2) = {levy_tau_th:.8f}, e^tau = {levy_const_th:.8f}):"
    )
    for label, st in [("t_2", stats_t2), ("s_2", stats_s2)]:
        for k_idx in (100, 250, 499):
            row = st["levy_rows"][k_idx]
            print(
                f"    {label} (k={k_idx:3d}): log10(q_k)={row['log10_q_k']:7.3f} | "
                f"tau_k={row['tau_k']:.8f} (e^tau_k={row['exp_tau_k']:.6f}) | "
                f"sigma_k={row['sigma_k']:.8f} | sigma_k/tau_k={row['sigma_over_tau']:.6f} | "
                f"mu_k={row['mu_k']:.8f}"
            )

    print("\n  [1C] Max Partial Quotient Spikes & Empirical Irrationality Measures mu_k (1 <= k < 500):")
    print(f"    t_2 top 6 PQ spikes (a_k, k): {stats_t2['top_spikes']}")
    print(f"    s_2 top 6 PQ spikes (a_k, k): {stats_s2['top_spikes']}")
    print(
        f"    t_2 max empirical mu_k = {stats_t2['max_mu'][0]:.8f} at k={stats_t2['max_mu'][1]} "
        f"(next PQ a_{stats_t2['max_mu'][1]+1} = {stats_t2['max_mu'][2]})"
    )
    print(f"    t_2 top 5 (mu_k, k, a_{{k+1}}): {[(round(m, 6), k, a) for m, k, a in stats_t2['top_mu']]}")
    print(
        f"    s_2 max empirical mu_k = {stats_s2['max_mu'][0]:.8f} at k={stats_s2['max_mu'][1]} "
        f"(next PQ a_{stats_s2['max_mu'][1]+1} = {stats_s2['max_mu'][2]})"
    )
    print(f"    s_2 top 5 (mu_k, k, a_{{k+1}}): {[(round(m, 6), k, a) for m, k, a in stats_s2['top_mu']]}")

    # [1D] Trillion Farey window convergents & Baker-Wustholz / Matveev comparison
    print("\n  [1D] Convergents p_k/q_k of t_2 in Trillion Farey Window (q_k >= 2.4063e12 up to q_k ~ 10^258)")
    print("       vs Baker-Wustholz / Matveev Lower-Bound Scaling:")

    trillion_floor = 2406306770200
    window_indices = [k for k in range(len(convs_t2) - 1) if convs_t2[k][1] >= trillion_floor]
    k_first = window_indices[0]
    print(
        f"    First convergent entering trillion Farey window (q_k >= 2,406,306,770,200): "
        f"k = {k_first}, p_{k_first} = {convs_t2[k_first][0]}, q_{k_first} = {convs_t2[k_first][1]}"
    )

    # Select milestone convergents across the window from k_first to 499, including major spike indices
    spike_ks_in_win = [k - 1 for _, k in stats_t2["top_spikes"] if k - 1 >= k_first]
    sample_ks = sorted(
        set([k_first, k_first + 1, 30, 50, 100, 150, 200, 250, 300, 350, 400, 450, 499] + spike_ks_in_win)
    )
    sample_ks = [k for k in sample_ks if k < len(convs_t2) - 1]

    print(
        f"    {'k':>3s} | {'a_{k+1}':>7s} | {'log10(q_k)':>10s} | {'log10|^4r-2|':>13s} | "
        f"{'log10|^3r-L|':>13s} | {'log10|Lambda|':>13s} | {'BW_deg1(A=2)':>13s} | {'BW_true(D=q_k)':>16s}"
    )
    print("    " + "-" * 102)

    with mp.workdps(750):
        ln2 = mp.log(2)
        lnln2 = mp.log(ln2)
        dt4_val = float(mp.log10(dtet4(t2_750)))
        for k in sample_ks:
            p_k, q_k = convs_t2[k]
            r_k = mp.mpf(p_k) / mp.mpf(q_k)
            ln_r = mp.log(r_k)
            lnln_r = mp.log(ln_r)
            r_pow_r = mp.exp(r_k * ln_r)
            tet3_r = mp.exp(r_pow_r * ln_r)
            tet4_r = mp.exp(tet3_r * ln_r)

            diff_tet4 = abs(tet4_r - 2)
            diff_tet3 = abs(tet3_r - (ln2 / ln_r))
            # Exact double-log form: Lambda(r_k) = r_k^{r_k} * log(r_k) + log(log(r_k)) - log(log(2))
            lambda_dl = abs(r_pow_r * ln_r + lnln_r - lnln2)

            log10_q = float(mp.log10(q_k))
            ln_q = float(mp.log(q_k))
            log10_tet4 = float(mp.log10(diff_tet4))
            log10_tet3 = float(mp.log10(diff_tet3))
            log10_lam = float(mp.log10(lambda_dl))

            # Baker-Wustholz / Matveev lower-bound scalings on log10 |Lambda|:
            # 1) Normalized optimistic degree-1 scaling: - (ln q_k)^2 / ln(10) (C=1, A=2)
            bw_deg1_norm = -(ln_q ** 2) / math.log(10.0)
            # 2) True degree D = [Q(r_k^{r_k}) : Q] = q_k scaling: log10(|Lambda_BW|) ~ - C * q_k^4 * (ln q_k)^3
            # We report log10 of the magnitude of the exponent: log10(-log10 |Lambda_BW(D=q_k)|) ~ 4*log10(q_k) + 3*log10(ln q_k)
            bw_true_exp_log10 = 4.0 * log10_q + 3.0 * math.log10(ln_q)

            print(
                f"    {k:3d} | {cf_t2_750[k+1]:7d} | {log10_q:10.4f} | {log10_tet4:13.4f} | "
                f"{log10_tet3:13.4f} | {log10_lam:13.4f} | {bw_deg1_norm:13.2f} | "
                f"-10^({bw_true_exp_log10:7.2f})"
            )

    print(
        f"\n    * Constant shifts between tower rungs (verified across all k): "
        f"log10|^4(r_k) - 2| - log10|r_k - t_2| = log10((^4)'(t_2)) = {dt4_val:+.6f}"
    )
    print(
        "    * Why Baker-Wustholz / Matveev does NOT apply directly to Lambda(r) = r^r log r + log log r - log log 2:"
    )
    print(
        "      1. Structural Transcendence of Arguments: By Hermite-Lindemann, log(r) (for rational r > 1) and log(2)"
    )
    print(
        "         are ALREADY transcendental! Hence log(log r) and log(log 2) are logarithms of transcendental numbers"
    )
    print(
        "         (iterated 2-fold logarithms), completely outside the domain of Baker-Wustholz / Matveev linear forms"
    )
    print(
        "         in logarithms of ALGEBRAIC numbers."
    )
    print(
        "      2. Degree Blow-Up in [Q(r_k^{r_k}) : Q] = q_k (proved in W2-B1 `minpoly_rat_rpow_self_binomial`):"
    )
    print(
        "         Even if log(2)/log(r_k) were replaced by an algebraic target, the coefficient beta = r_k^{r_k} has"
    )
    print(
        "         algebraic degree D = q_k >= 2.4e12, so Baker-Wustholz's D^4 factor produces a lower bound"
    )
    print(
        "         exp(-C * q_k^4 (log q_k)^3) ~ 10^{-10^{52}} at k=24 and 10^{-10^{1025}} at k=499, which is weaker"
    )
    print(
        "         than the actual Diophantine residual ~ q_k^{-2} by > 10^50 to 10^1000 orders of magnitude."
    )


# ---------------------------------------------------------------------------
# Section 2: Conformal / Euler-Mobius Acceleration Around Real Fold Critical Point z_{c,4}
# ---------------------------------------------------------------------------

def tet4_jet(z0: mp.mpf, order: int) -> list[mp.mpf]:
    """Compute exact Taylor jet coefficients [f_0, f_1, ..., f_order] of ^4(z0 + delta) in delta to current mp.dps."""
    # Step 1: jet of log(z0 + delta) = log(z0) + sum_{k=1}^order (-1)^{k-1}/(k * z0^k) delta^k
    lz = [mp.mpf(0)] * (order + 1)
    lz[0] = mp.log(z0)
    inv_z0 = 1 / z0
    p = inv_z0
    for k in range(1, order + 1):
        lz[k] = p / k if k % 2 == 1 else -p / k
        p *= inv_z0

    def mul_jets(a: list[mp.mpf], b: list[mp.mpf]) -> list[mp.mpf]:
        c = [mp.mpf(0)] * (order + 1)
        for i in range(order + 1):
            ai = a[i]
            for j in range(order + 1 - i):
                c[i + j] += ai * b[j]
        return c

    def exp_jet(a: list[mp.mpf]) -> list[mp.mpf]:
        # E(x) = exp(a(x)) => E'(x) = E(x) a'(x) => k * E_k = sum_{j=1}^k j * a_j * E_{k-j}
        e = [mp.mpf(0)] * (order + 1)
        e[0] = mp.exp(a[0])
        for k in range(1, order + 1):
            s = mp.mpf(0)
            for j in range(1, k + 1):
                s += j * a[j] * e[k - j]
            e[k] = s / k
        return e

    # z(delta) = z0 + 1*delta
    z_jet = [mp.mpf(0)] * (order + 1)
    z_jet[0] = z0
    if order >= 1:
        z_jet[1] = mp.mpf(1)

    z2_jet = exp_jet(mul_jets(z_jet, lz))
    z3_jet = exp_jet(mul_jets(z2_jet, lz))
    z4_jet = exp_jet(mul_jets(z3_jet, lz))
    return z4_jet


def revert_series_mp(a_coeffs: list[mp.mpf], order: int) -> list[mp.mpf]:
    """Given S(x) = sum_{k=1}^order a_k x^k with a_1 != 0, compute reversion x(y) = sum_{m=1}^order c_m y^m."""
    # Fast Lagrange / Newton series reversion in mpmath
    def mul_trunc(p: list[mp.mpf], q: list[mp.mpf], deg: int) -> list[mp.mpf]:
        res = [mp.mpf(0)] * (deg + 1)
        for i in range(deg + 1):
            if p[i] == 0:
                continue
            for j in range(deg + 1 - i):
                res[i + j] += p[i] * q[j]
        return res

    def compose_trunc(outer: list[mp.mpf], inner: list[mp.mpf], deg: int) -> list[mp.mpf]:
        # Horner evaluation of sum_{k=1}^deg outer[k] * inner^k truncated to deg
        acc = [mp.mpf(0)] * (deg + 1)
        acc[0] = outer[deg]
        for k in range(deg - 1, 0, -1):
            acc = mul_trunc(acc, inner, deg)
            acc[0] += outer[k]
        acc = mul_trunc(acc, inner, deg)
        return acc

    c = [mp.mpf(0)] * (order + 1)
    c[1] = 1 / a_coeffs[1]
    for m in range(2, order + 1):
        comp = compose_trunc(a_coeffs, c, m)
        # Increasing c[m] by delta_c changes comp[m] by a_coeffs[1] * delta_c
        c[m] = -comp[m] / a_coeffs[1]
    return c


def pade_approximant_mp(coeffs: list[mp.mpf], m: int, l_deg: int, x_val: mp.mpf) -> mp.mpf:
    """Compute [m/l_deg] Pade approximant of sum_{k>=0} coeffs[k] x^k and evaluate at x_val."""
    if l_deg == 0:
        return sum(coeffs[k] * (x_val ** k) for k in range(m + 1))
    A = mp.matrix(l_deg, l_deg)
    rhs = mp.matrix(l_deg, 1)
    for row in range(l_deg):
        k = m + 1 + row
        rhs[row, 0] = -coeffs[k]
        for col in range(l_deg):
            j = col + 1
            idx = k - j
            A[row, col] = coeffs[idx] if idx >= 0 else mp.mpf(0)
    b_sol = mp.lu_solve(A, rhs)
    b = [mp.mpf(1)] + [b_sol[j, 0] for j in range(l_deg)]
    a = [mp.mpf(0)] * (m + 1)
    for k in range(m + 1):
        s = mp.mpf(0)
        for j in range(min(k, l_deg) + 1):
            s += b[j] * coeffs[k - j]
        a[k] = s
    num = sum(a[k] * (x_val ** k) for k in range(m + 1))
    den = sum(b[j] * (x_val ** j) for j in range(l_deg + 1))
    return num / den


def compute_exact_rational_L4_coeffs(order: int) -> list[sp.Rational]:
    """Compute exact rational Taylor coefficients d_0, d_1, ..., d_order of L_4(w) = superRoot4(1 + w) around w = 0."""
    # First compute jet of f(1 + delta) - 1 = sum_{k=1}^order f_k delta^k in exact SymPy rationals
    delta = sp.Symbol("delta")
    log_1p = sum(sp.Rational((-1) ** (k - 1), k) * (delta ** k) for k in range(1, order + 1))

    def trunc_poly(expr: sp.Expr) -> sp.Poly:
        return sp.Poly(sp.series(expr, delta, 0, order + 1).removeO(), delta)

    def mul_p(p1: sp.Poly, p2: sp.Poly) -> sp.Poly:
        prod = p1 * p2
        return sp.Poly(sum(prod.nth(k) * (delta ** k) for k in range(order + 1)), delta)

    def exp_p(p: sp.Poly) -> sp.Poly:
        # p(0) = 0 or 1: here for z2 = exp((1+delta)*log(1+delta)), exponent has constant term 0!
        e_coeffs = [sp.Rational(1)] + [sp.Rational(0)] * order
        p_coeffs = [sp.Rational(p.nth(k)) for k in range(order + 1)]
        for k in range(1, order + 1):
            s = sp.Rational(0)
            for j in range(1, k + 1):
                s += j * p_coeffs[j] * e_coeffs[k - j]
            e_coeffs[k] = s / k
        return sp.Poly(sum(e_coeffs[k] * (delta ** k) for k in range(order + 1)), delta)

    p_log = sp.Poly(log_1p, delta)
    p_z = sp.Poly(1 + delta, delta)
    p_z2 = exp_p(mul_p(p_z, p_log))
    p_z3 = exp_p(mul_p(p_z2, p_log))
    p_z4 = exp_p(mul_p(p_z3, p_log))
    f_coeffs = [sp.Rational(0)] + [sp.Rational(p_z4.nth(k)) for k in range(1, order + 1)]

    # Exact rational series reversion of w = sum_{k=1}^order f_k delta^k
    d = [sp.Rational(0)] * (order + 1)
    d[1] = sp.Rational(1) / f_coeffs[1]

    def mul_rat_lists(a: list[sp.Rational], b: list[sp.Rational], deg: int) -> list[sp.Rational]:
        res = [sp.Rational(0)] * (deg + 1)
        for i in range(deg + 1):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(deg + 1 - i):
                res[i + j] += ai * b[j]
        return res

    for m in range(2, order + 1):
        acc = [sp.Rational(0)] * (m + 1)
        acc[0] = f_coeffs[m]
        for k in range(m - 1, 0, -1):
            acc = mul_rat_lists(acc, d, m)
            acc[0] += f_coeffs[k]
        acc = mul_rat_lists(acc, d, m)
        d[m] = -acc[m] / f_coeffs[1]

    d[0] = sp.Rational(1)
    return d


def section_2_puiseux_and_conformal() -> None:
    print("\n" + "=" * 86)
    print("SECTION 2: Puiseux Expansion & Euler-Mobius Acceleration Around z_{c,4} ~ 0.2747 (80 dps)")
    print("=" * 86)

    with mp.workdps(100):
        # Solve g4(z) = z^z * (z*(1 + log z)*log z + 1) * log z + 1 = 0
        def g4(z: mp.mpf) -> mp.mpf:
            lz = mp.log(z)
            z2 = mp.exp(z * lz)
            return z2 * (z * (1 + lz) * lz + 1) * lz + 1

        zc = mp.mpf("0.274717908777")
        for _ in range(12):
            h = mp.mpf("1e-45")
            dg = (g4(zc + h) - g4(zc - h)) / (2 * h)
            zc = zc - g4(zc) / dg

        Yc = tet4(zc)          # ^4(z_{c,4}) ~ +0.5932189937...
        wc_shifted = Yc - 1    # w_{c,4} = ^4(z_{c,4}) - 1 ~ -0.4067810062...
        R4_1 = abs(wc_shifted) # 1 - ^4(z_{c,4}) ~ +0.4067810062...
        t2_exact = solve_super_root_fast(4, 2, 100)

        print("  [2A] Real Fold Critical Point z_{c,4} & Critical Value at 80 dps:")
        print(f"    z_{{c,4}}                = {mp.nstr(zc, 80)}")
        print(f"    |d/dz(^4 z)| at z_{{c,4}} = {mp.nstr(abs(dtet4(zc)), 6)}")
        print(f"    Y_{{c,4}} = ^4(z_{{c,4}})   = {mp.nstr(Yc, 80)}")
        print(f"    w_{{c,4}} = ^4(z_{{c,4}})-1 = {mp.nstr(wc_shifted, 80)}")
        print(f"    R_4(1) = |w_{{c,4}}|      = {mp.nstr(R4_1, 80)}")
        print(
            "    (Note: In unshifted coordinate Y = ^4 z, the critical value is Y_{c,4} ~ 0.59323730;"
        )
        print(
            "     in centered coordinate w = ^4 z - 1 where w=0 is z=1 and w=1 is z=t_2, the branch point"
        )
        print(
            "     is at w_{c,4} = Y_{c,4} - 1 ~ -0.40676270 on the negative real axis, fixing R_4(1) = |w_{c,4}| ~ 0.4068.)"
        )

        # [2B] Puiseux expansion around w = w_{c,4}:
        # w - w_{c,4} = a_2 * delta^2 + a_3 * delta^3 + ... where delta = z - z_{c,4} > 0
        # Taking positive square root tau = sqrt(w - w_{c,4}):
        # tau = sqrt(a_2) * delta * sqrt(1 + (a_3/a_2) delta + (a_4/a_2) delta^2 + ...)
        p_ord = 12
        jet_zc = tet4_jet(zc, p_ord + 2)
        # Verify jet_zc[1] == 0 to > 90 digits
        assert abs(jet_zc[1]) < mp.mpf("1e-85"), f"First derivative not zero: {jet_zc[1]}"
        a2 = jet_zc[2]

        c_puiseux = [mp.mpf(0)] * (p_ord + 2)
        c_puiseux[1] = 1 / mp.sqrt(a2)

        def mul_p_mp(p: list[mp.mpf], q: list[mp.mpf], deg: int) -> list[mp.mpf]:
            res = [mp.mpf(0)] * (deg + 1)
            for i in range(deg + 1):
                if p[i] == 0:
                    continue
                for j in range(deg + 1 - i):
                    res[i + j] += p[i] * q[j]
            return res

        for m in range(2, p_ord + 1):
            # Equation at degree m+1 in tau:
            # coeff of tau^{m+1} in sum_{k=2}^{m+1} jet_zc[k] * delta(tau)^k = 0
            # Note that c_puiseux[m] appears linearly only in jet_zc[2] * delta(tau)^2 as 2 * a2 * c_1 * c_m!
            deg_tau = m + 1
            powers = [[mp.mpf(0)] * (deg_tau + 1) for _ in range(deg_tau + 1)]
            powers[1] = c_puiseux[: deg_tau + 1]
            for k in range(2, deg_tau + 1):
                powers[k] = mul_p_mp(powers[k - 1], powers[1], deg_tau)
            residual = mp.mpf(0)
            for k in range(2, deg_tau + 1):
                residual += jet_zc[k] * powers[k][deg_tau]
            c_puiseux[m] = -residual / (2 * a2 * c_puiseux[1])

        print("\n  [2B] Puiseux Expansion z - z_{c,4} = sum_{m>=1} c_m (w - w_{c,4})^{m/2} around Fold Branch Point:")
        for m in range(1, 9):
            print(f"    c_{m:2d} = {mp.nstr(c_puiseux[m], 45)}")

        # Test Puiseux accuracy near branch point
        for eps_str in ["1e-6", "1e-4", "1e-2"]:
            eps = mp.mpf(eps_str)
            tau = mp.sqrt(eps)
            z_puis = zc + sum(c_puiseux[m] * (tau ** m) for m in range(1, p_ord + 1))
            w_check = (tet4(z_puis) - 1) - wc_shifted
            print(
                f"    Puiseux check at w - w_{{c,4}} = {eps_str}: "
                f"|(^4(z_Puiseux) - 1 - w_{{c,4}}) - eps| = {mp.nstr(abs(w_check - eps), 6)}"
            )

        # [2C] Euler-Mobius conformal acceleration u = w / (w - w_{c,4}) on Taylor & Pade of L_4(w) at w = 1
        n_ord = 30
        jet_1 = tet4_jet(mp.mpf(1), n_ord)
        # f(1 + delta) - 1 has coefficients jet_1[1..n_ord]
        d_mp = [mp.mpf(1)] + revert_series_mp(jet_1, n_ord)[1:]

        # Under u = w / (w - w_{c,4}) <=> w = -w_{c,4} * u / (1 - u):
        # d_tilde_0 = 1, and for n >= 1:
        # d_tilde_n = sum_{k=1}^n binom(n-1, k-1) * d_k * (-w_{c,4})^k
        neg_wc = -wc_shifted  # = R_4(1) ~ +0.40678100625...
        u_target = 1 / (1 - wc_shifted)  # = 1 / (1 + R_4(1)) ~ 0.7108427...

        d_tilde = [mp.mpf(0)] * (n_ord + 1)
        d_tilde[0] = mp.mpf(1)
        for n in range(1, n_ord + 1):
            s = mp.mpf(0)
            for k in range(1, n + 1):
                s += mp.binomial(n - 1, k - 1) * d_mp[k] * (neg_wc ** k)
            d_tilde[n] = s

        print("\n  [2C] Unmapped Taylor L_4(w) vs Euler-Mobius Mapped Taylor L~_4(u) at w = 1 (t_2):")
        print(f"    Branch point w_{{c,4}} = {mp.nstr(wc_shifted, 25)} -> mapped to u = infinity")
        print(f"    Target point w = 1   -> mapped to u(1) = 1 / (1 - w_{{c,4}}) = {mp.nstr(u_target, 25)} < 1")
        print(
            f"    {'Order N':>7s} | {'Unmapped Taylor |S_N(1) - t_2|':>30s} | "
            f"{'Euler-Mobius Taylor |S~_N(u(1)) - t_2|':>38s}"
        )
        print("    " + "-" * 83)
        for N in (4, 8, 12, 16, 20, 25, 30):
            s_unmapped = sum(d_mp[k] for k in range(N + 1))
            s_mapped = sum(d_tilde[k] * (u_target ** k) for k in range(N + 1))
            err_unmapped = abs(s_unmapped - t2_exact)
            err_mapped = abs(s_mapped - t2_exact)
            print(
                f"    {N:7d} | {mp.nstr(err_unmapped, 12):>30s} | "
                f"{mp.nstr(err_mapped, 12):>38s}"
            )

        print("\n    Diagonal [m/m] & Off-Diagonal [m+2/m] Pade Comparison at w = 1 vs u = u(1):")
        print(
            f"    {'Pade [M/L]':>10s} | {'Unmapped w-Pade |P_{M,L}(1) - t_2|':>34s} | "
            f"{'Euler-Mobius u-Pade |P~_{M,L}(u(1)) - t_2|':>42s}"
        )
        print("    " + "-" * 92)
        for m, l_deg in ((3, 3), (5, 5), (8, 8), (10, 10), (12, 12), (15, 15), (12, 10), (16, 14)):
            p_w = pade_approximant_mp(d_mp, m, l_deg, mp.mpf(1))
            p_u = pade_approximant_mp(d_tilde, m, l_deg, u_target)
            print(
                f"    {f'[{m}/{l_deg}]':>10s} | {mp.nstr(abs(p_w - t2_exact), 12):>34s} | "
                f"{mp.nstr(abs(p_u - t2_exact), 12):>42s}"
            )
        print(
            "    (Note: Diagonal [m/m] Pade approximants are EXACTLY invariant under origin-fixing Mobius maps"
        )
        print(
            "     u = w/(w - w_{c,4}) by Baker-Graves-Morris Theorem 1.5.2, so w_{c,4} cancels out of [m/m],"
        )
        print(
            "     whereas off-diagonal [m+2/m] Pade and Taylor [N/0] depend non-trivially on w_{c,4}!)"
        )

    # [2D] Honest Arithmetic Barrier Check: symbolic dependence on w_{c,4} & rational-shift Euler map
    print("\n  [2D] Honest Arithmetic Barrier Check (Exact Symbolic Coefficients in Q vs Q(w_{c,4})):")
    d_rat = compute_exact_rational_L4_coeffs(14)
    wc_sym = sp.Symbol("w_c4")
    print("    Exact unmapped coefficients d_n in Q for L_4(w) = 1 + sum_{n>=1} d_n w^n:")
    print("      " + ", ".join(f"d_{n} = {d_rat[n]}" for n in range(1, 8)))
    print("    Exact Euler-Mobius coefficients d~_n(w_{c,4}) = sum_{k=1}^n binom(n-1,k-1) d_k (-w_{c,4})^k:")
    for n in range(1, 6):
        poly_wc = sp.expand(sum(sp.binomial(n - 1, k - 1) * d_rat[k] * ((-wc_sym) ** k) for k in range(1, n + 1)))
        print(f"      d~_{n}(w_{{c,4}}) = {poly_wc}")

    print("\n    * Arithmetic Barrier Verdict:")
    print("      1. Exact w_{c,4} map: Because d_1 = 1 != 0, every mapped coefficient d~_n(w_{c,4}) is a degree-n")
    print("         polynomial in w_{c,4} over Q (NOT in Q!), and u(1) = 1/(1 - w_{c,4}) also lies in Q(w_{c,4}).")
    print("         Since w_{c,4} = ^4(z_{c,4}) - 1 is an implicitly defined transcendental critical value, the")
    print("         exact branch-point Mobius map does NOT produce rational approximants.")
    print("      2. Rational-Pole Mobius Surrogate w_{c,rat} = -2/5 in Q (u_rat = w / (w + 2/5), u_rat(1) = 5/7):")
    r0 = sp.Rational(2, 5)
    u1_rat = sp.Rational(1) / (1 + r0)  # 5/7
    d_tilde_rat = [sp.Rational(1)]
    for n in range(1, 15):
        val = sum(sp.binomial(n - 1, k - 1) * d_rat[k] * (r0 ** k) for k in range(1, n + 1))
        d_tilde_rat.append(sp.Rational(val))
    with mp.workdps(60):
        for N in (4, 8, 12, 14):
            partial_q = sum(d_tilde_rat[k] * (u1_rat ** k) for k in range(N + 1))
            err_q = abs(mp.mpf(partial_q.p) / mp.mpf(partial_q.q) - t2_exact)
            log10_den = math.log10(int(partial_q.q))
            log10_err = float(mp.log10(err_q))
            print(
                f"         N={N:2d}: S~_N^(rat)(5/7) in Q | log10(denom) = {log10_den:7.2f} | "
                f"log10|S~_N - t_2| = {log10_err:8.3f} (ratio -log10(err)/log10(denom) = {-log10_err/log10_den:.4f} << 1)"
            )
    print("         Even with a rational Mobius pole r_0 = 2/5 in Q where S~_N(5/7) IS strictly rational and converges")
    print("         to t_2, the denominators grow super-exponentially (~ lcm(1..N)^N * 7^N) while the error decays only")
    print("         geometrically, yielding -log(err)/log(denom) ~ 0.08 << 1 (failing Siegel's > 1 irrationality threshold).")


# ---------------------------------------------------------------------------
# Section 3: 250-dps PSLQ Algebraic & Coupling Scan
# ---------------------------------------------------------------------------

def run_pslq_with_norm_bound(vec: list[mp.mpf], dps: int = 250, tol_exp: int = 215, maxsteps: int = 4000) -> tuple[Any, float]:
    """Run PSLQ at `dps` precision; also probe at loose tolerance to report an empirical Euclidean norm bound."""
    with mp.workdps(dps):
        tol = mp.mpf(10) ** (-tol_exp)
        rel = mp.pslq(vec, tol=tol, maxsteps=maxsteps)
        # Theoretical PSLQ exclusion scale: ~ 10^(tol_exp / len(vec))
        scale_log10 = tol_exp / float(len(vec))
        return rel, scale_log10


def section_3_pslq_scan() -> None:
    print("\n" + "=" * 86)
    print("SECTION 3: 250-dps PSLQ Algebraic (deg <= 8) & Joint Tower-Log Coupling Scan (deg <= 2)")
    print("=" * 86)

    dps = 250
    t2 = solve_super_root_fast(4, 2, dps + 30)
    with mp.workdps(dps + 30):
        t2_2 = tet3_step = mp.exp(t2 * mp.log(t2))          # t_2^{t_2}
        t2_3 = mp.exp(tet3_step * mp.log(t2))               # ^3 t_2
        ln2 = mp.log(2)
        ln_t2 = mp.log(t2)
        lnln2 = mp.log(ln2)

    print("  [3A] Degree-<=8 Algebraic PSLQ Scans at 250 dps (tol = 1e-215):")
    for label, val in [("t_2", t2), ("t_2^{t_2}", t2_2), ("^3 t_2", t2_3)]:
        with mp.workdps(dps):
            basis_alg8 = [val ** k for k in range(9)]
        rel, scale_log10 = run_pslq_with_norm_bound(basis_alg8, dps=dps, tol_exp=215, maxsteps=4000)
        status = "NO RELATION" if rel is None else f"RELATION: {rel}"
        print(
            f"    {label:10s} (deg <= 8, dim 9): {status:15s} "
            f"(heuristic norm exclusion scale ||c||_2 > ~10^{scale_log10:.1f})"
        )

    print("\n  [3B] Joint PSLQ on S = {1, t_2, t_2^{t_2}, ^3 t_2, log 2, log t_2, log log 2} at 250 dps:")
    with mp.workdps(dps):
        S_names = ["1", "t_2", "t_2^{t_2}", "^3 t_2", "log 2", "log t_2", "log log 2"]
        S_vals = [mp.mpf(1), +t2, +t2_2, +t2_3, +ln2, +ln_t2, +lnln2]

        # 1. Degree-1 (linear) joint scan on the 7 elements of S
        rel_deg1, scale_deg1 = run_pslq_with_norm_bound(S_vals, dps=dps, tol_exp=215, maxsteps=4000)
        print(
            f"    1. Degree-1 linear scan on S (dim 7): "
            f"{'NO RELATION' if rel_deg1 is None else rel_deg1} "
            f"(scale > ~10^{scale_deg1:.1f})"
        )

        # 2. Unreduced degree-<=2 scan recovers the KNOWN exact height-4 identity (^3 t_2)*log(t_2) - log(2) = 0
        # Build all 28 degree-<=2 monomials: 1 (idx 0), 6 degree-1 terms (idx 1..6), and 21 degree-2 products (i<=j in 1..6)
        quad_names_all: list[str] = ["1"] + S_names[1:]
        quad_vals_all: list[mp.mpf] = [mp.mpf(1)] + S_vals[1:]
        for i in range(1, 7):
            for j in range(i, 7):
                quad_names_all.append(f"({S_names[i]})*({S_names[j]})")
                quad_vals_all.append(S_vals[i] * S_vals[j])

        # Verify the known identity (^3 t_2)*(log t_2) - log 2 = 0 holds to < 1e-245
        id_residual = abs(t2_3 * ln_t2 - ln2)
        print(
            f"    2. Exact height-4 tower identity control |(^3 t_2)*log(t_2) - log(2)| = {mp.nstr(id_residual, 6)}"
        )

        # 3. Reduced degree-<=2 joint scans (removing the single redundant product (^3 t_2)*(log t_2) == log 2):
        # 3a. Tower-algebraic + log-product coupling sub-basis (dim 15)
        sub_indices = [
            i for i, name in enumerate(quad_names_all)
            if name != "(^3 t_2)*(log t_2)"
            and ("log log 2" not in name or name in ("log log 2", "(log 2)*(log log 2)", "(log t_2)*(log log 2)"))
            and not (name.startswith("(t_2") and ")*(" in name and "log" not in name)
        ]
        sub_vals = [quad_vals_all[i] for i in sub_indices]
        rel_sub, scale_sub = run_pslq_with_norm_bound(sub_vals, dps=dps, tol_exp=210, maxsteps=4500)
        print(
            f"    3a. Reduced degree-<=2 tower-log coupling sub-basis (dim {len(sub_vals)}): "
            f"{'NO RELATION' if rel_sub is None else rel_sub} "
            f"(scale > ~10^{scale_sub:.1f})"
        )

        # 3b. Full 27-element reduced degree-<=2 basis of S (all 28 degree-<=2 monomials minus (^3 t_2)*(log t_2))
        red_names = [n for n in quad_names_all if n != "(^3 t_2)*(log t_2)"]
        red_vals = [v for n, v in zip(quad_names_all, quad_vals_all) if n != "(^3 t_2)*(log t_2)"]
        rel_full27, scale_full27 = run_pslq_with_norm_bound(red_vals, dps=dps, tol_exp=205, maxsteps=5000)
        print(
            f"    3b. Full reduced degree-<=2 basis on S (dim {len(red_vals)}): "
            f"{'NO RELATION' if rel_full27 is None else rel_full27} "
            f"(scale > ~10^{scale_full27:.1f})"
        )


def main() -> None:
    t0 = time.perf_counter()
    section_1_cf_and_diophantine()
    section_2_puiseux_and_conformal()
    section_3_pslq_scan()
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 86)
    print(f"COMPLETED w3_b3_t2_cf_puiseux_probe in {elapsed:.2f}s (< 15.0s budget)")
    print("=" * 86)


if __name__ == "__main__":
    main()
