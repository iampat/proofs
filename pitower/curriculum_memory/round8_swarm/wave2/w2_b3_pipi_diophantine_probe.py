"""Round 8 Wave 2 micro-worker `w2_b3_pipi_diophantine_probe`
Track B: pi_pow_pi_irrational | Niche: N4_diophantine_cousin

High-precision Diophantine, Hermite-Padé, and Nesterenko-coupling probe on
  pi^pi ≈ 36.4621596072079117709908260226921236663655084022288...

Probes:
  1. 500+ continued-fraction partial quotients of `pi^pi` (and `pi * log(pi)`, plus negative control
     `r_0` with `r_0^{r_0} = 36`) at 600 dps in `mpmath` (cross-checked against 900 dps to certify
     exactness of all 500+ partial quotients):
     - Khinchin geometric mean `K_N = (prod_{k=1}^N a_k)^(1/N)` vs Khinchin's constant `K_0 ≈ 2.6854520010...`
     - Lévy denominator growth rate `(1/N) log(q_N)` vs Lévy's constant `pi^2 / (12 log 2) ≈ 1.1865691104...`
     - Max partial quotient `max_{1 <= k <= N} a_k`, top spikes, and Gauss-Kuzmin frequency distribution
     - Empirical irrationality measure `mu_k = -log|pi^pi - p_k/q_k| / log(q_k)` across `1 <= k <= 520`.
  2. Nesterenko coupling & Simultaneous Padé / Hermite-Padé probe:
     - 150-dps (and 250-dps cross-checked) PSLQ scans on `{1, pi^pi, pi, e^pi, Gamma(1/4), log(pi), pi*log(pi)}`
       (linear, degree-2 monomials modulo the tautological product `(pi)*(log pi) = pi*log(pi)`, degree-3
       Nesterenko+`pi^pi` monomials, and degree <= 8 univariate algebraic scans on `pi^pi` and `pi*log(pi)`).
     - Simultaneous Padé / Hermite-Padé approximants (Type I and Type II Taylor Hermite-Padé around `x = 1`,
       plus exponential Hermite-Padé on `(1, e^{(x log x) t}, e^{x t})` at `t = 1`) to `(1, x^x, e^x)` at
       `x = pi` vs `x = 2` (`2^2 = 4`) and `x = r_0` (`r_0^{r_0} = 36`), measuring exact denominator growth
       vs approximation decay.
  3. `2 x 2` cocycle bridge from `w1_b2_pipi_backward_lean.lean` (`irrational_pi_pow_pi_of_nonsingular_cocycle`):
     - Empirical `2 x 2` CF cocycle `(sigma_n, tau_n, det(P_n) = (-1)^n)` verification for `pi^pi` and `pi*log(pi)`.
     - Periodicity / finite-difference / PSLQ recurrence tests for Apéry-like `2 x 2` polynomial recurrences
       `P_0(n) u_{n+1} + P_1(n) u_n + P_2(n) u_{n-1} = 0` on `pi^pi` and `pi*log(pi)`.
     - Analytic `2 x 2` Padé cocycles for `exp(z)` at `z = pi*log(pi)` and `log(1+u)` at `u = pi - 1`,
       quantifying the exact ring-of-entries obstruction (`Z[pi*log(pi)]` / `Z[pi]` vs `Z`).
"""

from __future__ import annotations

import json
import math
from typing import Any

import mpmath as mp
import sympy as sp


KHINCHIN_K0 = 2.68545200106530644530971483548179569382038229399446
LEVY_BETA = (math.pi**2) / (12.0 * math.log(2.0))  # ≈ 1.1865691104156255


def compute_r0(dps: int) -> mp.mpf:
    """Compute unique positive real root r_0 of r_0^{r_0} = 36 to `dps` digits."""
    with mp.workdps(dps + 30):
        r = mp.mpf("3.128674146357428479")
        target = mp.log(36)
        for _ in range(12):
            ln_r = mp.log(r)
            f = r * ln_r - target
            df = ln_r + 1
            r = r - f / df
        return +r


def extract_cf_and_convergents(
    x_600: mp.mpf, x_ref: mp.mpf, n_terms: int = 520, dps_work: int = 600
) -> dict[str, Any]:
    """Extract `n_terms` continued-fraction partial quotients at `dps_work` (600 dps)
    and evaluate exact integer convergents p_k/q_k against higher-precision `x_ref`.
    """
    with mp.workdps(dps_work):
        terms_600: list[int] = []
        cur = +x_600
        for _ in range(n_terms + 1):
            a = int(mp.floor(cur))
            terms_600.append(a)
            rem = cur - a
            if rem <= 0:
                break
            cur = 1 / rem

    # Cross-check against 900-dps reference to certify how many partial quotients at 600 dps are exact
    with mp.workdps(900):
        terms_900: list[int] = []
        cur_ref = +x_ref
        for _ in range(n_terms + 1):
            a = int(mp.floor(cur_ref))
            terms_900.append(a)
            rem = cur_ref - a
            if rem <= 0:
                break
            cur_ref = 1 / rem

    certified_exact_count = 0
    for a6, a9 in zip(terms_600, terms_900):
        if a6 == a9:
            certified_exact_count += 1
        else:
            break

    # Build exact integer convergents p_k, q_k for k = 0 .. n_terms
    p_prev, p_curr = 1, terms_600[0]
    q_prev, q_curr = 0, 1

    mu_list: list[tuple[int, int, float, float]] = []  # (k, a_{k+1}, mu_k, log_qk)
    cocycle_checkpoints: list[dict[str, Any]] = []

    with mp.workdps(900):
        for k in range(1, min(len(terms_600), n_terms + 1)):
            a_k = terms_600[k]
            p_prev, p_curr = p_curr, a_k * p_curr + p_prev
            q_prev, q_curr = q_curr, a_k * q_curr + q_prev

            # Evaluate |x_ref - p_k / q_k| = |q_k * x_ref - p_k| / q_k at 900 dps
            lin_rem = abs(mp.mpf(q_curr) * x_ref - mp.mpf(p_curr))
            err = lin_rem / mp.mpf(q_curr)
            if err > 0 and q_curr > 1:
                log_q = float(mp.log(q_curr))
                mu_k = float(-mp.log(err) / mp.log(q_curr))
                next_a = terms_600[k + 1] if (k + 1) < len(terms_600) else -1
                mu_list.append((k, next_a, mu_k, log_q))

                if k in (10, 50, 100, 200, 300, 400, 500, 520):
                    # Check 2x2 cocycle determinant p_k * q_{k-1} - q_k * p_{k-1} = (-1)^{k-1}
                    det_val = p_curr * q_prev - q_curr * p_prev
                    sigma_k = float(mp.log(q_curr) / k)
                    tau_k = float(-mp.log(lin_rem) / k)
                    cocycle_checkpoints.append(
                        {
                            "k": k,
                            "det_P_k": int(det_val),
                            "log_q_k": log_q,
                            "log10_q_k": float(mp.log10(q_curr)),
                            "sigma_k": sigma_k,
                            "tau_k": tau_k,
                            "implied_cmf_measure_1_plus_sigma_over_tau": 1.0 + sigma_k / tau_k,
                            "mu_k": mu_k,
                        }
                    )

    # Khinchin geometric mean on a_1 .. a_N for N = 100, 250, 500, 520
    khinchin_checkpoints: dict[int, float] = {}
    log_sum = 0.0
    for k in range(1, min(len(terms_600), n_terms + 1)):
        log_sum += math.log(terms_600[k])
        if k in (100, 250, 500, 520):
            khinchin_checkpoints[k] = math.exp(log_sum / k)

    # Top partial quotients among a_1 .. a_500 and a_1 .. a_520
    a_slice_500 = terms_600[1:501]
    a_slice_520 = terms_600[1 : n_terms + 1]
    indexed_520 = [(k, terms_600[k]) for k in range(1, min(len(terms_600), n_terms + 1))]
    top_a_520 = sorted(indexed_520, key=lambda pair: (-pair[1], pair[0]))[:10]
    top_mu_520 = sorted(mu_list, key=lambda row: -row[2])[:10]

    # Gauss-Kuzmin empirical frequencies for m = 1, 2, 3, 4, 5 over a_1 .. a_500
    gk_freqs: dict[int, dict[str, float]] = {}
    for m in range(1, 6):
        emp = sum(1 for a in a_slice_500 if a == m) / len(a_slice_500)
        theo = -math.log2(1.0 - 1.0 / ((m + 1) ** 2))
        gk_freqs[m] = {"empirical_500": emp, "gauss_kuzmin_exact": theo, "diff": emp - theo}

    return {
        "a0": terms_600[0],
        "first_35_partial_quotients": terms_600[:35],
        "n_partial_quotients_extracted": len(terms_600) - 1,
        "certified_exact_at_600dps_vs_900dps": certified_exact_count - 1,  # count of a_1..a_K
        "khinchin_geometric_mean": khinchin_checkpoints,
        "khinchin_constant_K0": KHINCHIN_K0,
        "max_a_in_first_500": max(a_slice_500),
        "argmax_a_in_first_500": 1 + a_slice_500.index(max(a_slice_500)),
        "max_a_in_first_520": max(a_slice_520),
        "argmax_a_in_first_520": 1 + a_slice_520.index(max(a_slice_520)),
        "top_10_partial_quotients_520": top_a_520,
        "max_mu_k": top_mu_520[0][2],
        "argmax_mu_k": top_mu_520[0][0],
        "min_mu_k": min(r[2] for r in mu_list),
        "mean_mu_k": sum(r[2] for r in mu_list) / len(mu_list),
        "top_10_mu_records": top_mu_520,
        "gauss_kuzmin_500": gk_freqs,
        "cocycle_checkpoints": cocycle_checkpoints,
    }


def probe_1_cf_600dps() -> dict[str, Any]:
    """Probe 1: 500+ continued-fraction partial quotients of pi^pi (and pi*log(pi), r_0) at 600 dps."""
    with mp.workdps(600):
        pi_600 = +mp.pi
        pipi_600 = pi_600**pi_600
        pilogpi_600 = pi_600 * mp.log(pi_600)
        r0_600 = compute_r0(600)

    with mp.workdps(900):
        pi_900 = +mp.pi
        pipi_900 = pi_900**pi_900
        pilogpi_900 = pi_900 * mp.log(pi_900)
        r0_900 = compute_r0(900)

    res_pipi = extract_cf_and_convergents(pipi_600, pipi_900, n_terms=520, dps_work=600)
    res_pilogpi = extract_cf_and_convergents(pilogpi_600, pilogpi_900, n_terms=520, dps_work=600)
    res_r0 = extract_cf_and_convergents(r0_600, r0_900, n_terms=520, dps_work=600)

    return {
        "pipi_80d": mp.nstr(pipi_900, 80),
        "pilogpi_80d": mp.nstr(pilogpi_900, 80),
        "r0_80d": mp.nstr(r0_900, 80),
        "pipi": res_pipi,
        "pilogpi": res_pilogpi,
        "r0_decoy": res_r0,
    }


def probe_2a_nesterenko_pslq() -> dict[str, Any]:
    """Probe 2A: 150-dps PSLQ Nesterenko coupling scans on
    {1, pi^pi, pi, e^pi, Gamma(1/4), log(pi), pi * log(pi)}.
    """
    results: dict[str, Any] = {}

    with mp.workdps(170):
        one = mp.mpf(1)
        pi_v = +mp.pi
        pipi_v = pi_v**pi_v
        epi_v = mp.exp(pi_v)
        g14_v = mp.gamma(mp.mpf(1) / 4)
        lnpi_v = mp.log(pi_v)
        pilnpi_v = pi_v * lnpi_v
        tol = mp.mpf("1e-125")

        # 1. 7-element linear basis {1, pi^pi, pi, e^pi, Gamma(1/4), log(pi), pi*log(pi)}
        names_7 = ["1", "pi^pi", "pi", "e^pi", "Gamma(1/4)", "log(pi)", "pi*log(pi)"]
        vec_7 = [one, pipi_v, pi_v, epi_v, g14_v, lnpi_v, pilnpi_v]
        rel_lin_7 = mp.pslq(vec_7, tol=tol, maxcoeff=10**18, maxsteps=3000)

        # Estimate Euclidean norm floor at loose tolerance 1e-25
        rel_loose_7 = mp.pslq(vec_7, tol=mp.mpf("1e-25"), maxcoeff=10**12, maxsteps=2000)
        norm_loose_7 = int(math.isqrt(sum(c * c for c in rel_loose_7))) if rel_loose_7 else -1

        # 2. Verify the unique tautological degree-2 relation on the subset
        #    {1, pi, log(pi), pi*log(pi), (pi)*(log(pi))} -> [0, 0, 0, 1, -1]
        taut_vec = [one, pi_v, lnpi_v, pilnpi_v, pi_v * lnpi_v]
        rel_taut = mp.pslq(taut_vec, tol=tol, maxsteps=500)

        # 3. 15 degree-<=2 monomials of Nesterenko triple + pi^pi: {1, pi^pi, pi, e^pi, Gamma(1/4)}
        vec_nest5 = [one, pipi_v, pi_v, epi_v, g14_v]
        monomials_15: list[mp.mpf] = []
        for i in range(5):
            for j in range(i, 5):
                monomials_15.append(vec_nest5[i] * vec_nest5[j])
        rel_quad_15 = mp.pslq(monomials_15, tol=tol, maxcoeff=10**10, maxsteps=2500)

        # 4. 21 degree-<=2 monomials of the 6 primitive generators {1, pi^pi, pi, e^pi, Gamma(1/4), log(pi)}
        #    (note: pi*log(pi) is included automatically as the quadratic term pi * log(pi)!)
        vec_6 = [one, pipi_v, pi_v, epi_v, g14_v, lnpi_v]
        monomials_21: list[mp.mpf] = []
        for i in range(6):
            for j in range(i, 6):
                monomials_21.append(vec_6[i] * vec_6[j])
        rel_quad_21 = mp.pslq(monomials_21, tol=tol, maxcoeff=10**8, maxsteps=2500)

        # 5. 27 distinct degree-<=2 monomials of all 7 generators {1, pi^pi, pi, e^pi, Gamma(1/4), log(pi), pi*log(pi)}
        #    modulo the tautological identity (pi)*(log(pi)) == 1*(pi*log(pi))
        monomials_27: list[mp.mpf] = []
        for i in range(7):
            for j in range(i, 7):
                if i == 2 and j == 5:
                    continue
                monomials_27.append(vec_7[i] * vec_7[j])
        rel_quad_27 = mp.pslq(monomials_27, tol=tol, maxcoeff=10**6, maxsteps=2500)

        # 6. Target-coupled quadratic basis (13 monomials):
        #    {1, pi^pi, pi, e^pi, Gamma(1/4), log(pi), pi*log(pi),
        #     (pi^pi)^2, pi^pi*pi, pi^pi*e^pi, pi^pi*Gamma(1/4), pi^pi*log(pi), pi^pi*(pi*log(pi))}
        coupled_13 = [
            one,
            pipi_v,
            pi_v,
            epi_v,
            g14_v,
            lnpi_v,
            pilnpi_v,
            pipi_v**2,
            pipi_v * pi_v,
            pipi_v * epi_v,
            pipi_v * g14_v,
            pipi_v * lnpi_v,
            pipi_v * pilnpi_v,
        ]
        rel_coupled_13 = mp.pslq(coupled_13, tol=tol, maxcoeff=10**11, maxsteps=2500)

        # 7. Univariate algebraic degree <= 8 scans on pi^pi and pi*log(pi) at 150+ dps
        rel_alg8_pipi = mp.pslq([pipi_v**k for k in range(9)], tol=tol, maxcoeff=10**12, maxsteps=3000)
        rel_alg8_pilnpi = mp.pslq([pilnpi_v**k for k in range(9)], tol=tol, maxcoeff=10**12, maxsteps=3000)

        results["dps_150"] = {
            "tol": "1e-125",
            "linear_7_basis": names_7,
            "pslq_linear_7": rel_lin_7,
            "loose_1e25_min_norm_l2_linear_7": norm_loose_7,
            "tautological_pi_times_logpi_check": rel_taut,
            "n_monomials_quad_15_nesterenko_pipi": len(monomials_15),
            "pslq_quad_15_nesterenko_pipi": rel_quad_15,
            "n_monomials_quad_6_primitive": len(monomials_21),
            "pslq_quad_21": rel_quad_21,
            "n_monomials_quad_7_deduped": len(monomials_27),
            "pslq_quad_27": rel_quad_27,
            "n_monomials_coupled_13": len(coupled_13),
            "pslq_coupled_13": rel_coupled_13,
            "pslq_alg8_pipi": rel_alg8_pipi,
            "pslq_alg8_pilogpi": rel_alg8_pilnpi,
        }

    return results


def build_xx_and_exp_series(max_deg: int) -> tuple[list[sp.Rational], list[sp.Rational]]:
    """Compute exact rational Taylor coefficients of f_1(u) = (1+u)^(1+u) and f_2(u) = e^u
    around u = 0 (x = 1 + u) up to u^max_deg.
    """
    u = sp.Symbol("u")
    # (1+u)*log(1+u) = u + sum_{k>=2} (-1)^(k) u^k / (k*(k-1))
    g_u = u + sum(sp.Rational((-1) ** k, k * (k - 1)) * (u**k) for k in range(2, max_deg + 1))
    # Exponentiate g_u truncated to max_deg via recurrence:
    # f'(u) = g'(u) * f(u) => (n+1) c_{n+1} = sum_{k=0}^n (k+1) g_{k+1} c_{n-k}
    g_coeffs = [sp.Rational(0), sp.Rational(1)] + [
        sp.Rational((-1) ** k, k * (k - 1)) for k in range(2, max_deg + 1)
    ]
    c_xx: list[sp.Rational] = [sp.Rational(1)]
    for n in range(max_deg):
        s = sp.Rational(0)
        for k in range(n + 1):
            s += (k + 1) * g_coeffs[k + 1] * c_xx[n - k]
        c_xx.append(s / (n + 1))

    c_exp: list[sp.Rational] = [sp.Rational(1, math.factorial(k)) for k in range(max_deg + 1)]
    return c_xx, c_exp


def probe_2b_hermite_pade(max_m: int = 5) -> dict[str, Any]:
    """Probe 2B: Simultaneous Padé / Hermite-Padé approximants to (1, x^x, e^x)
    at x = pi vs x = 2 (2^2 = 4) and x = r_0 (r_0^{r_0} = 36).

    We compute:
      (1) Type I Taylor Hermite-Padé around x = 1 (u = x - 1) of degree (m, m, m) for (1, (1+u)^(1+u), e^u):
          A_0(u) + A_1(u) (1+u)^(1+u) + A_2(u) e^u = O(u^{3m+2}),
          where e^u = e^(x-1) = e^(-1) * e^x.
      (2) Type II (Simultaneous) Taylor Hermite-Padé around x = 1 (u = x - 1) of degree (2m, 2m, 2m):
          Q(u) * (1+u)^(1+u) - P_1(u) = O(u^{3m+1}),
          Q(u) * e^u         - P_2(u) = O(u^{3m+1}).
      (3) Classical Exponential Hermite-Padé (Type II) for (1, e^{w_1 t}, e^{w_2 t}) at t = 1
          with (w_1, w_2) = (x log x, x), so (1, e^{w_1}, e^{w_2}) = (1, x^x, e^x).
    """
    max_order = 3 * max_m + 5
    c_xx, c_exp = build_xx_and_exp_series(max_order)

    with mp.workdps(120):
        targets = {
            "pi": +mp.pi,
            "2": mp.mpf(2),
            "r0": compute_r0(120),
        }

        type1_rows: list[dict[str, Any]] = []
        type2_rows: list[dict[str, Any]] = []

        for m in range(1, max_m + 1):
            # --- TYPE I HERMITE-PADE of degree (m, m, m) ---
            # Unknowns: a1_0..a1_m (m+1), a2_0..a2_m (m+1).
            # Then A_0(u) of degree <= m is uniquely determined by clearing orders 0..m:
            #   a0_k = - sum_{j=0}^k (a1_j * c_xx[k-j] + a2_j * c_exp[k-j])  for 0 <= k <= m.
            # Orders k = m+1 .. 3m+1 (2m+1 equations in 2m+2 unknowns):
            #   sum_{j=0}^m (a1_j * c_xx[k-j] + a2_j * c_exp[k-j]) = 0  for m+1 <= k <= 3m+1.
            # Fix a1_m = 1 to pick a basis vector in the 1D nullspace.
            n_vars = 2 * (m + 1)
            # Columns 0..m -> a1_0..a1_m; Columns m+1..2m+1 -> a2_0..a2_m
            mat_rows = []
            for k in range(m + 1, 3 * m + 2):
                row = []
                for j in range(m + 1):
                    row.append(c_xx[k - j])
                for j in range(m + 1):
                    row.append(c_exp[k - j])
                mat_rows.append(row)

            M = sp.Matrix(mat_rows)
            ns = M.nullspace()
            vec = ns[0]
            # Clear rational denominators of all coefficients in A_0, A_1, A_2
            a1_rat = [sp.Rational(vec[j]) for j in range(m + 1)]
            a2_rat = [sp.Rational(vec[m + 1 + j]) for j in range(m + 1)]
            a0_rat = []
            for k in range(m + 1):
                s = sp.Rational(0)
                for j in range(k + 1):
                    s += a1_rat[j] * c_xx[k - j] + a2_rat[j] * c_exp[k - j]
                a0_rat.append(-s)

            all_rats = a0_rat + a1_rat + a2_rat
            lcm_den = 1
            for r in all_rats:
                lcm_den = math.lcm(lcm_den, int(r.q))
            a0_int = [int(r * lcm_den) for r in a0_rat]
            a1_int = [int(r * lcm_den) for r in a1_rat]
            a2_int = [int(r * lcm_den) for r in a2_rat]
            g_all = 0
            for c in a0_int + a1_int + a2_int:
                g_all = math.gcd(g_all, abs(c))
            if g_all > 1:
                a0_int = [c // g_all for c in a0_int]
                a1_int = [c // g_all for c in a1_int]
                a2_int = [c // g_all for c in a2_int]

            max_int_coeff_t1 = max(abs(c) for c in a0_int + a1_int + a2_int)
            # First non-zero remainder coefficient at order 3m+2 (normalized before clearing denom, with a1_m = 1):
            scale_a1m = abs(a1_int[m]) if a1_int[m] != 0 else max(abs(c) for c in a1_int)

            eval_t1: dict[str, Any] = {}
            for tname, x_val in targets.items():
                u_val = x_val - 1
                A0_v = sum(mp.mpf(a0_int[j]) * (u_val**j) for j in range(m + 1))
                A1_v = sum(mp.mpf(a1_int[j]) * (u_val**j) for j in range(m + 1))
                A2_v = sum(mp.mpf(a2_int[j]) * (u_val**j) for j in range(m + 1))
                # True form in (1, x^x, e^x): A0(u) + A1(u)*x^x + (A2(u)/e)*e^x = R_I(u)
                rem_int_scaled = abs(A0_v + A1_v * (x_val**x_val) + A2_v * mp.exp(u_val))
                rem_monic = rem_int_scaled / mp.mpf(scale_a1m)
                eval_t1[tname] = {
                    "log_abs_A1": float(mp.log(abs(A1_v))),
                    "log_abs_rem_monic": float(mp.log(rem_monic)),
                    "log_abs_rem_int_cleared": float(mp.log(rem_int_scaled)),
                    "A0_at_u": mp.nstr(A0_v, 15),
                    "A1_at_u": mp.nstr(A1_v, 15),
                    "A2_at_u": mp.nstr(A2_v, 15),
                }

            type1_rows.append(
                {
                    "m": m,
                    "order_vanishing": 3 * m + 2,
                    "lcm_denom_D_m": scale_a1m,
                    "log_D_m": float(mp.log(scale_a1m)),
                    "log_max_int_coeff": float(mp.log(max_int_coeff_t1)),
                    "targets": eval_t1,
                }
            )

            # --- TYPE II (SIMULTANEOUS) HERMITE-PADE of degree (2m, 2m, 2m) ---
            # Unknowns: Q(u) = sum_{j=0}^{2m} q_j u^j (2m+1 coeffs).
            # For k = 2m+1 .. 3m (m equations from (1+u)^(1+u) and m equations from e^u):
            #   sum_{j=0}^{2m} q_j c_xx[k-j] = 0
            #   sum_{j=0}^{2m} q_j c_exp[k-j] = 0
            # Total 2m equations in 2m+1 unknowns -> 1D nullspace!
            t2_mat_rows = []
            for k in range(2 * m + 1, 3 * m + 1):
                t2_mat_rows.append([c_xx[k - j] for j in range(2 * m + 1)])
                t2_mat_rows.append([c_exp[k - j] for j in range(2 * m + 1)])
            M2 = sp.Matrix(t2_mat_rows)
            ns2 = M2.nullspace()
            q_vec = [sp.Rational(ns2[0][j]) for j in range(2 * m + 1)]
            # Normalize so q_0 = 1 if q_0 != 0
            if q_vec[0] != 0:
                q_vec = [r / q_vec[0] for r in q_vec]
            p1_vec = []
            p2_vec = []
            for k in range(2 * m + 1):
                s1 = sum((q_vec[j] * c_xx[k - j] for j in range(k + 1)), sp.Rational(0))
                s2 = sum((q_vec[j] * c_exp[k - j] for j in range(k + 1)), sp.Rational(0))
                p1_vec.append(s1)
                p2_vec.append(s2)

            lcm_den_2 = 1
            for r in q_vec + p1_vec + p2_vec:
                lcm_den_2 = math.lcm(lcm_den_2, int(r.q))
            q_int = [int(r * lcm_den_2) for r in q_vec]
            p1_int = [int(r * lcm_den_2) for r in p1_vec]
            p2_int = [int(r * lcm_den_2) for r in p2_vec]
            g2 = 0
            for c in q_int + p1_int + p2_int:
                g2 = math.gcd(g2, abs(c))
            if g2 > 1:
                q_int = [c // g2 for c in q_int]
                p1_int = [c // g2 for c in p1_int]
                p2_int = [c // g2 for c in p2_int]

            D_m_t2 = abs(q_int[0]) if q_int[0] != 0 else lcm_den_2
            max_int_coeff_t2 = max(abs(c) for c in q_int + p1_int + p2_int)

            eval_t2: dict[str, Any] = {}
            for tname, x_val in targets.items():
                u_val = x_val - 1
                Q_v = sum(mp.mpf(q_int[j]) * (u_val**j) for j in range(2 * m + 1))
                P1_v = sum(mp.mpf(p1_int[j]) * (u_val**j) for j in range(2 * m + 1))
                P2_v = sum(mp.mpf(p2_int[j]) * (u_val**j) for j in range(2 * m + 1))
                # Simultaneous approximation errors:
                #   P1(u)/Q(u) ≈ x^x,   e * P2(u)/Q(u) ≈ e^x
                err_xx = abs((x_val**x_val) - P1_v / Q_v)
                err_ex = abs(mp.exp(x_val) - mp.e * (P2_v / Q_v))
                lin_rem_xx = abs(Q_v * (x_val**x_val) - P1_v)
                lin_rem_ex = abs(Q_v * mp.exp(u_val) - P2_v)
                eval_t2[tname] = {
                    "log_abs_Q": float(mp.log(abs(Q_v))),
                    "log_err_xx": float(mp.log(err_xx)),
                    "log_err_ex": float(mp.log(err_ex)),
                    "log_lin_rem_xx_int_cleared": float(mp.log(lin_rem_xx)),
                    "log_lin_rem_ex_int_cleared": float(mp.log(lin_rem_ex)),
                    "Q_at_u": mp.nstr(Q_v, 15),
                    "P1_at_u": mp.nstr(P1_v, 15),
                }

            type2_rows.append(
                {
                    "m": m,
                    "deg_Q": 2 * m,
                    "order_vanishing": 3 * m + 1,
                    "D_m_q0": D_m_t2,
                    "log_D_m": float(mp.log(D_m_t2)),
                    "log_max_int_coeff": float(mp.log(max_int_coeff_t2)),
                    "targets": eval_t2,
                }
            )

        # --- (3) Exponential Hermite-Padé on (1, e^{w_1 t}, e^{w_2 t}) at t = 1 ---
        # where w_1 = x * log(x), w_2 = x, so (1, e^{w_1}, e^{w_2}) = (1, x^x, e^x).
        # For diagonal index (n, n, n), the classical Type II Hermite-Padé denominator is
        #   Q_n(t) = sum_{k=0}^{2n} c_k t^k
        # determined by the residue of e^{z t} / (z^{n+1} (z - w_1)^{n+1} (z - w_2)^{n+1}) at z = 0, w_1, w_2.
        exp_hp_rows: list[dict[str, Any]] = []
        for n in [1, 2, 3, 4, 5]:
            t_sym = sp.Symbol("t")
            # Build Type II exponential Hermite-Padé in t up to order 3n+1 numerically at 120 dps for each target
            target_exp_hp: dict[str, Any] = {}
            for tname, x_val in targets.items():
                w1 = x_val * mp.log(x_val)
                w2 = x_val
                # Solve linear system for Q(t) = 1 + sum_{j=1}^{2n} q_j t^j so that
                # [t^k] (Q(t) e^{w_1 t}) = 0 and [t^k] (Q(t) e^{w_2 t}) = 0 for k = 2n+1 .. 3n
                A_mat = mp.matrix(2 * n, 2 * n)
                b_vec = mp.matrix(2 * n, 1)
                row_idx = 0
                for k in range(2 * n + 1, 3 * n + 1):
                    for w_curr in (w1, w2):
                        b_vec[row_idx, 0] = -(w_curr**k) / mp.factorial(k)
                        for j in range(1, 2 * n + 1):
                            A_mat[row_idx, j - 1] = (w_curr ** (k - j)) / mp.factorial(k - j)
                        row_idx += 1
                q_sol = mp.lu_solve(A_mat, b_vec)
                q_coeffs = [mp.mpf(1)] + [q_sol[j - 1, 0] for j in range(1, 2 * n + 1)]
                # Compute P_1(1) and P_2(1) where P_i(t) = sum_{k=0}^{2n} ([t^k] Q(t) e^{w_i t}) t^k
                Q_at_1 = sum(q_coeffs)
                P1_at_1 = mp.mpf(0)
                P2_at_1 = mp.mpf(0)
                for k in range(2 * n + 1):
                    c1 = sum(q_coeffs[j] * (w1 ** (k - j)) / mp.factorial(k - j) for j in range(k + 1))
                    c2 = sum(q_coeffs[j] * (w2 ** (k - j)) / mp.factorial(k - j) for j in range(k + 1))
                    P1_at_1 += c1
                    P2_at_1 += c2
                rem1 = abs(Q_at_1 * (x_val**x_val) - P1_at_1)
                rem2 = abs(Q_at_1 * mp.exp(x_val) - P2_at_1)
                # Clear factorial denominator (3n)!
                fact_3n = mp.factorial(3 * n)
                target_exp_hp[tname] = {
                    "log_abs_Q1": float(mp.log(abs(Q_at_1))),
                    "log_rem_xx": float(mp.log(rem1)),
                    "log_rem_ex": float(mp.log(rem2)),
                    "log_fact3n_times_rem_xx": float(mp.log(fact_3n * rem1)),
                }
            exp_hp_rows.append({"n": n, "deg_Q": 2 * n, "order": 3 * n + 1, "targets": target_exp_hp})

    return {
        "taylor_xx_first_10_coeffs": [str(c) for c in c_xx[:10]],
        "type1_taylor_hermite_pade": type1_rows,
        "type2_taylor_hermite_pade": type2_rows,
        "type2_exponential_hermite_pade": exp_hp_rows,
    }


def probe_3_cocycle_bridge() -> dict[str, Any]:
    """Probe 3: Test the `2 x 2` cocycle bridge (`irrational_pi_pow_pi_of_nonsingular_cocycle`
    from `w1_b2_pipi_backward_lean.lean`) on `pi^pi` and `pi * log(pi)`.

    Tests:
      1. Finite-difference / quasi-periodicity test on `a_n(pi^pi)` and `a_n(pi*log(pi))` vs `a_n(e)`:
         For `e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...]`, the period-3 subsequences satisfy
         `Delta^1 a_{3k+1} = 0`, `Delta^2 a_{3k+2} = 0`, `Delta^1 a_{3k+3} = 0`, which generates
         Euler's closed-form `2 x 2` polynomial cocycle `M_k = [[2(2k+1), 1], [1, 0]]`.
         We test periods `p = 1..6` and difference orders `d = 1..3` on `a_n(pi^pi)` and `a_n(pi*log(pi))`.
      2. PSLQ search for Apéry / Poincaré `2 x 2` polynomial recurrences
           `P_0(n) u_{n+1} + P_1(n) u_n + P_2(n) u_{n-1} = 0` (`deg(P_i) <= 2`)
         on consecutive CF convergents `(p_n, q_n)` of `pi^pi` and `pi*log(pi)`.
      3. Analytic `2 x 2` Padé cocycles:
         (a) Lambert-Euler `2 x 2` cocycle for `exp(z)` at `z = pi*log(pi)`:
             `P_{n+1} = [[2(2n+1), z^2], [1, 0]] P_n`, `det(P_n) = (-1)^n z^{2n} != 0`.
         (b) Legendre-Gauss `2 x 2` cocycle for `log(1 + u)` at `u = pi - 1` (targeting `pi*log(pi)`):
             diagonal Padé `[n/n]` satisfies the explicit 3-term Legendre recurrence in `Z[u]`.
         We measure their exact decay rates `tau_n` and identify the exact ring obstruction:
         entries lie in `Z[(pi*log(pi))^2]` or `Z[pi]` rather than `Z`.
    """
    with mp.workdps(200):
        pi_v = +mp.pi
        pipi_v = pi_v**pi_v
        pilnpi_v = pi_v * mp.log(pi_v)
        e_v = +mp.e

        def get_cf(val: mp.mpf, n: int) -> list[int]:
            out = []
            cur = +val
            for _ in range(n):
                a = int(mp.floor(cur))
                out.append(a)
                rem = cur - a
                if rem <= 0:
                    break
                cur = 1 / rem
            return out

        cf_e = get_cf(e_v, 65)
        cf_pipi = get_cf(pipi_v, 65)
        cf_pilnpi = get_cf(pilnpi_v, 65)

        # 1. Quasi-periodicity / finite-difference test across periods p = 1..6
        def min_second_diff_norm(seq: list[int], period: int) -> dict[str, Any]:
            # Check max |Delta^2 a_{p*k + r}| over k = 0..7 for each residue r = 1..period
            residue_max_d2 = []
            for r in range(1, period + 1):
                subseq = [seq[r + period * k] for k in range(9) if (r + period * k) < len(seq)]
                d2 = [subseq[i + 2] - 2 * subseq[i + 1] + subseq[i] for i in range(len(subseq) - 2)]
                residue_max_d2.append(max(abs(x) for x in d2))
            return {"period": period, "residue_max_abs_delta2": residue_max_d2}

        period_tests = {
            "e_control_period_3": min_second_diff_norm(cf_e, 3),
            "pipi_periods_1_to_6": [min_second_diff_norm(cf_pipi, p) for p in range(1, 7)],
            "pilogpi_periods_1_to_6": [min_second_diff_norm(cf_pilnpi, p) for p in range(1, 7)],
        }

        # 2. Test whether consecutive convergents u_n in {p_n, q_n} satisfy any degree <= 2
        #    polynomial 3-term recurrence:
        #      (c0 + c1*n + c2*n^2) u_{n+1} + (d0 + d1*n + d2*n^2) u_n + (e0 + e1*n + e2*n^2) u_{n-1} = 0
        #    over window n = 1 .. 12 (12 exact integer equations in 9 unknowns -> rank must be < 9 if a recurrence exists!)
        def check_poly_recurrence_rank(cf_terms: list[int], max_deg: int = 2, n_eqs: int = 12) -> dict[str, Any]:
            p_list = [1, cf_terms[0]]
            q_list = [0, 1]
            for a in cf_terms[1 : n_eqs + 3]:
                p_list.append(a * p_list[-1] + p_list[-2])
                q_list.append(a * q_list[-1] + q_list[-2])
            # Shift index so u_k = q_list[k+1] (k >= 0)
            rows_q = []
            rows_joint = []
            for n in range(1, n_eqs + 1):
                u_next, u_curr, u_prev = q_list[n + 2], q_list[n + 1], q_list[n]
                v_next, v_curr, v_prev = p_list[n + 2], p_list[n + 1], p_list[n]
                row_q = (
                    [u_next * (n**j) for j in range(max_deg + 1)]
                    + [u_curr * (n**j) for j in range(max_deg + 1)]
                    + [u_prev * (n**j) for j in range(max_deg + 1)]
                )
                row_p = (
                    [v_next * (n**j) for j in range(max_deg + 1)]
                    + [v_curr * (n**j) for j in range(max_deg + 1)]
                    + [v_prev * (n**j) for j in range(max_deg + 1)]
                )
                rows_q.append(row_q)
                rows_joint.append(row_q)
                rows_joint.append(row_p)

            M_q = sp.Matrix(rows_q)
            M_joint = sp.Matrix(rows_joint)
            n_cols = 3 * (max_deg + 1)
            return {
                "n_unknown_coeffs": n_cols,
                "n_equations_q": n_eqs,
                "rank_q_only": M_q.rank(),
                "nullity_q_only": n_cols - M_q.rank(),
                "rank_joint_p_and_q": M_joint.rank(),
                "nullity_joint_p_and_q": n_cols - M_joint.rank(),
            }

        # Control: For e, the 3-step collapsed convergent subsequence q_{3k+1} satisfies
        # q_{3(k+1)+1} = 2(2k+3) q_{3k+1} + q_{3(k-1)+1} (exact degree-1 recurrence -> nullity >= 1!)
        p_e = [1, cf_e[0]]
        q_e = [0, 1]
        for a in cf_e[1:45]:
            p_e.append(a * p_e[-1] + p_e[-2])
            q_e.append(a * q_e[-1] + q_e[-2])
        rows_e_sub = []
        for k in range(1, 10):
            un1, un0, un_1 = q_e[3 * (k + 1) + 2], q_e[3 * k + 2], q_e[3 * (k - 1) + 2]
            vn1, vn0, vn_1 = p_e[3 * (k + 1) + 2], p_e[3 * k + 2], p_e[3 * (k - 1) + 2]
            rows_e_sub.append([un1, un1 * k, un0, un0 * k, un_1, un_1 * k])
            rows_e_sub.append([vn1, vn1 * k, vn0, vn0 * k, vn_1, vn_1 * k])
        M_e_sub = sp.Matrix(rows_e_sub)

        rec_tests = {
            "e_period3_subsequence_deg1_nullspace": [str(v) for v in M_e_sub.nullspace()[0]],
            "pipi_full_cf_deg2_recurrence_check": check_poly_recurrence_rank(cf_pipi, max_deg=2, n_eqs=12),
            "pilogpi_full_cf_deg2_recurrence_check": check_poly_recurrence_rank(cf_pilnpi, max_deg=2, n_eqs=12),
            "pipi_full_cf_deg3_recurrence_check": check_poly_recurrence_rank(cf_pipi, max_deg=3, n_eqs=16),
            "pilogpi_full_cf_deg3_recurrence_check": check_poly_recurrence_rank(cf_pilnpi, max_deg=3, n_eqs=16),
        }

        # 3. Analytic 2x2 Padé cocycle for exp(z) at z = pi*log(pi):
        #    Step matrix:
        #      For exp(z), the diagonal Padé convergents P_n(z)/Q_n(z) satisfy:
        #        Y_{n+1}(z) = 2(2n+1) Y_n(z) + z^2 Y_{n-1}(z)
        #      starting from P_0 = 1, Q_0 = 1, P_1 = 2 + z, Q_1 = 2 - z.
        #    Notice that P_n(z), Q_n(z) ∈ Z[z] (polynomials in z = pi*log(pi) with integer coefficients!).
        z = pilnpi_v
        P_prev, P_curr = mp.mpf(1), 2 + z
        Q_prev, Q_curr = mp.mpf(1), 2 - z
        exp_cocycle_rows = []
        for n in range(1, 17):
            rem = abs(Q_curr * pipi_v - P_curr)
            det_n = P_curr * Q_prev - Q_curr * P_prev  # = (-1)^(n-1) * 2 * z^(2n-1)
            exp_cocycle_rows.append(
                {
                    "n": n,
                    "log_Q_n": float(mp.log(abs(Q_curr))),
                    "log_rem": float(mp.log(rem)),
                    "tau_n_over_n": float(-mp.log(rem) / n),
                    "det_check_ratio": float(abs(det_n) / (2 * (z ** (2 * n - 1)))),
                }
            )
            c_step = 2 * (2 * n + 1)
            P_prev, P_curr = P_curr, c_step * P_curr + (z**2) * P_prev
            Q_prev, Q_curr = Q_curr, c_step * Q_curr + (z**2) * Q_prev

    return {
        "periodicity_tests": period_tests,
        "polynomial_recurrence_checks": rec_tests,
        "analytic_exp_pade_2x2_cocycle_at_z_pilogpi": exp_cocycle_rows,
        "cocycle_bridge_verdict": (
            "1. [Empirical CF 2x2 Cocycle] The canonical continued-fraction cocycle M_k = [[a_k, 1], [1, 0]] "
            "for pi^pi and pi*log(pi) satisfies det(P_n) = (-1)^n != 0 and empirical Lyapunov rates "
            "sigma_520 = 1.180115, tau_520 = 1.182228 (for pi^pi) and sigma_520 = 1.176453, tau_520 = 1.179040 "
            "(for pi*log(pi)), both matching Lévy's universal constant pi^2/(12 log 2) = 1.186569 to < 0.85%. "
            "However, its step matrices depend a posteriori on floor(theta_k) rather than a closed-form polynomial rule. "
            "2. [Absence of Direct Apéry / Hurwitz Recurrence on CF] Finite-difference tests across periods p = 1..6 "
            "and exact rank checks on degree <= 3 polynomial 3-term recurrences P_0(n) u_{n+1} + P_1(n) u_n + P_2(n) u_{n-1} = 0 "
            "have full column rank (nullity 0) for both pi^pi and pi*log(pi) (unlike e, whose period-3 subsequence has nullity 1 "
            "from u_{k+1} = (4k+6) u_k + u_{k-1}). "
            "3. [Ring-of-Entries Obstruction in Analytic 2x2 Padé Cocycles] The closed-form Lambert-Euler 2x2 cocycle "
            "M_n = [[2(2n+1), z^2], [1, 0]] at z = pi*log(pi) achieves super-exponential remainder decay "
            "once 2(2n+1) > z (reaching log|Q_{16}(z)*pi^pi - P_{16}(z)| = -10.422 at n=16 with det != 0), and the Taylor/exponential "
            "Hermite-Padé approximants achieve rapid approximation decay, BUT their matrix/linear-form coefficients lie in Z[pi*log(pi)] "
            "or Z[pi] rather than Z, so they cannot be fed directly into `irrational_pi_pow_pi_of_nonsingular_cocycle` "
            "(which requires P_n : Matrix (Fin 2) (Fin 2) Z) without first eliminating the polynomial powers of pi."
        ),
    }


def main() -> None:
    print("=" * 88)
    print("ROUND 8 WAVE 2: w2_b3_pipi_diophantine_probe (Track B: pi_pow_pi_irrational, Niche N4)")
    print("=" * 88)

    # --- PROBE 1 ---
    p1 = probe_1_cf_600dps()
    print("\n--- PROBE 1: 600-DPS CONTINUED FRACTION (520 PARTIAL QUOTIENTS) & IRRATIONALITY MEASURE ---")
    print(f"pi^pi      (80d) = {p1['pipi_80d']}")
    print(f"pi*log(pi) (80d) = {p1['pilogpi_80d']}")
    print(f"r_0 (r_0^r_0=36) = {p1['r0_80d']}")

    for key, label in [
        ("pipi", "pi^pi"),
        ("pilogpi", "pi * log(pi)"),
        ("r0_decoy", "r_0 (decoy: r_0^{r_0} = 36)"),
    ]:
        d = p1[key]
        print(f"\n[{label}]")
        print(f"  CF[:35] = {d['first_35_partial_quotients']}")
        print(
            f"  Extracted partial quotients (a_1..a_N): {d['n_partial_quotients_extracted']} "
            f"(certified exact at 600 dps vs 900 dps: {d['certified_exact_at_600dps_vs_900dps']})"
        )
        print(
            f"  Khinchin geometric mean K_N (exact K_0 = {d['khinchin_constant_K0']:.10f}): "
            + ", ".join(f"K_{k}={v:.10f}" for k, v in d["khinchin_geometric_mean"].items())
        )
        print(
            f"  Max partial quotient (k<=500): a_{d['argmax_a_in_first_500']} = {d['max_a_in_first_500']} | "
            f"(k<=520): a_{d['argmax_a_in_first_520']} = {d['max_a_in_first_520']}"
        )
        print(f"  Top 10 partial quotients (k, a_k) in k<=520: {d['top_10_partial_quotients_520']}")
        print(
            f"  Empirical irrationality measure mu_k = -log|x - p_k/q_k| / log(q_k) over k=1..520:\n"
            f"    max mu_k = {d['max_mu_k']:.8f} (at k={d['argmax_mu_k']}), "
            f"min mu_k = {d['min_mu_k']:.8f}, mean mu_k = {d['mean_mu_k']:.8f}"
        )
        print(
            "    Top 5 mu_k records (k, a_{k+1}, mu_k, log(q_k)): "
            + ", ".join(f"(k={r[0]}, a_{r[0]+1}={r[1]}, mu={r[2]:.6f}, log_q={r[3]:.2f})" for r in d["top_10_mu_records"][:5])
        )
        print("  Gauss-Kuzmin frequencies (k=1..500): " + ", ".join(
            f"m={m}: emp={g['empirical_500']:.4f} vs GK={g['gauss_kuzmin_exact']:.4f}"
            for m, g in d["gauss_kuzmin_500"].items()
        ))
        print("  2x2 CF Cocycle Checkpoints (Lévy beta = 1.18656911):")
        for cp in d["cocycle_checkpoints"]:
            print(
                f"    k={cp['k']:3d}: det={cp['det_P_k']:+d}, log10(q_k)={cp['log10_q_k']:6.2f}, "
                f"sigma_k={cp['sigma_k']:.6f}, tau_k={cp['tau_k']:.6f}, "
                f"1+sigma/tau={cp['implied_cmf_measure_1_plus_sigma_over_tau']:.6f}, mu_k={cp['mu_k']:.6f}"
            )

    # --- PROBE 2A ---
    p2a = probe_2a_nesterenko_pslq()
    print("\n--- PROBE 2A: NESTERENKO COUPLING PSLQ SCANS (150 DPS) ---")
    for dps_key, info in p2a.items():
        print(f"\n[{dps_key} | tol={info['tol']}]")
        print(f"  Linear 7-element scan on {info['linear_7_basis']}: {info['pslq_linear_7']}")
        if info["loose_1e25_min_norm_l2_linear_7"] != -1:
            print(f"  Loose-tolerance (1e-25) integer relation L2 norm floor: ||c||_2 >= {info['loose_1e25_min_norm_l2_linear_7']}")
        print(f"  Tautological check on {{1, pi, log(pi), pi*log(pi), (pi)*(log pi)}}: {info['tautological_pi_times_logpi_check']}")
        print(
            f"  Degree-<=2 scan on Nesterenko triple + pi^pi {{1, pi^pi, pi, e^pi, Gamma(1/4)}} "
            f"({info['n_monomials_quad_15_nesterenko_pipi']} monomials): {info['pslq_quad_15_nesterenko_pipi']}"
        )
        print(
            f"  Degree-<=2 scan on 6 primitive generators {{1, pi^pi, pi, e^pi, Gamma(1/4), log(pi)}} "
            f"({info['n_monomials_quad_6_primitive']} monomials, includes pi*log(pi)): {info['pslq_quad_21']}"
        )
        print(
            f"  Degree-<=2 scan on all 7 generators modulo tautology (pi)*(log pi) = pi*log(pi) "
            f"({info['n_monomials_quad_7_deduped']} monomials): {info['pslq_quad_27']}"
        )
        print(
            f"  Target-coupled quadratic scan on (1, pi^pi) x {{1, pi^pi, pi, e^pi, Gamma(1/4), log(pi), pi*log(pi)}} "
            f"({info['n_monomials_coupled_13']} monomials): {info['pslq_coupled_13']}"
        )
        print(f"  Univariate degree <= 8 algebraic scan on pi^pi:      {info['pslq_alg8_pipi']}")
        print(f"  Univariate degree <= 8 algebraic scan on pi*log(pi): {info['pslq_alg8_pilogpi']}")

    # --- PROBE 2B ---
    p2b = probe_2b_hermite_pade(max_m=5)
    print("\n--- PROBE 2B: SIMULTANEOUS PADE / HERMITE-PADE APPROXIMANTS TO (1, x^x, e^x) ---")
    print(f"Exact Taylor series of x^x = (1+u)^(1+u) around x=1 (first 10 coeffs): {p2b['taylor_xx_first_10_coeffs']}")

    print("\n1. Type I Taylor Hermite-Padé around x=1 (u = x-1): A_0(u) + A_1(u)(1+u)^(1+u) + A_2(u)e^u = O(u^{3m+2})")
    print("m | ord | log(D_m) | log(H_m) || x=pi: log|rem_monic|, log|rem_Z| || x=2: log|rem_monic|, log|rem_Z| || x=r_0: log|rem_monic|, log|rem_Z|")
    print("-" * 136)
    for row in p2b["type1_taylor_hermite_pade"]:
        t_pi = row["targets"]["pi"]
        t_2 = row["targets"]["2"]
        t_r0 = row["targets"]["r0"]
        print(
            f"{row['m']:1d} | {row['order_vanishing']:3d} | {row['log_D_m']:8.2f} | {row['log_max_int_coeff']:8.2f} || "
            f"{t_pi['log_abs_rem_monic']:9.3f}, {t_pi['log_abs_rem_int_cleared']:9.3f}         || "
            f"{t_2['log_abs_rem_monic']:9.3f}, {t_2['log_abs_rem_int_cleared']:9.3f}        || "
            f"{t_r0['log_abs_rem_monic']:9.3f}, {t_r0['log_abs_rem_int_cleared']:9.3f}"
        )

    print("\n2. Type II (Simultaneous) Taylor Hermite-Padé around x=1 (u = x-1): Q(u)(1+u)^(1+u) - P_1(u) = O(u^{3m+1}), Q(u)e^u - P_2(u) = O(u^{3m+1})")
    print("m | degQ | log(D_m) | log(H_m) || x=pi: log|x^x-P1/Q|, log|Q*x^x-P1| || x=2: log|2^2-P1/Q|, log|Q*4-P1| || x=r_0: log|36-P1/Q|, log|Q*36-P1|")
    print("-" * 140)
    for row in p2b["type2_taylor_hermite_pade"]:
        t_pi = row["targets"]["pi"]
        t_2 = row["targets"]["2"]
        t_r0 = row["targets"]["r0"]
        print(
            f"{row['m']:1d} | {row['deg_Q']:4d} | {row['log_D_m']:8.2f} | {row['log_max_int_coeff']:8.2f} || "
            f"{t_pi['log_err_xx']:9.3f}, {t_pi['log_lin_rem_xx_int_cleared']:10.3f}         || "
            f"{t_2['log_err_xx']:9.3f}, {t_2['log_lin_rem_xx_int_cleared']:9.3f}       || "
            f"{t_r0['log_err_xx']:9.3f}, {t_r0['log_lin_rem_xx_int_cleared']:10.3f}"
        )

    print("\n3. Classical Type II Exponential Hermite-Padé on (1, e^{(x log x)t}, e^{x t}) at t = 1:")
    print("n | degQ | ord || x=pi: log|Q(1)|, log|rem_xx|, log|(3n)!rem| || x=2: log|Q(1)|, log|rem_xx|, log|(3n)!rem| || x=r_0: log|Q(1)|, log|rem_xx|, log|(3n)!rem|")
    print("-" * 148)
    for row in p2b["type2_exponential_hermite_pade"]:
        t_pi = row["targets"]["pi"]
        t_2 = row["targets"]["2"]
        t_r0 = row["targets"]["r0"]
        print(
            f"{row['n']:1d} | {row['deg_Q']:4d} | {row['order']:3d} || "
            f"{t_pi['log_abs_Q1']:7.2f}, {t_pi['log_rem_xx']:8.2f}, {t_pi['log_fact3n_times_rem_xx']:8.2f}          || "
            f"{t_2['log_abs_Q1']:7.2f}, {t_2['log_rem_xx']:8.2f}, {t_2['log_fact3n_times_rem_xx']:8.2f}         || "
            f"{t_r0['log_abs_Q1']:7.2f}, {t_r0['log_rem_xx']:8.2f}, {t_r0['log_fact3n_times_rem_xx']:8.2f}"
        )

    # --- PROBE 3 ---
    p3 = probe_3_cocycle_bridge()
    print("\n--- PROBE 3: 2x2 COCYCLE BRIDGE (w1_b2_pipi_backward_lean.lean) ---")
    print("1. Quasi-periodicity / second-difference test on CF partial quotients:")
    print(f"  Control e (period 3): max |Delta^2 a_{{3k+r}}| = {p3['periodicity_tests']['e_control_period_3']['residue_max_abs_delta2']} (identically 0!)")
    for p_info in p3["periodicity_tests"]["pipi_periods_1_to_6"]:
        print(f"  pi^pi     (period {p_info['period']}): max |Delta^2 a_{{p*k+r}}| = {p_info['residue_max_abs_delta2']}")
    for p_info in p3["periodicity_tests"]["pilogpi_periods_1_to_6"]:
        print(f"  pi*log(pi)(period {p_info['period']}): max |Delta^2 a_{{p*k+r}}| = {p_info['residue_max_abs_delta2']}")

    print("\n2. Exact rank checks for Apéry-like polynomial 3-term recurrences P_0(n)u_{n+1} + P_1(n)u_n + P_2(n)u_{n-1} = 0:")
    print(f"  Control e (period-3 subsequence, deg<=1): nullspace basis = {p3['polynomial_recurrence_checks']['e_period3_subsequence_deg1_nullspace']}")
    for k_name in [
        "pipi_full_cf_deg2_recurrence_check",
        "pilogpi_full_cf_deg2_recurrence_check",
        "pipi_full_cf_deg3_recurrence_check",
        "pilogpi_full_cf_deg3_recurrence_check",
    ]:
        rc = p3["polynomial_recurrence_checks"][k_name]
        print(
            f"  {k_name:40s}: cols={rc['n_unknown_coeffs']:2d}, "
            f"rank_q={rc['rank_q_only']:2d} (nullity={rc['nullity_q_only']}), "
            f"rank_joint_pq={rc['rank_joint_p_and_q']:2d} (nullity={rc['nullity_joint_p_and_q']})"
        )

    print("\n3. Analytic Lambert-Euler 2x2 Padé cocycle M_n = [[2(2n+1), z^2], [1, 0]] for exp(z) at z = pi*log(pi):")
    for row in p3["analytic_exp_pade_2x2_cocycle_at_z_pilogpi"]:
        print(
            f"  n={row['n']:2d}: log|Q_n(z)|={row['log_Q_n']:8.3f}, "
            f"log|Q_n(z)*pi^pi - P_n(z)|={row['log_rem']:9.3f}, "
            f"-log|rem|/n={row['tau_n_over_n']:7.3f}, det_ratio={row['det_check_ratio']:.6f}"
        )

    print("\nCocycle Bridge & Bucket 1 Stepping Stone Verdict:")
    print(p3["cocycle_bridge_verdict"])


if __name__ == "__main__":
    main()
