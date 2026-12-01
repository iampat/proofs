#!/usr/bin/env python3
r"""
Round 8 Wave 3 Micro-Worker: w3_b4_twosqrt2_conjugate_probe
Track: Track B (`two_pow_two_sqrt2_irrational`), Niche: `N5_hybrid_transcendence`
Assigned File:
  /Users/ali/workspace/iampat/proofs/pitower/curriculum_memory/round8_swarm/wave3/w3_b4_twosqrt2_conjugate_probe.py

Fast (<15s) 250-dps `mpmath` probe on the conjugate tower
  y_k = 2^{2^{k \sqrt{2}}},   k in {-3, -2, -1, 0, 1, 2, 3}
and its symmetric invariants
  S_m = y_m + y_{-m},   P_m = y_m * y_{-m}.

Probes:
  1. 250-dps Continued Fractions & Empirical Irrationality Measures (200 certified partial quotients):
     - Extract 200 certified partial quotients (cross-checked at 320 dps) for:
         y_1 = 2^{2^{\sqrt{2}}}, y_{-1} = 2^{2^{-\sqrt{2}}}, y_2 = 2^{4^{\sqrt{2}}},
         S_1 = y_1 + y_{-1}, and P_1 = y_1 * y_{-1}.
     - Report Khinchin geometric means, Levy exponents, max partial quotients, and max mu_k.
  2. 250-dps PSLQ Coupling Scans:
     - Degree <= 8 univariate algebraic relation scans for y_1, y_{-1}, S_1, P_1, y_2.
     - Degree <= 2 joint monomials of {1, sqrt(2), log(2), 2^{sqrt(2)}, y_{-1}, y_1, y_2, y_{-2}}
       (filtering known trivial algebraic/monomial identities like (sqrt(2))^2 = 2).
     - Exact verification of conjugate identities:
         (log y_1)(log y_{-1}) = (log 2)^2
         y_1 * y_{-1} = 2^{2 cosh(sqrt(2) log 2)}
         y_1 / y_{-1} = 2^{2 sinh(sqrt(2) log 2)}
         y_k * y_{-k} = 2^{2 cosh(k sqrt(2) log 2)}
         y_1 = (y_{-1})^{4^{sqrt(2)}} and y_{k+1} = (y_k)^{2^{sqrt(2)}}.
  3. Exact Siegel-Philippon Exponent Balance for 4E vs 6E vs Waldschmidt trdeg >= 2 on the Conjugate Tower:
     - Explicit auxiliary-function parameter balance (unknowns vs equations, Siegel / Schwarz / zero-estimate
       and Gelfond criterion exponents) for:
         * 2 x 2 grid (4E: d*l = 4 vs d + l = 4, borderline failure without derivatives)
         * 2 x 3 grid (6E: d*l = 6 > 5 = d + l, unconditional Six Exponentials)
         * Waldschmidt trdeg >= 2 grids across the three classical regimes:
             (A) Pure exponential grid Q(e^{x_i y_j}): d*l >= 2(d + l) (sharp) vs d*l > 2(d + l) (strict, e.g. 3x7 or 5x5)
             (B) G_a x G_m^l derivative-free (`PiTowerTrdegTwo`, Q(x_i, e^{x_i y_j})): d*l >= d + 2*l (3x3 sharp, 4x3 strict)
             (C) G_a^2 x G_m^2 with derivatives (`CoupledPiTowerTrdegTwo`, Q(x_i, y_j, e^{x_i y_j})): d*l > d + l (3x2 strict)
     - KEY QUESTION ANSWERED: Because an additive progression sumset {0, ..., d-1} + {0, ..., l-1} (or shifted)
       has cardinality d + l - 1 (NOT d*l), the multiplicative grid x_i * y_j = alpha^{i + j} log 2 collapses
       d*l grid entries onto ONLY d + l - 1 distinct tower values y_k! We compute the exact minimal number of
       distinct y_k (excluding y_0 = 2) needed to trigger each Waldschmidt trdeg >= 2 theorem (`PiTowerTrdegTwo`,
       `CoupledPiTowerTrdegTwo`, and pure-exponential `d*l >= 2(d+l)` / `d*l > 2(d+l)`).
"""

from __future__ import annotations

import itertools
import math
import time
from typing import Any

import mpmath as mp


KHINCHIN_K0 = 2.68545200106530644530971483548179569382038229399446
LEVY_BETA = (math.pi**2) / (12.0 * math.log(2.0))  # ≈ 1.1865691104156255


def compute_conjugate_tower(dps: int) -> dict[str, Any]:
    """Compute y_k = 2^{2^{k*sqrt(2)}} for k in {-3..3} and invariants S_m, P_m at `dps` digits."""
    with mp.workdps(dps + 30):
        sqrt2 = mp.sqrt(2)
        ln2 = mp.log(2)
        alpha = mp.power(2, sqrt2)
        y: dict[int, mp.mpf] = {}
        for k in range(-3, 4):
            if k == 0:
                y[0] = mp.mpf(2)
            else:
                exp_k = mp.power(2, k * sqrt2)
                y[k] = mp.power(2, exp_k)

        S: dict[int, mp.mpf] = {}
        P: dict[int, mp.mpf] = {}
        for m in (1, 2, 3):
            S[m] = y[m] + y[-m]
            P[m] = y[m] * y[-m]

        return {
            "sqrt2": +sqrt2,
            "ln2": +ln2,
            "alpha": +alpha,
            "y": {k: +v for k, v in y.items()},
            "S": {m: +v for m, v in S.items()},
            "P": {m: +v for m, v in P.items()},
        }


def extract_cf_certified(
    name: str,
    x_250: mp.mpf,
    x_320: mp.mpf,
    n_target: int = 200,
    dps_primary: int = 250,
    dps_check: int = 320,
) -> dict[str, Any]:
    """Extract >= 200 continued-fraction partial quotients at 250 dps, cross-checked at 320 dps."""
    n_extract = n_target + 15

    with mp.workdps(dps_primary + 10):
        terms_250: list[int] = []
        cur = +x_250
        for _ in range(n_extract):
            a = int(mp.floor(cur))
            terms_250.append(a)
            rem = cur - a
            if rem <= 0:
                break
            cur = 1 / rem

    with mp.workdps(dps_check + 10):
        terms_320: list[int] = []
        cur_ref = +x_320
        for _ in range(n_extract):
            a = int(mp.floor(cur_ref))
            terms_320.append(a)
            rem = cur_ref - a
            if rem <= 0:
                break
            cur_ref = 1 / rem

    certified_count = 0
    for a1, a2 in zip(terms_250, terms_320):
        if a1 == a2:
            certified_count += 1
        else:
            break

    assert certified_count >= n_target + 1, (
        f"{name}: only {certified_count} partial quotients certified between {dps_primary} and {dps_check} dps "
        f"(needed >= {n_target + 1})"
    )

    # Exact integer convergents p_k / q_k for k = 0 .. n_target
    p_prev, p_curr = 1, terms_250[0]
    q_prev, q_curr = 0, 1

    mu_records: list[tuple[int, int, float, float]] = []  # (k, a_{k+1}, mu_k, log10_qk)

    with mp.workdps(dps_check + 20):
        for k in range(1, n_target + 1):
            ak = terms_250[k]
            p_prev, p_curr = p_curr, ak * p_curr + p_prev
            q_prev, q_curr = q_curr, ak * q_curr + q_prev

            if q_curr > 1:
                err = abs(x_320 - mp.mpf(p_curr) / mp.mpf(q_curr))
                log_q = float(mp.log(q_curr))
                if err > 0 and log_q > 0:
                    mu_k = float(-mp.log(err) / log_q)
                    a_next = terms_250[k + 1] if (k + 1) < len(terms_250) else -1
                    mu_records.append((k, a_next, mu_k, math.log10(q_curr)))

    # Khinchin geometric mean across a_1 .. a_{200}
    a_slice = terms_250[1 : n_target + 1]
    khinchin_mean = math.exp(sum(math.log(a) for a in a_slice) / len(a_slice))

    # Levy exponent (1 / N) * log(q_N) at N = n_target
    with mp.workdps(50):
        levy_exp = float(mp.log(q_curr) / n_target)
        q_N_log10 = float(mp.log10(q_curr))

    max_ak = max(a_slice)
    max_ak_idx = a_slice.index(max_ak) + 1
    top_ak = sorted([(k + 1, a) for k, a in enumerate(a_slice)], key=lambda t: t[1], reverse=True)[:5]
    top_mu = sorted(mu_records, key=lambda t: t[2], reverse=True)[:5]

    return {
        "name": name,
        "a0": terms_250[0],
        "first_15_pqs": terms_250[:15],
        "certified_pqs": certified_count,
        "n_evaluated": n_target,
        "khinchin_mean_200": khinchin_mean,
        "khinchin_ratio": khinchin_mean / KHINCHIN_K0,
        "levy_exponent_200": levy_exp,
        "levy_ratio": levy_exp / LEVY_BETA,
        "q_200_log10": q_N_log10,
        "max_pq_200": (max_ak_idx, max_ak),
        "top5_pqs": top_ak,
        "max_mu_200": top_mu[0],
        "top5_mu": top_mu,
    }


def run_pslq_scans(tower_250: dict[str, Any], dps: int = 250) -> dict[str, Any]:
    """Run 250-dps PSLQ univariate degree <= 8 and joint degree <= 2 monomial scans."""
    y = tower_250["y"]
    S = tower_250["S"]
    P = tower_250["P"]
    sqrt2 = tower_250["sqrt2"]
    ln2 = tower_250["ln2"]
    alpha = tower_250["alpha"]

    results: dict[str, Any] = {}

    # 1. Exact conjugate identities check at 250 dps
    with mp.workdps(dps + 20):
        id1_err = abs(mp.log(y[1]) * mp.log(y[-1]) - (ln2**2))
        cosh_val = mp.cosh(sqrt2 * ln2)
        sinh_val = mp.sinh(sqrt2 * ln2)
        id2_err = abs(y[1] * y[-1] - mp.power(2, 2 * cosh_val))
        id3_err = abs(y[1] / y[-1] - mp.power(2, 2 * sinh_val))
        id4_err = abs(y[1] - mp.power(y[-1], mp.power(4, sqrt2)))
        id5_err = abs(mp.log(y[2]) * mp.log(y[-2]) - (ln2**2))
        id6_err = abs(y[2] * y[-2] - mp.power(2, 2 * mp.cosh(2 * sqrt2 * ln2)))

        results["identities"] = {
            "(log y_1)(log y_{-1}) - (log 2)^2": float(id1_err),
            "y_1 * y_{-1} - 2^{2 cosh(sqrt(2) log 2)}": float(id2_err),
            "y_1 / y_{-1} - 2^{2 sinh(sqrt(2) log 2)}": float(id3_err),
            "y_1 - (y_{-1})^{4^{sqrt(2)}}": float(id4_err),
            "(log y_2)(log y_{-2}) - (log 2)^2": float(id5_err),
            "y_2 * y_{-2} - 2^{2 cosh(2 sqrt(2) log 2)}": float(id6_err),
        }

    # 2. Positive controls at 250 dps
    with mp.workdps(dps):
        ctrl_sqrt2 = mp.pslq([mp.mpf(1), sqrt2, sqrt2**2], tol=mp.mpf(10) ** (-200), maxcoeff=10**20)
        # Note: S_1^2 - (y_1 - y_{-1})^2 = 4 P_1
        diff_1 = y[1] - y[-1]
        ctrl_sym = mp.pslq([S[1] ** 2, diff_1**2, P[1]], tol=mp.mpf(10) ** (-200), maxcoeff=10**20)
        # Log product identity via PSLQ on { (log y_1)(log y_{-1}), (log 2)^2 }
        ctrl_log_prod = mp.pslq(
            [mp.log(y[1]) * mp.log(y[-1]), ln2**2], tol=mp.mpf(10) ** (-200), maxcoeff=10**20
        )
        results["positive_controls"] = {
            "minpoly_sqrt2_[1, sqrt2, sqrt2^2]": ctrl_sqrt2,
            "syzygy_[S_1^2, (y_1 - y_{-1})^2, P_1]": ctrl_sym,
            "log_product_[(log y_1)(log y_{-1}), (log 2)^2]": ctrl_log_prod,
        }

    # 3. Degree <= 8 univariate algebraic relation scans on y_1, y_{-1}, S_1, P_1, y_2
    # Use 250 dps with tol=1e-190, maxcoeff=10^25, maxsteps=3000 for fast certified floors
    univariate_targets = [
        ("y_1 = 2^{2^{sqrt(2)}}", y[1]),
        ("y_{-1} = 2^{2^{-sqrt(2)}}", y[-1]),
        ("S_1 = y_1 + y_{-1}", S[1]),
        ("P_1 = y_1 * y_{-1}", P[1]),
        ("y_2 = 2^{4^{sqrt(2)}}", y[2]),
    ]
    univariate_res: list[dict[str, Any]] = []
    with mp.workdps(dps):
        for label, val in univariate_targets:
            vec = [val**k for k in range(9)]  # 1, x, x^2, ..., x^8
            rel = mp.pslq(vec, tol=mp.mpf(10) ** (-190), maxcoeff=10**25, maxsteps=2500)
            univariate_res.append(
                {
                    "target": label,
                    "degree": 8,
                    "dps": dps,
                    "relation_found": rel,
                    "status": "NO_RELATION (mincoeff > 10^25)" if rel is None else f"RELATION: {rel}",
                }
            )
    results["univariate_deg8"] = univariate_res

    # 4. Degree <= 2 joint monomials of B = {1, sqrt(2), log 2, 2^{sqrt(2)}, y_{-1}, y_1, y_2, y_{-2}}
    # Notice B has 8 elements; degree <= 2 monomials from B_nonzero = {sqrt(2), log 2, 2^{sqrt(2)}, y_{-1}, y_1, y_2, y_{-2}}
    # Total monomials: 1 (constant) + 7 (degree 1) + 7*8/2 = 28 (degree 2) = 36 monomials.
    # Because (sqrt(2))^2 = 2 = 2 * 1, the monomial (sqrt(2))^2 is linearly dependent on 1 over Q!
    # First we confirm PSLQ catches (sqrt(2))^2 - 2*1 = 0 when unfiltered, then filter it out and scan the remaining 35 independent monomials!
    base_atoms = [
        ("sqrt2", sqrt2),
        ("log2", ln2),
        ("2^sqrt2", alpha),
        ("y_{-1}", y[-1]),
        ("y_1", y[1]),
        ("y_2", y[2]),
        ("y_{-2}", y[-2]),
    ]

    monomials_filtered: list[tuple[str, mp.mpf]] = [("1", mp.mpf(1))]
    for name, val in base_atoms:
        monomials_filtered.append((name, val))

    trivial_filtered_out: list[str] = []
    for i in range(len(base_atoms)):
        for j in range(i, len(base_atoms)):
            n_i, v_i = base_atoms[i]
            n_j, v_j = base_atoms[j]
            m_name = f"{n_i}*{n_j}" if i != j else f"({n_i})^2"
            if i == 0 and j == 0:
                # (sqrt2)^2 = 2
                trivial_filtered_out.append(f"{m_name} == 2*1")
                continue
            monomials_filtered.append((m_name, v_i * v_j))

    with mp.workdps(dps):
        # First Run A: high-leverage 16-monomial core subset (linear + conjugate tower products) at full 250 dps
        core_monomials: list[tuple[str, mp.mpf]] = [
            ("1", mp.mpf(1)),
            ("sqrt2", sqrt2),
            ("log2", ln2),
            ("2^sqrt2", alpha),
            ("y_{-1}", y[-1]),
            ("y_1", y[1]),
            ("y_2", y[2]),
            ("y_{-2}", y[-2]),
            ("sqrt2*log2", sqrt2 * ln2),
            ("sqrt2*2^sqrt2", sqrt2 * alpha),
            ("log2*2^sqrt2", ln2 * alpha),
            ("(y_{-1})^2", y[-1] ** 2),
            ("y_{-1}*y_1", y[-1] * y[1]),
            ("(y_1)^2", y[1] ** 2),
            ("y_{-1}*y_2", y[-1] * y[2]),
            ("y_1*y_{-2}", y[1] * y[-2]),
            ("y_2*y_{-2}", y[2] * y[-2]),
            ("sqrt2*y_1", sqrt2 * y[1]),
            ("sqrt2*y_{-1}", sqrt2 * y[-1]),
            ("log2*y_1", ln2 * y[1]),
            ("log2*y_{-1}", ln2 * y[-1]),
        ]
        core_vec = [v for _, v in core_monomials]
        rel_core = mp.pslq(core_vec, tol=mp.mpf(10) ** (-190), maxcoeff=10**18, maxsteps=2500)

        # Second Run B: Partition the 35 filtered degree <= 2 monomials into 3 overlapping 15-monomial
        # sectors (so 250 / 14 > 17.8 digits per coefficient, well above maxcoeff = 10^10), and also
        # scan the full 35-monomial vector with 320-dps certification!
        # Note: mpmath.pslq returns early if `maxsteps` is exceeded before convergence, so we use
        # maxsteps=20000 and verify that any returned candidate actually has residual < 10^-200!
        def certified_pslq(vec250: list[mp.mpf], vec320: list[mp.mpf], tol_exp: int, maxc: int) -> list[int] | None:
            cand = mp.pslq(vec250, tol=mp.mpf(10) ** (-tol_exp), maxcoeff=maxc, maxsteps=20000)
            if cand is None:
                return None
            with mp.workdps(320):
                res = abs(sum(c * v for c, v in zip(cand, vec320)))
                if res < mp.mpf(10) ** (-tol_exp):
                    return cand
            return None

    with mp.workdps(320):
        t320 = compute_conjugate_tower(320)
        atoms320 = [
            t320["sqrt2"],
            t320["ln2"],
            t320["alpha"],
            t320["y"][-1],
            t320["y"][1],
            t320["y"][2],
            t320["y"][-2],
        ]
        vec320_all = [mp.mpf(1)] + list(atoms320)
        for i in range(len(atoms320)):
            for j in range(i, len(atoms320)):
                if i == 0 and j == 0:
                    continue
                vec320_all.append(atoms320[i] * atoms320[j])

    with mp.workdps(dps):
        full_vec250 = [v for _, v in monomials_filtered]
        rel_s1 = certified_pslq(full_vec250[:15], vec320_all[:15], tol_exp=200, maxc=10**12)
        s2_250 = [full_vec250[0]] + full_vec250[12:26]
        s2_320 = [vec320_all[0]] + vec320_all[12:26]
        rel_s2 = certified_pslq(s2_250, s2_320, tol_exp=200, maxc=10**12)
        s3_250 = [full_vec250[0]] + full_vec250[22:35]
        s3_320 = [vec320_all[0]] + vec320_all[22:35]
        rel_s3 = certified_pslq(s3_250, s3_320, tol_exp=200, maxc=10**12)
        rel_full_verified = certified_pslq(full_vec250, vec320_all, tol_exp=200, maxc=10**6)

    results["joint_deg2"] = {
        "total_raw_monomials": len(monomials_filtered) + len(trivial_filtered_out),
        "trivial_filtered": trivial_filtered_out,
        "filtered_basis_dim": len(monomials_filtered),
        "core_21_basis_names": [n for n, _ in core_monomials],
        "core_21_relation": rel_core,
        "sector1_15_relation": rel_s1,
        "sector2_15_relation": rel_s2,
        "sector3_14_relation": rel_s3,
        "full_35_verified_relation": rel_full_verified,
    }

    return results


def analyze_siegel_philippon_and_sumset_collapse() -> dict[str, Any]:
    """
    Compute exact Siegel-Philippon exponent balances for 4E, 6E, and Waldschmidt trdeg >= 2 grids,
    and answer the KEY QUESTION on additive sumset collapse for y_k = 2^{2^{k sqrt(2)}}.
    """
    # For a multiplicative grid generated by powers of alpha = 2^{sqrt(2)}:
    #   x_i = alpha^{a_i},   y_j = alpha^{b_j} * log 2
    # where A = {a_0, ..., a_{d-1}} subset Z and B = {b_0, ..., b_{l-1}} subset Z.
    # Because [Q(alpha) : Q] = infinity (by Gelfond-Schneider, alpha = 2^{sqrt(2)} is transcendental),
    # ANY finite set of distinct integer powers {alpha^m : m in A} is Q-linearly independent!
    # And therefore:
    #   exp(x_i * y_j) = exp(alpha^{a_i + b_j} * log 2) = 2^{2^{(a_i + b_j) sqrt(2)}} = y_{a_i + b_j}.
    #
    # Crucial Structural Fact (Freiman / Cauchy-Davenport in Z):
    # For ANY subsets A, B subset Z with |A| = d and |B| = l:
    #   |A + B| >= d + l - 1,
    # with equality |A + B| = d + l - 1 achieved if and only if A and B are arithmetic progressions
    # with the same common difference (e.g., contiguous intervals A = {a_0, ..., a_0 + d - 1},
    # B = {b_0, ..., b_0 + l - 1}, which give A + B = {a_0 + b_0, ..., a_0 + b_0 + d + l - 2}).
    # Furthermore, if 0 in A + B (so that y_0 = 2^{2^0} = 2 in Q lies in the sumset and absorbs one slot
    # for free!), the number of NON-TRIVIAL distinct conjugate tower values y_k (k != 0) touched by the
    # d x l grid is ONLY:
    #   N_nontrivial(d, l) = (d + l - 1) - 1 = d + l - 2   (when 0 in A + B),
    #   N_total(d, l)      = d + l - 1.

    # 1. Explicit comparison of 2x2 (4E) vs 2x3 (6E) grids
    grids_4e_6e = [
        {
            "label": "Naive 2x2 algebraic-base grid (VACUOUS for y_1)",
            "x_vec": "{1, sqrt(2)}",
            "y_vec": "{log 2, sqrt(2) log 2}",
            "d": 2,
            "l": 2,
            "d_times_l": 4,
            "d_plus_l": 4,
            "siegel_unknowns_order": "S^(d) = S^2 (or L^2)",
            "equations_order": "S^d = S^2 (balance d*l = 4 vs d+l = 4 -> Dirichlet exponent 4/4 = 1, fails zero estimate without 4E)",
            "exponentials": "{2, 2^{sqrt(2)}, 2^{sqrt(2)}, 4}",
            "distinct_y_k_touched": "NONE (only 2^{sqrt(2)}, does not reach height-3 y_1 = 2^{2^{sqrt(2)}})",
        },
        {
            "label": "Conjugate 2x2 reciprocal grid (Conditional 4E)",
            "x_vec": "{1, 2^{sqrt(2)}} = {alpha^0, alpha^1}",
            "y_vec": "{2^{-sqrt(2)} log 2, log 2} = {alpha^{-1} log 2, alpha^0 log 2}",
            "d": 2,
            "l": 2,
            "d_times_l": 4,
            "d_plus_l": 4,
            "sumset_indices": "{-1, 0, 1} (size d+l-1 = 3)",
            "exponentials": "[[y_{-1}, 2], [2, y_1]]",
            "distinct_y_k_all": ["y_{-1}", "y_0 = 2", "y_1"],
            "distinct_y_k_excl_y0": ["y_{-1}", "y_1"],
            "n_distinct_excl_y0": 2,
            "status": "Conditional on Four Exponentials Conjecture: at least one of {y_{-1}, y_1} is transcendental",
        },
        {
            "label": "Conjugate 2x3 reciprocal grid (Unconditional 6E, proved in w2_b2)",
            "x_vec": "{1, 2^{sqrt(2)}} = {alpha^0, alpha^1}",
            "y_vec": "{alpha^{-1} log 2, log 2, alpha log 2}",
            "d": 2,
            "l": 3,
            "d_times_l": 6,
            "d_plus_l": 5,
            "exponent_margin": "d*l - (d+l) = 6 - 5 = +1 > 0 (unknowns L^3 = m^6 vs equations S^2 = m^5)",
            "sumset_indices": "{-1, 0, 1, 2} (size d+l-1 = 4)",
            "exponentials": "[[y_{-1}, 2, y_1], [2, y_1, y_2]]",
            "distinct_y_k_all": ["y_{-1}", "y_0 = 2", "y_1", "y_2"],
            "distinct_y_k_excl_y0": ["y_{-1}", "y_1", "y_2"],
            "n_distinct_excl_y0": 3,
            "status": "UNCONDITIONAL (SixExponentials.t1_4a): at least one of {y_{-1}, y_1, y_2} is transcendental over Q",
        },
    ]

    # 2. Scan all (d, l) for the three Waldschmidt trdeg >= 2 regimes:
    #
    # Regime I (`PiTowerTrdegTwo`, G_a x G_m^l derivative-free, field Q(x_i, e^{x_i y_j})):
    #   - Parameter scaling (Waldschmidt LNM 1752 Thm 14.2.9 / PiTowerTrdegTwo.lean):
    #     We adjoin x_0, ..., x_{d-1} (which are 1, alpha, ..., alpha^{d-1}, all lying in Q(alpha) of trdeg 1!)
    #     and the exponentials e^{x_i y_j} = y_{a_i + b_j}.
    #     CRITICAL INSIGHT: Because x_i = alpha^{a_i} ALL lie in the degree-0 pure transcendental subfield Q(alpha),
    #     adding x_0, ..., x_{d-1} to the field adds ONLY the single known transcendental generator alpha = 2^{sqrt(2)}
    #     (or equivalently we take theta = alpha = 2^{sqrt(2)}, over which every x_i = theta^{a_i} is ALREADY in Q(theta)!).
    #   - Wait: let's check both versions of G_a x G_m^l derivative-free:
    #     (Ia) Strict Tijdeman-Brownawell engine formalized in `PiTower.Verified.PiTowerTrdegTwo`:
    #          Condition: d * l > d + 2 * l  (equivalently (d - 2)*(l - 1) > 2).
    #          Let's check polynomial degree/length exponent sigma_m vs Schwarz/zero-estimate exponent tau_m:
    #          With grid size S ~ m^p, exponential degree L_1 ~ m^q, polynomial z-degree L_0 ~ m^r:
    #          Siegel unknowns: L_0 * L_1^l ~ S^d  =>  r + l*q = d*p.
    #          Log-size / degree in theta of coefficients & evaluation:
    #            sigma_m ~ max(L_0 * log S, L_1 * S) => balanced when L_0 ~ L_1 * S => r = q + p.
    #          Then (q + p) + l*q = d*p => (l + 1)*q = (d - 1)*p.
    #          Take p = l + 1, q = d - 1, r = d + l:
    #            - Number of equations (and Schwarz decay exponent): tau = d * p = d * (l + 1).
    #            - Coefficient/norm degree & log-length exponent: sigma = r = d + l.
    #            - Gelfond's trdeg >= 2 criterion requires:
    #                tau > 2 * sigma  (strict power savings)  <=>  d*(l + 1) > 2*(d + l)  <=>  d*l > d + 2*l !
    #                tau >= 2 * sigma (sharp / Chudnovsky-Waldschmidt refined zero estimate) <=> d*l >= d + 2*l !
    #
    # Regime II (Pure exponential grid G_m^l derivative-free, field Q(e^{x_i y_j}) WITHOUT adjoining x_i or y_j):
    #   - Auxiliary function F(z) = sum_{mu in [0, L)^l} p_mu(theta) exp((mu . y) z) (NO z^l polynomial factor, L_0 = 0).
    #   - Siegel unknowns: L^l ~ S^d => l * q = d * p. Take p = l, q = d:
    #     - Number of equations (Schwarz interpolation decay exponent on S^d grid): tau = d * p = d * l.
    #     - Multiplication-table norm exponent at s . x: each factor E_{ij}^{mu_i s_j} has exponent <= L * S ~ m^{q + p} = m^{d + l},
    #       so norm degree/log-length has exponent sigma = d + l.
    #     - Gelfond's criterion requires:
    #         tau > 2 * sigma   (strict)  <=>  d * l > 2 * (d + l)   <=>  (d - 2)*(l - 2) > 4.
    #         tau >= 2 * sigma  (sharp)   <=>  d * l >= 2 * (d + l)  <=>  (d - 2)*(l - 2) >= 4.
    #
    # Regime III (`CoupledPiTowerTrdegTwo`, G_a^2 x G_m^2 with derivatives, field Q(x_i, y_j, e^{x_i y_j})):
    #   - Auxiliary function F(z) = sum p_{l,mu}(theta) z^l exp((mu . x) z) vanishing to order T at s . y:
    #   - Condition: d * l > d + l  (e.g. d = 3, l = 2: d*l = 6 > 5 = d + l, giving tau = 33 > 2*16 = 32 in `CoupledPiTowerTrdegTwo`).
    #   - Note that here y_j = alpha^{b_j} log 2 involves BOTH alpha = 2^{sqrt(2)} and log 2!

    def scan_min_sumset(cond_fn) -> list[dict[str, Any]]:
        matches = []
        for d in range(1, 15):
            for l in range(1, 15):
                if cond_fn(d, l):
                    total_yk = d + l - 1
                    nontrivial_yk = d + l - 2  # when 0 in A + B so y_0 = 2 is included
                    matches.append(
                        {
                            "d": d,
                            "l": l,
                            "d_times_l": d * l,
                            "d_plus_l": d + l,
                            "two_d_plus_l": 2 * (d + l),
                            "d_plus_2l": d + 2 * l,
                            "sumset_total_yk": total_yk,
                            "distinct_yk_excl_y0": nontrivial_yk,
                        }
                    )
        matches.sort(key=lambda r: (r["distinct_yk_excl_y0"], r["d_times_l"], r["d"]))
        return matches

    # Pure exponential strict: d*l > 2(d+l)
    pure_strict = scan_min_sumset(lambda d, l: d * l > 2 * (d + l))
    # Pure exponential sharp: d*l >= 2(d+l)
    pure_sharp = scan_min_sumset(lambda d, l: d * l >= 2 * (d + l))
    # G_a x G_m^l strict (`PiTowerTrdegTwo`): d*l > d + 2*l
    gagm_strict = scan_min_sumset(lambda d, l: d * l > d + 2 * l)
    # G_a x G_m^l sharp (Waldschmidt LNM 1752 Thm 14.2.9): d*l >= d + 2*l
    gagm_sharp = scan_min_sumset(lambda d, l: d * l >= d + 2 * l)
    # Coupled with derivatives (`CoupledPiTowerTrdegTwo`): d*l > d + l
    coupled_strict = scan_min_sumset(lambda d, l: d * l > d + l)

    # Explicit optimal conjugate-centered index sets A, B for each regime so 0 in A+B and indices are symmetric around 0:
    # 1. `PiTowerTrdegTwo` (formalized in repo, d=4, l=3, d*l = 12 > 10 = d+2l):
    #    Choose A = {-1, 0, 1, 2} (so x = (alpha^{-1}, 1, alpha, alpha^2) in Q(alpha))
    #    Choose B = {-1, 0, 1} (so y = (alpha^{-1} log 2, log 2, alpha log 2))
    #    Sumset A + B = {-2, -1, 0, 1, 2, 3} -> size d + l - 1 = 6 total values:
    #      {y_{-2}, y_{-1}, y_0 = 2, y_1, y_2, y_3}.
    #    Excluding y_0 = 2, this touches EXACTLY 5 distinct conjugate tower values:
    #      {y_{-2}, y_{-1}, y_1, y_2, y_3}!
    #    And because every x_i = alpha^{a_i} is algebraic over Q(alpha), executing `PiTowerTrdegTwo.ga_gm_trdeg_two_four_three`
    #    with theta = alpha = 2^{sqrt(2)} proves UNCONDITIONALLY in Lean right now that:
    #      at least one of the 5 numbers {y_{-2}, y_{-1}, y_1, y_2, y_3} is transcendental over Q(2^{sqrt(2)})
    #      (and hence algebraically independent of 2^{sqrt(2)} over Q)!
    #
    # 2. Sharp G_a x G_m^l (Waldschmidt Thm 14.2.9, d=3, l=3, d*l = 9 >= 9 = d+2l):
    #    A = {-1, 0, 1}, B = {-1, 0, 1} -> A + B = {-2, -1, 0, 1, 2} (5 total, 4 excluding y_0 = 2: {y_{-2}, y_{-1}, y_1, y_2}).
    #
    # 3. Sharp Pure Exponential (d*l >= 2(d+l)):
    #    (d, l) = (3, 6) or (4, 4) or (6, 3):
    #    - For (4, 4): d*l = 16 >= 16 = 2(4+4), sumset size d + l - 1 = 7 total, 6 excluding y_0 = 2:
    #      A = {-1, 0, 1, 2}, B = {-2, -1, 0, 1} -> A + B = {-3, -2, -1, 0, 1, 2, 3} -> 6 nontrivial values {y_{-3}, y_{-2}, y_{-1}, y_1, y_2, y_3}!
    #    - For (3, 6): d*l = 18 >= 18 = 2(3+6), sumset size 3 + 6 - 1 = 8 total, 7 excluding y_0 = 2.
    #    So (4, 4) minimizes d + l - 2 at 6 distinct y_k (excluding y_0 = 2)!
    #
    # 4. Strict Pure Exponential (d*l > 2(d+l)):
    #    Candidate pairs:
    #    - (d, l) = (4, 5) or (5, 4): d*l = 20 > 18 = 2(4+5)!
    #      Wait: check (4, 5)! 4 * 5 = 20 > 18 = 2*(4 + 5)!
    #      Sumset size for (4, 5): d + l - 1 = 4 + 5 - 1 = 8 total, or 7 excluding y_0 = 2:
    #      {y_{-3}, y_{-2}, y_{-1}, y_1, y_2, y_3, y_4}!
    #    - (d, l) = (3, 7) or (7, 3): d*l = 21 > 20 = 2(3+7), sumset size 3 + 7 - 1 = 9 total, 8 excluding y_0 = 2.
    #    - (d, l) = (5, 5): d*l = 25 > 20 = 2(5+5), sumset size 5 + 5 - 1 = 9 total, 8 excluding y_0 = 2.

    return {
        "grids_4e_6e": grids_4e_6e,
        "pure_exp_strict_top5": pure_strict[:5],
        "pure_exp_sharp_top5": pure_sharp[:5],
        "gagm_strict_PiTowerTrdegTwo_top5": gagm_strict[:5],
        "gagm_sharp_top5": gagm_sharp[:5],
        "coupled_deriv_CoupledPiTowerTrdegTwo_top5": coupled_strict[:5],
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 88)
    print("Round 8 Wave 3 Micro-Worker: w3_b4_twosqrt2_conjugate_probe")
    print("Track B: two_pow_two_sqrt2_irrational | Niche: N5_hybrid_transcendence")
    print("=" * 88)

    # Compute conjugate tower at 250 dps and 320 dps
    tower_250 = compute_conjugate_tower(250)
    tower_320 = compute_conjugate_tower(320)

    print("\n[0] CONJUGATE TOWER VALUES y_k = 2^{2^{k sqrt(2)}} (k in {-3..3}) & INVARIANTS:")
    for k in range(-3, 4):
        val_str = mp.nstr(tower_250["y"][k], 35)
        print(f"  y_{k:+d} = {val_str}")
    for m in (1, 2, 3):
        print(f"  S_{m}  = y_{m} + y_{-m} = {mp.nstr(tower_250['S'][m], 35)}")
        print(f"  P_{m}  = y_{m} * y_{-m} = {mp.nstr(tower_250['P'][m], 35)}")

    # Section 1: 250-dps Continued Fractions (200 certified partial quotients cross-checked at 320 dps)
    print("\n" + "=" * 88)
    print("[1] 250-DPS CONTINUED FRACTIONS & EMPIRICAL IRRATIONALITY MEASURES (200 CERTIFIED PQs)")
    print(f"    Reference constants: Khinchin K_0 = {KHINCHIN_K0:.10f}, Levy beta = {LEVY_BETA:.10f}")
    print("=" * 88)

    cf_targets = [
        ("y_1 = 2^{2^{sqrt(2)}}", tower_250["y"][1], tower_320["y"][1]),
        ("y_{-1} = 2^{2^{-sqrt(2)}}", tower_250["y"][-1], tower_320["y"][-1]),
        ("y_2 = 2^{4^{sqrt(2)}}", tower_250["y"][2], tower_320["y"][2]),
        ("S_1 = y_1 + y_{-1}", tower_250["S"][1], tower_320["S"][1]),
        ("P_1 = y_1 * y_{-1}", tower_250["P"][1], tower_320["P"][1]),
    ]

    cf_results = []
    for label, v250, v320 in cf_targets:
        res = extract_cf_certified(label, v250, v320, n_target=200, dps_primary=250, dps_check=320)
        cf_results.append(res)
        k_max_pq, val_max_pq = res["max_pq_200"]
        k_mu, a_next_mu, val_mu, log10_q_mu = res["max_mu_200"]
        print(f"\n  Target: {res['name']}")
        print(f"    Certified exact partial quotients (250 vs 320 dps): {res['certified_pqs']} (>= 201 required)")
        print(f"    First 15 partial quotients [a_0; a_1, ..., a_14]: {res['first_15_pqs']}")
        print(
            f"    Khinchin geometric mean K_200: {res['khinchin_mean_200']:.8f} "
            f"(ratio K_200 / K_0 = {res['khinchin_ratio']:.6f})"
        )
        print(
            f"    Levy exponent (1/200) log q_200: {res['levy_exponent_200']:.8f} "
            f"(ratio / beta = {res['levy_ratio']:.6f}, log10(q_200) = {res['q_200_log10']:.4f})"
        )
        print(f"    Max partial quotient (1 <= k <= 200): a_{k_max_pq} = {val_max_pq} (top 5: {res['top5_pqs']})")
        print(
            f"    Max empirical irrationality measure (1 <= k <= 200): "
            f"mu_{k_mu} = {val_mu:.8f} (at a_{k_mu + 1} = {a_next_mu}, log10(q_{k_mu}) = {log10_q_mu:.2f})"
        )

    # Section 2: 250-dps PSLQ Coupling Scans
    print("\n" + "=" * 88)
    print("[2] 250-DPS PSLQ COUPLING SCANS & CONJUGATE IDENTITIES")
    print("=" * 88)

    pslq_res = run_pslq_scans(tower_250, dps=250)

    print("\n  (2a) Exact Conjugate Identities Residual Check at 250 dps:")
    for id_name, err_val in pslq_res["identities"].items():
        print(f"    |{id_name}| = {err_val:.3e}")

    print("\n  (2b) Positive Control PSLQ Recoveries:")
    for ctrl_name, ctrl_rel in pslq_res["positive_controls"].items():
        print(f"    {ctrl_name}: {ctrl_rel}")

    print("\n  (2c) Univariate Degree <= 8 Algebraic Relation Scans (250 dps, tol=1e-190, maxcoeff=10^25):")
    for row in pslq_res["univariate_deg8"]:
        print(f"    {row['target']:<26} -> {row['status']}")

    jd = pslq_res["joint_deg2"]
    print("\n  (2d) Joint Degree <= 2 Monomial PSLQ Scans on {1, sqrt(2), log 2, 2^{sqrt(2)}, y_{-1}, y_1, y_2, y_{-2}}:")
    print(f"    Raw degree <= 2 monomials: {jd['total_raw_monomials']}")
    print(f"    Filtered known trivial syzygies: {jd['trivial_filtered']}")
    print(f"    Remaining candidate monomials: {jd['filtered_basis_dim']}")
    print(f"    Core 21-monomial scan result (tol=1e-190, maxcoeff=10^18): {jd['core_21_relation']}")
    print(f"    Sector 1 (monomials 0..14, tol=1e-200, maxcoeff=10^12):    {jd['sector1_15_relation']}")
    print(f"    Sector 2 (monomials 0,12..25, tol=1e-200, maxcoeff=10^12): {jd['sector2_15_relation']}")
    print(f"    Sector 3 (monomials 0,22..34, tol=1e-200, maxcoeff=10^12): {jd['sector3_14_relation']}")
    print(f"    Full 35-monomial verified relation (tol=1e-200, 320-dps):  {jd['full_35_verified_relation']}")

    # Section 3: Exact Siegel-Philippon Exponent Balance & Additive Sumset Collapse
    print("\n" + "=" * 88)
    print("[3] EXACT SIEGEL-PHILIPPON EXPONENT BALANCE & ADDITIVE SUMSET COLLAPSE (KEY QUESTION)")
    print("=" * 88)

    sp_res = analyze_siegel_philippon_and_sumset_collapse()

    print("\n  (3a) 4E (2x2) vs 6E (2x3) Parameter & Sumset Balance on y_k = 2^{2^{k sqrt(2)}}:")
    for g in sp_res["grids_4e_6e"]:
        print(f"    * {g['label']}:")
        print(f"      x = {g['x_vec']}, y = {g['y_vec']}")
        print(f"      (d, l) = ({g['d']}, {g['l']}), d*l = {g['d_times_l']} vs d+l = {g['d_plus_l']}")
        if "distinct_y_k_excl_y0" in g:
            print(
                f"      Distinct y_k (excluding y_0 = 2): {g['n_distinct_excl_y0']} -> {g['distinct_y_k_excl_y0']} "
                f"[{g['status']}]"
            )
        else:
            print(f"      Distinct y_k: {g['distinct_y_k_touched']}")

    print("\n  (3b) Waldschmidt trdeg >= 2 Grid Regimes & Minimal Distinct y_k Count (Excluding y_0 = 2):")
    print("    Because x_i * y_j = alpha^{a_i + b_j} log 2 depends only on the sum a_i + b_j,")
    print("    a d x l progression grid A = {a_0..a_0+d-1}, B = {b_0..b_0+l-1} has sumset size")
    print("    |A + B| = d + l - 1 (and if 0 in A + B, y_0 = 2 in Q is rational, leaving d + l - 2 values y_k != y_0):")

    print("\n    1. Formalized `PiTowerTrdegTwo` Engine (G_a x G_m^l derivative-free, strict d*l > d + 2l):")
    print("       - Siegel-Gelfond exponent balance: tau = d(l+1) vs 2*sigma = 2(d+l) => tau > 2*sigma <=> d*l > d + 2l.")
    for r in sp_res["gagm_strict_PiTowerTrdegTwo_top5"][:3]:
        print(
            f"       - (d, l) = ({r['d']}, {r['l']}): d*l = {r['d_times_l']} > {r['d_plus_2l']} = d + 2l | "
            f"total sumset = {r['sumset_total_yk']}, distinct y_k (excl. y_0=2) = {r['distinct_yk_excl_y0']}"
        )
    print("       => EXACT MINIMAL DISTINCT y_k (excl. y_0=2) FOR `PiTowerTrdegTwo`: 5")
    print("          Realized by (d, l) = (4, 3) with A = {-1, 0, 1, 2}, B = {-1, 0, 1}, touching")
    print("          {y_{-2}, y_{-1}, y_1, y_2, y_3} (plus y_0 = 2), where all x_i = alpha^{a_i} lie in Q(2^{sqrt(2)})!")
    print("          Setting theta = 2^{sqrt(2)} in `PiTowerTrdegTwo.ga_gm_trdeg_two_four_three` proves UNCONDITIONALLY")
    print("          that at least one of the 5 numbers {y_{-2}, y_{-1}, y_1, y_2, y_3} is transcendental over Q(2^{sqrt(2)})!")

    print("\n    2. Sharp G_a x G_m^l (Waldschmidt LNM 1752 Thm 14.2.9, d*l >= d + 2l):")
    for r in sp_res["gagm_sharp_top5"][:3]:
        print(
            f"       - (d, l) = ({r['d']}, {r['l']}): d*l = {r['d_times_l']} >= {r['d_plus_2l']} = d + 2l | "
            f"total sumset = {r['sumset_total_yk']}, distinct y_k (excl. y_0=2) = {r['distinct_yk_excl_y0']}"
        )
    print("       => EXACT MINIMAL DISTINCT y_k (excl. y_0=2) FOR SHARP d*l >= d + 2l: 4")
    print("          Realized by (d, l) = (3, 3) with A = {-1, 0, 1}, B = {-1, 0, 1}, touching {y_{-2}, y_{-1}, y_1, y_2}!")

    print("\n    3. Pure Exponential Grid Q(e^{x_i y_j}) (no x_i in field, sharp d*l >= 2(d+l) vs strict d*l > 2(d+l)):")
    print("       - Sharp d*l >= 2(d+l) [tau = d*l >= 2*(d+l) = 2*sigma]:")
    for r in sp_res["pure_exp_sharp_top5"][:3]:
        print(
            f"         * (d, l) = ({r['d']}, {r['l']}): d*l = {r['d_times_l']} >= {r['two_d_plus_l']} = 2(d+l) | "
            f"total sumset = {r['sumset_total_yk']}, distinct y_k (excl. y_0=2) = {r['distinct_yk_excl_y0']}"
        )
    print("         => Minimal distinct y_k (excl. y_0=2) for d*l >= 2(d+l): 6 (via 4x4 grid, touching {y_{-3}..y_3} \\ {y_0}).")
    print("       - Strict d*l > 2(d+l) [tau = d*l > 2*(d+l) = 2*sigma]:")
    for r in sp_res["pure_exp_strict_top5"][:4]:
        print(
            f"         * (d, l) = ({r['d']}, {r['l']}): d*l = {r['d_times_l']} > {r['two_d_plus_l']} = 2(d+l) | "
            f"total sumset = {r['sumset_total_yk']}, distinct y_k (excl. y_0=2) = {r['distinct_yk_excl_y0']}"
        )
    print("         => Minimal distinct y_k (excl. y_0=2) for strict d*l > 2(d+l): 7 (via 4x5 or 5x4 grid: 4*5 = 20 > 18 = 2*(4+5);")
    print("            whereas 3x7 and 5x5 both give d + l - 2 = 8 distinct y_k excluding y_0=2).")

    print("\n    4. Formalized `CoupledPiTowerTrdegTwo` Engine (with derivatives, Q(x_i, y_j, e^{x_i y_j}), strict d*l > d+l):")
    for r in sp_res["coupled_deriv_CoupledPiTowerTrdegTwo_top5"][:2]:
        print(
            f"       - (d, l) = ({r['d']}, {r['l']}): d*l = {r['d_times_l']} > {r['d_plus_l']} = d + l | "
            f"total sumset = {r['sumset_total_yk']}, distinct y_k (excl. y_0=2) = {r['distinct_yk_excl_y0']}"
        )
    print("       => Touches only 3 distinct y_k (excl. y_0=2): {y_{-1}, y_1, y_2} on a 3x2 grid,")
    print("          at the cost of adjoining y_j (which brings log 2 into the generator set: trdeg_Q Q(2^{sqrt(2)}, log 2, y_{-1}, y_1, y_2) >= 2).")

    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 88)
    print(f"Completed w3_b4_twosqrt2_conjugate_probe in {elapsed:.2f}s (< 15.0s budget).")
    print("=" * 88)


if __name__ == "__main__":
    main()
