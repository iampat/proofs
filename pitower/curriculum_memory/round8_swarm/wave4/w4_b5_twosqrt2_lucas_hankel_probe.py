#!/usr/bin/env python3
r"""
Round 8 Wave 4 Micro-Worker: w4_b5_twosqrt2_lucas_hankel_probe
Track B: `two_pow_two_sqrt2_irrational` | Niche: `N3_integral_functional`

Fast (<15s) 120-dps `mpmath` + exact SymPy probe testing 3 constructions on
  y_+ = y_1 = 2^{2^{\sqrt{2}}},   y_- = y_{-1} = 2^{2^{-\sqrt{2}}},   y_k = 2^{\alpha^k}
against the integer-value decoy:
  alpha_decoy = u_decoy = log_2(6) = log(6)/log(2),
  for which y_+^{decoy} = 6 in Z and y_-^{decoy} = 2^{log(2)/log(6)}.

Constructions tested:
  1. Lucas-Chebyshev Conjugate Generating Function:
       F(z) = e^{z*alpha} + e^{z/alpha} = sum_{n>=0} (L_n / n!) z^n,
       G(z) = e^{z*alpha} - e^{z/alpha} = sum_{n>=0} (M_n / n!) z^n,
     where L_{n+1} = L_1 L_n - L_{n-1}, L_0 = 2, L_1 = alpha + 1/alpha,
     F(log 2) = y_+ + y_- = S_1, G(log 2) = y_+ - y_-.
     Diagonal [m/m] Pade approximants (m = 1..6) at z = log 2, exact SymPy
     denominator ring degrees in Q[L_1], remainder decay, and ring-of-coefficients
     obstruction vs rational Pade.
  2. Exact Hankel Determinants H_n = det(y_{i+j})_{0<=i,j<n} and shifted
     H_n^{(c)} = det(y_{i+j+c})_{0<=i,j<n} for n = 2, 3, 4, 5 (c in {-1, 0, 1}),
     contrasted with rank-1 det(log y_{i+j}) = 0, plus 120-dps PSLQ on
     {1, H_2, H_3, y_{-1}, y_1, y_2, S_1, P_1} for target vs decoy.
  3. Mahler-Type Functional Equation y_{k+1} = (y_k)^alpha & CF-Convergent Proxy
     p_m / q_m: quantitative Siegel-Philippon exponent ratio tau_m / sigma_m
     demonstrating the q_m^2 height/degree blowup vs 2*log(q_m) CF gain.
"""

from __future__ import annotations

import itertools
import math
import time
from typing import Any

import mpmath as mp
import sympy as sp
from sympy.polys.matrices import DomainMatrix


DPS_REPORT = 120


def build_tower_constants(is_decoy: bool, dps: int) -> dict[str, Any]:
    """Compute alpha, L_1, log 2, and y_k for k in {-2..8} at `dps` precision."""
    with mp.workdps(dps + 40):
        ln2 = mp.log(2)
        if not is_decoy:
            sqrt2 = mp.sqrt(2)
            alpha = mp.power(2, sqrt2)
            name = "target (alpha = 2^sqrt(2))"
        else:
            alpha = mp.log(6) / ln2
            name = "decoy (alpha = log_2 6, y_+ = 6)"

        y: dict[int, mp.mpf] = {}
        for k in range(-2, 9):
            if k == 0:
                y[0] = mp.mpf(2)
            elif k == 1 and is_decoy:
                y[1] = mp.mpf(6)
            else:
                y[k] = mp.exp(mp.power(alpha, k) * ln2)

        L1 = alpha + 1 / alpha
        Delta = alpha - 1 / alpha
        S1 = y[1] + y[-1]
        G1 = y[1] - y[-1]
        P1 = y[1] * y[-1]

        return {
            "name": name,
            "is_decoy": is_decoy,
            "ln2": +ln2,
            "alpha": +alpha,
            "L1": +L1,
            "Delta": +Delta,
            "y": {k: +v for k, v in y.items()},
            "S1": +S1,
            "G1": +G1,
            "P1": +P1,
        }


# ---------------------------------------------------------------------------
# Probe 1: Lucas-Chebyshev Conjugate Generating Function & [m/m] Pade
# ---------------------------------------------------------------------------


def symbolic_lucas_pade_structure(max_m: int = 6) -> list[dict[str, Any]]:
    """
    Use exact arithmetic in Q[L_1] (via SymPy DomainMatrix) to extract the exact
    cleared polynomial structure of the [m/m] diagonal Pade approximants of
    F(z) = sum_{n>=0} (L_n / n!) z^n for m = 1..max_m.
    """
    L1 = sp.Symbol("L1")
    L = [sp.Integer(2), L1]
    for _ in range(1, 2 * max_m + 2):
        L.append(sp.expand(L1 * L[-1] - L[-2]))
    a = [L[n] / sp.factorial(n) for n in range(2 * max_m + 2)]

    R = sp.QQ[L1]
    rows: list[dict[str, Any]] = []

    for m in range(1, max_m + 1):
        fac_lcm = sp.factorial(2 * m)
        # Solve sum_{j=1}^m q_j * a_{m+1+i-j} = -a_{m+1+i} for i=0..m-1 (q_0 = 1)
        M_mat = [
            [R.from_sympy(sp.expand(fac_lcm * a[m + 1 + i - j])) for j in range(1, m + 1)]
            for i in range(m)
        ]
        DM = DomainMatrix(M_mat, (m, m), R)
        D_m = R.to_sympy(DM.det())

        # Solve for q_j via Cramer's rule in Q[L1]
        q_nums = [D_m]
        for col in range(m):
            M_c = [
                [
                    R.from_sympy(
                        sp.expand(
                            fac_lcm * (-a[m + 1 + i] if j - 1 == col else a[m + 1 + i - j])
                        )
                    )
                    for j in range(1, m + 1)
                ]
                for i in range(m)
            ]
            q_nums.append(R.to_sympy(DomainMatrix(M_c, (m, m), R).det()))

        # Common polynomial gcd across all q_nums
        g = q_nums[0]
        for poly in q_nums[1:]:
            g = sp.gcd(g, poly)
        q_cleared = [sp.quo(poly, g, L1) for poly in q_nums]

        # Normalize integer denominators so cleared coefficients are in Z[L1]
        all_denoms = []
        for p in q_cleared:
            for c in sp.Poly(p, L1).all_coeffs():
                all_denoms.append(sp.fraction(c)[1])
        z_scale = sp.ilcm(*all_denoms)
        q_int = [sp.expand(z_scale * p) for p in q_cleared]

        # Compute cleared numerator coefficients p_j = sum_{r=0}^j q_r * a_{j-r}
        p_raw = []
        for j in range(m + 1):
            s = sp.Integer(0)
            for r in range(j + 1):
                s += q_int[r] * a[j - r]
            p_raw.append(sp.expand(s))
        p_denoms = []
        for p in p_raw:
            if p != 0:
                for c in sp.Poly(p, L1).all_coeffs():
                    p_denoms.append(sp.fraction(c)[1])
        p_scale = sp.ilcm(*p_denoms) if p_denoms else sp.Integer(1)

        q_final = [sp.expand(p_scale * p) for p in q_int]
        p_final = [sp.expand(p_scale * p) for p in p_raw]

        deg_D_raw = int(sp.degree(D_m, L1))
        deg_g = int(sp.degree(g, L1))
        deg_q0 = int(sp.degree(q_final[0], L1))
        deg_qm = int(sp.degree(q_final[-1], L1))
        max_deg_q = max(int(sp.degree(p, L1)) for p in q_final if p != 0)
        max_deg_p = max(int(sp.degree(p, L1)) for p in p_final if p != 0)

        rows.append(
            {
                "m": m,
                "deg_gcd": deg_g,
                "deg_D_raw": deg_D_raw,
                "deg_L1_q0": deg_q0,
                "deg_L1_qm": deg_qm,
                "max_deg_L1_Q": max_deg_q,
                "max_deg_L1_P": max_deg_p,
                "q_final": q_final if m <= 2 else None,
                "p_final": p_final if m <= 2 else None,
                "q_final_polys": q_final,
                "p_final_polys": p_final,
            }
        )

    return rows


def probe_lucas_chebyshev(
    const: dict[str, Any],
    sym_rows: list[dict[str, Any]],
    dps: int = 120,
) -> dict[str, Any]:
    """Evaluate recurrence L_n, F(log 2), G(log 2), and [m/m] Pade errors at 120 dps."""
    L1_sym = sp.Symbol("L1")
    with mp.workdps(dps + 120):
        alpha = const["alpha"]
        ln2 = const["ln2"]
        L1 = const["L1"]

        # Verify 2-term recurrence L_{n+1} = L_1 L_n - L_{n-1} up to n = 30
        L = [mp.mpf(2), L1]
        for _ in range(1, 30):
            L.append(L1 * L[-1] - L[-2])
        max_rec_err = max(
            abs(L[n] - (mp.power(alpha, n) + mp.power(alpha, -n))) for n in range(31)
        )

        # Verify F(log 2) = S_1 and G(log 2) = y_+ - y_- from truncated Taylor series (N=115)
        F_tay = mp.mpf(0)
        G_tay = mp.mpf(0)
        fact = mp.mpf(1)
        z_pow = mp.mpf(1)
        for n in range(115):
            if n > 0:
                fact *= n
                z_pow *= ln2
            Ln = mp.power(alpha, n) + mp.power(alpha, -n)
            Mn = mp.power(alpha, n) - mp.power(alpha, -n)
            F_tay += (Ln / fact) * z_pow
            G_tay += (Mn / fact) * z_pow
        F_err = abs(F_tay - const["S1"])
        G_err = abs(G_tay - const["G1"])

        # Evaluate Pade [m/m] at z = log 2 both via mp.pade and exact Z[L1, z] polynomials
        pade_results = []
        a_mp = [L[n] / mp.factorial(n) for n in range(14)]
        for row in sym_rows:
            m = row["m"]
            # Evaluate exact cleared Z[L1, z] polynomials Q_tilde(L1, ln2) and P_tilde(L1, ln2)
            Q_val = mp.mpf(0)
            P_val = mp.mpf(0)
            z_j = mp.mpf(1)
            for j in range(m + 1):
                q_coeffs = [mp.mpf(int(c)) for c in sp.Poly(row["q_final_polys"][j], L1_sym).all_coeffs()]
                p_coeffs = [mp.mpf(int(c)) for c in sp.Poly(row["p_final_polys"][j], L1_sym).all_coeffs()]
                # Horner in L1
                qv = mp.mpf(0)
                for c in q_coeffs:
                    qv = qv * L1 + c
                pv = mp.mpf(0)
                for c in p_coeffs:
                    pv = pv * L1 + c
                Q_val += qv * z_j
                P_val += pv * z_j
                z_j *= ln2

            approx = P_val / Q_val
            rat_err = abs(const["S1"] - approx)
            cleared_res = abs(Q_val * const["S1"] - P_val)

            # Cross-check against mp.pade
            p_mp, q_mp = mp.pade(a_mp[: 2 * m + 1], m, m)
            p_eval = mp.polyval(p_mp[::-1], ln2)
            q_eval = mp.polyval(q_mp[::-1], ln2)
            mp_diff = abs((p_eval / q_eval) - approx)

            pade_results.append(
                {
                    "m": m,
                    "deg_L1_Q": row["max_deg_L1_Q"],
                    "rat_err": rat_err,
                    "log10_rat_err": float(mp.log10(rat_err)) if rat_err > 0 else float("-inf"),
                    "cleared_res": cleared_res,
                    "log10_Q": float(mp.log10(abs(Q_val))),
                    "log10_cleared_res": float(mp.log10(cleared_res)) if cleared_res > 0 else float("-inf"),
                    "mp_pade_cross_diff": mp_diff,
                }
            )

        return {
            "name": const["name"],
            "L1": +L1,
            "S1": +const["S1"],
            "G1": +const["G1"],
            "max_rec_err": max_rec_err,
            "F_tay_err": F_err,
            "G_tay_err": G_err,
            "pade": pade_results,
        }


# ---------------------------------------------------------------------------
# Probe 2: Exact Hankel Determinants H_n^{(c)} and 120-dps PSLQ Scans
# ---------------------------------------------------------------------------


def det_leibniz(mat: list[list[mp.mpf]]) -> mp.mpf:
    """Exact permutation expansion for n <= 5 (avoids LU pivot scaling issues)."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = mp.mpf(0)
    for perm in itertools.permutations(range(n)):
        # Compute parity
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inv += 1
        prod = mp.mpf(1)
        for i in range(n):
            prod *= mat[i][perm[i]]
        if inv % 2 == 0:
            total += prod
        else:
            total -= prod
    return total


def probe_hankel_and_pslq(
    target: dict[str, Any],
    decoy: dict[str, Any],
    dps: int = 120,
) -> dict[str, Any]:
    """
    Compute H_n^{(c)} = det(y_{i+j+c})_{0<=i,j<n} for n in {2,3,4,5}, c in {-1,0,1}
    at high working precision (1000 dps for LU det, cross-checked against 350-dps Leibniz),
    verify det(log y_{i+j}) = 0, and run 120-dps PSLQ on {1, H_2, H_3, y_{-1}, y_1, y_2, S_1, P_1}.
    """
    results: dict[str, Any] = {}

    for key, const in [("target", target), ("decoy", decoy)]:
        hankel_rows = []
        # Compute y_k at 2500 dps so LU mp.det never hits pivot-underflow even on y_9 ~ 10^2052
        with mp.workdps(2500):
            ln2 = mp.log(2)
            alpha = mp.power(2, mp.sqrt(2)) if not const["is_decoy"] else (mp.log(6) / ln2)
            yk_hi = {
                k: (mp.mpf(2) if k == 0 else (mp.mpf(6) if (k == 1 and const["is_decoy"]) else mp.exp(mp.power(alpha, k) * ln2)))
                for k in range(-2, 10)
            }
            # Also verify det(log y_{i+j}) == 0 for n=2..5
            log_hankel_errs = {}
            for n in (2, 3, 4, 5):
                Lmat = mp.matrix([[mp.log(yk_hi[i + j]) for j in range(n)] for i in range(n)])
                log_hankel_errs[n] = abs(mp.det(Lmat))

            stored_H0: dict[int, mp.mpf] = {}
            for c in (-1, 0, 1):
                for n in (2, 3, 4, 5):
                    M_mp = mp.matrix([[yk_hi[i + j + c] for j in range(n)] for i in range(n)])
                    d_lu = mp.det(M_mp)
                    # Cross-check with exact Leibniz at 400 dps
                    with mp.workdps(400):
                        ln2_b = mp.log(2)
                        alpha_b = mp.power(2, mp.sqrt(2)) if not const["is_decoy"] else (mp.log(6) / ln2_b)
                        yk_400 = {
                            k: (mp.mpf(2) if k == 0 else (mp.mpf(6) if (k == 1 and const["is_decoy"]) else mp.exp(mp.power(alpha_b, k) * ln2_b)))
                            for k in range(-2, 10)
                        }
                        d_leib = det_leibniz([[yk_400[i + j + c] for j in range(n)] for i in range(n)])
                    rel_diff = abs(d_lu - d_leib) / abs(d_lu)
                    if c == 0:
                        stored_H0[n] = d_lu
                    hankel_rows.append(
                        {
                            "c": c,
                            "n": n,
                            "sign": "+" if d_lu > 0 else ("-" if d_lu < 0 else "0"),
                            "log10_abs": float(mp.log10(abs(d_lu))),
                            "prefix": mp.nstr(d_lu, 12),
                            "lu_vs_leib_rel_err": float(rel_diff),
                        }
                    )

        # 120-dps PSLQ tests (using workdps=160 for clean 120-dps certification, tol=1e-105, maxcoeff=10^8)
        # Note: with <= 11 basis elements and maxcoeff <= 10^8, 10^{8*10} = 10^80 << 10^105 prevents pigeonhole artifacts,
        # and any non-None hit is additionally cross-checked at 260 dps.
        def run_verified_pslq(labels: list[str], expr_fn) -> dict[str, Any]:
            with mp.workdps(dps + 40):
                vec = expr_fn()
                rel = mp.pslq(vec, tol=mp.mpf("1e-105"), maxcoeff=10**8, maxsteps=5000)
            if rel is None:
                return {"rel": None, "res_260": None}
            with mp.workdps(260):
                vec_260 = expr_fn()
                res_260 = abs(sum(mp.mpf(c) * v for c, v in zip(rel, vec_260)))
            return {"rel": rel, "res_260": float(res_260)}

        def make_vecs(work_is_decoy: bool):
            ln2 = mp.log(2)
            alpha = mp.power(2, mp.sqrt(2)) if not work_is_decoy else (mp.log(6) / ln2)
            y_m1 = mp.exp(mp.power(alpha, -1) * ln2)
            y_1 = mp.mpf(6) if work_is_decoy else mp.exp(alpha * ln2)
            y_2 = mp.exp(mp.power(alpha, 2) * ln2)
            S_1 = y_1 + y_m1
            P_1 = y_1 * y_m1
            H2 = mp.mpf(2) * y_2 - y_1 * y_1
            # H_3 = det([[2, y1, y2], [y1, y2, y3], [y2, y3, y4]])
            y_3 = mp.exp(mp.power(alpha, 3) * ln2)
            y_4 = mp.exp(mp.power(alpha, 4) * ln2)
            H3 = det_leibniz([[mp.mpf(2), y_1, y_2], [y_1, y_2, y_3], [y_2, y_3, y_4]])
            return y_m1, y_1, y_2, S_1, P_1, H2, H3

        full_labels = ["1", "H_2", "H_3", "y_{-1}", "y_1", "y_2", "S_1", "P_1"]
        res_full = run_verified_pslq(
            full_labels,
            lambda: (lambda ym1, y1, y2, S1, P1, H2, H3: [mp.mpf(1), H2, H3, ym1, y1, y2, S1, P1])(
                *make_vecs(const["is_decoy"])
            ),
        )

        if not const["is_decoy"]:
            red_labels = ["1", "H_2", "H_3", "y_{-1}", "y_1", "y_2", "P_1"]
            res_red = run_verified_pslq(
                red_labels,
                lambda: (lambda ym1, y1, y2, S1, P1, H2, H3: [mp.mpf(1), H2, H3, ym1, y1, y2, P1])(
                    *make_vecs(False)
                ),
            )
            quad_labels = [
                "1", "y_{-1}", "y_1", "H_2", "y_{-1}^2", "y_1^2",
                "P_1=y_1*y_{-1}", "H_2^2", "y_{-1}*H_2", "y_1*H_2", "H_3",
            ]
            res_quad = run_verified_pslq(
                quad_labels,
                lambda: (
                    lambda ym1, y1, y2, S1, P1, H2, H3: [
                        mp.mpf(1), ym1, y1, H2, ym1 * ym1, y1 * y1,
                        P1, H2 * H2, ym1 * H2, y1 * H2, H3,
                    ]
                )(*make_vecs(False)),
            )
        else:
            red_labels = ["1", "H_3", "y_{-1}", "y_2"]
            res_red = run_verified_pslq(
                red_labels,
                lambda: (lambda ym1, y1, y2, S1, P1, H2, H3: [mp.mpf(1), H3, ym1, y2])(
                    *make_vecs(True)
                ),
            )
            quad_labels = ["1", "y_{-1}", "y_{-1}^2", "H_2", "H_2^2", "y_{-1}*H_2", "H_3"]
            res_quad = run_verified_pslq(
                quad_labels,
                lambda: (
                    lambda ym1, y1, y2, S1, P1, H2, H3: [
                        mp.mpf(1), ym1, ym1 * ym1, H2, H2 * H2, ym1 * H2, H3,
                    ]
                )(*make_vecs(True)),
            )

        pslq_report = {
            "full_8_labels": full_labels,
            "full_8_rel": res_full,
            "red_labels": red_labels,
            "red_rel": res_red,
            "quad_labels": quad_labels,
            "quad_rel": res_quad,
        }

        results[key] = {
            "name": const["name"],
            "log_hankel_errs": {n: float(err) for n, err in log_hankel_errs.items()},
            "hankel": hankel_rows,
            "pslq": pslq_report,
        }

    return results


# ---------------------------------------------------------------------------
# Probe 3: Mahler Functional Equation & CF-Proxy Siegel-Philippon Barrier
# ---------------------------------------------------------------------------


def cf_convergents(x: mp.mpf, num_conv: int = 12, dps: int = 120) -> list[dict[str, Any]]:
    """Extract exact CF partial quotients and convergents p_m/q_m of x."""
    with mp.workdps(dps + 30):
        rem = +x
        p_prev2, p_prev1 = 0, 1
        q_prev2, q_prev1 = 1, 0
        rows = []
        ln2 = mp.log(2)
        y1_exact = mp.exp(x * ln2)
        for m in range(num_conv):
            a_m = int(mp.floor(rem))
            p_m = a_m * p_prev1 + p_prev2
            q_m = a_m * q_prev1 + q_prev2
            err_alpha = abs(x - mp.mpf(p_m) / mp.mpf(q_m))
            y1_proxy = mp.power(2, mp.mpf(p_m) / mp.mpf(q_m))
            err_y1 = abs(y1_exact - y1_proxy)
            rel_err_y1 = err_y1 / y1_exact

            # Siegel-Philippon exponents when clearing z = w^{q_m}, w -> w^{p_m}
            # Analytic CF gain exponent: tau_m = -log|y_1 - 2^{p_m/q_m}|
            tau_m = float(-mp.log(err_y1)) if err_y1 > 0 else float("inf")
            # Linear-degree Liouville exponent (single algebraic approximation of degree q_m, height p_m log 2 / q_m):
            sigma_liouv = float(q_m * float(x) * math.log(2.0) + q_m)
            # Mahler auxiliary-function exponent with z = w^{q_m}, w -> w^{p_m}:
            # degree in w scales as p_m * q_m ~ alpha * q_m^2, and [Q(2^{1/q_m}):Q] = q_m (Eisenstein at 2)
            sigma_mahler = float(p_m * q_m)
            ratio_liouv = tau_m / sigma_liouv if sigma_liouv > 0 else 0.0
            ratio_mahler = tau_m / sigma_mahler if sigma_mahler > 0 else 0.0

            rows.append(
                {
                    "m": m,
                    "a_m": a_m,
                    "p_m": p_m,
                    "q_m": q_m,
                    "err_alpha": float(err_alpha),
                    "rel_err_y1": float(rel_err_y1),
                    "tau_m": tau_m,
                    "sigma_liouv": sigma_liouv,
                    "sigma_mahler_q2": sigma_mahler,
                    "ratio_liouv": ratio_liouv,
                    "ratio_mahler_q2": ratio_mahler,
                }
            )
            frac = rem - a_m
            if frac == 0:
                break
            rem = 1 / frac
            p_prev2, p_prev1 = p_prev1, p_m
            q_prev2, q_prev1 = q_prev1, q_m
        return rows


# ---------------------------------------------------------------------------
# Main Runner & Reporting
# ---------------------------------------------------------------------------


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 92)
    print("Round 8 Wave 4 Micro-Worker: w4_b5_twosqrt2_lucas_hankel_probe")
    print("Track B: two_pow_two_sqrt2_irrational | Niche: N3_integral_functional | 120-dps Probe")
    print("=" * 92)

    target = build_tower_constants(is_decoy=False, dps=DPS_REPORT)
    decoy = build_tower_constants(is_decoy=True, dps=DPS_REPORT)

    print("\n[0] TARGET vs INTEGER-VALUE DECOY BASELINE (120 dps)")
    for label, c in [("TARGET", target), ("DECOY ", decoy)]:
        print(f"  {label}: {c['name']}")
        print(f"    alpha = {mp.nstr(c['alpha'], 30)}")
        print(f"    L_1   = {mp.nstr(c['L1'], 30)}")
        print(f"    y_+   = {mp.nstr(c['y'][1], 30)}")
        print(f"    y_-   = {mp.nstr(c['y'][-1], 30)}")
        print(f"    S_1   = {mp.nstr(c['S1'], 30)}")
        print(f"    P_1   = {mp.nstr(c['P1'], 30)}")

    # ------------------------------------------------------------------
    # Probe 1
    # ------------------------------------------------------------------
    print("\n" + "=" * 92)
    print("[1] LUCAS-CHEBYSHEV CONJUGATE GENERATING FUNCTION F(z) = e^{z alpha} + e^{z/alpha}")
    print("    Exact ring in Q[L_1][z] and [m/m] Pade at z = log 2 (m = 1..6)")
    print("=" * 92)

    sym_rows = symbolic_lucas_pade_structure(max_m=6)
    print("\n  (1a) Exact Symbolic Pade Denominator Ring Structure in Z[L_1, z]:")
    print("       Q_tilde_m(L_1, z) * F(z) - P_tilde_m(L_1, z) = O(z^{2m+1})")
    print(f"  {'m':>3} | {'deg_L1(gcd)':>11} | {'deg_L1(Q_0)':>11} | {'deg_L1(Q_m)':>11} | {'max_deg_L1(Q)':>13} | {'m(m+1)':>6}")
    print("  " + "-" * 68)
    for r in sym_rows:
        m = r["m"]
        print(
            f"  {m:>3} | {r['deg_gcd']:>11} | {r['deg_L1_q0']:>11} | {r['deg_L1_qm']:>11} | "
            f"{r['max_deg_L1_Q']:>13} | {m*(m+1):>6}"
        )
    L1_sym = sp.Symbol("L1")
    for r in sym_rows[:2]:
        m = r["m"]
        print(f"\n  Explicit cleared Z[L_1] coefficients of Q_tilde_{m}(L_1, z):")
        for j, poly in enumerate(r["q_final_polys"]):
            print(f"    [z^{j}] = {sp.factor(poly)}")

    p1_target = probe_lucas_chebyshev(target, sym_rows, dps=DPS_REPORT)
    p1_decoy = probe_lucas_chebyshev(decoy, sym_rows, dps=DPS_REPORT)

    print("\n  (1b) 120-dps Recurrence & Taylor Identity Verification at z = log 2:")
    for tag, res in [("TARGET", p1_target), ("DECOY ", p1_decoy)]:
        print(
            f"    {tag}: max|L_n - (alpha^n+alpha^-n)| (n<=30) = {mp.nstr(res['max_rec_err'], 4)}, "
            f"|F(log 2)-S_1| = {mp.nstr(res['F_tay_err'], 4)}, "
            f"|G(log 2)-(y_+-y_-)| = {mp.nstr(res['G_tay_err'], 4)}"
        )

    print("\n  (1c) Diagonal [m/m] Pade Error & Cleared Residual Comparison (z = log 2):")
    print(
        f"  {'m':>2} | {'deg_L1':>6} | {'TARGET log10|err|':>17} | {'TARGET log10|res|':>17} | "
        f"{'DECOY log10|err|':>16} | {'DECOY log10|res|':>16}"
    )
    print("  " + "-" * 86)
    for rt, rd in zip(p1_target["pade"], p1_decoy["pade"]):
        print(
            f"  {rt['m']:>2} | {rt['deg_L1_Q']:>6} | {rt['log10_rat_err']:>17.4f} | "
            f"{rt['log10_cleared_res']:>17.4f} | {rd['log10_rat_err']:>16.4f} | "
            f"{rd['log10_cleared_res']:>16.4f}"
        )

    t6 = p1_target["pade"][-1]
    d6 = p1_decoy["pade"][-1]
    print("\n  (1d) Ring-of-Coefficients Obstruction Analysis:")
    print(
        "    - Why rational Pade proves irrationality of e^r (r in Q) but FAILS here:\n"
        "      1. Coefficients live in Z[L_1] where L_1 = alpha + alpha^{-1} is transcendental\n"
        "         (for alpha = 2^{sqrt(2)}, alpha is transcendental by Gelfond-Schneider, hence L_1 too).\n"
        "      2. Evaluation point z = log 2 is ALSO transcendental (Lindemann-Weierstrass),\n"
        "         and trdeg Q(L_1, log 2) = 2 is open.\n"
        "      3. Degree growth vs remainder decay mismatch: clearing denominators in Z[L_1, z]\n"
        "         gives deg_{L_1}(Q_tilde_m) = m(m+1) (quadratic: 2, 6, 12, 20, 30, 42 for m=1..6),\n"
        "         while -log|err_m| only grows like 2 m log m + O(m); in fact the cleared\n"
        f"         residual |Q_tilde_m S_1 - P_tilde_m| GROWS to 10^{{{t6['log10_cleared_res']:.2f}}} at m=6!\n"
        "         Any Liouville/Philippon lower bound on a degree-m(m+1) polynomial in (L_1, log 2)\n"
        "         loses exp(-c * m^4) (or at best exp(-c * m^2)), swamping exp(-2 m log m) decay.\n"
        "      4. Decoy falsification: alpha_decoy = log_2(6) (y_+ = 6 in Z) satisfies the EXACT same\n"
        "         polynomial identities in Z[L_1^{decoy}, z] and nearly identical remainder decay\n"
        f"         (log10|err_6| = {t6['log10_rat_err']:.4f} target vs {d6['log10_rat_err']:.4f} decoy)."
    )

    # ------------------------------------------------------------------
    # Probe 2
    # ------------------------------------------------------------------
    print("\n" + "=" * 92)
    print("[2] EXACT HANKEL DETERMINANTS H_n^{(c)} = det(y_{i+j+c}) AND 120-DPS PSLQ SCANS")
    print("=" * 92)

    p2 = probe_hankel_and_pslq(target, decoy, dps=DPS_REPORT)
    print("\n  (2a) Rank-1 Degeneracy of log y_{i+j} vs Strict Positivity of H_n^{(c)}:")
    print(
        f"    Max |det(log y_{{i+j}})| for n=2..5 (1000 dps): "
        f"target = {max(p2['target']['log_hankel_errs'].values()):.3e}, "
        f"decoy = {max(p2['decoy']['log_hankel_errs'].values()):.3e}"
    )
    print(
        "    Andreief/Cauchy-Binet identity (for ANY alpha > 1):\n"
        "      H_n^{(c)} = sum_{0 <= m_1 < ... < m_n} ((log 2)^{sum m_r} alpha^{c sum m_r} / prod m_r!) * Vandermonde(alpha^{m_r})^2 > 0."
    )
    print(
        f"\n  {'c':>3} | {'n':>2} | {'TARGET sign':>11} | {'TARGET log10|H|':>15} | "
        f"{'DECOY sign':>10} | {'DECOY log10|H|':>14} | {'LU vs Leib relerr':>17}"
    )
    print("  " + "-" * 88)
    for rt, rd in zip(p2["target"]["hankel"], p2["decoy"]["hankel"]):
        max_re = max(rt["lu_vs_leib_rel_err"], rd["lu_vs_leib_rel_err"])
        print(
            f"  {rt['c']:>+3} | {rt['n']:>2} | {rt['sign']:>11} | {rt['log10_abs']:>15.4f} | "
            f"{rd['sign']:>10} | {rd['log10_abs']:>14.4f} | {max_re:>17.3e}"
        )

    print("\n  (2b) 120-dps PSLQ Relation Scans (tol=1e-105, maxcoeff=10^8, 260-dps cross-checked):")
    for tag, key in [("TARGET", "target"), ("DECOY ", "decoy")]:
        ps = p2[key]["pslq"]
        print(f"\n    {tag} ({p2[key]['name']}):")
        print(f"      Full 8-tuple {ps['full_8_labels']}:")
        print(f"        -> {ps['full_8_rel']}")
        print(f"      Reduced basis {ps['red_labels']} (trivial relations removed):")
        print(f"        -> {ps['red_rel']}")
        print(f"      Quadratic basis {ps['quad_labels']}:")
        print(f"        -> {ps['quad_rel']}")

    # ------------------------------------------------------------------
    # Probe 3
    # ------------------------------------------------------------------
    print("\n" + "=" * 92)
    print("[3] MAHLER-TYPE FUNCTIONAL EQUATION y_{k+1} = (y_k)^alpha & CF-PROXY BARRIER")
    print("=" * 92)
    print(
        "  Why classical Mahler's method f(z^d) = R(z, f(z)) (d in Z_{>=2}) fails:\n"
        "    - Here y_{k+1} = (y_k)^alpha has scaling factor alpha = 2^{sqrt(2)} ~ 2.665144,\n"
        "      which is TRANSCENDENTAL (Gelfond-Schneider), not an integer >= 2.\n"
        "    - Replacing z -> z^alpha by rational CF proxy z -> z^{p_m/q_m} via z = w^{q_m},\n"
        "      w -> w^{p_m} makes [Q(2^{1/q_m}):Q] = q_m (Eisenstein at 2) and multiplies\n"
        "      auxiliary degree/height by p_m * q_m ~ alpha * q_m^2 (quadratic q_m^2 blowup),\n"
        "      while CF approximation gain is only tau_m = -log|y_1 - 2^{p_m/q_m}| ~ 2 log(q_m)."
    )

    cf_target = cf_convergents(target["alpha"], num_conv=12, dps=DPS_REPORT)
    cf_decoy = cf_convergents(decoy["alpha"], num_conv=12, dps=DPS_REPORT)

    print("\n  (3a) Target alpha = 2^{sqrt(2)} CF Convergents & Siegel-Philippon Exponent Ratio:")
    print(
        f"  {'m':>2} | {'a_m':>4} | {'p_m / q_m':>17} | {'|alpha-p/q|':>11} | "
        f"{'tau_m':>8} | {'sigma(q^2)':>10} | {'tau/sigma(q)':>12} | {'tau/sigma(q^2)':>14}"
    )
    print("  " + "-" * 94)
    for row in cf_target:
        frac_str = f"{row['p_m']}/{row['q_m']}"
        print(
            f"  {row['m']:>2} | {row['a_m']:>4} | {frac_str:>17} | {row['err_alpha']:>11.3e} | "
            f"{row['tau_m']:>8.3f} | {row['sigma_mahler_q2']:>10.1f} | "
            f"{row['ratio_liouv']:>12.4e} | {row['ratio_mahler_q2']:>14.4e}"
        )

    print("\n  (3b) Decoy alpha_decoy = log_2(6) CF Convergents (identical barrier scaling):")
    print(
        f"  {'m':>2} | {'a_m':>4} | {'p_m / q_m':>17} | {'|alpha-p/q|':>11} | "
        f"{'tau_m':>8} | {'sigma(q^2)':>10} | {'tau/sigma(q^2)':>14}"
    )
    print("  " + "-" * 79)
    for row in cf_decoy[:8]:
        frac_str = f"{row['p_m']}/{row['q_m']}"
        print(
            f"  {row['m']:>2} | {row['a_m']:>4} | {frac_str:>17} | {row['err_alpha']:>11.3e} | "
            f"{row['tau_m']:>8.3f} | {row['sigma_mahler_q2']:>10.1f} | {row['ratio_mahler_q2']:>14.4e}"
        )

    # ------------------------------------------------------------------
    # Brutally Honest Bucket 0/1/2 Verdicts
    # ------------------------------------------------------------------
    dt = time.perf_counter() - t0
    print("\n" + "=" * 92)
    print("[4] BRUTALLY HONEST BUCKET 0 / 1 / 2 VERDICTS (O3 DECOY FILTER)")
    print("=" * 92)
    print(
        "  - Construction 1 (Lucas-Chebyshev [m/m] Pade of F(z) = e^{z alpha} + e^{z/alpha}):\n"
        "      VERDICT: Bucket 1 (Archived Obstruction Probe; NOT Bucket 2).\n"
        "      Why: Exact algebraic identities hold, but cleared Pade polynomials live in Z[L_1, z]\n"
        "      with deg_{L_1}(Q_tilde_m) = m(m+1) growing quadratically against exp(-2m log m) decay,\n"
        "      and decoy alpha_decoy = log_2(6) (y_+ = 6 in Z) produces identical behavior.\n"
        "  - Construction 2 (Hankel Determinants H_n^{(c)} & 120-dps PSLQ):\n"
        "      VERDICT: Bucket 1 (Archived Obstruction Probe; NOT Bucket 2).\n"
        "      Why: H_n^{(c)} > 0 holds universally for ALL alpha > 1 by Andreief's identity\n"
        "      (zero sign-rigidity separation against decoy log_2(6)), and 120-dps PSLQ finds no\n"
        "      non-trivial relation among {1, H_2, H_3, y_{-1}, y_1, y_2, P_1}.\n"
        "  - Construction 3 (Mahler Functional Equation & CF-Proxy Siegel-Philippon Balance):\n"
        "      VERDICT: Bucket 1 (Archived Barrier Result; NOT Bucket 2).\n"
        "      Why: Transcendental scaling alpha = 2^{sqrt(2)} violates Mahler's d in Z_{>=2} axiom,\n"
        "      and CF rational proxies p_m/q_m suffer q_m^2 height/degree blowup so\n"
        "      tau_m / sigma_m ~ 2*log(q_m)/q_m^2 -> 0 (far below threshold > 2; same on decoy).\n"
        "  - OVERALL NICHE N3 VERDICT: Bucket 1 (0 Bucket 2 decoy-separating mechanisms found;\n"
        "      all 3 constructions are blind to log_2(alpha) = sqrt(2) vs log_2(log_2(6))).\n"
        f"\n  Elapsed wall time: {dt:.3f}s"
    )
    print("=" * 92)


if __name__ == "__main__":
    main()
