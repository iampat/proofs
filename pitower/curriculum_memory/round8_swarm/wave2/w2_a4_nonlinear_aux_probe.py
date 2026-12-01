"""Round 8 Wave 2 micro-worker: w2_a4_nonlinear_aux_probe.

Track A: tet4_pi | Niche: N5_hybrid_transcendence.
High-variance lateral hunt testing 3 genuinely non-standard auxiliary /
transcendence ideas outside linear ODEs, Mahler equations, 1-point
polynomials at pi, and s=0 -> log(pi) h_r(s) constructions:

1. Multi-point interpolation at {0, 1, log 2, log 3, log pi} for tower functions
   (e^s, f_2, f_3, f_4) and g(s) = exp(i * e^s): exact Siegel / Hermite-Pade
   parameter count vs height blowup (including ^4 3 ~ exp(8.38e12)), plus
   exact integer LLL/nullspace interpolants at {0, log 2} and {0, log 2, log 3}.
2. Differential-algebraic / Pfaffian resultant Res_{f_4}(P, DP) and rational
   approximant P/Q (Pade-Hermite in the tower differential ring
   D(f_k) = f_k * (f_{k-1} + s * D(f_{k-1}))): testing whether P/Q or
   differential elimination escapes the Schwarz gain vs Cauchy cost wall.
3. Wild-card nonlinear test: Coupled (2*pi*i, i*alpha*b) Shift-Tower Casoratian
   & Monodromy Defects + Shifted Half-Plane Carleman Growth Integral.

Evaluates against negative controls (base_2, base_3, t_2, t_3, t_10,
E_alpha_base4, E_alpha_t10) and positive controls (^3 pi, ^4 e).
"""

from __future__ import annotations

import math
import sys
import time
from pathlib import Path
from typing import Any

import mpmath as mp
import sympy as sp

ROOT_DIR = Path(__file__).resolve().parents[3]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from prm_search.round8_archive import compute_super_root4, evaluate_python_decoy_probe

DPS = 160


def fmt(x: mp.mpf | mp.mpc | float, digits: int = 10) -> str:
    if isinstance(x, float):
        return f"{x:.6g}"
    if isinstance(x, mp.mpc):
        re_s = mp.nstr(mp.re(x), digits)
        im_s = mp.nstr(mp.im(x), digits)
        return f"({re_s} + {im_s}j)"
    return mp.nstr(x, digits)


def tower_values_mp(s: mp.mpc | mp.mpf) -> tuple[mp.mpc, mp.mpc, mp.mpc, mp.mpc]:
    """Return (f1, f2, f3, f4) at complex s where f1=e^s, f_k=exp(s*f_{k-1})."""
    sc = mp.mpc(s)
    f1 = mp.exp(sc)
    f2 = mp.exp(sc * f1)
    f3 = mp.exp(sc * f2)
    f4 = mp.exp(sc * f3)
    return f1, f2, f3, f4


def tower_jets_mp(s0: mp.mpc | mp.mpf, order: int) -> dict[str, list[mp.mpc]]:
    """Exact Taylor coefficients a[n] = f^(n)(s0)/n! for s, f1, f2, f3, f4."""
    n = order + 1

    def jmul(a: list[mp.mpc], b: list[mp.mpc]) -> list[mp.mpc]:
        out = [mp.mpc(0)] * n
        for i in range(n):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(n - i):
                out[i + j] += ai * b[j]
        return out

    def jexp(a: list[mp.mpc]) -> list[mp.mpc]:
        out = [mp.mpc(0)] * n
        out[0] = mp.exp(a[0])
        for k in range(1, n):
            acc = mp.mpc(0)
            for j in range(1, k + 1):
                acc += j * a[j] * out[k - j]
            out[k] = acc / k
        return out

    s_jet = [mp.mpc(0)] * n
    s_jet[0] = mp.mpc(s0)
    if n > 1:
        s_jet[1] = mp.mpc(1)
    f1 = jexp(s_jet)
    f2 = jexp(jmul(s_jet, f1))
    f3 = jexp(jmul(s_jet, f2))
    f4 = jexp(jmul(s_jet, f3))
    return {"s": s_jet, "f1": f1, "f2": f2, "f3": f3, "f4": f4}


def build_control_points(dps: int) -> dict[str, tuple[mp.mpf, mp.mpf]]:
    with mp.workdps(dps):
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)
        return {
            "pi_standard": (mp.pi, mp.mpf(1)),
            "e_standard": (mp.e, mp.mpf(1)),
            "base_2": (mp.mpf(2), mp.mpf(1)),
            "base_3": (mp.mpf(3), mp.mpf(1)),
            "E_alpha_base4": (mp.mpf(4), mp.pi / mp.mpf(4)),
            "t_2": (t2, mp.mpf(1)),
            "t_3": (t3, mp.mpf(1)),
            "t_10": (t10, mp.mpf(1)),
            "E_alpha_t10": (t10, mp.pi / t10),
        }


# ===========================================================================
# IDEA 1: Multi-Point Interpolation at {0, 1, log 2, log 3, log pi}
# ===========================================================================

def exact_tower_taylor_coeffs_at_zero(max_order: int) -> dict[str, list[sp.Rational]]:
    """Compute exact Taylor series coefficients c_m = f^(m)(0)/m! for f1..f4."""
    n = max_order + 1

    def jmul_q(a: list[sp.Rational], b: list[sp.Rational]) -> list[sp.Rational]:
        out = [sp.Integer(0)] * n
        for i in range(n):
            if a[i] == 0:
                continue
            for j in range(n - i):
                out[i + j] += a[i] * b[j]
        return out

    def jexp_q(a: list[sp.Rational]) -> list[sp.Rational]:
        # Requires a[0] == 0 or a[0] == 0 after factoring exp(a[0]); at s=0 all exponents vanish.
        assert a[0] == 0
        out = [sp.Integer(0)] * n
        out[0] = sp.Integer(1)
        for k in range(1, n):
            acc = sp.Integer(0)
            for j in range(1, k + 1):
                acc += j * a[j] * out[k - j]
            out[k] = sp.Rational(acc, k)
        return out

    s_jet = [sp.Integer(0)] * n
    if n > 1:
        s_jet[1] = sp.Integer(1)
    f1 = jexp_q(s_jet)
    f2 = jexp_q(jmul_q(s_jet, f1))
    f3 = jexp_q(jmul_q(s_jet, f2))
    f4 = jexp_q(jmul_q(s_jet, f3))
    return {"s": s_jet, "f1": f1, "f2": f2, "f3": f3, "f4": f4}


def multipoint_siegel_optimization() -> list[dict[str, Any]]:
    """Compute exact parameter count, Siegel height blowup, Schwarz gain, and Philippon ratio
    for multi-point Hermite-Pade interpolation at nodes S <= {0, log 2, log 3, log pi}.

    Evaluates:
    - Target: ^4 pi (n=5 functions (s, f1, f2, f3, f4) or n=4 without s, d=4, k=4)
    - Positive controls: ^3 pi (n=4, d=3, k=3) and ^4 e (n=5, d=3, k=4)
    - Negative control: base_2 (n=4, d=1, k=3)
    """
    log2 = math.log(2.0)
    log3 = math.log(3.0)
    logpi = math.log(math.pi)
    log_tet4_3 = (3 ** 27) * log3  # ~ 8.3776e12
    log_tet3_3 = math.log(3 ** 27)  # ~ 29.6625
    log_tet4_2 = math.log(65536.0)  # ~ 11.0904
    log_tet4_pi = 1.5343e18  # ^3(pi) * log(pi)

    def T3_approx(r: float) -> float:
        # T_3(r) = r * exp(r * exp(r * exp(r))) for moderate r
        return r * math.exp(r * math.exp(r * math.exp(r)))

    results: list[dict[str, Any]] = []

    # Test regimes: (label, n_vars, d_trdeg, k_height, s_eval, use_node3, log_val3, log_val_eval)
    regimes = [
        ("target_tet4_pi_with_log3", 5, 4, 4, logpi, True, log_tet4_3, log_tet4_pi),
        ("target_tet4_pi_no_log3", 5, 4, 4, logpi, False, 0.0, log_tet4_pi),
        ("pos_ctrl_tet3_pi_with_log3", 4, 3, 3, logpi, True, log_tet3_3, math.log(1.34016e18)),
        ("pos_ctrl_tet4_e_with_log3", 5, 3, 4, 1.0, True, log_tet4_3, 3.81427e6),
        ("neg_ctrl_tet3_2_with_log3", 4, 1, 3, log2, True, log_tet3_3, math.log(16.0)),
    ]

    for label, n_vars, d_tr, k_ht, s_eval, use_node3, log_v3, _ in regimes:
        for logD in (4.0, 8.0, 16.0, 100.0):
            D = 10.0 ** logD
            # U ~ D^n / n!
            log_U = n_vars * logD * math.log(10.0) - math.lgamma(n_vars + 1)
            U = math.exp(min(log_U, 700.0)) if log_U < 700.0 else float("inf")

            # Best-case (optimistic) parameter scan over M0 fraction of U
            # Also track realistic Q-linear penalty when M_2 > 1 or M_3 > 1 (deg m in log 2, log 3)
            # Notice: even with M_2 = 1, M_3 = 1 (value-only at log 2, log 3: ZERO log-degree penalty!),
            # node log 3 injects D_iso * log_v3 into the Siegel RHS!
            best_log10_ratio = -1e9
            best_detail: dict[str, Any] = {}

            # Scan M0 as fraction of U in log space: M0 = 10^logM0, with logM0 <= log10(U/2)
            max_log10_M = log_U / math.log(10.0) - 0.301
            for step in range(40):
                log10_M0 = 1.0 + (max_log10_M - 1.0) * step / 39.0
                if log10_M0 < 0:
                    continue
                log_M0 = log10_M0 * math.log(10.0)
                # Optimal radius R satisfies T_{k-1}(R) ~ M0 / (4 * D)
                # i.e. log(M0 / D) sets R ~ log^{(k-1)}(M0 / D)
                ratio_MD = log_M0 - logD * math.log(10.0)
                if ratio_MD <= 1.0:
                    R_opt = 0.5
                    omega = -1.0
                else:
                    # Iterated log for k=4 or k=3
                    val = math.exp(min(ratio_MD, 500.0)) if ratio_MD < 500.0 else ratio_MD
                    # Safe iterated logs directly in log-space:
                    # T_3(R) <= M0/(4D) => R*exp(R*exp(R*exp(R))) <= exp(ratio_MD)/4
                    # Compute exact R by bisection on log(T_{k-1}(R)) = ratio_MD - log(4)
                    target_log = ratio_MD - math.log(4.0)
                    lo_r, hi_r = 0.1, 20.0 if k_ht == 4 else 500.0
                    for _ in range(50):
                        mid = 0.5 * (lo_r + hi_r)
                        try:
                            if k_ht == 4:
                                # log(mid) + mid * exp(mid * exp(mid))
                                lt = math.log(mid) + mid * math.exp(min(700.0, mid * math.exp(min(700.0, mid))))
                            else:
                                # k_ht == 3: log(mid) + mid * exp(mid)
                                lt = math.log(mid) + mid * math.exp(min(700.0, mid))
                        except OverflowError:
                            lt = 1e30
                        if lt < target_log:
                            lo_r = mid
                        else:
                            hi_r = mid
                    R_opt = lo_r
                    omega = math.log(R_opt / s_eval) if R_opt > s_eval else -10.0

                if omega <= 0:
                    continue

                # Siegel height log H ~ M0^2 * log(M0) / (2 * U) + node_3 contribution
                log_gain = log_M0 + math.log(omega)
                log_h_s0 = 2.0 * log_M0 + math.log(max(log_M0, 1.0)) - math.log(2.0) - log_U
                if use_node3:
                    # Compare: (a) M_3 = 1 (value-only at log 3), (b) M_3 = 0.25*M0 (heavy multi-point, optimistic)
                    log_h_n3_val1 = logD * math.log(10.0) + math.log(log_v3) - (log_U - math.log(2.0))
                    log_h_n3_heavy = (log_M0 + math.log(0.25)) + logD * math.log(10.0) + math.log(log_v3) - log_U
                    log_h = max(log_h_s0, log_h_n3_val1)
                    # Note: if heavy multi-point M_3 = 0.25*M0 is used, gain only adds ~1.8 in log10(S)
                    # from |log(pi)-log(3)| = 0.0461, while height increases by log_h_n3_heavy!
                    log_h_heavy = max(log_h_s0, log_h_n3_heavy)
                else:
                    log_h = log_h_s0
                    log_h_heavy = log_h_s0

                # Philippon threshold: D^d * (h + D)
                log_D_val = logD * math.log(10.0)
                log_h_plus_D = max(log_h, log_D_val) + math.log1p(math.exp(-abs(log_h - log_D_val)))
                log_phil = d_tr * log_D_val + log_h_plus_D
                log_h_plus_D_heavy = max(log_h_heavy, log_D_val) + math.log1p(math.exp(-abs(log_h_heavy - log_D_val)))
                log_phil_heavy = d_tr * log_D_val + log_h_plus_D_heavy

                log10_ratio = (log_gain - log_phil) / math.log(10.0)
                if log10_ratio > best_log10_ratio:
                    best_log10_ratio = log10_ratio
                    best_detail = {
                        "regime": label,
                        "log10_D": logD,
                        "n": n_vars,
                        "d": d_tr,
                        "k": k_ht,
                        "opt_log10_M0": round(log10_M0, 2),
                        "R_opt": round(R_opt, 4),
                        "log10_S": round(log_gain / math.log(10.0), 2),
                        "log10_h": round(log_h / math.log(10.0), 2),
                        "log10_Phil": round(log_phil / math.log(10.0), 2),
                        "log10_S_over_Phil": round(log10_ratio, 2),
                        "heavy_M3_log10_S_over_Phil": round((log_gain + math.log(65.0) - log_phil_heavy) / math.log(10.0), 2),
                    }
            if best_detail:
                results.append(best_detail)
    return results


def exact_multipoint_lll_experiments(points: dict[str, tuple[mp.mpf, mp.mpf]]) -> dict[str, Any]:
    """Build exact integer multi-point Siegel/LLL polynomials:
    (A) P(f1, f2, f3) of degree D=2 (U=10) vanishing at {0, log 2, log 3} + 5 derivatives at 0 (M_eq=8).
    (B) P(f1, f2, f3, f4) of degree D=2 (U=15) vanishing at {0, log 2} + 12 derivatives at 0 (M_eq=13).
    Evaluate across all positive and negative controls at DPS precision.
    """
    coeffs0 = exact_tower_taylor_coeffs_at_zero(14)

    # --- Experiment A: (f1, f2, f3), deg <= 2, U = 10 ---
    exps3 = [
        (a, b, c)
        for a in range(3)
        for b in range(3 - a)
        for c in range(3 - a - b)
    ]
    assert len(exps3) == 10

    def poly_jet_at_zero(exps: list[tuple[int, ...]], funcs: list[list[sp.Rational]], order: int) -> list[list[sp.Rational]]:
        n = order + 1

        def mul_q(p: list[sp.Rational], q: list[sp.Rational]) -> list[sp.Rational]:
            out = [sp.Integer(0)] * n
            for i in range(n):
                if p[i] == 0:
                    continue
                for j in range(n - i):
                    out[i + j] += p[i] * q[j]
            return out

        cols = []
        for exp_tup in exps:
            cur = [sp.Integer(1)] + [sp.Integer(0)] * (n - 1)
            for idx, power in enumerate(exp_tup):
                for _ in range(power):
                    cur = mul_q(cur, funcs[idx][:n])
            cols.append(cur)
        return cols  # cols[col_idx][m]

    cols_A0 = poly_jet_at_zero(exps3, [coeffs0["f1"], coeffs0["f2"], coeffs0["f3"]], order=5)
    rows_A: list[list[int]] = []
    # 5 derivatives at s=0 (orders m=0..4, clearing m! so rows are exact integers)
    for m in range(5):
        fact_m = int(sp.factorial(m))
        rows_A.append([int(cols_A0[c][m] * fact_m) for c in range(10)])
    # Node s = log 2: (f1, f2, f3) = (2, 4, 16)
    rows_A.append([(2 ** a) * (4 ** b) * (16 ** c) for (a, b, c) in exps3])
    # Node s = log 3: (f1, f2, f3) = (3, 27, 3^27 = 7625597484987)
    tet3_3 = 3 ** 27
    rows_A.append([(3 ** a) * (27 ** b) * (tet3_3 ** c) for (a, b, c) in exps3])

    mat_A = sp.Matrix(rows_A)
    ns_A = mat_A.nullspace()
    # Turn nullspace basis into integer lattice vectors and LLL-reduce
    int_vecs_A: list[list[int]] = []
    for vec in ns_A:
        lcm_den = 1
        for x in vec:
            lcm_den = sp.ilcm(lcm_den, sp.fraction(x)[1])
        int_vecs_A.append([int(x * lcm_den) for x in vec])
    lll_A = sp.Matrix(int_vecs_A).lll()
    best_A = [int(x) for x in lll_A.row(0)]
    height_A = max(abs(x) for x in best_A)

    # Evaluate P_A(f1(s), f2(s), f3(s)) at all controls
    eval_A: dict[str, str] = {}
    for label, (b, alpha) in points.items():
        s0 = mp.log(b)
        f1, f2, f3, _ = tower_values_mp(s0)
        val = mp.mpc(0)
        for coeff, (a, b_e, c_e) in zip(best_A, exps3):
            if coeff:
                val += coeff * (f1 ** a) * (f2 ** b_e) * (f3 ** c_e)
        eval_A[label] = fmt(abs(val), 8)
    for node_name, s_node in [("node_0", mp.mpf(0)), ("node_log2", mp.log(2)), ("node_log3", mp.log(3))]:
        f1, f2, f3, _ = tower_values_mp(s_node)
        val = sum(c * (f1 ** a) * (f2 ** b_e) * (f3 ** c_e) for c, (a, b_e, c_e) in zip(best_A, exps3))
        eval_A[node_name] = fmt(abs(val), 8)

    # --- Experiment B: (f1, f2, f3, f4), deg <= 2, U = 15 ---
    exps4 = [
        (a, b, c, d)
        for a in range(3)
        for b in range(3 - a)
        for c in range(3 - a - b)
        for d in range(3 - a - b - c)
    ]
    assert len(exps4) == 15
    cols_B0 = poly_jet_at_zero(exps4, [coeffs0["f1"], coeffs0["f2"], coeffs0["f3"], coeffs0["f4"]], order=12)
    rows_B: list[list[int]] = []
    # 12 equations at s=0 (m=0..11) + 1 equation at s=log 2 (2, 4, 16, 65536) = 13 eqs in 15 vars
    for m in range(12):
        fact_m = int(sp.factorial(m))
        rows_B.append([int(cols_B0[c][m] * fact_m) for c in range(15)])
    rows_B.append([(2 ** a) * (4 ** b) * (16 ** c) * (65536 ** d) for (a, b, c, d) in exps4])

    mat_B = sp.Matrix(rows_B)
    ns_B = mat_B.nullspace()
    int_vecs_B: list[list[int]] = []
    for vec in ns_B:
        lcm_den = 1
        for x in vec:
            lcm_den = sp.ilcm(lcm_den, sp.fraction(x)[1])
        int_vecs_B.append([int(x * lcm_den) for x in vec])
    lll_B = sp.Matrix(int_vecs_B).lll()
    best_B = [int(x) for x in lll_B.row(0)]
    height_B = max(abs(x) for x in best_B)

    eval_B: dict[str, str] = {}
    for label, (b, alpha) in points.items():
        s0 = mp.log(b)
        f1, f2, f3, f4 = tower_values_mp(s0)
        val = mp.mpc(0)
        for coeff, (a, b_e, c_e, d_e) in zip(best_B, exps4):
            if coeff:
                val += coeff * (f1 ** a) * (f2 ** b_e) * (f3 ** c_e) * (f4 ** d_e)
        eval_B[label] = fmt(mp.log10(abs(val)) if abs(val) > 0 else mp.mpf("-inf"), 8)
    for node_name, s_node in [("node_0", mp.mpf(0)), ("node_log2", mp.log(2))]:
        f1, f2, f3, f4 = tower_values_mp(s_node)
        val = sum(c * (f1 ** a) * (f2 ** b_e) * (f3 ** c_e) * (f4 ** d_e) for c, (a, b_e, c_e, d_e) in zip(best_B, exps4))
        eval_B[node_name] = fmt(mp.log10(abs(val)) if abs(val) > 0 else mp.mpf("-inf"), 8)

    # --- Experiment C: Lagrange multi-point error on f3, f4 at {0, log 2, log 3, 1} ---
    nodes = [mp.mpf(0), mp.log(2), mp.mpf(1), mp.log(3)]
    vals_f3 = [tower_values_mp(z)[2] for z in nodes]
    vals_f4 = [tower_values_mp(z)[3] for z in nodes]

    def lagrange_eval(x: mp.mpf, xs: list[mp.mpf], ys: list[mp.mpc]) -> mp.mpc:
        tot = mp.mpc(0)
        for i, (xi, yi) in enumerate(zip(xs, ys)):
            num = mp.mpc(1)
            den = mp.mpc(1)
            for j, xj in enumerate(xs):
                if i != j:
                    num *= (x - xj)
                    den *= (xi - xj)
            tot += yi * num / den
        return tot

    lag_errors: dict[str, dict[str, str]] = {}
    for label, (b, _) in points.items():
        s0 = mp.log(b)
        _, _, f3, f4 = tower_values_mp(s0)
        l3 = lagrange_eval(s0, nodes, vals_f3)
        l4 = lagrange_eval(s0, nodes, vals_f4)
        lag_errors[label] = {
            "log10_err_f3": fmt(mp.log10(abs(f3 - l3) + mp.mpf("1e-120")), 6),
            "log10_err_f4": fmt(mp.log10(abs(f4 - l4) + mp.mpf("1e-120")), 6),
        }

    return {
        "exp_A_f123_height": height_A,
        "exp_A_log10_H": round(math.log10(height_A), 3),
        "exp_A_evals": eval_A,
        "exp_B_f1234_log10_H": round(math.log10(height_B), 3),
        "exp_B_evals_log10": eval_B,
        "exp_C_lagrange_errors": lag_errors,
    }


# ===========================================================================
# IDEA 2: Differential-Algebraic / Pfaffian Resultant & Pade-Hermite P/Q
# ===========================================================================

def verify_tower_diff_ring_sympy() -> dict[str, Any]:
    """Symbolically verify D(f_k) = f_k * (f_{k-1} + s * D(f_{k-1})) on Q[s, f1..f4]
    and compute the exact polynomial multipliers P_k = D(f_k)/f_k."""
    s, f1, f2, f3, f4 = sp.symbols("s f1 f2 f3 f4")
    f0 = sp.Integer(1)
    d0 = sp.Integer(0)
    d1 = f1 * (f0 + s * d0)
    d2 = f2 * (f1 + s * d1)
    d3 = f3 * (f2 + s * d2)
    d4 = f4 * (f3 + s * d3)

    # Verify numerically against mpmath jet derivatives at s0 = log(pi)
    s0 = mp.log(mp.pi)
    jets = tower_jets_mp(s0, order=2)
    subs = {
        s: s0,
        f1: jets["f1"][0],
        f2: jets["f2"][0],
        f3: jets["f3"][0],
        f4: jets["f4"][0],
    }
    rel_errs = {}
    for name, expr, jet_val in [
        ("f1", d1, jets["f1"][1]),
        ("f2", d2, jets["f2"][1]),
        ("f3", d3, jets["f3"][1]),
        ("f4", d4, jets["f4"][1]),
    ]:
        val = mp.mpc(complex(expr.evalf(60, subs={k: complex(v) for k, v in subs.items()})))
        # High-precision evaluation directly via lambdify-free polynomial eval
        # Compute directly in mpmath:
        df1 = jets["f1"][0]
        df2 = jets["f2"][0] * (jets["f1"][0] + s0 * df1)
        df3 = jets["f3"][0] * (jets["f2"][0] + s0 * df2)
        df4 = jets["f4"][0] * (jets["f3"][0] + s0 * df3)
        mp_d = {"f1": df1, "f2": df2, "f3": df3, "f4": df4}[name]
        rel_errs[name] = fmt(abs(mp_d - jet_val) / abs(jet_val), 4)

    return {
        "P1": str(sp.factor(d1 / f1)),
        "P2": str(sp.factor(d2 / f2)),
        "P3": str(sp.expand(d3 / f3)),
        "P4": str(sp.expand(d4 / f4)),
        "rel_errs_at_log_pi": rel_errs,
    }


def pade_univariate_tower_probe(points: dict[str, tuple[mp.mpf, mp.mpf]]) -> list[dict[str, Any]]:
    """Compute exact univariate diagonal Pade approximants [L/L]_{f_k}(s) at s=0
    in exact SymPy Rationals for k=2, 3, 4 and L=2, 3, 4, 5, 6.
    Measures coefficient log-height, minimum pole modulus in C, and errors at controls.
    """
    coeffs = exact_tower_taylor_coeffs_at_zero(14)
    out: list[dict[str, Any]] = []

    for k in (2, 3, 4):
        c_list = coeffs[f"f{k}"]
        for L in (2, 4, 6):
            # Solve sum_{j=0}^L q_j c_{m-j} = 0 for m = L+1 .. 2L (q_0 = 1)
            M_rows = []
            rhs = []
            for m in range(L + 1, 2 * L + 1):
                row = [c_list[m - j] for j in range(1, L + 1)]
                M_rows.append(row)
                rhs.append(-c_list[m])
            q_tail = sp.Matrix(M_rows).LUsolve(sp.Matrix(rhs))
            q_poly_coeffs = [sp.Integer(1)] + [q_tail[j] for j in range(L)]
            p_poly_coeffs = []
            for m in range(L + 1):
                pm = sum(q_poly_coeffs[j] * c_list[m - j] for j in range(m + 1))
                p_poly_coeffs.append(pm)

            # Clear common denominator to measure integer height
            lcm_den = 1
            for val in q_poly_coeffs + p_poly_coeffs:
                lcm_den = sp.ilcm(lcm_den, sp.fraction(val)[1])
            q_ints = [int(val * lcm_den) for val in q_poly_coeffs]
            p_ints = [int(val * lcm_den) for val in p_poly_coeffs]
            H = max(max(abs(x) for x in q_ints), max(abs(x) for x in p_ints))

            # Pole locations of Q(s) = sum q_j s^j in C
            q_mp = [mp.mpf(x) for x in reversed(q_ints)]
            roots = mp.polyroots(q_mp)
            min_pole = min(abs(r) for r in roots)

            # Evaluate P(s)/Q(s) error at log(2), log(t_10), 1, log(pi)
            def eval_poly(cs: list[int], z: mp.mpf) -> mp.mpf:
                acc = mp.mpf(0)
                for pwr, cc in enumerate(cs):
                    acc += mp.mpf(cc) * (z ** pwr)
                return acc

            errs = {}
            for lbl in ("base_2", "t_10", "e_standard", "pi_standard"):
                b_val, _ = points[lbl]
                s_val = mp.log(b_val)
                fk_true = tower_values_mp(s_val)[k - 1]
                q_val = eval_poly(q_ints, s_val)
                p_val = eval_poly(p_ints, s_val)
                approx = p_val / q_val
                rel_err = abs(fk_true - approx) / abs(fk_true)
                errs[lbl] = fmt(rel_err, 5)

            out.append({
                "k": k,
                "pade_type": f"[{L}/{L}]",
                "M_order": 2 * L + 1,
                "log_H": round(math.log(H), 3),
                "min_pole_radius": fmt(min_pole, 6),
                "poles_inside_log_pi": sum(1 for r in roots if abs(r) < mp.log(mp.pi)),
                "rel_errs": errs,
            })
    return out


def pade_tower_ring_and_resultant_probe(points: dict[str, tuple[mp.mpf, mp.mpf]]) -> dict[str, Any]:
    """Test:
    (1) Tower-ring Pade approximant P(s, f1, f2, f3) / Q(s, f1, f2, f3) ~ f4(s)
        with deg(P), deg(Q) <= 1 (U = 5+5 = 10, M_0 = 9), comparing height, |Q(s0)|,
        and linearized |P - Q*f4| vs quotient |f4 - P/Q|.
    (2) Pfaffian differential resultant Res_{f_4}(P, DP) on a D=1 (and D=2)
        tower polynomial P(s, f1, f2, f3, f4) at s=0.
    """
    coeffs0 = exact_tower_taylor_coeffs_at_zero(20)
    n_ord = 18

    def mul_q(a: list[sp.Rational], b: list[sp.Rational]) -> list[sp.Rational]:
        out = [sp.Integer(0)] * (n_ord + 1)
        for i in range(n_ord + 1):
            if a[i] == 0:
                continue
            for j in range(n_ord + 1 - i):
                out[i + j] += a[i] * b[j]
        return out

    # --- Part (1): Degree-1 tower-ring Pade: P(s,f1,f2,f3) - Q(s,f1,f2,f3)*f4 = O(s^9) ---
    basis_pq = [
        [sp.Integer(1)] + [sp.Integer(0)] * n_ord,
        coeffs0["s"][: n_ord + 1],
        coeffs0["f1"][: n_ord + 1],
        coeffs0["f2"][: n_ord + 1],
        coeffs0["f3"][: n_ord + 1],
    ]
    f4_jet = coeffs0["f4"][: n_ord + 1]
    neg_q_basis = [[-x for x in mul_q(b, f4_jet)] for b in basis_pq]
    all_cols = basis_pq + neg_q_basis  # 10 columns

    rows_pq = []
    for m in range(9):
        fact_m = int(sp.factorial(m))
        rows_pq.append([int(all_cols[c][m] * fact_m) for c in range(10)])
    ns_pq = sp.Matrix(rows_pq).nullspace()
    vec = ns_pq[0]
    lcm_d = 1
    for x in vec:
        lcm_d = sp.ilcm(lcm_d, sp.fraction(x)[1])
    pq_ints = [int(x * lcm_d) for x in vec]
    p_c = pq_ints[:5]
    q_c = pq_ints[5:]

    # Leading Taylor remainder order at s=0
    rem_order = None
    rem_coeff = sp.Integer(0)
    for m in range(9, n_ord + 1):
        val = sum(pq_ints[c] * all_cols[c][m] for c in range(10))
        if val != 0:
            rem_order = m
            rem_coeff = val
            break

    pade_ring_evals = {}
    for label, (b, _) in points.items():
        s0 = mp.log(b)
        f1, f2, f3, f4 = tower_values_mp(s0)
        coords = [mp.mpf(1), s0, mp.re(f1), mp.re(f2), mp.re(f3)]
        pv = sum(mp.mpf(c) * v for c, v in zip(p_c, coords))
        qv = sum(mp.mpf(c) * v for c, v in zip(q_c, coords))
        lin_err = abs(pv - qv * mp.re(f4))
        quot_err = abs(mp.re(f4) - pv / qv) if qv != 0 else mp.mpf("inf")
        pade_ring_evals[label] = {
            "Q": fmt(qv, 6),
            "log10_lin_err": fmt(mp.log10(lin_err), 6),
            "log10_quot_err": fmt(mp.log10(quot_err), 6),
        }

    # --- Part (2): Pfaffian Differential Resultant Res_{f4}(P, DP) ---
    # Build deg-2 polynomial P(s, f1, f2, f3, f4) with M=3 (actually let's use
    # deg-2 in (s, f1, f2, f3, f4) has U = C(7,5) = 21 monomials, M_0 = 19 equations -> 2D nullspace!)
    exps5 = [
        (e0, e1, e2, e3, e4)
        for e0 in range(3)
        for e1 in range(3 - e0)
        for e2 in range(3 - e0 - e1)
        for e3 in range(3 - e0 - e1 - e2)
        for e4 in range(3 - e0 - e1 - e2 - e3)
    ]
    assert len(exps5) == 21
    f_jets = [coeffs0["s"][: n_ord + 1], coeffs0["f1"][: n_ord + 1], coeffs0["f2"][: n_ord + 1],
              coeffs0["f3"][: n_ord + 1], coeffs0["f4"][: n_ord + 1]]
    cols_5 = []
    for tup in exps5:
        cur = [sp.Integer(1)] + [sp.Integer(0)] * n_ord
        for idx, pwr in enumerate(tup):
            for _ in range(pwr):
                cur = mul_q(cur, f_jets[idx])
        cols_5.append(cur)

    rows_5 = []
    for m in range(19):
        fact_m = int(sp.factorial(m))
        rows_5.append([int(cols_5[c][m] * fact_m) for c in range(21)])
    ns_5 = sp.Matrix(rows_5).nullspace()
    vecs_5 = []
    for v in ns_5:
        ld = 1
        for x in v:
            ld = sp.ilcm(ld, sp.fraction(x)[1])
        vecs_5.append([int(x * ld) for x in v])
    lll_5 = sp.Matrix(vecs_5).lll()
    p5_coeffs = [int(x) for x in lll_5.row(0)]

    s, f1, f2, f3, f4 = sp.symbols("s f1 f2 f3 f4")
    P_sym = sp.Integer(0)
    for coeff, (e0, e1, e2, e3, e4) in zip(p5_coeffs, exps5):
        if coeff:
            P_sym += coeff * (s ** e0) * (f1 ** e1) * (f2 ** e2) * (f3 ** e3) * (f4 ** e4)

    d1_sym = f1
    d2_sym = f2 * (f1 + s * d1_sym)
    d3_sym = f3 * (f2 + s * d2_sym)
    d4_sym = f4 * (f3 + s * d3_sym)
    DP_sym = sp.expand(
        sp.diff(P_sym, s)
        + sp.diff(P_sym, f1) * d1_sym
        + sp.diff(P_sym, f2) * d2_sym
        + sp.diff(P_sym, f3) * d3_sym
        + sp.diff(P_sym, f4) * d4_sym
    )

    # Sylvester resultant eliminating f4
    Res4 = sp.expand(sp.resultant(sp.Poly(P_sym, f4), sp.Poly(DP_sym, f4)))
    Res4_poly = sp.Poly(Res4, s, f1, f2, f3)
    res_max_coeff = max(abs(int(c)) for c in Res4_poly.coeffs())

    # Check vanishing order of Res4 at s=0 via exact rational Taylor-jet evaluation (fast)
    max_res_ord = 45
    coeffs_res = exact_tower_taylor_coeffs_at_zero(max_res_ord)
    n_res_ord = max_res_ord + 1

    def jmul_res(a: list[sp.Rational], b: list[sp.Rational]) -> list[sp.Rational]:
        out = [sp.Integer(0)] * n_res_ord
        for i in range(n_res_ord):
            if a[i] == 0:
                continue
            for j in range(n_res_ord - i):
                out[i + j] += a[i] * b[j]
        return out

    def jpow_res(base: list[sp.Rational], p: int) -> list[sp.Rational]:
        if p == 0:
            return [sp.Integer(1)] + [sp.Integer(0)] * max_res_ord
        res_p = [sp.Integer(1)] + [sp.Integer(0)] * max_res_ord
        cur = base
        while p > 0:
            if p & 1:
                res_p = jmul_res(res_p, cur)
            p >>= 1
            if p:
                cur = jmul_res(cur, cur)
        return res_p

    max_e = [max(m[i] for m, _ in Res4_poly.terms()) for i in range(4)]
    s_pows = [jpow_res(coeffs_res["s"], e) for e in range(max_e[0] + 1)]
    f1_pows = [jpow_res(coeffs_res["f1"], e) for e in range(max_e[1] + 1)]
    f2_pows = [jpow_res(coeffs_res["f2"], e) for e in range(max_e[2] + 1)]
    f3_pows = [jpow_res(coeffs_res["f3"], e) for e in range(max_e[3] + 1)]

    res_jet = [sp.Integer(0)] * n_res_ord
    for (e0, e1, e2, e3), cc in Res4_poly.terms():
        c_int = int(cc)
        term = jmul_res(jmul_res(s_pows[e0], f1_pows[e1]), jmul_res(f2_pows[e2], f3_pows[e3]))
        for idx_m in range(n_res_ord):
            res_jet[idx_m] += c_int * term[idx_m]

    res_ord_0 = None
    for pw in range(n_res_ord):
        if res_jet[pw] != 0:
            res_ord_0 = pw
            break

    # Evaluate P(s0), DP(s0), and Res4(s0) numerically across controls
    # Build fast evaluator for Res4 polynomial
    res_terms = [(monom, int(c)) for monom, c in Res4_poly.terms()]
    res_evals = {}
    for label, (b, _) in points.items():
        s0 = mp.log(b)
        fv1, fv2, fv3, fv4 = tower_values_mp(s0)
        sv, v1, v2, v3, v4 = s0, mp.re(fv1), mp.re(fv2), mp.re(fv3), mp.re(fv4)
        pval = mp.mpf(0)
        for coeff, (e0, e1, e2, e3, e4) in zip(p5_coeffs, exps5):
            if coeff:
                pval += coeff * (sv ** e0) * (v1 ** e1) * (v2 ** e2) * (v3 ** e3) * (v4 ** e4)
        rval = mp.mpf(0)
        for (e0, e1, e2, e3), cc in res_terms:
            rval += cc * (sv ** e0) * (v1 ** e1) * (v2 ** e2) * (v3 ** e3)
        res_evals[label] = {
            "log10_abs_P": fmt(mp.log10(abs(pval)), 6),
            "log10_abs_Res4": fmt(mp.log10(abs(rval)), 6),
        }

    return {
        "pade_ring_P_coeffs": p_c,
        "pade_ring_Q_coeffs": q_c,
        "pade_ring_H": max(abs(x) for x in pq_ints),
        "pade_ring_rem_order": rem_order,
        "pade_ring_rem_coeff": str(rem_coeff),
        "pade_ring_evals": pade_ring_evals,
        "P5_deg": 2,
        "P5_log_H": round(math.log(max(abs(x) for x in p5_coeffs)), 3),
        "Res4_total_deg": Res4_poly.total_degree(),
        "Res4_num_terms": len(res_terms),
        "Res4_log_H": round(math.log(res_max_coeff), 3),
        "Res4_vanishing_order_at_0": res_ord_0,
        "Res4_evals": res_evals,
    }


# ===========================================================================
# IDEA 3 (Wild-Card): Coupled (2*pi*i, i*alpha*b) Shift-Tower Casoratian,
#                     Monodromy Defects & Carleman Half-Plane Integral
# ===========================================================================

def wildcard_shift_monodromy_probe(b: mp.mpf, alpha: mp.mpf) -> dict[str, Any]:
    """Evaluate:
    1) 2*pi*i monodromy defects M_k(b) - 1 = exp(2*pi*i * f_{k-1}(log b)) - 1 for k=2,3,4
    2) Column-normalized 4x4 Nonlinear Shift Casoratian C_4(b, alpha) of
       (f1, f2_norm, L3_norm, g_alpha) at s_r = s0 + r * i*alpha*b (r = 0..3),
       where L3(s) = s*f2(s) = log f3(s) and g_alpha(s) = exp(i*alpha*e^s).
       Note: at (pi, 1), (t_10, pi/t_10), and (4, pi/4), i*alpha*b = i*pi, so f1 flips sign
       alternatingly (+b, -b, +b, -b) and g_alpha = (-1, -1, -1, -1)!
    """
    s0 = mp.mpc(mp.log(b))
    f1_0, f2_0, f3_0, _ = tower_values_mp(s0)
    # Monodromy defects M_k - 1 = exp(2*pi*i * f_{k-1}) - 1 (computed via mod 1 to avoid huge trig args)
    m2_def = abs(mp.exp(mp.mpc(0, 2) * mp.pi * mp.frac(mp.re(f1_0))) - 1)
    m3_def = abs(mp.exp(mp.mpc(0, 2) * mp.pi * mp.frac(mp.re(f2_0))) - 1)
    if abs(f3_0) < mp.mpf(10) ** (DPS - 20):
        m4_def = abs(mp.exp(mp.mpc(0, 2) * mp.pi * mp.frac(mp.re(f3_0))) - 1)
    else:
        m4_def = mp.mpf("nan")

    # 4x4 Nonlinear Shift Casoratian at s_r = s0 + r * i * alpha * b (r = 0..3)
    # using (f1, f2_norm, L3_norm, g_alpha) which never overflows mpz across any control.
    step = mp.mpc(0, alpha * b)
    mat = []
    for r in range(4):
        sr = s0 + r * step
        f1_r = mp.exp(sr)
        f2_r = mp.exp(sr * f1_r)
        f2_norm = mp.exp(sr * f1_r - s0 * f1_0)
        L3_norm = (sr * f2_r) / (s0 * f2_0)
        g_r = mp.exp(mp.mpc(0, alpha) * f1_r)
        mat.append([f1_r, f2_norm, L3_norm, g_r])

    # Column-scale so condition number stays O(1) while preserving exact zero/nonzero status
    col_scales = [max(abs(mat[r][c]) for r in range(4)) or mp.mpf(1) for c in range(4)]
    mat_scaled = [[mat[r][c] / col_scales[c] for c in range(4)] for r in range(4)]
    det_scaled = mp.det(mp.matrix(mat_scaled))
    log10_abs_C4 = (
        mp.log10(abs(det_scaled)) + sum(mp.log10(s_c) for s_c in col_scales)
        if abs(det_scaled) > 0
        else mp.mpf("-inf")
    )

    # Also test 3x3 tower-only shift Casoratian of (f1, f2_norm, L3_norm) at r=0..2
    mat3_scaled = [row[:3] for row in mat_scaled[:3]]
    det3_scaled = mp.det(mp.matrix(mat3_scaled))
    log10_abs_C3 = (
        mp.log10(abs(det3_scaled)) + sum(mp.log10(s_c) for s_c in col_scales[:3])
        if abs(det3_scaled) > 0
        else mp.mpf("-inf")
    )

    # Cross-ratio invariant of (f2_norm(s0), f2_norm(s1), f2_norm(s2), f2_norm(s3))
    v = [mat[r][1] for r in range(4)]
    cross_ratio = ((v[0] - v[2]) * (v[1] - v[3])) / ((v[0] - v[3]) * (v[1] - v[2]))

    return {
        "m2_def": m2_def,
        "m3_def": m3_def,
        "m4_def": m4_def,
        "log10_C3": log10_abs_C3,
        "log10_C4": log10_abs_C4,
        "abs_cross_ratio": abs(cross_ratio),
        "g0_plus_1": abs(mat[0][3] + 1),
    }


def carleman_vertical_integral(rx: mp.mpf, Y_vals: list[int]) -> dict[int, dict[str, str]]:
    """Compute truncated Carleman boundary integral
       I_k(Y; R_x) = (1/pi) * int_{-Y}^{Y} log^+|f_k(R_x + i*y)| / (1 + y^2) dy
    for k = 2, 3, 4 on the vertical line Re(s) = R_x, using overflow-safe log-space
    evaluation for f4 when Re(s * f2(s)) is large.
    """
    out: dict[int, dict[str, str]] = {}
    for Y in Y_vals:
        n_pts = 120
        dy = mp.mpf(2 * Y) / n_pts
        sums = {2: mp.mpf(0), 3: mp.mpf(0)}
        max_log10_l4 = mp.mpf("-inf")
        for j in range(n_pts):
            y = -mp.mpf(Y) + (j + mp.mpf("0.5")) * dy
            s = mp.mpc(rx, y)
            f1 = mp.exp(s)
            l2 = mp.re(s * f1)
            f2 = mp.exp(s * f1)
            z3 = s * f2
            l3 = mp.re(z3)
            w = dy / (mp.pi * (1 + y * y))
            if l2 > 0:
                sums[2] += w * l2
            if l3 > 0:
                sums[3] += w * l3
            # For l4 = Re(s * exp(z3)), log10(|s| * exp(l3)) = log10|s| + l3 / log(10)
            # whenever cos(arg(s) + Im(z3)) > 0; report exact peak log10(|s * f3|)
            peak_log10 = mp.log10(abs(s)) + l3 / mp.log(10)
            if peak_log10 > max_log10_l4:
                max_log10_l4 = peak_log10
        out[Y] = {
            "I2": fmt(sums[2], 5),
            "log10_I3": fmt(mp.log10(sums[3]) if sums[3] > 0 else mp.mpf("-inf"), 5),
            "peak_log10_logf4": fmt(max_log10_l4, 5),
        }
    return out


def main() -> None:
    t_start = time.time()
    with mp.workdps(DPS):
        points = build_control_points(DPS)

        print("=" * 80)
        print("IDEA 1: MULTI-POINT INTERPOLATION AT {0, 1, log 2, log 3, log pi}")
        print("=" * 80)
        print("--- 1A. Node Arithmetic Inventory ---")
        for lbl, s_nd in [
            ("s=0", mp.mpf(0)),
            ("s=log 2", mp.log(2)),
            ("s=log 3", mp.log(3)),
            ("s=1 (log e)", mp.mpf(1)),
            ("s=log pi", mp.log(mp.pi)),
            ("s=log t_2", mp.log(points["t_2"][0])),
            ("s=log t_10", mp.log(points["t_10"][0])),
        ]:
            f1, f2, f3, f4 = tower_values_mp(s_nd)
            g = mp.exp(mp.mpc(0, 1) * f1)
            print(
                f"  {lbl:12s} | f1={fmt(f1, 6):>10s} | f2={fmt(f2, 6):>12s} | "
                f"log10(f3)={fmt(mp.log10(f3), 6):>9s} | log10(f4)={fmt(mp.log10(f4), 8):>14s} | "
                f"g=exp(i*f1)={fmt(g, 5)}"
            )

        print("\n--- 1B. Siegel / Hermite-Pade Parameter Count vs Height Blowup vs Philippon ---")
        opt_rows = multipoint_siegel_optimization()
        for row in opt_rows:
            print(
                f"  {row['regime']:28s} | D=1e{int(row['log10_D']):<3d} | "
                f"opt_M0=1e{row['opt_log10_M0']:<6.2f} | R={row['R_opt']:<7.4f} | "
                f"log10(S)={row['log10_S']:<6.2f} | log10(h)={row['log10_h']:<6.2f} | "
                f"log10(Phil)={row['log10_Phil']:<7.2f} | val1_S/Phil={row['log10_S_over_Phil']:+8.2f} | "
                f"heavyM3_S/Phil={row['heavy_M3_log10_S_over_Phil']:+8.2f}"
            )

        print("\n--- 1C. Exact Integer Multi-Point Siegel/LLL & Lagrange Experiments ---")
        exp1_res = exact_multipoint_lll_experiments(points)
        print(f"  Exp A (f1,f2,f3 deg<=2, U=10, M_0=5 + {{log2, log3}}, M_eq=8): H={exp1_res['exp_A_f123_height']} (log10 H = {exp1_res['exp_A_log10_H']})")
        for k, v in exp1_res["exp_A_evals"].items():
            print(f"    {k:14s}: |P_A| = {v}")
        print(f"  Exp B (f1,f2,f3,f4 deg<=2, U=15, M_0=12 + {{log2}}, M_eq=13): log10 H = {exp1_res['exp_B_f1234_log10_H']}")
        for k, v in exp1_res["exp_B_evals_log10"].items():
            print(f"    {k:14s}: log10|P_B| = {v}")
        print("  Exp C (Lagrange interpolant on {0, log 2, 1, log 3}):")
        for k, d_err in exp1_res["exp_C_lagrange_errors"].items():
            print(f"    {k:14s}: log10|err_f3|={d_err['log10_err_f3']:>10s} | log10|err_f4|={d_err['log10_err_f4']:>12s}")

        print("\n" + "=" * 80)
        print("IDEA 2: PFAFFIAN DIFFERENTIAL RESULTANT & PADE-HERMITE P/Q IN TOWER RING")
        print("=" * 80)
        print("--- 2A. Exact Tower Differential Ring Verification ---")
        ring_info = verify_tower_diff_ring_sympy()
        for k in ("P1", "P2", "P3", "P4"):
            print(f"  D(f_{k[1:]})/f_{k[1:]} = {ring_info[k]}")
        print(f"  120-dps jet match rel errors at s=log(pi): {ring_info['rel_errs_at_log_pi']}")

        print("\n--- 2B. Exact Univariate Pade [L/L]_{f_k}(s) at s=0 ---")
        pade_rows = pade_univariate_tower_probe(points)
        for pr in pade_rows:
            print(
                f"  f_{pr['k']} {pr['pade_type']:5s} (M={pr['M_order']:2d}) | log(H)={pr['log_H']:7.3f} | "
                f"min_pole={pr['min_pole_radius']:>10s} (in<log_pi: {pr['poles_inside_log_pi']}) | "
                f"rel_err(pi)={pr['rel_errs']['pi_standard']} | rel_err(t10)={pr['rel_errs']['t_10']}"
            )

        print("\n--- 2C. Tower-Ring Pade P/Q ~ f4 & Pfaffian Resultant Res_{f4}(P, DP) ---")
        p2c = pade_tower_ring_and_resultant_probe(points)
        print(f"  Deg-1 Tower Pade P/Q ~ f4 (M=9): P={p2c['pade_ring_P_coeffs']}, Q={p2c['pade_ring_Q_coeffs']}")
        print(f"  H={p2c['pade_ring_H']}, remainder order={p2c['pade_ring_rem_order']}, coeff={p2c['pade_ring_rem_coeff']}")
        for lbl, ev in p2c["pade_ring_evals"].items():
            print(
                f"    {lbl:14s}: Q={ev['Q']:>12s} | log10|P-Q*f4|={ev['log10_lin_err']:>10s} | "
                f"log10|f4-P/Q|={ev['log10_quot_err']:>10s}"
            )
        print(
            f"  Pfaffian Resultant Res_{{f4}}(P_5, DP_5) for deg-2 P_5 (log H={p2c['P5_log_H']}, M_0=19): "
            f"total_deg={p2c['Res4_total_deg']}, terms={p2c['Res4_num_terms']}, "
            f"log H(Res4)={p2c['Res4_log_H']}, ord_0(Res4)={p2c['Res4_vanishing_order_at_0']}"
        )
        for lbl, ev in p2c["Res4_evals"].items():
            print(f"    {lbl:14s}: log10|P_5|={ev['log10_abs_P']:>12s} | log10|Res_4|={ev['log10_abs_Res4']:>12s}")

        print("\n" + "=" * 80)
        print("IDEA 3 (WILD-CARD): SHIFT-TOWER CASORATIAN, MONODROMY & CARLEMAN WALL")
        print("=" * 80)
        print("--- 3A. Coupled (2*pi*i, i*alpha*b) Shift Casoratian & Monodromy ---")
        for lbl, (b, alpha) in points.items():
            wc = wildcard_shift_monodromy_probe(b, alpha)
            print(
                f"  {lbl:14s} | |M2-1|={fmt(wc['m2_def'], 5):>11s} | |M3-1|={fmt(wc['m3_def'], 5):>11s} | "
                f"|M4-1|={fmt(wc['m4_def'], 5):>11s} | |g0+1|={fmt(wc['g0_plus_1'], 5):>11s} | "
                f"log10|C3|={fmt(wc['log10_C3'], 6):>10s} | log10|C4|={fmt(wc['log10_C4'], 6):>10s} | "
                f"|CR|={fmt(wc['abs_cross_ratio'], 6):>10s}"
            )

        print("\n--- 3B. Vertical-Line Carleman Boundary Integral I_k(Y; R_x) ---")
        for lbl, rx in [("log 2", mp.log(2)), ("log t_10", mp.log(points["t_10"][0])), ("1 (e)", mp.mpf(1)), ("log pi", mp.log(mp.pi))]:
            c_res = carleman_vertical_integral(rx, [2, 4, 8, 16])
            row_str = " | ".join(
                f"Y={Y}: I2={d['I2']}, log10(I3)={d['log10_I3']}, peak_log10(|log f4|)={d['peak_log10_logf4']}"
                for Y, d in c_res.items()
            )
            print(f"  Re(s)={lbl:9s} | {row_str}")

        print("\n--- Decoy Filter Checks (evaluate_python_decoy_probe, dps=80) ---")
        def pred_multipoint_log3_small(b: mp.mpf, alpha: mp.mpf) -> bool:
            # Does P_A(f1, f2, f3) vanish or stay tiny? No, only at 0, log2, log3.
            s0 = mp.log(b)
            f1, f2, f3, _ = tower_values_mp(s0)
            return abs(f3) < 1

        def pred_monodromy_m2_zero(b: mp.mpf, alpha: mp.mpf) -> bool:
            # Holds at integers 2, 3, 4, fails at pi and t_N
            return wildcard_shift_monodromy_probe(b, alpha)["m2_def"] < mp.mpf("1e-20")

        def pred_euler_g_minus_one_and_m2_nonzero(b: mp.mpf, alpha: mp.mpf) -> bool:
            wc = wildcard_shift_monodromy_probe(b, alpha)
            return wc["g0_plus_1"] < mp.mpf("1e-20") and wc["m2_def"] > mp.mpf("1e-10")

        for name, fn in [
            ("multipoint_f3_lt_1", pred_multipoint_log3_small),
            ("monodromy_m2_zero", pred_monodromy_m2_zero),
            ("euler_and_nonint_b", pred_euler_g_minus_one_and_m2_nonzero),
        ]:
            res_p = evaluate_python_decoy_probe(fn, dps=80)
            print(
                f"  {name:24s} -> bucket={res_p['bucket']}, score={res_p['score']}, "
                f"decoys_broken={res_p['decoys_broken']}, holds_at_pi={res_p['holds_at_pi']}, "
                f"controls_passed={res_p['controls_passed']}"
            )

    print(f"\nElapsed: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()
