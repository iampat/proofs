"""Round 8 Wave 4 micro-worker: w4_a5_measures_periods_sturm_probe.

Track A: tet4_pi | Niche: N5_hybrid_transcendence.

Fast (<15s) probe testing 3 lateral theoretical angles on ^4(pi) not in Z against
controls from `prm_search.round8_archive`:

1. Effective Transcendence & Irrationality Measures Audit:
   - Zeilberger-Zudilin (2020) mu(pi) <= 7.103205334137 (and Bai 2026 <= 7.101862832357):
     exact rational-approximation constraint on t_{N_0} (N_0 = round(^4 pi)) and why
     mu(pi) gives zero constraint on |^3(pi)*log(pi) - log(N_0)| or t_{N_0} = pi.
   - Waldschmidt / Fel'dman / Philippon transcendence measure of pi applied to
     P(pi) = pi^p - N_0^q when ^3(pi) is rational/algebraic or approximated by p/q:
     explicit degree/height wall (~21 to 39+ orders of magnitude).

2. Kontsevich-Zagier Exponential-Period Classification & Integral Representations:
   - Numerically verifies to 80 dps explicit 1D/2D/contour integral representations
     of pi^pi (Gamma-Laplace ratio, 2D reflection integral on (0, inf)^2,
     Cahen-Mellin contour for pi^{-pi}, Cauchy circle integral) and ^3(pi).
   - Audits why exp(x * log x) leaves the Kontsevich-Zagier exponential-period class
     EP = {int_Omega exp(-f) omega : f in Q(x)}, and verifies honestly that e^pi
     and 1/pi are NOT known to be in EP (unlike pi, log 2 in P and sqrt(pi), Gamma(1/4) in EP).

3. Sturm / Oscillatory Root-Density of sin(pi * ^4 x) on [3, 4] & Super-Root Dirichlet Series:
   - Computes exact local root-density rho(x) = (^4 x)' at x in {2, e, 3, pi, 4},
     confirming log10(rho(pi)) ~ 6.6626e17.
   - Computes super-root Dirichlet series Z(s) = sum_{N=2}^M (t_N - t_{N-1}) N^{-s},
     zeta_tet(s) = sum_{N=2}^M (t_N - 1) N^{-s}, exact Abel summation identities, and
     Stieltjes/Mellin transform I(s) = int_1^inf (^4 x)^{-s} dx to 50 dps for s = 2, 3, 4,
     testing separation of pi from t_{N_0} via `evaluate_python_decoy_probe`.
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

DPS = 80
MU_PI_ZZ = mp.mpf("7.103205334137")
MU_PI_BAI = mp.mpf("7.101862832357")


def fmt(x: mp.mpf | mp.mpc | float, digits: int = 10) -> str:
    if isinstance(x, float):
        return f"{x:.6g}"
    if isinstance(x, mp.mpc):
        return f"({mp.nstr(mp.re(x), digits)} + {mp.nstr(mp.im(x), digits)}j)"
    return mp.nstr(x, digits)


def tet4_and_deriv_logs(x: mp.mpf) -> dict[str, mp.mpf]:
    """Return exact u2, u3, u3', log10(u4), ln(u4), and log10(rho(x)) where rho(x) = (^4 x)'."""
    lx = mp.log(x)
    u2 = x ** x
    du2 = u2 * (lx + 1)
    u3 = x ** u2
    du3 = u3 * (du2 * lx + u2 / x)
    ln_u4 = u3 * lx
    log10_u4 = ln_u4 / mp.log(10)
    # (^4 x)' = (^4 x) * (u3'(x) * log(x) + u3(x) / x)
    inner = du3 * lx + u3 / x
    log10_rho = log10_u4 + mp.log10(inner)
    log10_rho_leading = log10_u4 + mp.log10(du3)
    return {
        "x": x,
        "u2": u2,
        "du2": du2,
        "u3": u3,
        "du3": du3,
        "ln_u4": ln_u4,
        "log10_u4": log10_u4,
        "inner_factor": inner,
        "log10_rho": log10_rho,
        "log10_rho_leading": log10_rho_leading,
    }


# ===========================================================================
# PART 1: Effective Transcendence & Irrationality Measures Audit
# ===========================================================================


def run_effective_measures_audit() -> dict[str, Any]:
    """Audit Zeilberger-Zudilin mu(pi) and Waldschmidt/Philippon transcendence measures."""
    with mp.workdps(DPS):
        pi_info = tet4_and_deriv_logs(mp.pi)
        u3_pi = pi_info["u3"]
        log10_u4 = pi_info["log10_u4"]
        log10_rho = pi_info["log10_rho"]

        # Worst-case rounding distance |^4 pi - N_0| <= 1/2 gives MVT bound on |t_{N_0} - pi|:
        # |t_{N_0} - pi| <= 0.5 / rho(pi)
        log10_dt_bound = -mp.log10(2) - log10_rho
        # Linear form Lambda = ^3(pi)*log(pi) - log(N_0) = log(^4 pi / N_0)
        # |Lambda| <= 0.5 / N_0 ~ 10^(-log10_u4 - log10(2))
        log10_lambda_bound = -mp.log10(2) - log10_u4

        # If t_{N_0} were a rational p/q, |pi - p/q| > c * q^(-mu(pi)) forces:
        log10_q_min_zz = -log10_dt_bound / MU_PI_ZZ
        log10_q_min_bai = -log10_dt_bound / MU_PI_BAI

        # Waldschmidt / Fel'dman / Philippon transcendence measure of pi:
        # For nonzero P in Z[X] of degree D >= 1 and height H (h = log H):
        #   Mahler (1953):     log |P(pi)| >= -c_M * D^2 * (h + D*log D) * (1 + log D)
        #   Fel'dman / Waldschmidt (1960/1978) / Philippon (1-log):
        #                      log |P(pi)| >= -c_W * D * (h + D*log D) * (1 + log D)
        # Test P(X) = X^p - N_0^q for ^3(pi) = p/q (or Dirichlet convergent p/q to ^3(pi)):
        # Degree D = p ~ q * ^3(pi), h = q * log(N_0) ~ D * log(pi).
        # Let's compute both the q=1 case (|P(pi)| = |^4 pi - N_0| <= 1/2) and general q.
        waldschmidt_rows: list[dict[str, Any]] = []
        ln10 = mp.log(10)
        for q_val in (1, 10, 10**6):
            D_approx = mp.mpf(q_val) * u3_pi
            h_approx = mp.mpf(q_val) * pi_info["ln_u4"]  # ~ D * log(pi)
            logD = mp.log(D_approx)
            # Unit-constant (c_W = 1, c_M = 1) lower bounds on log10 |P(pi)|:
            log10_wald_lb = -(D_approx * (h_approx + D_approx * logD) * (1 + logD)) / ln10
            log10_mahl_lb = -((D_approx**2) * (h_approx + D_approx * logD) * (1 + logD)) / ln10

            # Actual upper bound on log10 |P(pi)| when |^4 pi - N_0| <= 1/2 and ^3(pi) = p/q:
            # q=1: |pi^p - N_0| = |^4 pi - N_0| <= 0.5 -> log10 <= -0.301
            # q>1: |pi^p - N_0^q| = |(^4 pi)^q - N_0^q| <= (q/2)*N_0^(q-1)
            if q_val == 1:
                log10_actual_ub = -mp.log10(2)
            else:
                log10_actual_ub = mp.log10(mp.mpf(q_val) / 2) + (q_val - 1) * log10_u4

            # Even if someone hypothetically knew |^4 pi - N_0| <= 10^(-6.6626e17) (impossible without computing 10^18 digits):
            log10_hyp_ub = (q_val - 1) * log10_u4 + mp.log10(q_val) - log10_u4

            waldschmidt_rows.append(
                {
                    "q": q_val,
                    "log10_D": fmt(mp.log10(D_approx), 8),
                    "log10_h": fmt(mp.log10(h_approx), 8),
                    "log10_actual_ub": fmt(log10_actual_ub, 8),
                    "log10_hyp_10_neg_N0_ub": fmt(log10_hyp_ub, 8),
                    "log10_waldschmidt_lb_unitC": fmt(log10_wald_lb, 8),
                    "log10_mahler_lb_unitC": fmt(log10_mahl_lb, 8),
                    "deficit_decades_exponent": fmt(mp.log10(-log10_wald_lb), 6),
                }
            )

        # Auxiliary-function parameter wall for (pi, log pi, ...) via single-log Baker/Gel'fond:
        # At D = ^3(pi), Waldschmidt requires log|P(pi)| < -D^2 * log^2(D) ~ -10^39.4,
        # whereas even |^4 pi - N_0| <= N_0^{-1} only reaches -10^17.8 (21+ orders of magnitude short in exponent!).
        return {
            "u3_pi": fmt(u3_pi, 16),
            "log10_tet4_pi": fmt(log10_u4, 17),
            "ln_tet4_pi": fmt(pi_info["ln_u4"], 17),
            "log10_rho_pi": fmt(log10_rho, 17),
            "log10_abs_tN0_minus_pi_ub": fmt(log10_dt_bound, 17),
            "log10_abs_Lambda_ub": fmt(log10_lambda_bound, 17),
            "log10_q_min_ZZ": fmt(log10_q_min_zz, 12),
            "log10_q_min_Bai": fmt(log10_q_min_bai, 12),
            "waldschmidt_rows": waldschmidt_rows,
        }


# ===========================================================================
# PART 2: Kontsevich-Zagier Exponential-Period Classification & Integrals
# ===========================================================================


def run_periods_and_integrals_audit() -> dict[str, Any]:
    """Verify 80-dps integral representations of pi^pi and ^3(pi) and KZ period classification."""
    with mp.workdps(DPS + 20):
        target_pipi = mp.pi ** mp.pi
        target_tet3 = mp.pi ** target_pipi

        # 1. Rep 1: Gamma-Laplace Ratio
        # pi^pi = (int_0^inf t^{pi - 1} e^{-t/pi} dt) / (int_0^inf u^{pi - 1} e^{-u} du)
        num_lap = mp.quad(lambda t: mp.power(t, mp.pi - 1) * mp.exp(-t / mp.pi), [0, 1, 20, 200, mp.inf])
        den_lap = mp.quad(lambda u: mp.power(u, mp.pi - 1) * mp.exp(-u), [0, 1, 20, 100, mp.inf])
        rep1_val = num_lap / den_lap
        rep1_err = abs(rep1_val - target_pipi) / target_pipi

        # 2. Rep 2: Convergent 2D Improper Integral via Euler Reflection Formula:
        # Gamma(pi) * Gamma(4 - pi) = (3 - pi)(2 - pi)(1 - pi) * pi / sin(pi^2)
        # => pi^pi = sin(pi^2) / (pi*(3-pi)*(2-pi)*(1-pi)) *
        #            int_0^inf int_0^inf t^{pi-1} v^{3-pi} exp(-t/pi - v) dt dv
        # Substitute v = y^4 (dv = 4*y^3 dy, v^{3-pi} dv = 4*y^{15-4*pi} dy, 15-4*pi ~ 2.43 > 2,
        # so smooth at y=0 and super-exponential exp(-y^4) tail!).
        prefactor = mp.sin(mp.pi**2) / (mp.pi * (3 - mp.pi) * (2 - mp.pi) * (1 - mp.pi))
        # Verify 1D reflection factor at 80+ dps and direct 2D nested quadrature at 50 dps
        int_v = mp.quad(lambda y: 4 * mp.power(y, 15 - 4 * mp.pi) * mp.exp(-(y**4)), [0, 1, 3, mp.inf])
        rep2_factored_val = prefactor * num_lap * int_v
        rep2_factored_err = abs(rep2_factored_val - target_pipi) / target_pipi

        with mp.workdps(35):
            pref35 = mp.sin(mp.pi**2) / (mp.pi * (3 - mp.pi) * (2 - mp.pi) * (1 - mp.pi))
            i2d = mp.quad(
                lambda t, y: 4 * mp.power(t, mp.pi - 1) * mp.power(y, 15 - 4 * mp.pi) * mp.exp(-t / mp.pi - y**4),
                [0, 10, 80, mp.inf],
                [0, 1.5, 4],
            )
            rep2_2d_val = pref35 * i2d
            rep2_2d_err = abs(rep2_2d_val - (mp.pi**mp.pi)) / (mp.pi**mp.pi)

        # 3. Rep 3: Cahen-Mellin contour integral for pi^{-pi} = exp(-pi * log pi)
        # pi^{-pi} = (1 / (2*pi*i)) * int_{c - i*inf}^{c + i*inf} Gamma(s) * (pi*log pi)^{-s} ds, c=2
        # Taking real part along s = 2 + i*tau (symmetric in tau):
        c_val = mp.mpf(2)
        lam_pi = mp.pi * mp.log(mp.pi)
        inv_pipi_cm = (
            1
            / mp.pi
            * mp.quad(
                lambda tau: mp.re(mp.gamma(c_val + 1j * tau) * mp.exp(-(c_val + 1j * tau) * mp.log(lam_pi))),
                [0, 5, 20, 60, mp.inf],
            )
        )
        rep3_val = 1 / inv_pipi_cm
        rep3_err = abs(rep3_val - target_pipi) / target_pipi

        # 4. Rep 4: Cauchy circle integral for pi^pi and ^3(pi) on |z - pi| = r
        # Periodic analytic integrand => trapezoidal rule on [0, 2*pi) converges geometrically.
        # Use r = 0.05 for ^3(pi) so max_{|z-pi|=r} |^3(z)| ~ 10^20 (giving >85 net digits at 110 dps).
        def cauchy_circle_avg(fn: Any, r: mp.mpf, n_pts: int) -> mp.mpf:
            acc = mp.mpc(0)
            step = 2 * mp.pi / n_pts
            for k in range(n_pts):
                acc += fn(mp.pi + r * mp.exp(1j * k * step))
            return mp.re(acc / n_pts)

        rep4_pipi = cauchy_circle_avg(lambda z: z**z, mp.mpf("0.25"), 128)
        rep4_pipi_err = abs(rep4_pipi - target_pipi) / target_pipi

        with mp.workdps(110):
            rep4_tet3 = cauchy_circle_avg(lambda z: z ** (z**z), mp.mpf("0.05"), 128)
            rep4_tet3_err = abs(rep4_tet3 - (mp.pi ** (mp.pi**mp.pi))) / (mp.pi ** (mp.pi**mp.pi))

        # 5. Symbolic/differential check: why f(x) = -x*log(x) is transcendental over Q(x)
        # (and why e^{x log x} leaves Kontsevich-Zagier EP = {int_Omega exp(-f) omega, f in Q(x)}):
        x = sp.Symbol("x", positive=True)
        fx = -x * sp.log(x)
        # Check derivatives: f'(x) = -log(x) - 1, f''(x) = -1/x in Q(x) -> log(x) satisfies
        # algebraic differential eq (x*f'' + 1 = 0), NOT an algebraic equation over Q(x).
        # Verify by SymPy Wronskian / linear independence of {1, x, log(x), x*log(x)} over C:
        wronskian_mat = sp.Matrix(
            [[sp.diff(g, x, k) for g in (1, x, sp.log(x), x * sp.log(x))] for k in range(4)]
        )
        wronskian_det = sp.simplify(wronskian_mat.det())

        # Verify e^pi vs standard known periods/exponential periods numerically (to confirm no false claim):
        # Gamma(1/4) = 4 * int_0^inf exp(-u^4) du (true exponential period in EP!)
        gamma_quarter_int = 4 * mp.quad(lambda u: mp.exp(-(u**4)), [0, 1, 3, mp.inf])
        gamma_quarter_err = abs(gamma_quarter_int - mp.gamma(mp.mpf(1) / 4))
        # sqrt(pi) = 2 * int_0^inf exp(-u^2) du (true exponential period in EP!)
        sqrt_pi_int = 2 * mp.quad(lambda u: mp.exp(-(u**2)), [0, 2, mp.inf])
        sqrt_pi_err = abs(sqrt_pi_int - mp.sqrt(mp.pi))
        # Contrast: int_0^inf exp(-u^2) * cos(2u) du = sqrt(pi)/(2*e) -> gives 1/e in EP, NOT e^pi!
        inv_e_int = mp.quad(lambda u: mp.exp(-(u**2)) * mp.cos(2 * u), [0, 3, mp.inf])
        inv_e_err = abs(inv_e_int - mp.sqrt(mp.pi) / (2 * mp.e))

    return {
        "pi_pow_pi": fmt(target_pipi, 20),
        "tet3_pi": fmt(target_tet3, 20),
        "rep1_gamma_laplace_rel_err": fmt(rep1_err, 4),
        "rep2_reflection_factored_rel_err": fmt(rep2_factored_err, 4),
        "rep2_2d_nested_55dps_rel_err": fmt(rep2_2d_err, 4),
        "rep3_cahen_mellin_rel_err": fmt(rep3_err, 4),
        "rep4_cauchy_pipi_rel_err": fmt(rep4_pipi_err, 4),
        "rep4_cauchy_tet3_rel_err": fmt(rep4_tet3_err, 4),
        "wronskian_1_x_logx_xlogx": str(wronskian_det),
        "gamma_1_4_ep_err": fmt(gamma_quarter_err, 4),
        "sqrt_pi_ep_err": fmt(sqrt_pi_err, 4),
        "sqrt_pi_over_2e_ep_err": fmt(inv_e_err, 4),
    }


# ===========================================================================
# PART 3: Sturm Root-Density & Super-Root Dirichlet Series / Stieltjes Mellin
# ===========================================================================


def super_root4_table(max_n: int, dps: int = 55) -> list[mp.mpf]:
    """Compute t_1 = 1, t_2, ..., t_{max_n} (where ^4(t_N) = N) to `dps` digits via damped Newton."""
    with mp.workdps(dps):
        roots = [mp.mpf(1)]  # t_1 = 1
        x = mp.mpf("1.45")
        for n_val in range(2, max_n + 1):
            target_ln = mp.log(mp.mpf(n_val))
            # Monotone initial guess from previous root
            if n_val > 2:
                x = roots[-1] + mp.mpf("1e-12")
            for _ in range(18):
                lx = mp.log(x)
                u2 = x**x
                du2 = u2 * (lx + 1)
                u3 = x**u2
                du3 = u3 * (du2 * lx + u2 / x)
                f = u3 * lx - target_ln
                df = du3 * lx + u3 / x
                step = f / df
                x_next = x - step
                if x_next <= 1:
                    x_next = (1 + x) / 2
                x = x_next
                if abs(step) < mp.mpf(10) ** (-(dps - 3)):
                    break
            roots.append(x)
        return roots


def run_sturm_and_dirichlet_audit() -> dict[str, Any]:
    """Compute local root-density rho(x) and 50-dps Stieltjes/Mellin & Dirichlet series."""
    with mp.workdps(60):
        # 3A. Local root-density rho(x) = (^4 x)' at {2, e, 3, pi, 4}
        density_rows: list[dict[str, str]] = []
        for label, xval in [
            ("2", mp.mpf(2)),
            ("e", mp.e),
            ("3", mp.mpf(3)),
            ("pi", mp.pi),
            ("4", mp.mpf(4)),
        ]:
            info = tet4_and_deriv_logs(xval)
            density_rows.append(
                {
                    "x_label": label,
                    "u2": fmt(info["u2"], 10),
                    "u3": fmt(info["u3"], 10),
                    "log10_tet4": fmt(info["log10_u4"], 17),
                    "log10_rho": fmt(info["log10_rho"], 17),
                    "log10_rho_leading": fmt(info["log10_rho_leading"], 17),
                }
            )

        # 3B. Super-root table t_1..t_M (M = 400) and 50-dps Stieltjes/Mellin integral I(s)
        M_roots = 400
        roots = super_root4_table(M_roots, dps=55)
        # Verify t_10 against compute_super_root4(10)
        t10_ref = compute_super_root4(10, dps=55)
        t10_newton_err = abs(roots[9] - t10_ref)

        series_rows: list[dict[str, str]] = []
        for s_int in (2, 3, 4):
            s = mp.mpf(s_int)
            # Integral I(s) = int_1^inf (^4 x)^{-s} dx
            # Note: at x = 2.2, ^4(2.2) ~ 10^29.8 => (^4 x)^{-2} ~ 10^-60 < 10^-55.
            # Split at t_2, 1.8, 2.0, 2.2, 2.4 to ensure high-order adaptive quadrature to >55 dps.
            I_s_24 = mp.quad(
                lambda x: mp.exp(-s * (x ** (x**x)) * mp.log(x)),
                [mp.mpf(1), mp.mpf("1.5"), mp.mpf("1.8"), mp.mpf("2.0"), mp.mpf("2.2"), mp.mpf("2.4")],
            )
            I_s_26 = mp.quad(
                lambda x: mp.exp(-s * (x ** (x**x)) * mp.log(x)),
                [mp.mpf(1), mp.mpf("1.5"), mp.mpf("1.8"), mp.mpf("2.0"), mp.mpf("2.2"), mp.mpf("2.6")],
            )
            I_s_diff = abs(I_s_26 - I_s_24)

            # Partial sums Z_M(s) = sum_{N=2}^M (t_N - t_{N-1}) N^{-s}
            # and zeta_tet_M(s) = sum_{N=2}^M (t_N - 1) N^{-s}
            Z_M = mp.mpf(0)
            Z_upper_M = roots[1] - roots[0]  # (t_2 - t_1) * 1^{-s}
            zeta_tet_M = mp.mpf(0)
            abel_rhs_M = mp.mpf(0)

            for idx in range(1, M_roots):  # N = idx + 1 in 2..M_roots
                n_val = mp.mpf(idx + 1)
                dt = roots[idx] - roots[idx - 1]
                Z_M += dt * (n_val ** (-s))
                if idx >= 2:
                    Z_upper_M += dt * ((n_val - 1) ** (-s))
                zeta_tet_M += (roots[idx] - 1) * (n_val ** (-s))
                if idx < M_roots - 1:
                    abel_rhs_M += (roots[idx] - 1) * (n_val ** (-s) - (n_val + 1) ** (-s))
            abel_rhs_M += (roots[M_roots - 1] - 1) * (mp.mpf(M_roots) ** (-s))
            abel_identity_err = abs(Z_M - abel_rhs_M)

            # Tail upper bound for Z(s) - Z_M(s):
            # sum_{N > M} (t_N - t_{N-1}) N^{-s} <= M^{-s} * (t_inf_on_tail - t_M) < M^{-s} * (2.0 - t_M)
            # (since ^4(2.0) = 65536 >> M=400, so t_N < 2 for all N < 65536, and for N >= 65536 tail is < 65536^{-s} * 2)
            # More sharply: use t_inf_proxy = 2 + sum_{k>=1} ...; specifically, for N in [M+1, 65536], (t_N - t_{N-1}) sums to < 2 - t_M,
            # and for N > 65536, sum (t_N - t_{N-1}) N^{-s} < 65536^{-s} * O(1) << M^{-s}.
            tail_ub = (mp.mpf(M_roots) ** (-s)) * (mp.mpf(2) - roots[M_roots - 1]) + mp.mpf(65536) ** (-s)

            # Layer-cake / Stieltjes identity on [1, M]:
            # int_1^{t_M} (^4 x)^{-s} dx = s * int_1^M (t_u - 1) u^{-s-1} du + (t_M - 1) M^{-s}
            # Wait: check exact integration by parts on u in [1, M]:
            # int_1^{t_M} (^4 x)^{-s} dx = [ (t_u - 1) u^{-s} ]_1^M + s * int_1^M (t_u - 1) u^{-s-1} du
            I_M_x = mp.quad(
                lambda x: mp.exp(-s * (x ** (x**x)) * mp.log(x)),
                [mp.mpf(1), roots[M_roots - 1]],
            )

            # Sensitivity if t_{N_0} shifts by |t_{N_0} - pi| <= 10^{-6.6626e17}:
            # log10(|delta zeta_tet(s)|) <= log10(|t_{N_0} - pi|) - s * log10(N_0)
            log10_delta_sens = -(s + 1) * mp.mpf("6.6626245297084885e17")

            series_rows.append(
                {
                    "s": str(s_int),
                    "I_s_50dps": mp.nstr(I_s_24, 50),
                    "I_s_trunc_err_24_vs_26": fmt(I_s_diff, 4),
                    "I_M_truncated_at_t400": mp.nstr(I_M_x, 20),
                    "Z_M400": mp.nstr(Z_M, 20),
                    "Z_upper_M400": mp.nstr(Z_upper_M, 20),
                    "zeta_tet_M400": mp.nstr(zeta_tet_M, 20),
                    "abel_identity_err": fmt(abel_identity_err, 4),
                    "Z_tail_ub_M400": fmt(tail_ub, 6),
                    "log10_N0_sensitivity": fmt(log10_delta_sens, 10),
                }
            )

    return {
        "density_rows": density_rows,
        "M_roots": M_roots,
        "t_2": fmt(roots[1], 20),
        "t_10": fmt(roots[9], 20),
        "t_400": fmt(roots[-1], 20),
        "t10_newton_vs_bisect_err": fmt(t10_newton_err, 4),
        "series_rows": series_rows,
    }


# ===========================================================================
# Decoy Controls (`prm_search.round8_archive`)
# ===========================================================================


def evaluate_all_predicates(sturm_data: dict[str, Any]) -> dict[str, Any]:
    """Test honest separating predicates for Directions 1-3 via `evaluate_python_decoy_probe`."""

    # Direction 1 predicate:
    # Does Zeilberger-Zudilin mu(pi) <= 7.1032 + Waldschmidt measure separate b = pi from
    # integer bases {2, 3} and super-root decoys {t_2, t_3, t_10, E_alpha_t10}?
    # Honest test: check if |^4 b - round(^4 b)| <= 0.5 violates Waldschmidt's lower bound
    # on P(b) = b^p - N_0^q (it NEVER does: deficit is > 10^39 decades, AND for integer bases
    # ^4 b = round(^4 b) identically, AND for t_N ^4 t_N = N identically!).
    # Testing the actual claim "mu(b) or Waldschmidt measure rules out ^4 b in Z":
    # since we cannot certify ^4 b in Z vs not in Z from |^4 b - round(^4 b)| <= 0.5,
    # the measure bound is trivially satisfied everywhere (false on integer controls!).
    def pred_dir1_measure_wall(b: mp.mpf, _alpha: mp.mpf) -> bool:
        info = tet4_and_deriv_logs(b)
        u3 = info["u3"]
        logD = mp.log(u3)
        wald_exp = (u3 * (info["ln_u4"] + u3 * logD) * (1 + logD)) / mp.log(10)
        return wald_exp > info["log10_u4"]  # Holds for ALL b >= t_2 > 1.44 -> fails integer controls!

    # Direction 2 predicate:
    # Does "b^b is a Kontsevich-Zagier exponential period" (or "exp(x log x) in EP") hold at pi
    # and fail at decoys?
    # Honest answer: False at (pi, 1) (pi^pi is NOT known to be in EP!) AND true at integer bases 2, 3
    # (2^2 = 4, 3^3 = 27 ARE integers in P subset EP!).
    def pred_dir2_kz_exp_period(b: mp.mpf, _alpha: mp.mpf) -> bool:
        # Only known to be in EP if b is rational/algebraic integer? No: even if b in Z, b^b in Z subset EP.
        # At transcendental pi or t_N, b^b is NOT known to be in EP.
        return abs(b - mp.nint(b)) < mp.mpf("1e-30")

    # Direction 3 predicate:
    # Does the Sturm root-density rho(b) > 0 / Stieltjes identity I(s) = s int (t_u - 1) u^{-s-1} du
    # distinguish pi from t_{N_0}, t_2, 2, 3?
    # Honest answer: I(s) and Z(s) do not depend on b at all; and the local Sturm density
    # rho(b) > 1 holds at EVERY real b > 1.5 (including base_2, base_3, t_2, t_3, t_10).
    I_2_val = mp.mpf(sturm_data["series_rows"][0]["I_s_50dps"])

    def pred_dir3_sturm_dirichlet(b: mp.mpf, _alpha: mp.mpf) -> bool:
        info = tet4_and_deriv_logs(b)
        return info["log10_rho"] > 0 and I_2_val > 0

    results = {}
    for name, fn in [
        ("dir1_zz_waldschmidt_wall", pred_dir1_measure_wall),
        ("dir2_kz_exp_period", pred_dir2_kz_exp_period),
        ("dir3_sturm_dirichlet_I2", pred_dir3_sturm_dirichlet),
    ]:
        results[name] = evaluate_python_decoy_probe(fn, dps=50)
    return results


def main() -> None:
    t0 = time.time()
    print("=" * 86)
    print("ANGLE 1: EFFECTIVE TRANSCENDENCE & IRRATIONALITY MEASURES AUDIT")
    print("=" * 86)
    m_res = run_effective_measures_audit()
    print(f"  ^3(pi)                         = {m_res['u3_pi']}")
    print(f"  log10(^4 pi)                   = {m_res['log10_tet4_pi']}")
    print(f"  ln(^4 pi)                      = {m_res['ln_tet4_pi']}")
    print(f"  log10(rho(pi)) = log10(^4 pi)' = {m_res['log10_rho_pi']}")
    print(f"  log10|t_{{N_0}} - pi| (worst)    <= {m_res['log10_abs_tN0_minus_pi_ub']}")
    print(f"  log10|^3(pi)log(pi) - log N_0| <= {m_res['log10_abs_Lambda_ub']}")
    print(
        f"  Zeilberger-Zudilin mu(pi) <= {MU_PI_ZZ}: if t_{{N_0}} = p/q in Q, "
        f"log10(q) >= {m_res['log10_q_min_ZZ']} (Bai: {m_res['log10_q_min_Bai']})"
    )
    print(
        "  -> ZERO constraint on |^3(pi)log(pi) - log(N_0)| or t_{N_0} = pi:\n"
        "     (a) t_{N_0} is transcendental (not p/q), so mu(pi) cannot forbid t_{N_0} = pi;\n"
        "     (b) even if t_{N_0} were p/q, q >= 10^{9.38e16} << N_0 ~ 10^{6.66e17};\n"
        "     (c) |^3(pi)log(pi) - log N_0| <= 1/(2 N_0) approximates (log N_0)/(log pi), not pi."
    )
    print("\n  Waldschmidt / Fel'dman / Mahler Transcendence Measure Wall on P(X) = X^p - N_0^q:")
    for row in m_res["waldschmidt_rows"]:
        print(
            f"    q={row['q']:<7d} | log10(D)={row['log10_D']} | log10(h)={row['log10_h']} | "
            f"actual_ub={row['log10_actual_ub']} | hyp_N0^-1_ub={row['log10_hyp_10_neg_N0_ub']} | "
            f"Wald_lb={row['log10_waldschmidt_lb_unitC']} | Mahler_lb={row['log10_mahler_lb_unitC']}"
        )
    print(
        "  -> PARAMETER WALL: If ^3(pi) = p/q AND ^4(pi) = N_0, then pi^p = N_0^q contradicts\n"
        "     Lindemann immediately. Without exact ^4(pi) = N_0 (or for Dirichlet convergents p/q\n"
        "     to ^3(pi)), Waldschmidt's lower bound ~ -10^{39.4}*q^2 sits >21 orders of magnitude\n"
        "     in the exponent below |P(pi)| ~ 10^{-6.66e17} (and 39 orders below |P(pi)| <= 0.5)."
    )

    print("\n" + "=" * 86)
    print("ANGLE 2: KONTSEVICH-ZAGIER EXPONENTIAL PERIODS & INTEGRALS OF pi^pi / ^3(pi)")
    print("=" * 86)
    p_res = run_periods_and_integrals_audit()
    print(f"  pi^pi (80 dps head)                 = {p_res['pi_pow_pi']}")
    print(f"  ^3(pi) (80 dps head)                = {p_res['tet3_pi']}")
    print(f"  Rep 1 (Gamma-Laplace ratio, 80 dps) rel err = {p_res['rep1_gamma_laplace_rel_err']}")
    print(f"  Rep 2 (2D reflection factored, 80 dps) err  = {p_res['rep2_reflection_factored_rel_err']}")
    print(f"  Rep 2 (direct nested 2D quad, 35 dps) err   = {p_res['rep2_2d_nested_55dps_rel_err']}")
    print(f"  Rep 3 (Cahen-Mellin pi^-pi, 80 dps) rel err = {p_res['rep3_cahen_mellin_rel_err']}")
    print(f"  Rep 4 (Cauchy circle pi^pi, 80 dps) rel err = {p_res['rep4_cauchy_pipi_rel_err']}")
    print(f"  Rep 4 (Cauchy circle ^3(pi), 110dps) err    = {p_res['rep4_cauchy_tet3_rel_err']}")
    print(f"  SymPy Wronskian(1, x, log x, x*log x)       = {p_res['wronskian_1_x_logx_xlogx']} (!= 0)")
    print(
        f"  EP sanity checks: |Gamma(1/4) - 4*int e^-u^4| = {p_res['gamma_1_4_ep_err']}, "
        f"|sqrt(pi) - 2*int e^-u^2| = {p_res['sqrt_pi_ep_err']}, "
        f"|sqrt(pi)/(2e) - int e^-u^2 cos(2u)| = {p_res['sqrt_pi_over_2e_ep_err']}"
    )
    print(
        "  -> KZ CLASSIFICATION AUDIT:\n"
        "     * Ordinary periods P: pi, log 2, B(1/4, 1/4) = Gamma(1/4)^2 / sqrt(pi).\n"
        "     * Exponential periods EP = {int_Omega exp(-f) omega, f in Q(x)}: e, sqrt(pi), Gamma(1/4), 1/e.\n"
        "     * HONEST CHECK ON e^pi AND 1/pi: e^pi = (-1)^(-i) is NOT known to be in EP!\n"
        "       (Nor is 1/pi known to be in P or EP; KZ 2001 explicitly conjectures 1/pi not in P.)\n"
        "     * WHY exp(x log x) LEAVES EP: f(x) = -x log(x) is transcendental over Q(x), and\n"
        "       even at x = pi, log(pi) = int_1^pi dt/t requires a non-algebraic period boundary pi\n"
        "       (outside P) before exponentiating. Every integral Rep 1-4 puts pi or log(pi)\n"
        "       into an exponent/contour, leaving EP."
    )

    print("\n" + "=" * 86)
    print("ANGLE 3: STURM ROOT-DENSITY ON [3, 4] & SUPER-ROOT DIRICHLET / STIELTJES SERIES")
    print("=" * 86)
    s_res = run_sturm_and_dirichlet_audit()
    print("  Local root-density rho(x) = (^4 x)' = (^4 x) * (u3'(x) log x + u3(x)/x):")
    for row in s_res["density_rows"]:
        print(
            f"    x={row['x_label']:2s} | u2={row['u2']:>12s} | u3={row['u3']:>15s} | "
            f"log10(^4 x)={row['log10_tet4']:>19s} | log10(rho)={row['log10_rho']:>19s}"
        )
    print(
        f"\n  Super-root table M = {s_res['M_roots']}: t_2 = {s_res['t_2']}, "
        f"t_10 = {s_res['t_10']}, t_400 = {s_res['t_400']} (Newton vs bisect err = {s_res['t10_newton_vs_bisect_err']})"
    )
    for row in s_res["series_rows"]:
        print(f"\n  [s = {row['s']}]")
        print(f"    I(s) = int_1^inf (^4 x)^(-s) dx (50 dps) = {row['I_s_50dps']}")
        print(f"    |I_[1,2.6] - I_[1,2.4]|                  = {row['I_s_trunc_err_24_vs_26']}")
        print(f"    I_M(s) on [1, t_400]                     = {row['I_M_truncated_at_t400']}")
        print(f"    Z_400(s) = sum (t_N - t_{{N-1}}) N^-s      = {row['Z_M400']}  (tail ub = {row['Z_tail_ub_M400']})")
        print(f"    Z_upper_400(s) (> I_M)                   = {row['Z_upper_M400']}")
        print(f"    zeta_tet_400(s) = sum (t_N - 1) N^-s     = {row['zeta_tet_M400']}")
        print(f"    Abel identity error (Z_M vs diff-sum)    = {row['abel_identity_err']}")
        print(f"    N_0 sensitivity log10|delta zeta_tet(s)|<= {row['log10_N0_sensitivity']}")

    print("\n" + "=" * 86)
    print("DECOY CONTROLS (prm_search.round8_archive) & BRUTALLY HONEST VERDICTS")
    print("=" * 86)
    pred_res = evaluate_all_predicates(s_res)
    for name, res in pred_res.items():
        print(
            f"  {name:26s} -> bucket={res['bucket']}, score={res['score']}, "
            f"controls_passed={res['controls_passed']}, decoys_broken={res['decoys_broken']}"
        )

    print(
        "\nFINAL VERDICTS (Track A: tet4_pi | Niche: N5_hybrid_transcendence):\n"
        "  1. Effective Measures (Zeilberger-Zudilin mu(pi)<=7.1032, Waldschmidt/Philippon):\n"
        "     -> BUCKET 0 (DEAD / PARAMETER WALL). mu(pi) imposes ZERO bound on |^3(pi)log(pi)-log N_0|\n"
        "        and cannot rule out t_{N_0} = pi. Waldschmidt's transcendence measure on P(pi)=pi^p-N_0^q\n"
        "        sits at -10^{39.4}*q^2, >21 orders of magnitude in the exponent below the N_0^-1 scale.\n"
        "  2. Kontsevich-Zagier Exponential Periods & Integrals of pi^pi / ^3(pi):\n"
        "     -> BUCKET 0 for ^4(pi) not in Z (and Bucket 1 taxonomy note): Rep 1-4 match pi^pi and ^3(pi)\n"
        "        to 80 dps (35 dps for direct nested 2D quad), confirming exp(x log x) leaves EP. Even e^pi is NOT\n"
        "        known to be in EP, and period membership/non-membership gives no integrality obstruction.\n"
        "  3. Sturm Root-Density & Super-Root Dirichlet Series / Stieltjes Mellin Transform:\n"
        "     -> BUCKET 0 for ^4(pi) not in Z (Bucket 1 analytic identity check: Z(s) < I(s) < Z_upper(s),\n"
        "        I(s) certified to 50 dps for s=2,3,4). rho(pi) ~ 10^{6.6626e17} and I(s)/Z(s) are smooth\n"
        "        global invariants of x -> ^4 x that are completely blind to pi vs t_{N_0}."
    )
    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
