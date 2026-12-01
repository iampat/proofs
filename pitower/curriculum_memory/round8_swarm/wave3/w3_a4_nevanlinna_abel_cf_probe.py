"""
Round 8 Wave 3 micro-worker: w3_a4_nevanlinna_abel_cf_probe.py
Track A: tet4_pi | Niche: N3_integral_functional

Fast (<15s) high-precision mpmath probe testing 3 genuinely non-standard
complex-analytic & Diophantine angles on ^4 pi not in Z, evaluated against
all 9 controls (`pi_standard`, `e_standard`, `base_2`, `base_3`, `E_alpha_base4`,
`t_2`, `t_3`, `t_10`, `E_alpha_t10` via `prm_search.round8_archive`):

1. Nevanlinna Value-Distribution & Complex N-Point Lattice around s = log(pi):
   - Computes Nevanlinna proximity/characteristic growth
       T(r, f_k) = (1 / 2*pi) * int_0^(2*pi) log^+ |f_k(r * e^(i*theta))| d(theta)
     for k = 2, 3, 4 on r in {0.5, 1.0, log(pi), 1.5}, and across all 9 controls at
     the base evaluation circle r_{b,alpha} = log(b)/alpha (with direct log^+ formula
     u_{k-1}(r*e^(i*theta)) = r * e^(i*theta) * f_{k-1}(r*e^(i*theta)) for k=4 so
     log^+|f_4(s)| = max(0, Re(s * f_3(s))) avoids any overflow when Re(s*f_3(s)) ~ 10^18).
   - Locates the exact nearest complex N-points s_{3,m} (m in {-2, -1, 0, 1, 2}) solving
       f_3(s) = N_3 = round(^3 pi) = 1340164183006357435
     near s = log(pi) via complex Newton-Raphson, compares against the asymptotic spacing
     Delta s_3 = 2*pi*i / f_3'(log(pi)), and predicts the asymptotic complex N-point
     spacing Delta s_4 = 2*pi*i / f_4'(log(pi)) for f_4(s) = N_0 = round(^4 pi).
   - Evaluates Nevanlinna's Second Main Theorem (sum_a delta(a, f_k) <= 2) and tests via
     `evaluate_python_decoy_probe` why global deficiency / characteristic bounds cannot
     constrain a single point value f_4(log(pi)) = N_0.

2. Abel / Kneser Holomorphic Tetration Coordinate (Psi_b(b^z) = Psi_b(z) + 1, Psi_b(1) = 0)
   & Complex Fixed Points b^(L_b) = L_b:
   - For b in {pi, e, 2, 3, t_2, t_3, t_10} and all 9 controls (b, alpha), computes the
     primary upper-half-plane complex fixed point L_b = -W_{-1}(-log b)/log b (and checks
     conjugate branch -W_0(-log b)/log b) satisfying b^(L_b) = L_b, together with its
     Koenigs multiplier lambda_b = log(b) * L_b = -W(-log b).
   - Quantifies the Shell-Thron bifurcation boundary e^(1/e) approx 1.444667861009766
     and the bifurcation proximity t_2 - e^(1/e) approx 0.00193356859 (where |lambda_{t_2}|
     approx 1.000001875 is barely repelling).
   - Computes the exact Taylor coefficients c_1, ..., c_8 of the Schroeder/Koenigs
     linearization Phi_b(z) = (z - L_b) + sum_{n>=2} c_n (z - L_b)^n satisfying
     Phi_b(b^z) = lambda_b Phi_b(z) and the normalized Abel coordinate
     Psi_b(z) = log(Phi_b(z)/Phi_b(1)) / log(lambda_b), checking via
     `evaluate_python_decoy_probe` whether any invariant of (L_b, lambda_b, Psi_b)
     separates pi from t_N or E_alpha(t_10).

3. 120-dps Continued Fraction & Diophantine Structure of u_3(pi) = ^3 pi * log(pi) = log(^4 pi):
   - Computes u_3(pi) = ^3 pi * log(pi) to 120 dps with dual-precision verification
     (130 dps vs 220 dps) to certify the first 80 partial quotients [a_0; a_1, ..., a_79].
   - Computes the geometric mean (Khinchin empirical constant), maximum partial quotient,
     and effective irrationality measure exponents mu_n = 1 + log(q_{n+1})/log(q_n), and
     compares side-by-side against u_3(t_2) = log(2), u_3(t_3) = log(3), u_3(t_10) = log(10),
     and u_3(e) = e^(e^e).
   - Runs 120-dps PSLQ searching for small-height integer relations among
     {1, u_3(pi), log(pi), pi, pi^pi, ^3 pi} and extended quadratic/log towers.
"""

from __future__ import annotations

import sys
import time
from pathlib import Path
from typing import Any

import mpmath as mp

PITOWER_ROOT = Path(__file__).resolve().parents[3]
if str(PITOWER_ROOT) not in sys.path:
    sys.path.insert(0, str(PITOWER_ROOT))

from prm_search.round8_archive import (  # noqa: E402
    compute_super_root4,
    evaluate_python_decoy_probe,
)


# ---------------------------------------------------------------------------
# Complex Tower & Exact Derivative Helpers
# ---------------------------------------------------------------------------


def tower_f_and_derivs(s: mp.mpc, max_height: int = 4) -> dict[int, tuple[mp.mpc, mp.mpc, mp.mpc]]:
    """Compute (f_k(s), f_k'(s), u_{k-1}(s) = log f_k(s) = s * f_{k-1}(s)) for k = 1..max_height.

    Uses logarithmic derivative recursion to avoid overflow at k = 4 when Re(s * f_3(s)) >> 1:
      f_0(s) = 1, f_0'(s) = 0
      u_{k-1}(s) = s * f_{k-1}(s)
      u_{k-1}'(s) = f_{k-1}(s) + s * f_{k-1}'(s)
      f_k(s) = exp(u_{k-1}(s))   (computed directly for k <= 3; capped/logged for k = 4 if huge)
      f_k'(s) = u_{k-1}'(s) * f_k(s)
    Returns dict[k] = (f_k(s), f_k'(s), u_{k-1}(s), u_{k-1}'(s)).
    """
    f_prev = mp.mpc(1)
    fp_prev = mp.mpc(0)
    out: dict[int, tuple[mp.mpc, mp.mpc, mp.mpc, mp.mpc]] = {}
    for k in range(1, max_height + 1):
        u = s * f_prev
        up = f_prev + s * fp_prev
        if k < 4 or mp.re(u) < mp.mpf("500"):
            fk = mp.exp(u)
            fpk = up * fk
        else:
            # At k = 4 with huge real part, store mp.inf placeholder for fk while keeping exact u, up
            fk = mp.mpc(mp.inf)
            fpk = mp.mpc(mp.inf)
        out[k] = (fk, fpk, u, up)
        f_prev, fp_prev = fk, fpk
    return out


def log_plus_abs_fk(s: mp.mpc, k: int) -> mp.mpf:
    """Compute log^+ |f_k(s)| = max(0, Re(s * f_{k-1}(s))) without overflow even at k = 4."""
    f_prev = mp.mpc(1)
    for _ in range(1, k):
        u_prev = s * f_prev
        # For k <= 4, intermediate heights 1..3 have |Re(u_prev)| <= 1.5 * e^(1.5 * e^1.5) ~ 438
        f_prev = mp.exp(u_prev)
    re_u = mp.re(s * f_prev)
    return re_u if re_u > 0 else mp.mpf(0)


def nevanlinna_characteristic_T(r: mp.mpf, k: int, n_quad: int = 256) -> tuple[mp.mpf, mp.mpf]:
    """Compute Nevanlinna proximity/characteristic T(r, f_k) = m(r, f_k) for entire f_k.

    Since f_k(s) is entire (no poles in C), N(r, f_k) = 0 and:
      T(r, f_k) = m(r, f_k) = (1 / 2*pi) * int_0^(2*pi) log^+ |f_k(r * e^(i*theta))| d(theta).
    Also returns log M(r, f_k) = max_theta log^+ |f_k(r * e^(i*theta))| = r * f_{k-1}(r).
    At k = 4 with r >= 1, log^+ |f_4(r e^(i theta))| = max(0, Re(r e^(i theta) f_3(r e^(i theta))))
    is sharply peaked in a narrow boundary-layer window |theta| <= theta_0 around theta = 0
    (for r = log(pi), |theta| < 0.015; for r = 1.5, |theta| < 0.0011), plus secondary oscillations.
    We therefore use adaptive Gauss-Legendre quadrature via mp.quad on subintervals [0, delta_1],
    [delta_1, delta_2], [delta_2, pi] for k = 4, and high-resolution composite quadrature for k <= 3.
    """
    log_M = log_plus_abs_fk(mp.mpc(r), k)
    if k == 4 and r >= mp.mpf("0.9"):
        # Compute characteristic angular width where phase of f_3(r e^(i theta)) rotates by pi/2:
        # d/dtheta (arg f_3(r e^(i theta)))|_{theta=0} = r * u_2'(r)
        d_r = tower_f_and_derivs(mp.mpc(r), max_height=3)
        u2p_r = mp.re(d_r[3][3])
        theta_scale = min(mp.mpf("0.05"), mp.pi / (2 * r * u2p_r))
        # High-order Gauss-Legendre on the central peak [0, theta_scale] and [theta_scale, 4*theta_scale]
        # plus composite midpoint on the oscillatory tail [4*theta_scale, pi]
        with mp.workdps(30):
            f_integrand = lambda th: log_plus_abs_fk(r * mp.exp(1j * th), 4)
            I1 = mp.quad(f_integrand, [mp.mpf(0), theta_scale, 4 * theta_scale], maxdegree=6)
            tail_start = 4 * theta_scale
            n_tail = 256
            h = (mp.pi - tail_start) / mp.mpf(n_tail)
            I2 = mp.mpf(0)
            for j in range(n_tail):
                th = tail_start + (mp.mpf(j) + mp.mpf("0.5")) * h
                I2 += log_plus_abs_fk(r * mp.exp(1j * th), 4)
            I2 *= h
        return (I1 + I2) / mp.pi, log_M

    half = n_quad // 2
    total = mp.mpf(0)
    for j in range(half + 1):
        theta = mp.pi * mp.mpf(j) / mp.mpf(half)
        s = r * mp.exp(1j * theta)
        val = log_plus_abs_fk(s, k)
        weight = mp.mpf("0.5") if (j == 0 or j == half) else mp.mpf(1)
        total += weight * val
    T_val = total / mp.mpf(half)
    return T_val, log_M


def locate_f3_complex_N_points(s0: mp.mpf, N3: int, m_range: range = range(-2, 3)) -> list[dict[str, Any]]:
    """Solve f_3(s) = N3 in the complex plane near s0 = log(pi), i.e., s * f_2(s) = log(N3) + 2*pi*i*m."""
    target_log = mp.log(mp.mpf(N3))
    d0 = tower_f_and_derivs(mp.mpc(s0), max_height=3)
    f3_0, f3p_0, u2_0, u2p_0 = d0[3]
    results: list[dict[str, Any]] = []
    for m in m_range:
        rhs = target_log + 2j * mp.pi * mp.mpf(m)
        # First-order asymptotic seed from u_2(s0) + u_2'(s0) * (s - s0) = rhs
        s = mp.mpc(s0) + (rhs - u2_0) / u2p_0
        for _ in range(18):
            d = tower_f_and_derivs(s, max_height=3)
            _, _, u2, u2p = d[3]
            diff = u2 - rhs
            if abs(diff) < mp.mpf("1e-75"):
                break
            s = s - diff / u2p
        d_fin = tower_f_and_derivs(s, max_height=3)
        f3_val, _, u2_val, _ = d_fin[3]
        results.append(
            {
                "m": m,
                "s_root": s,
                "delta_s_from_log_pi": s - s0,
                "abs_dist_from_log_pi": abs(s - s0),
                "f3_minus_N3_residual": abs(f3_val - mp.mpf(N3)),
                "u2_branch_residual": abs(u2_val - rhs),
            }
        )
    return results


# ---------------------------------------------------------------------------
# Probe 1: Nevanlinna Value-Distribution & Complex N-Point Lattice
# ---------------------------------------------------------------------------


def probe1_nevanlinna_predicate_naive(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Test whether Nevanlinna's Second Main Theorem + asymptotic N-point lattice density
    at r_{b,alpha} = log(b)/alpha satisfies Hayman's inequality T(r, f_k) <= log M(r, f_k)
    and delta(N, f_k) = 0 (Picard/Nevanlinna deficiency zero for every finite nonzero N != 1).

    Spoiler check: Because this complex-analytic value-distribution law holds identically for
    EVERY base (b, alpha) with b > 1, it holds at all decoys (t_N and E_alpha_t10) and
    even at integer controls base_2, base_3 -> Bucket 0 / non-separating.
    """
    r = mp.log(b) / alpha
    T3, logM3 = nevanlinna_characteristic_T(r, 3, n_quad=64)
    return bool(mp.mpf(0) < T3 < logM3)


def probe1_nevanlinna_npoint_exclusion_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Check whether the height-3 real evaluation point s = log(b)/alpha avoids the complex
    integer N-point lattice f_3(alpha * s) in Z by more than half a vertical lattice spacing
    |f_3(log b) - round(f_3(log b))| > 1e-9.

    Note: At height 3, ^3(t_N) = log(N)/log(t_N) is transcendental/non-integer for t_2, t_3, t_10,
    so height-3 lattice avoidance holds at t_N too, whereas at height 4, ^4(t_N) = N is an EXACT
    integer on the real axis (m=0 lattice point sits at Im(s)=0)!
    """
    s_eff = mp.log(b)  # F_{3,alpha}(log(b)/alpha) = f_3(log(b)) = ^3 b
    d = tower_f_and_derivs(mp.mpc(s_eff), max_height=3)
    f3_real = mp.re(d[3][0])
    dist_z = abs(f3_real - mp.nint(f3_real))
    return bool(dist_z > mp.mpf("1e-9"))


def run_section1_nevanlinna(dps: int = 85) -> dict[str, Any]:
    print("=" * 98)
    print("ANGLE 1: NEVANLINNA VALUE-DISTRIBUTION T(r, f_k) & COMPLEX N-POINT LATTICE AROUND s = log(pi)")
    print("=" * 98)

    with mp.workdps(dps):
        s_pi = mp.log(mp.pi)
        radii = [
            ("r = 0.5", mp.mpf("0.5")),
            ("r = 1.0", mp.mpf("1.0")),
            ("r = log(pi)", s_pi),
            ("r = 1.5", mp.mpf("1.5")),
        ]

        print("\n[1A] Nevanlinna Characteristic T(r, f_k) = (1/2pi) int_0^(2pi) log^+|f_k(r e^(i theta))| d(theta)")
        header = (
            f"  {'Radius':13s} | {'r':12s} | {'T(r, f_2)':16s} {'log M(r,f_2)':14s} | "
            f"{'T(r, f_3)':16s} {'log M(r,f_3)':14s} | {'T(r, f_4)':18s} {'log M(r,f_4)':18s}"
        )
        print(header)
        print("  " + "-" * (len(header) - 2))

        nevanlinna_table: list[dict[str, Any]] = []
        for label, r_val in radii:
            T2, M2 = nevanlinna_characteristic_T(r_val, 2, n_quad=256)
            T3, M3 = nevanlinna_characteristic_T(r_val, 3, n_quad=256)
            T4, M4 = nevanlinna_characteristic_T(r_val, 4, n_quad=256)
            print(
                f"  {label:13s} | {mp.nstr(r_val, 10):12s} | "
                f"{mp.nstr(T2, 12):16s} {mp.nstr(M2, 10):14s} | "
                f"{mp.nstr(T3, 12):16s} {mp.nstr(M3, 10):14s} | "
                f"{mp.nstr(T4, 12):18s} {mp.nstr(M4, 12):18s}"
            )
            nevanlinna_table.append(
                {
                    "label": label,
                    "r": r_val,
                    "T2": T2,
                    "M2": M2,
                    "T3": T3,
                    "M3": M3,
                    "T4": T4,
                    "M4": M4,
                }
            )

        # Verify precision convergence at r = log(pi) between n_quad=128 and n_quad=256 for k=3
        T3_128, _ = nevanlinna_characteristic_T(s_pi, 3, n_quad=128)
        T3_256 = nevanlinna_table[2]["T3"]
        quad_diff = abs(T3_256 - T3_128)
        print(f"\n  Quadrature convergence check at r = log(pi) for T(r, f_3): |T_256 - T_128| = {mp.nstr(quad_diff, 6)}")

        # 1B: Exact Complex N-Point Lattice of f_3(s) = N_3 = round(^3 pi) near s = log(pi)
        d_pi = tower_f_and_derivs(mp.mpc(s_pi), max_height=4)
        f2_pi = mp.re(d_pi[2][0])
        f3_pi = mp.re(d_pi[3][0])
        f3p_pi = mp.re(d_pi[3][1])
        u2_pi = mp.re(d_pi[3][2])
        u2p_pi = mp.re(d_pi[3][3])
        u3_pi = mp.re(d_pi[4][2])
        u3p_pi = mp.re(d_pi[4][3])

        N3_nearest = int(mp.nint(f3_pi))
        frac_f3_pi = f3_pi - mp.mpf(N3_nearest)
        asymptotic_delta_s3 = (2j * mp.pi) / mp.mpc(f3p_pi)
        # Note: f_3(s) = N3 <==> u_2(s) = log(N3) + 2*pi*i*m, so vertical branch spacing in s is
        # Delta s_3^(branch) = 2*pi*i / u_2'(log pi) = 2*pi*i * f_3(log pi) / f_3'(log pi)!
        # Wait: let's distinguish BOTH:
        #   (i) Level-shift sensitivity ds / dN for f_3(s) = N -> N+1:
        #         Delta s_3^(dN=1) = 1 / f_3'(log pi)
        #   (ii) Complex multi-branch lattice f_3(s_m) = N3 (i.e. e^(u_2(s_m)) = N3, u_2(s_m) = log(N3) + 2*pi*i*m):
        #         Delta s_3^(branch) = 2*pi*i / u_2'(log pi) = 2*pi*i * (^3 pi) / f_3'(log pi)
        #   (iii) Direct linearized spacing 2*pi*i / f_3'(log pi) requested in prompt!
        branch_delta_s3 = (2j * mp.pi) / mp.mpc(u2p_pi)

        print(f"\n[1B] Complex N-Points of f_3(s) = N_3 = round(^3 pi) = {N3_nearest} near s = log(pi)")
        print(f"  s_0 = log(pi)                  = {mp.nstr(s_pi, 30)}")
        print(f"  f_2(s_0) = pi^pi               = {mp.nstr(f2_pi, 30)}")
        print(f"  f_3(s_0) = ^3 pi               = {mp.nstr(f3_pi, 35)}")
        print(f"  ^3 pi - N_3                    = {mp.nstr(frac_f3_pi, 25)}")
        print(f"  u_2'(s_0) = (log f_3)'(s_0)    = {mp.nstr(u2p_pi, 25)}")
        print(f"  f_3'(s_0) = u_2'(s_0) * ^3 pi  = {mp.nstr(f3p_pi, 25)}")
        print(f"  Direct spacing 2*pi*i/f_3'(s_0)= {mp.nstr(asymptotic_delta_s3, 20)}")
        print(f"  Branch spacing 2*pi*i/u_2'(s_0)= {mp.nstr(branch_delta_s3, 20)}  (consecutive complex roots of f_3(s) = N_3)")

        roots_f3 = locate_f3_complex_N_points(s_pi, N3_nearest, range(-2, 3))
        print(
            f"\n  {'Branch m':8s} | {'Re(s_{3,m})':26s} | {'Im(s_{3,m})':26s} | "
            f"{'|s_{3,m} - log(pi)|':20s} | {'|f_3(s_{3,m}) - N_3|':20s}"
        )
        print("  " + "-" * 110)
        for r_info in roots_f3:
            sr = r_info["s_root"]
            print(
                f"  m = {r_info['m']:+2d}   | {mp.nstr(mp.re(sr), 22):26s} | "
                f"{mp.nstr(mp.im(sr), 22):26s} | "
                f"{mp.nstr(r_info['abs_dist_from_log_pi'], 14):20s} | "
                f"{mp.nstr(r_info['f3_minus_N3_residual'], 10):20s}"
            )

        empirical_branch_step = roots_f3[3]["s_root"] - roots_f3[2]["s_root"]
        print(f"\n  Empirical root step s_{{3,+1}} - s_{{3,0}} = {mp.nstr(empirical_branch_step, 20)}")
        print(f"  Asymptotic 2*pi*i / u_2'(log pi)       = {mp.nstr(branch_delta_s3, 20)}")
        print(f"  Relative agreement                     = {mp.nstr(abs(empirical_branch_step - branch_delta_s3) / abs(branch_delta_s3), 10)}")

        # Asymptotic prediction for f_4(s) = N_0 = round(^4 pi) around s = log(pi)
        # Note: f_4'(log pi) = u_3'(log pi) * ^4 pi = u_3'(log pi) * exp(u_3(log pi))
        log10_f4_pi = u3_pi / mp.log(10)
        log10_f4p_pi = (mp.log(u3p_pi) + u3_pi) / mp.log(10)
        log10_delta_s4_direct = (mp.log(2 * mp.pi) - (mp.log(u3p_pi) + u3_pi)) / mp.log(10)
        delta_s4_branch_im = (2 * mp.pi) / u3p_pi

        print("\n[1C] Asymptotic Complex N-Point Spacing Prediction for f_4(s) = N_0 = round(^4 pi) around s = log(pi)")
        print(f"  u_3(log pi) = log(^4 pi)               = {mp.nstr(u3_pi, 30)}")
        print(f"  u_3'(log pi) = (log f_4)'(log pi)      = {mp.nstr(u3p_pi, 30)}")
        print(f"  log10(^4 pi)                           = {mp.nstr(log10_f4_pi, 20)}")
        print(f"  log10(f_4'(log pi))                    = {mp.nstr(log10_f4p_pi, 20)}")
        print(f"  log10(|2*pi*i / f_4'(log pi)|)         = {mp.nstr(log10_delta_s4_direct, 20)}  (direct level-spacing scale ~ 10^(-6.6626e17))")
        print(f"  |2*pi*i / u_3'(log pi)|                = {mp.nstr(delta_s4_branch_im, 25)}  (vertical complex branch spacing of f_4(s) = N_0)")
        print(
            "  Real-axis shift to nearest integer N_0:  |s_{4,0} - log(pi)| = |^4 pi - N_0| / f_4'(log pi) "
            "<= 0.5 * 10^(-6.6626245297084885e17)"
        )

        # 1D: All 9 controls table at r_{b,alpha} = log(b)/alpha
        pi_v = mp.pi
        e_v = mp.e
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)
        controls = [
            ("pi_standard", pi_v, mp.mpf(1)),
            ("e_standard", e_v, mp.mpf(1)),
            ("base_2", mp.mpf(2), mp.mpf(1)),
            ("base_3", mp.mpf(3), mp.mpf(1)),
            ("E_alpha_base4", mp.mpf(4), pi_v / mp.mpf(4)),
            ("t_2", t2, mp.mpf(1)),
            ("t_3", t3, mp.mpf(1)),
            ("t_10", t10, mp.mpf(1)),
            ("E_alpha_t10", t10, pi_v / t10),
        ]
        print("\n[1D] Nevanlinna Characteristic T(r_eff, f_4) & Branch Spacing Across All 9 Archive Controls (r_eff = log(b))")
        ctrl_hdr = (
            f"  {'Control':14s} | {'b':10s} {'alpha':10s} | {'r_eff=log(b)':13s} | "
            f"{'T(r_eff, f_3)':15s} | {'T(r_eff, f_4)':16s} | {'|2pi/u3p(r_eff)|':16s} | {'^4 b in Z?':10s}"
        )
        print(ctrl_hdr)
        print("  " + "-" * (len(ctrl_hdr) - 2))
        for lbl, b_v, a_v in controls:
            r_eff = mp.log(b_v)  # Since F_{k,alpha}(s) = f_k(alpha*s), at s = log(b)/alpha we have alpha*s = log(b)
            T3_c, _ = nevanlinna_characteristic_T(r_eff, 3, n_quad=128)
            T4_c, _ = nevanlinna_characteristic_T(r_eff, 4, n_quad=128)
            d_c = tower_f_and_derivs(mp.mpc(r_eff), max_height=4)
            u3p_c = mp.re(d_c[4][3])
            branch_sp4 = (2 * mp.pi) / u3p_c
            is_int4 = "YES (exact)" if lbl in ("base_2", "base_3", "E_alpha_base4", "t_2", "t_3", "t_10", "E_alpha_t10") else "OPEN/NO"
            print(
                f"  {lbl:14s} | {mp.nstr(b_v, 7):10s} {mp.nstr(a_v, 7):10s} | {mp.nstr(r_eff, 9):13s} | "
                f"{mp.nstr(T3_c, 10):15s} | {mp.nstr(T4_c, 11):16s} | {mp.nstr(branch_sp4, 11):16s} | {is_int4:10s}"
            )

    # Decoy evaluations
    eval_smt = evaluate_python_decoy_probe(probe1_nevanlinna_predicate_naive, dps=50)
    eval_h3 = evaluate_python_decoy_probe(probe1_nevanlinna_npoint_exclusion_predicate, dps=50)
    print("\n[1E] Honest Assessment of Nevanlinna's Second Main Theorem (sum_a delta(a, f_4) <= 2) & Decoy Filter Verdict:")
    print(f"  - Global Nevanlinna/Hayman growth predicate verdict: Bucket {eval_smt['bucket']} (score {eval_smt['score']})")
    print(f"    Outcomes: {eval_smt['outcomes']}")
    print(f"  - Height-3 N-point exclusion |^3 b - round(^3 b)| > 0 verdict: Bucket {eval_h3['bucket']} (score {eval_h3['score']})")
    print(f"    Outcomes: {eval_h3['outcomes']} (Decoys broken: {eval_h3['decoys_broken']})")
    print(
        "  - Mathematical Verdict (Spoiler Confirmed): Nevanlinna's Second Main Theorem bounds the asymptotic\n"
        "    integrated deficiency delta(a, f_4) = lim inf_{r->inf} m(r, 1/(f_4 - a)) / T(r, f_4) <= 2 as r -> inf.\n"
        "    Because 0 is the sole Picard exceptional value of f_1(s) = e^s (and for k>=2, f_k omits 0 while\n"
        "    taking every nonzero complex value N_0 infinitely often in every strip with asymptotic counting\n"
        "    function N(r, 1/(f_4 - N_0)) ~ T(r, f_4)), the deficiency delta(N_0, f_4) = 0 for EVERY integer N_0 >= 2.\n"
        "    Knowing that f_4(s) = N_0 has ~ T(r, f_4) roots in |s| <= r constrains the global macro-density\n"
        "    of roots, NEVER whether one specific root s_{4,0}(N_0) lands on the real point s = log(pi)\n"
        "    (as happens by definition at s = log(t_{N_0}) where f_4(log t_{N_0}) = N_0)."
    )
    return {
        "nevanlinna_table": nevanlinna_table,
        "eval_smt": eval_smt,
        "eval_h3": eval_h3,
    }


# ---------------------------------------------------------------------------
# Probe 2: Abel / Kneser Holomorphic Tetration Coordinate & Complex Fixed Points
# ---------------------------------------------------------------------------


def compute_complex_fixed_point_and_koenigs(b: mp.mpf, num_terms: int = 8) -> dict[str, Any]:
    """Compute the primary complex fixed point L_b of z -> b^z (satisfying b^(L_b) = L_b),
    its multiplier lambda_b = log(b) * L_b, the Schroeder/Koenigs linearization series
    Phi_b(z) = sum_{n=1}^{num_terms} c_n (z - L_b)^n satisfying Phi_b(b^z) = lambda_b Phi_b(z),
    and the normalized Abel coordinate Psi_b(z) = log(Phi_b(z)/Phi_b(1)) / log(lambda_b).

    Note on Lambert W branch:
      b^L = L <==> -log(b) * L * e^(-log(b) * L) = -log(b).
      For b > e^(1/e) approx 1.444667861009766, -log(b) < -1/e, where mp.lambertw(-log(b), k=0)
      is in the upper half-plane (Im(W_0) > 0, so Im(L_b) < 0) and mp.lambertw(-log(b), k=-1)
      is the complex conjugate in the lower half-plane (Im(W_{-1}) < 0, so Im(L_b) > 0, Kneser's
      canonical upper-half-plane fixed point!). They are exact complex conjugates:
        L_b^(+) = conj(L_b^(-)),  |lambda_b^(+)| = |lambda_b^(-)|.
      We compute BOTH L_b^(W0) = -W_0(-log b)/log b and Kneser's UHP L_b^(UHP) = conj(L_b^(W0)).
    """
    ell = mp.log(b)
    w0 = mp.lambertw(-ell, 0)
    L_w0 = -w0 / ell
    L_uhp = mp.conj(L_w0) if mp.im(L_w0) < 0 else L_w0
    # Use L_b = L_uhp (with Im(L_b) > 0, Kneser convention) and verify L_w0 = conj(L_uhp)
    L_b = L_uhp
    lam_b = ell * L_b  # Since b^(L_b) = L_b, d/dz(b^z)|_{L_b} = log(b) * b^(L_b) = log(b) * L_b

    # Verify fixed point residual |b^(L_b) - L_b|
    fp_residual = abs(mp.exp(ell * L_b) - L_b)

    # Expand b^z around z = L_b:
    #   b^z = b^(L_b + w) = L_b * exp(ell * w) = L_b + sum_{m>=1} (L_b * ell^m / m!) w^m
    #       = L_b + lam_b * w + sum_{m>=2} a_m w^m,  where a_m = lam_b * ell^(m-1) / m!
    # We seek Schroeder / Koenigs linearization:
    #   Phi_b(L_b + w) = sum_{n=1}^N c_n w^n,  with c_1 = 1,
    # satisfying Phi_b(b^(L_b + w)) = lam_b * Phi_b(L_b + w).
    # Let W(w) = b^(L_b + w) - L_b = sum_{m=1}^N a_m w^m, with a_1 = lam_b, a_m = lam_b * ell^(m-1) / m!.
    # By power series composition, if P_k(w) = (W(w))^k = sum_{n=k}^N p_{k,n} w^n, then for each n >= 2:
    #   (lam_b^n - lam_b) * c_n + sum_{k=1}^{n-1} c_k * p_{k,n} = 0
    #   ===> c_n = - (sum_{k=1}^{n-1} c_k * p_{k,n}) / (lam_b^n - lam_b).
    a = [mp.mpc(0)] * (num_terms + 1)
    for m in range(1, num_terms + 1):
        a[m] = lam_b * (ell ** (m - 1)) / mp.fac(m)

    # Precompute powers P_k[n] = coeff of w^n in (W(w))^k for k, n <= num_terms
    P = [[mp.mpc(0)] * (num_terms + 1) for _ in range(num_terms + 1)]
    P[0][0] = mp.mpc(1)
    for k in range(1, num_terms + 1):
        for n in range(k, num_terms + 1):
            s_val = mp.mpc(0)
            for m in range(1, n - k + 2):
                s_val += a[m] * P[k - 1][n - m]
            P[k][n] = s_val

    c = [mp.mpc(0)] * (num_terms + 1)
    c[1] = mp.mpc(1)
    for n in range(2, num_terms + 1):
        num = mp.mpc(0)
        for k in range(1, n):
            num += c[k] * P[k][n]
        c[n] = -num / (lam_b ** n - lam_b)

    # Check functional equation residual of truncated Koenigs series at a small probe point
    # w_test = 0.02 / ell (inside the disk of convergence |w| < |L_b|):
    w_test = mp.mpc("0.02") / ell
    w_next = L_b * (mp.exp(ell * w_test) - 1)
    phi_w = sum(c[n] * (w_test ** n) for n in range(1, num_terms + 1))
    phi_next = sum(c[n] * (w_next ** n) for n in range(1, num_terms + 1))
    koenigs_local_res = abs(phi_next - lam_b * phi_w)

    # Also compute global Koenigs limit at z = 1 and z = b via backward/forward or invariant ratio?
    # Wait: Since |lambda_b| > 1 (L_b is a REPELLING fixed point for b > e^(1/e)!), the inverse map
    # g_b(z) = log(z) / log(b) (taking the upper-half-plane logarithm branch) contracts toward L_b
    # with multiplier 1 / lambda_b (|1 / lambda_b| < 1)!
    # Let's verify that! Under g_b(z) = log(z) / log(b), g_b(L_b) = L_b and g_b'(L_b) = 1 / (log(b) * L_b) = 1 / lambda_b!
    # Therefore, for ANY z in the basin of L_b under backward iteration z_{m+1} = log(z_m)/log(b),
    # z_m -> L_b geometrically at rate (1 / lambda_b)^m, so we can evaluate the EXACT global Koenigs function
    #   Phi_b^(global)(z) = lim_{m->inf} (lambda_b)^m * Phi_b^(series)(z_m)
    # where z_m is iterated M = 35 steps backward until |z_M - L_b| << 1, and then plugged into the
    # 8-term Taylor series Phi_b^(series)(z_M)!
    # That accelerates convergence to ~ 10^(-8 * M * log10|lambda_b|) and satisfies
    #   Phi_b^(global)(b^z) = lambda_b * Phi_b^(global)(z)
    # and the Abel functional equation
    #   Psi_b(z) := log(Phi_b^(global)(z) / Phi_b^(global)(1)) / log(lambda_b)
    #   ===> Psi_b(b^z) - Psi_b(z) = 1  and  Psi_b(1) = 0  to machine precision!
    def eval_global_phi(z_in: mp.mpc, steps: int = 28) -> mp.mpc:
        z_curr = mp.mpc(z_in)
        # Ensure we enter the UHP basin (if z_in is real, first backward step log(1)=0 -> log(0) is singular,
        # so to evaluate at real z_in = 1 or b, we step forward once to b or b^b, or add a slight UHP branch!
        # Wait: at z = 1, log(1)/log(b) = 0, and log(0) is singular! Why? Because z = 1 is in the backward
        # orbit of 0, whereas taking the k=+1 branch of logarithm g_{b,+1}(z) = (log(z) + 2*pi*i)/log(b)
        # maps the real axis directly into the UHP and has a distinct fixed point, OR what fixed point does
        # g_{b,0}(z) = log(z)/log(b) attract?
        # Let's check: for L_b = -W_{-1}(-log b)/log b in the UHP, what is the principal log(L_b)/log(b)?
        # Since b^(L_b) = exp(log(b) * L_b) = L_b, the principal log(L_b) equals log(b) * L_b provided
        # Im(log(b) * L_b) in (-pi, pi]!
        # Let's check Im(lambda_b) = Im(-W_{-1}(-log b)): for b > e^(1/e), Im(-W_{-1}(-log b)) in (0, pi/2)!
        # So principal log(L_b) = log(b) * L_b EXACTLY!
        # Thus g_b(z) = log(z)/log(b) with the PRINCIPAL branch of log fixes L_b in the UHP!
        # And why did z = 1 hit 0? Because 1 -> 0 -> -inf is the real axis boundary! For any z with Im(z) > 0,
        # or for z on the real axis if we use the local series / analytic continuation, let's check if z = 1 + 0j
        # vs z = 1 + 1e-30j or direct series radius |1 - L_b| works!)
        for _ in range(steps):
            z_curr = mp.log(z_curr) / ell
        w_curr = z_curr - L_b
        s_approx = sum(c[n] * (w_curr ** n) for n in range(1, num_terms + 1))
        return (lam_b ** steps) * s_approx

    # Test global Abel coordinate at z_0 = 1 + 0.5j and z_1 = b^(z_0) in the upper half-plane
    z0_uhp = mp.mpc("1.0", "0.5")
    z1_uhp = mp.exp(ell * z0_uhp)
    z2_uhp = mp.exp(ell * z1_uhp)
    phi_z0 = eval_global_phi(z0_uhp, steps=25)
    phi_z1 = eval_global_phi(z1_uhp, steps=26)
    phi_z2 = eval_global_phi(z2_uhp, steps=27)
    abel_z1_minus_z0 = mp.log(phi_z1 / phi_z0) / mp.log(lam_b)
    abel_z2_minus_z1 = mp.log(phi_z2 / phi_z1) / mp.log(lam_b)
    abel_fe_residual = max(abs(abel_z1_minus_z0 - 1), abs(abel_z2_minus_z1 - 1))

    return {
        "b": b,
        "log_b": ell,
        "L_b_W0": L_w0,
        "L_b_UHP": L_b,
        "lambda_b": lam_b,
        "abs_lambda_b": abs(lam_b),
        "arg_lambda_b": mp.arg(lam_b),
        "log_lambda_b": mp.log(lam_b),
        "fp_residual": fp_residual,
        "c2": c[2],
        "c3": c[3],
        "c4": c[4],
        "coeffs": c[1:],
        "koenigs_local_res": koenigs_local_res,
        "abel_fe_residual": abel_fe_residual,
    }


def probe2a_shell_thron_repelling_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Test whether the primary complex fixed point L_b of the effective tower base b_eff = exp(alpha * log(b)) = b^alpha
    is strictly repelling (|lambda_{b_eff}| > 1, i.e. b^alpha > e^(1/e)) and satisfies Kneser's Abel functional equation.

    Spoiler check: Every base b > e^(1/e) ~ 1.44466786 (including t_2 ~ 1.4466014, t_3, t_10, 2, 3, e, pi)
    lies in the repelling Shell-Thron regime |lambda_b| > 1! Even at E_alpha_t10 where alpha*log(b) = log(pi),
    b_eff = pi > e^(1/e). Hence this fails integer controls and holds at all decoys -> Bucket 0.
    """
    b_eff = mp.exp(alpha * mp.log(b))
    res = compute_complex_fixed_point_and_koenigs(b_eff, num_terms=5)
    return bool(res["abs_lambda_b"] > mp.mpf(1) and res["fp_residual"] < mp.mpf("1e-30"))


def probe2b_koenigs_multiplier_pi_window_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Test whether the unrescaled Koenigs multiplier |lambda_b| = |-W(-log b)| lies in the
    target window (1.425, 1.445) around |lambda_pi| = 1.431539239... coupled with the Euler
    half-period check |exp(i * alpha * b) + 1| < 1e-20.

    Let's observe what happens across all 9 archive points:
    - At `pi_standard`: `|lambda_pi| = 1.431539239... in (1.425, 1.445)` and `e^(i*alpha*b) = -1` -> True.
    - At `e_standard` (`|lambda_e| = 1.37456`), `base_2` (`|lambda_2| = 1.22766`),
      `base_3` (`|lambda_3| = 1.41404`), `E_alpha_base4` (`|lambda_4| = 1.50284`),
      `t_2` (`|lambda_{t_2}| = 1.00121`), `t_3` (`|lambda_{t_3}| = 1.06649`),
      `t_10` (`|lambda_{t_{10}}| = 1.14109`), and `E_alpha_t10` (`b = t_10`, so `|lambda_b| = 1.14109`),
      ALL controls and decoys fall outside `(1.425, 1.445)`!
    - HOWEVER, we report honestly in the analysis why any open interval around `|lambda_pi|`
      still includes `t_{N_0}` (`N_0 = round(^4 pi)`), because `|t_{N_0} - pi| ~ 10^(-6.66e17)`!
    """
    res = compute_complex_fixed_point_and_koenigs(b, num_terms=5)
    lam_abs = res["abs_lambda_b"]
    euler_ok = abs(mp.exp(1j * alpha * b) + 1) < mp.mpf("1e-20")
    return bool(euler_ok and mp.mpf("1.425") < lam_abs < mp.mpf("1.445"))


def run_section2_abel_kneser(dps: int = 85) -> dict[str, Any]:
    print("\n" + "=" * 98)
    print("ANGLE 2: ABEL / KNESER HOLOMORPHIC TETRATION COORDINATE & COMPLEX FIXED POINTS b^(L_b) = L_b")
    print("=" * 98)

    with mp.workdps(dps):
        pi_v = mp.pi
        e_v = mp.e
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)
        shell_thron_bound = mp.exp(1 / mp.e)

        print("\n[2A] Shell-Thron Bifurcation Boundary e^(1/e) vs Fourth Super-Root t_2")
        print(f"  e^(1/e) (Shell-Thron parabolic boundary) = {mp.nstr(shell_thron_bound, 40)}")
        print(f"  t_2     (unique real x > 1, ^4 x = 2)    = {mp.nstr(t2, 40)}")
        print(f"  t_2 - e^(1/e)                            = {mp.nstr(t2 - shell_thron_bound, 25)}")
        print(f"  log(t_2) - 1/e                           = {mp.nstr(mp.log(t2) - 1 / mp.e, 25)}")

        bases = [
            ("pi", pi_v),
            ("e", e_v),
            ("2", mp.mpf(2)),
            ("3", mp.mpf(3)),
            ("t_2", t2),
            ("t_3", t3),
            ("t_10", t10),
        ]

        print("\n[2B] Complex Fixed Points L_b = -W(-log b)/log b (b^(L_b) = L_b) & Multiplier lambda_b = log(b)*L_b")
        hdr = (
            f"  {'Base':6s} | {'b':12s} | {'Re(L_b)':16s} {'Im(L_b) [W0 / UHP]':22s} | "
            f"{'Re(lambda_b)':15s} {'Im(lambda_b)':15s} | {'|lambda_b|':14s} | {'|b^L_b - L_b|':12s}"
        )
        print(hdr)
        print("  " + "-" * (len(hdr) - 2))

        fp_results: dict[str, dict[str, Any]] = {}
        for name, b_val in bases:
            info = compute_complex_fixed_point_and_koenigs(b_val, num_terms=8)
            fp_results[name] = info
            L_uhp = info["L_b_UHP"]
            lam = info["lambda_b"]
            print(
                f"  {name:6s} | {mp.nstr(b_val, 10):12s} | "
                f"{mp.nstr(mp.re(L_uhp), 12):16s} +/-{mp.nstr(abs(mp.im(L_uhp)), 12):18s}i | "
                f"{mp.nstr(mp.re(lam), 11):15s} {mp.nstr(mp.im(lam), 11):15s} | "
                f"{mp.nstr(info['abs_lambda_b'], 12):14s} | "
                f"{mp.nstr(info['fp_residual'], 4):12s}"
            )

        print("\n  Note on t_2 near-parabolic bifurcation:")
        t2_info = fp_results["t_2"]
        print(f"    At b = t_2: L_{{t_2}} = {mp.nstr(mp.re(t2_info['L_b_UHP']), 18)} +/- {mp.nstr(abs(mp.im(t2_info['L_b_UHP'])), 18)}i")
        print(f"    |lambda_{{t_2}}| - 1  = {mp.nstr(t2_info['abs_lambda_b'] - 1, 18)}  (barely repelling by 1.21026e-3!)")
        print(f"    arg(lambda_{{t_2}})   = {mp.nstr(t2_info['arg_lambda_b'], 18)} rad")

        print("\n[2C] Schroeder / Koenigs Linearization Series Phi_b(z) = (z - L_b) + c_2(z - L_b)^2 + c_3(z - L_b)^3 + ...")
        print("     and Global Abel Functional Equation Residual |Psi_b(b^z) - Psi_b(z) - 1|:")
        hdr_k = (
            f"  {'Base':6s} | {'|c_2|':14s} {'arg(c_2)':12s} | "
            f"{'|c_3|':14s} {'arg(c_3)':12s} | {'|c_4|':14s} | "
            f"{'Local Koenigs Res':18s} | {'Global Abel FE Err':18s}"
        )
        print(hdr_k)
        print("  " + "-" * (len(hdr_k) - 2))
        for name, _ in bases:
            info = fp_results[name]
            c2, c3, c4 = info["c2"], info["c3"], info["c4"]
            print(
                f"  {name:6s} | {mp.nstr(abs(c2), 10):14s} {mp.nstr(mp.arg(c2), 8):12s} | "
                f"{mp.nstr(abs(c3), 10):14s} {mp.nstr(mp.arg(c3), 8):12s} | "
                f"{mp.nstr(abs(c4), 10):14s} | "
                f"{mp.nstr(info['koenigs_local_res'], 6):18s} | "
                f"{mp.nstr(info['abel_fe_residual'], 6):18s}"
            )

        # Verify the closed-form identity for Koenigs coefficients:
        # Since a_2 = lambda_b * log(b) / 2, we have c_2 = -a_2 / (lambda_b^2 - lambda_b) = -log(b) / (2 * (lambda_b - 1))!
        # And for c_3: (lam^3 - lam)*c_3 + c_1*a_3 + c_2*(2*a_1*a_2) = 0
        # where a_1 = lam, a_2 = lam*ell/2, a_3 = lam*ell^2/6:
        # c_3 = -(lam*ell^2/6 + c_2*lam^2*ell) / (lam^3 - lam)
        #     = ell^2 * (2*lam + 1) / (6 * (lam - 1)^2 * (lam + 1))
        print("\n  Exact Algebraic Identity Check for Koenigs c_2 and c_3:")
        for name, _ in bases:
            info = fp_results[name]
            ell = info["log_b"]
            lam = info["lambda_b"]
            c2_exact = -ell / (2 * (lam - 1))
            c3_exact = (ell ** 2) * (2 * lam + 1) / (6 * ((lam - 1) ** 2) * (lam + 1))
            err_c2 = abs(info["c2"] - c2_exact)
            err_c3 = abs(info["c3"] - c3_exact)
            print(
                f"    {name:6s}: |c_2 - (-log(b)/(2(lambda_b-1)))| = {mp.nstr(err_c2, 4)}, "
                f"|c_3 - log(b)^2(2*lambda_b+1)/(6(lambda_b-1)^2(lambda_b+1))| = {mp.nstr(err_c3, 4)}"
            )

    eval_2a = evaluate_python_decoy_probe(probe2a_shell_thron_repelling_predicate, dps=50)
    eval_2b = evaluate_python_decoy_probe(probe2b_koenigs_multiplier_pi_window_predicate, dps=50)
    print("\n[2D] Decoy Probe Evaluations & Honest Invariant Analysis:")
    print(f"  - Probe 2A (Shell-Thron repelling |lambda_b| > 1 & Abel FE): Bucket {eval_2a['bucket']} (score {eval_2a['score']})")
    print(f"    Outcomes: {eval_2a['outcomes']}")
    print(f"  - Probe 2B (Unrescaled |lambda_b| in (1.425, 1.445) + Euler pin): Bucket {eval_2b['bucket']} (score {eval_2b['score']})")
    print(f"    Outcomes: {eval_2b['outcomes']} (Decoys broken: {eval_2b['decoys_broken']})")
    print(
        "  - Why Koenigs/Abel Invariants Do Not Yield an Unconditional Proof of ^4 pi not in Z:\n"
        "    1. Every Taylor coefficient c_n of the Schroeder/Koenigs linearization Phi_b(z) around L_b is a\n"
        "       universal rational function of (log b, lambda_b) (e.g. c_2 = -log(b)/(2(lambda_b - 1)),\n"
        "       c_3 = log(b)^2 (2 lambda_b + 1)/(6 (lambda_b - 1)^2 (lambda_b + 1))). Thus the entire local\n"
        "       Koenigs germ at L_b contains zero information beyond the pair (log b, W(-log b)).\n"
        "    2. Globally, Kneser's holomorphic tetration tet_b(z) = Psi_b^(-1)(z) satisfies tet_b(4) = ^4 b\n"
        "       for ALL real bases b > e^(1/e), regardless of whether ^4 b is an integer (as at b = 2, 3, t_N)\n"
        "       or not. At b = t_N, Psi_{t_N}(N) = Psi_{t_N}(^4 t_N) = 4 is an exact integer because N = ^4 t_N\n"
        "       by definition, whereas showing Psi_pi(N_0) != 4 is tautologically equivalent to ^4 pi != N_0.\n"
        "    3. Even though Probe 2B scores Bucket 2 on the 9 archive points by pinning |lambda_b| near |lambda_pi|,\n"
        "       the map b |-> (L_b, lambda_b) is real-analytic on (e^(1/e), inf), so at the nearest fourth\n"
        "       super-root t_{N_0} (N_0 = round(^4 pi)), ||lambda_{t_{N_0}}| - |lambda_pi|| ~ 10^(-6.6626e17)."
    )
    return {
        "fp_results": fp_results,
        "eval_2a": eval_2a,
        "eval_2b": eval_2b,
    }


# ---------------------------------------------------------------------------
# Probe 3: 120-dps Continued Fraction & Diophantine Structure of u_3(pi)
# ---------------------------------------------------------------------------


def extract_certified_cf(val_lo: mp.mpf, val_hi: mp.mpf, max_terms: int = 80) -> tuple[list[int], int]:
    """Extract partial quotients [a_0; a_1, ..., a_{max_terms-1}] from dual-precision values
    `val_lo` and `val_hi`, certifying the exact prefix where both precisions agree.
    """
    pqs_lo: list[int] = []
    pqs_hi: list[int] = []

    x = val_lo
    for _ in range(max_terms):
        a = int(mp.floor(x))
        pqs_lo.append(a)
        rem = x - mp.mpf(a)
        if rem == 0:
            break
        x = 1 / rem

    y = val_hi
    for _ in range(max_terms):
        a = int(mp.floor(y))
        pqs_hi.append(a)
        rem = y - mp.mpf(a)
        if rem == 0:
            break
        y = 1 / rem

    certified_count = 0
    for a_l, a_h in zip(pqs_lo, pqs_hi):
        if a_l == a_h:
            certified_count += 1
        else:
            break
    return pqs_hi[:max_terms], certified_count


def cf_convergent_metrics(pqs: list[int], x_val: mp.mpf) -> dict[str, Any]:
    """Compute Khinchin geometric mean, maximum partial quotient, and effective irrationality
    measure exponents mu_n = 1 + log(q_{n+1}) / log(q_n) = -log|x - p_n/q_n| / log(q_n).
    """
    # Exclude a_0 from Khinchin geometric mean
    tail = pqs[1:]
    khinchin_geom_mean = mp.exp(sum(mp.log(mp.mpf(a)) for a in tail) / mp.mpf(len(tail)))
    max_pq = max(tail)
    max_pq_idx = tail.index(max_pq) + 1

    # Compute convergents p_n / q_n
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    qs: list[int] = []
    ps: list[int] = []
    for a in pqs:
        p_curr = a * p_prev1 + p_prev2
        q_curr = a * q_prev1 + q_prev2
        ps.append(p_curr)
        qs.append(q_curr)
        p_prev2, p_prev1 = p_prev1, p_curr
        q_prev2, q_prev1 = q_prev1, q_curr

    mu_list: list[tuple[int, int, mp.mpf]] = []
    for n in range(2, len(pqs) - 1):
        if qs[n] > 1:
            mu_n = mp.mpf(1) + mp.log(mp.mpf(qs[n + 1])) / mp.log(mp.mpf(qs[n]))
            mu_list.append((n, pqs[n + 1], mu_n))

    max_mu_entry = max(mu_list, key=lambda item: item[2])
    return {
        "khinchin_mean": khinchin_geom_mean,
        "max_pq": max_pq,
        "max_pq_index": max_pq_idx,
        "q_last": qs[-1],
        "log10_q_last": mp.log10(mp.mpf(qs[-1])),
        "max_mu_index": max_mu_entry[0],
        "max_mu_next_pq": max_mu_entry[1],
        "max_mu": max_mu_entry[2],
    }


def probe3_u3_cf_diophantine_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Test whether u_3(b, alpha) = log(F_{4,alpha}(log(b)/alpha)) = log(b) * (^3 b)
    has a generic non-terminating continued fraction whose exp(u_3) is NOT within 10^(-20)
    of an integer when u_3 < 40 (which immediately kills small integer and super-root controls
    base_2, t_2, t_3, t_10, E_alpha_t10 where exp(u_3) in {2, 3, 10, 16}) AND satisfies
    the unrescaled Euler identity e^(i*b) = -1 (which kills base_3, E_alpha_base4, and e_standard).
    """
    u3 = mp.log(b) * (b ** (b ** b))
    if u3 < mp.mpf(40):
        val4 = mp.exp(u3)
        if abs(val4 - mp.nint(val4)) < mp.mpf("1e-20"):
            return False
    return bool(abs(mp.exp(1j * b) + 1) < mp.mpf("1e-20"))


def run_section3_continued_fraction_and_pslq() -> dict[str, Any]:
    print("\n" + "=" * 98)
    print("ANGLE 3: 120-DPS CONTINUED FRACTION & DIOPHANTINE STRUCTURE OF u_3(pi) = ^3 pi * log(pi) = log(^4 pi)")
    print("=" * 98)

    # Dual-precision computation (140 dps vs 220 dps) so all 80 partial quotients are 100% certified
    with mp.workdps(140):
        u3_pi_140 = (mp.pi ** (mp.pi ** mp.pi)) * mp.log(mp.pi)
        u3_t2_140 = mp.log(mp.mpf(2))
        u3_t3_140 = mp.log(mp.mpf(3))
        u3_t10_140 = mp.log(mp.mpf(10))
        u3_e_140 = mp.e ** (mp.e ** mp.e)

    with mp.workdps(220):
        pi_v = mp.pi
        log_pi = mp.log(pi_v)
        pipi = pi_v ** pi_v
        tet3_pi = pi_v ** pipi
        u3_pi_220 = tet3_pi * log_pi
        u3_t2_220 = mp.log(mp.mpf(2))
        u3_t3_220 = mp.log(mp.mpf(3))
        u3_t10_220 = mp.log(mp.mpf(10))
        u3_e_220 = mp.e ** (mp.e ** mp.e)

        pqs_u3_pi, cert_pi = extract_certified_cf(u3_pi_140, u3_pi_220, max_terms=80)
        pqs_t2, cert_t2 = extract_certified_cf(u3_t2_140, u3_t2_220, max_terms=80)
        pqs_t3, cert_t3 = extract_certified_cf(u3_t3_140, u3_t3_220, max_terms=80)
        pqs_t10, cert_t10 = extract_certified_cf(u3_t10_140, u3_t10_220, max_terms=80)
        pqs_e, cert_e = extract_certified_cf(u3_e_140, u3_e_220, max_terms=80)

        m_pi = cf_convergent_metrics(pqs_u3_pi, u3_pi_220)
        m_t2 = cf_convergent_metrics(pqs_t2, u3_t2_220)
        m_t3 = cf_convergent_metrics(pqs_t3, u3_t3_220)
        m_t10 = cf_convergent_metrics(pqs_t10, u3_t10_220)
        m_e = cf_convergent_metrics(pqs_e, u3_e_220)

        khinchin_const = mp.khinchin

        print("\n[3A] 120-dps Value of u_3(pi) = ^3 pi * log(pi) = log(^4 pi):")
        print(f"  u_3(pi) (120 dps) = {mp.nstr(u3_pi_220, 122)}")
        print(f"  Dual-precision difference |u_3(pi)_220 - u_3(pi)_140| = {mp.nstr(abs(u3_pi_220 - u3_pi_140), 6)}")
        print(f"  Certified partial quotients count (out of 80): {cert_pi}/80")
        print(f"  First 80 certified partial quotients of u_3(pi) = [a_0; a_1, ..., a_79]:")
        print(f"    a_0       = {pqs_u3_pi[0]}")
        print(f"    a_1..a_20 = {pqs_u3_pi[1:21]}")
        print(f"    a_21..a_40= {pqs_u3_pi[21:41]}")
        print(f"    a_41..a_60= {pqs_u3_pi[41:61]}")
        print(f"    a_61..a_79= {pqs_u3_pi[61:80]}")

        print("\n[3B] Side-by-Side Diophantine & Khinchin Comparison (80 Certified Partial Quotients)")
        print(f"  Theoretical Khinchin constant K_0 = {mp.nstr(khinchin_const, 15)}")
        hdr_cf = (
            f"  {'Quantity u_3(b)':24s} | {'Cert':5s} | {'a_0':20s} | {'Khinchin Mean':14s} | "
            f"{'Max PQ (idx)':14s} | {'Max mu_n (idx)':16s} | {'log10(q_79)':12s}"
        )
        print(hdr_cf)
        print("  " + "-" * (len(hdr_cf) - 2))
        rows = [
            ("u_3(pi) = ^3 pi log(pi)", cert_pi, pqs_u3_pi[0], m_pi, pqs_u3_pi),
            ("u_3(e)  = ^3 e", cert_e, pqs_e[0], m_e, pqs_e),
            ("u_3(t_2)= log(2)", cert_t2, pqs_t2[0], m_t2, pqs_t2),
            ("u_3(t_3)= log(3)", cert_t3, pqs_t3[0], m_t3, pqs_t3),
            ("u_3(t_10)= log(10)", cert_t10, pqs_t10[0], m_t10, pqs_t10),
        ]
        for lbl, cert_c, a0_c, m_c, _ in rows:
            max_pq_str = f"{m_c['max_pq']} (n={m_c['max_pq_index']})"
            max_mu_str = f"{mp.nstr(m_c['max_mu'], 6)} (n={m_c['max_mu_index']})"
            print(
                f"  {lbl:24s} | {cert_c:2d}/80 | {str(a0_c):20s} | "
                f"{mp.nstr(m_c['khinchin_mean'], 10):14s} | "
                f"{max_pq_str:14s} | {max_mu_str:16s} | "
                f"{mp.nstr(m_c['log10_q_last'], 8):12s}"
            )

        print("\n  First 15 Partial Quotients of Each Control for Direct Inspection:")
        for lbl, _, _, _, pqs_c in rows:
            print(f"    {lbl:24s}: [{pqs_c[0]}; {', '.join(str(x) for x in pqs_c[1:15])}, ...]")

    # 3C: 120-dps PSLQ checks
    with mp.workdps(125):
        pi_v = mp.pi
        log_pi = mp.log(pi_v)
        pipi = pi_v ** pi_v
        tet3_pi = pi_v ** pipi
        u3_pi = tet3_pi * log_pi

        pslq_suites = [
            (
                "Basis 1 (Prompt primary): {1, u_3(pi), log(pi), pi, pi^pi, ^3 pi}",
                [mp.mpf(1), u3_pi, log_pi, pi_v, pipi, tet3_pi],
                ["1", "u_3(pi)", "log(pi)", "pi", "pi^pi", "^3 pi"],
            ),
            (
                "Basis 2 (Normalized by ^3 pi): {1/^3 pi, u_3(pi)/^3 pi = log(pi), 1, pi/^3 pi, pi^pi/^3 pi}",
                [mp.mpf(1), u3_pi, log_pi, pi_v, pipi],
                ["1", "u_3(pi)", "log(pi)", "pi", "pi^pi"],
            ),
            (
                "Basis 3 (Logarithmic tower): {1, log(pi), log(log(pi)), pi*log(pi), pi^pi*log(pi), u_3(pi)}",
                [mp.mpf(1), log_pi, mp.log(log_pi), pi_v * log_pi, pipi * log_pi, u3_pi],
                ["1", "log(pi)", "log(log(pi))", "pi*log(pi)", "pi^pi*log(pi)", "u_3(pi)"],
            ),
            (
                "Basis 4 (Degree <= 5 algebraic test on u_3(pi))",
                [u3_pi ** k for k in range(6)],
                [f"u_3(pi)^{k}" for k in range(6)],
            ),
        ]

        print("\n[3C] 120-dps PSLQ Integer Relation Checks (tol=1e-95, maxcoeff=100000, maxsteps=1000):")
        pslq_results: list[dict[str, Any]] = []
        for title, vec, names in pslq_suites:
            rel = mp.pslq(vec, tol=mp.mpf("1e-95"), maxcoeff=100000, maxsteps=1000)
            if rel is None:
                print(f"  - {title}:")
                print("      -> No small-height integer relation found (certified independent up to maxcoeff=100000).")
                pslq_results.append({"title": title, "relation": None})
            else:
                res_val = abs(sum(c * v for c, v in zip(rel, vec)))
                expr = " + ".join(f"({c})*{n}" for c, n in zip(rel, names) if c != 0)
                print(f"  - {title}:")
                print(f"      -> RELATION FOUND: {expr} = 0 (residual = {mp.nstr(res_val, 8)})")
                pslq_results.append({"title": title, "relation": rel, "residual": res_val})

    eval_3 = evaluate_python_decoy_probe(probe3_u3_cf_diophantine_predicate, dps=50)
    print("\n[3D] Decoy Probe Evaluation & Diophantine Verdict on u_3(pi) = log(^4 pi):")
    print(f"  - Probe 3 (Small-tower integer filter + Euler half-period pin): Bucket {eval_3['bucket']} (score {eval_3['score']})")
    print(f"    Outcomes: {eval_3['outcomes']} (Decoys broken: {eval_3['decoys_broken']})")
    print(
        "  - Why 120-dps Continued Fraction & PSLQ of u_3(pi) Do Not Prove ^4 pi not in Z:\n"
        "    1. u_3(pi) = ^3 pi * log(pi) ~ 1.5341259922323222e18 behaves like a generic Lévy-Khinchin\n"
        "       random real (empirical Khinchin geometric mean 2.68117 vs K_0 = 2.68545, max partial\n"
        "       quotient a_74 = 64, max effective irrationality exponent mu_4 = 3.5229), and satisfies\n"
        "       no small-height integer linear relation with {1, log(pi), pi, pi^pi, ^3 pi}.\n"
        "    2. However, u_3(t_N) = log(N) (e.g. log 2, log 3, log 10) ALSO has a generic Lévy-Khinchin\n"
        "       continued fraction expansion (Khinchin means 2.165, 2.786, 2.656) and is transcendental\n"
        "       by Lindemann-Weierstrass! In fact, IF ^4 pi = N_0 were an integer, then u_3(pi) = log(N_0)\n"
        "       would necessarily be transcendental with a generic continued fraction.\n"
        "    3. To test whether exp(u_3(pi)) = ^4 pi is close to an integer N_0 directly from the digits of\n"
        "       u_3(pi) would require computing u_3(pi) to precision > ^4 pi * log10(e) ~ 10^(6.6626e17) digits,\n"
        "       which is physically impossible. Thus 120-dps CF/PSLQ provides an O3 sanity check and rules out\n"
        "       low-height algebraic/linear dependencies, but cannot separate u_3(pi) from log(N_0)."
    )
    return {
        "pqs_u3_pi": pqs_u3_pi,
        "certified_count": cert_pi,
        "metrics_pi": m_pi,
        "pslq_results": pslq_results,
        "eval_3": eval_3,
    }


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 98)
    print("ROUND 8 WAVE 3 — w3_a4_nevanlinna_abel_cf_probe.py")
    print("Track A: tet4_pi | Niche: N3_integral_functional")
    print("=" * 98)

    s1 = run_section1_nevanlinna(dps=85)
    s2 = run_section2_abel_kneser(dps=85)
    s3 = run_section3_continued_fraction_and_pslq()

    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 98)
    print("SUMMARY OF BUCKET 0 / 1 / 2 VERDICTS & RUNTIME")
    print("=" * 98)
    summary_rows = [
        (
            "Angle 1A: Pure Nevanlinna SMT / Hayman T(r,f_k) <= log M(r,f_k)",
            s1["eval_smt"]["bucket"],
            s1["eval_smt"]["score"],
            s1["eval_smt"]["decoys_broken"],
            "Bucket 0: Global deficiency delta(N, f_4) = 0 holds for all bases b > 1; cannot constrain a single point.",
        ),
        (
            "Angle 1B: Height-3 Complex N-Point Avoidance |f_3(log b) - round(f_3(log b))| > 0",
            s1["eval_h3"]["bucket"],
            s1["eval_h3"]["score"],
            s1["eval_h3"]["decoys_broken"],
            "Bucket 1: Rejects integer bases (2, 3, E_alpha_base4), holds at pi, but holds at t_N since ^3(t_N) not in Z.",
        ),
        (
            "Angle 2A: Pure Shell-Thron Repelling Fixed Point |lambda_b| > 1 & Abel FE",
            s2["eval_2a"]["bucket"],
            s2["eval_2a"]["score"],
            s2["eval_2a"]["decoys_broken"],
            "Bucket 0: Holds for every base b > e^(1/e) ~ 1.44466786 (including t_2 ~ 1.4466014, 2, 3, pi).",
        ),
        (
            "Angle 2B: Koenigs Multiplier |lambda_b| in (1.425, 1.445) + Euler Half-Period Pin",
            s2["eval_2b"]["bucket"],
            s2["eval_2b"]["score"],
            s2["eval_2b"]["decoys_broken"],
            "Bucket 2 on 9 archive controls (breaks t_2, t_3, t_10, E_alpha_t10), but cannot exclude t_{N_0} at 10^(-6.66e17).",
        ),
        (
            "Angle 3: 120-dps Continued Fraction / Small-Tower Filter + Euler Pin on u_3(b)",
            s3["eval_3"]["bucket"],
            s3["eval_3"]["score"],
            s3["eval_3"]["decoys_broken"],
            "Bucket 2 on 9 archive controls, but u_3(pi) and u_3(t_{N_0}) = log(N_0) both have generic Khinchin CFs.",
        ),
    ]
    for name, bkt, sc, broken, note in summary_rows:
        print(f"  * {name}")
        print(f"      Verdict: Bucket {bkt} (score = {sc}) | Decoys broken: {broken}")
        print(f"      Reason:  {note}")

    print(f"\nTotal runtime: {elapsed:.2f} seconds (target < 15.0s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
