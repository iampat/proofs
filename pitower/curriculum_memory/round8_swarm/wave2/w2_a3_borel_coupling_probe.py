"""Round 8 Wave 2 micro-worker: w2_a3_borel_coupling_probe.

Track A: tet4_pi
Niche: N2_deriv_pinning

Designs and numerically tests 3 concrete analytic constructions in `mpmath` (at 80+ dps)
that attempt to couple BOTH:
  (1) Derivative normalization E_alpha'(0) = alpha = 1, AND
  (2) Euler's half-period relation E_alpha(i * b) = exp(i * alpha * b) = -1
directly to the iterated exponential tower f_k(s) = ^k(e^s) (or its Borel transform,
simultaneous contour / Jensen-Poisson formula, and Schwarzian / Wronskian differential
couplings).

Evaluates each construction and its failure modes rigorously with `evaluate_python_decoy_probe`
from `prm_search.round8_archive` across:
  - Target: `pi_standard = (pi, 1)`
  - Positive controls: `e_standard = (e, 1)`, `^3 pi`, `^4 e`, `^4(5/2)`
  - Integer negative controls: `base_2 = (2, 1)`, `base_3 = (3, 1)`, `E_alpha_base4 = (4, pi/4)`
  - Decoys: `t_2 = (t_2, 1)`, `t_3 = (t_3, 1)`, `t_10 = (t_10, 1)`, `E_alpha_t10 = (t_10, pi/t_10)`
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import mpmath as mp
import sympy as sp

PITOWER_DIR = Path(__file__).resolve().parents[3]
if str(PITOWER_DIR) not in sys.path:
    sys.path.insert(0, str(PITOWER_DIR))

from prm_search.round8_archive import (
    compute_super_root4,
    evaluate_python_decoy_probe,
)


# ---------------------------------------------------------------------------
# Construction 1: Borel-Laplace Transform of the Tree-Exponential Series T_k(s)/s
#                 (Form F7) under E_alpha
# ---------------------------------------------------------------------------
# Mathematical Analysis:
# Let f_k(s) = ^k(e^s) and T_k(s) = s * f_{k-1}(s) so that f_k(s) = exp(T_k(s)).
# Specifically:
#   T_1(s) = s
#   T_2(s) = s * e^s
#   T_3(s) = s * exp(s * e^s)
#   T_4(s) = s * exp(s * exp(s * e^s)) = \sum_{n=1}^\infty a_{4,n} s^n / (n-1)!
# Notice that T_k(s) / s = f_{k-1}(s) = \sum_{m=0}^\infty c_{k,m} s^m / m!
# where c_{4,m} are the rooted-tree / Bell-tower integers:
#   c_{4,0} = 1, c_{4,1} = 1, c_{4,2} = 3, c_{4,3} = 12, c_{4,4} = 65, c_{4,5} = 436, ...
#
# There are TWO natural ways to couple E_alpha(z) = exp(alpha * z) to the tower T_k(s)/s:
#   (1A) Canonical E_alpha-Logarithm Coupling (L_alpha(b) = log(b)/alpha):
#        Here step m -> m+1 applies E_alpha(y * L_alpha(b)) = exp(alpha * y * log(b)/alpha) = b^y.
#        In the s = L_alpha(b) = log(b)/alpha chart, each E_alpha step multiplies by alpha,
#        so T_{k,alpha}^{(canon)}(L_alpha(b)) / L_alpha(b) = f_{k-1}(alpha * L_alpha(b)) = f_{k-1}(log b) = ^{k-1} b!
#        Crucial finding: under canonical logarithm rescaling s_alpha = log(b)/alpha,
#        the Borel-Laplace transform
#          \int_0^\infty e^{-t} B(T_{k,alpha}/s)(t * s_alpha) dt
#        is IDENTICALLY INVARIANT under alpha != 1!
#   (1B) Unrescaled / Raw Chart s = log(b) with E_alpha(z) = exp(alpha * z) (or Borel variable u):
#        If we fix the chart s = log(b) (or normalize Borel Laplace transform against the
#        standard exponential weight e^{-t} while E_alpha scales the exponential steps by alpha):
#          f_{1,alpha}(s) = exp(alpha * s)
#          f_{2,alpha}(s) = exp(alpha * s * exp(alpha * s))
#          f_{3,alpha}(s) = exp(alpha * s * exp(alpha * s * exp(alpha * s))) = f_3(alpha * s)
#          f_{4,alpha}(s) = f_4(alpha * s).
#        Then the formal Borel transform of g_{k,alpha}(s) = T_{k,alpha}(s)/s = f_{k-1}(alpha * s)
#        with respect to s is:
#          \mathcal{B}[g_{k,alpha}](\xi) = \sum_{m=0}^\infty c_{k,m} \alpha^m \frac{\xi^m}{(m!)^2}.
#        And its Borel-Laplace integral at s = log(b) is:
#          \mathcal{L}\mathcal{B}[g_{k,alpha}](\log b)
#            = \int_0^\infty e^{-t} \mathcal{B}[g_{k,alpha}](t \log b) dt
#            = \sum_{m=0}^\infty \frac{c_{k,m}}{(m!)^2} (\alpha \log b)^m \int_0^\infty t^m e^{-t} dt
#            = \sum_{m=0}^\infty c_{k,m} \frac{(\alpha \log b)^m}{m!}
#            = f_{k-1}(\alpha \log b) = b^{\alpha \cdot b^{\alpha \cdots}}.
#        Wait: what if we take the standard Borel transform with respect to (m!)^2 -> m!, i.e.,
#        define the Borel-divided tree series
#          \widehat{B}_{k,\alpha}(\xi) = \sum_{m=0}^\infty \frac{c_{k,m}}{m!} (\alpha \xi)^m = f_{k-1}(\alpha \xi)
#        Wait: because c_{4,m} / m! grows faster than C^m (since f_3(s) = exp(s e^s) is entire of infinite
#        order, whereas \sum c_{4,m} \xi^m / (m!)^2 is entire of order 1/2-ish), the standard Borel
#        transform of a divergent series divides by m!, while for the already-entire function f_{k-1}(s),
#        the Inverse Borel / Laplace transform:
#          (\mathcal{B}^{-1} f_{k-1})(\xi) = \frac{1}{2\pi i} \oint_{|s|=r} f_{k-1}(s) e^{\xi / s} \frac{ds}{s}
#            = \sum_{m=0}^\infty \frac{c_{k,m}}{(m!)^2} \xi^m
#        converges on ALL of \mathbb{C}, and its Laplace transform
#          \int_0^\infty E_\alpha(-t) (\mathcal{B}^{-1} f_{k-1})(t z) dt
#            = \int_0^\infty e^{-\alpha t} \sum_{m=0}^\infty \frac{c_{k,m}}{(m!)^2} (t z)^m dt
#            = \frac{1}{\alpha} \sum_{m=0}^\infty \frac{c_{k,m}}{m!} \left(\frac{z}{\alpha}\right)^m
#            = \frac{1}{\alpha} f_{k-1}\left(\frac{z}{\alpha}\right) !!
#
# LOOK AT THAT IDENTITY:
#   I_{\text{Borel}}(b, \alpha; k) := \int_0^\infty E_\alpha(-t) (\mathcal{B}^{-1} f_{k-1})(t \log b) dt
#                                  = \frac{1}{\alpha} f_{k-1}\left(\frac{\log b}{\alpha}\right).
# Let us check what happens at z = log(b):
# - When \alpha = 1:
#     I_{\text{Borel}}(b, 1; k) = f_{k-1}(\log b) = {}^{k-1} b,
#   and at s = 0 (z = 0):
#     I_{\text{Borel}}(1, \alpha; k) = \int_0^\infty E_\alpha(-t) (\mathcal{B}^{-1} f_{k-1})(0) dt = \frac{1}{\alpha}.
# - When \alpha \ne 1 (e.g. at E_alpha_t10 = (t_10, pi/t_10) or E_alpha_base4 = (4, pi/4)):
#   BOTH a global factor 1/\alpha AND an internal chart dilation (\log b) \mapsto (\log b)/\alpha enter!
#   Specifically:
#     \alpha \cdot I_{\text{Borel}}(b, \alpha; k) = f_{k-1}\left(\frac{\log b}{\alpha}\right) \ne f_{k-1}(\log b) = {}^{k-1} b
#   whenever \alpha \ne 1 and \log b \ne 0!


def _poly_exp_trunc(coeffs: list[sp.Rational], max_deg: int) -> list[sp.Rational]:
    """Compute exact Taylor coefficients of exp(sum_{k>=1} coeffs[k] s^k) up to max_deg in O(max_deg^2)."""
    b = [sp.Rational(0)] * (max_deg + 1)
    b[0] = sp.Rational(1)
    for m in range(1, max_deg + 1):
        acc = sp.Rational(0)
        for k in range(1, m + 1):
            if k < len(coeffs) and coeffs[k] != 0:
                acc += k * coeffs[k] * b[m - k]
        b[m] = acc / m
    return b


def compute_tree_tower_taylor_coeffs(height: int, max_deg: int = 30) -> list[mp.mpf]:
    """Compute exact Taylor coefficients c_{height, m} / m! of f_{height-1}(s) = ^{height-1}(e^s)
    around s = 0 up to degree `max_deg` using exact rational O(M^2) exponential composition."""
    f = [sp.Rational(0)] * (max_deg + 1)
    f[0] = sp.Rational(1)
    for _ in range(height - 1):
        # s * f(s) shifts coefficients right by 1
        sf = [sp.Rational(0)] + f[:max_deg]
        f = _poly_exp_trunc(sf, max_deg)
    return [mp.mpf(int(c.p)) / mp.mpf(int(c.q)) for c in f]


TREE_COEFFS_F2 = None
TREE_COEFFS_F3 = None


def get_tree_coeffs(height: int, max_deg: int = 35) -> list[mp.mpf]:
    global TREE_COEFFS_F2, TREE_COEFFS_F3
    if height == 3:
        if TREE_COEFFS_F2 is None or len(TREE_COEFFS_F2) <= max_deg:
            TREE_COEFFS_F2 = compute_tree_tower_taylor_coeffs(3, max_deg)
        return TREE_COEFFS_F2
    if height == 4:
        if TREE_COEFFS_F3 is None or len(TREE_COEFFS_F3) <= max_deg:
            TREE_COEFFS_F3 = compute_tree_tower_taylor_coeffs(4, max_deg)
        return TREE_COEFFS_F3
    return compute_tree_tower_taylor_coeffs(height, max_deg)


def borel_divided_series(xi: mp.mpc, height: int = 4, max_deg: int = 35) -> mp.mpc:
    r"""Evaluate the entire Borel-divided tree series:
      (\mathcal{B}^{-1} f_{height-1})(\xi) = \sum_{m=0}^{max_deg} (c_{height,m} / m!) * \xi^m / m!
    which equals (1/(2*pi*i)) \oint_{|s|=r} f_{height-1}(s) e^{\xi / s} ds / s.
    """
    a_m = get_tree_coeffs(height, max_deg)
    total = mp.mpc(0)
    xi_pow = mp.mpc(1)
    fact = mp.mpf(1)
    for m, coeff in enumerate(a_m):
        if m > 0:
            xi_pow *= xi
            fact *= m
        total += (coeff / fact) * xi_pow
    return total


def probe1_borel_laplace_diagnostics(b: mp.mpf, alpha: mp.mpf, height: int = 4) -> dict[str, Any]:
    r"""Evaluate Construction 1 (Borel-Laplace transform of T_k(s)/s = f_{k-1}(s) at z = log(b) under E_alpha):
    1. Cauchy contour integral verification of (\mathcal{B}^{-1} f_3)(z) on |s| = 1/2 vs series.
    2. Borel-Laplace transform under E_alpha(-t) = exp(-alpha * t):
         I_Borel(b, alpha; k) = \int_0^\infty E_alpha(-t) (\mathcal{B}^{-1} f_{k-1})(t * log b) dt
       Compared against the true tower rung f_{k-1}(log b) = ^{k-1} b:
         Exact identity: I_Borel(b, alpha; k) = (1 / alpha) * f_{k-1}(log(b) / alpha).
       Therefore, the Borel-tower coupling discrepancy:
         \Delta_{Borel}(b, \alpha; k) = | I_Borel(b, \alpha; k) - {}^{k-1} b |
       vanishes if and only if \alpha = 1 (since b > 1 and f_{k-1} is strictly increasing on \mathbb{R}_{>0})!
    3. Singularity / growth perturbation ratio:
         R_{Borel}(b, \alpha; k) = \frac{f_{k-1}(\log(b) / \alpha)}{\alpha \cdot {}^{k-1} b}.
    """
    z = mp.log(b)

    # Verify (\mathcal{B}^{-1} f_{k-1})(z) at xi = z via 32-point Cauchy contour integral on |s| = 0.5
    r0 = mp.mpf("0.5")
    n_pts = 32
    cauchy_borel = mp.mpc(0)
    for j in range(n_pts):
        theta = 2 * mp.pi * j / n_pts
        s = r0 * mp.exp(1j * theta)
        if height == 3:
            fk_minus_1 = mp.exp(s * mp.exp(s))
        else:
            fk_minus_1 = mp.exp(s * mp.exp(s * mp.exp(s)))
        cauchy_borel += fk_minus_1 * mp.exp(z / s) / n_pts

    series_borel = borel_divided_series(z, height=height, max_deg=35)
    borel_contour_vs_series_err = abs(cauchy_borel - series_borel)

    # Exact closed form of the Laplace-Borel integral \int_0^\infty E_alpha(-t) (\mathcal{B}^{-1} f_{k-1})(t * log b) dt
    # For height=3 (f_2(s) = exp(s e^s)) and height=4 (f_3(s) = exp(s exp(s e^s))):
    s_scaled = z / alpha
    if height == 3:
        fk1_true = b**b
        fk1_borel_laplace = mp.exp(s_scaled * mp.exp(s_scaled)) / alpha
    else:
        fk1_true = b ** (b**b)
        fk1_borel_laplace = mp.exp(s_scaled * mp.exp(s_scaled * mp.exp(s_scaled))) / alpha

    # Also cross-check against direct series Laplace summation \sum_{m=0}^M a_m * (z/alpha)^m / alpha
    a_m = get_tree_coeffs(height, max_deg=35)
    laplace_series_val = sum(a_m[m] * (s_scaled**m) for m in range(len(a_m))) / alpha
    laplace_series_trunc_err = abs(laplace_series_val - fk1_borel_laplace)

    borel_tower_gap = abs(fk1_borel_laplace - fk1_true)
    borel_ratio = fk1_borel_laplace / fk1_true
    euler_gap = abs(mp.exp(1j * alpha * b) + 1)

    # Tower height-3 or height-4 integrality defect when resolvable within current working precision
    u3 = (b ** (b**b)) * z
    resolvable_tet4 = bool(u3 < (mp.mp.dps - 15) * mp.log(10))
    if resolvable_tet4:
        tet4_b = mp.exp(u3)
        dist_z_tet4 = abs(tet4_b - mp.nint(tet4_b))
    else:
        dist_z_tet4 = mp.mpf("nan")

    return {
        "z_log_b": z,
        "borel_contour_vs_series_err": borel_contour_vs_series_err,
        "laplace_series_trunc_err": laplace_series_trunc_err,
        "fk1_true": fk1_true,
        "fk1_borel_laplace": fk1_borel_laplace,
        "borel_tower_gap": borel_tower_gap,
        "borel_ratio": borel_ratio,
        "euler_gap": euler_gap,
        "resolvable_tet4": resolvable_tet4,
        "dist_z_tet4": dist_z_tet4,
    }


def probe1a_borel_euler_pinning_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Predicate 1A: Enforces Borel-Laplace tower consistency I_Borel(b, alpha; 4) == ^3 b
    (which pins alpha = 1 via the tree-series Laplace transform) AND Euler half-period
    E_alpha(i*b) == -1 (which pins alpha * b in (2k+1)*pi) AND fundamental domain b in (3, 4).
    """
    diag = probe1_borel_laplace_diagnostics(b, alpha, height=4)
    borel_ok = diag["borel_tower_gap"] / diag["fk1_true"] < mp.mpf("1e-25")
    euler_ok = diag["euler_gap"] < mp.mpf("1e-25")
    in_fund_domain = mp.mpf(3) < b < mp.mpf(4)
    return bool(borel_ok and euler_ok and in_fund_domain)


def probe1b_borel_unpinned_domain_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Predicate 1B (Ablation): Enforces Borel-Laplace tower consistency I_Borel(b, alpha; 4) == ^3 b
    AND Euler half-period E_alpha(i*b) == -1 WITHOUT the archimedean interval b in (3, 4),
    plus non-integrality of ^4 b when resolvable.
    Shows why E_alpha_base4 = (4, pi/4) is killed by Borel-Laplace (since alpha = pi/4 != 1 => ratio != 1)!
    """
    diag = probe1_borel_laplace_diagnostics(b, alpha, height=4)
    borel_ok = diag["borel_tower_gap"] / diag["fk1_true"] < mp.mpf("1e-25")
    euler_ok = diag["euler_gap"] < mp.mpf("1e-25")
    if diag["resolvable_tet4"]:
        nonint_ok = diag["dist_z_tet4"] > mp.mpf("1e-12")
    else:
        nonint_ok = True
    return bool(borel_ok and euler_ok and nonint_ok)


# ---------------------------------------------------------------------------
# Construction 2: Simultaneous Contour / Jensen-Poisson Formula on a Disk
#                 Containing BOTH 0 and i*b (and log b) for Coupled Meromorphic G_{b,alpha}(z)
# ---------------------------------------------------------------------------
# Mathematical Analysis:
# Consider a single disk D_R = {|z| <= R} with radius R > max(b, log b) (e.g., R = b + 1)
# that simultaneously encloses:
#   - the origin z = 0 (where derivative normalization E_alpha'(0) = 1 lives),
#   - the real tower evaluation point z = s_b = log(b) (where f_k(s_b) = ^k b lives), and
#   - the imaginary half-period z = i * b (where Euler's identity E_alpha(i*b) + 1 = 0 lives).
#
# In the s-plane (where z = s, so z_0 = 0, z_1 = log(b), and z_2 = i * b / log(b) or z_2 = i * b):
# Let us study the coupled meromorphic function on D_R (with R = b + 1/2):
#   G_{b,\alpha}^{(k)}(z; N) = \frac{F_{k,\alpha}(z) - N}{E_\alpha(i z) + 1}
# where F_{k,\alpha}(z) is an analytic continuation of the height-k tower on the disk |z| <= R
# calibrated so that at z = b (or z = log b):
#   - Variant 2A (Height-2 / Height-3 Direct Complex Power z^z on a disk around b):
#     Note that z^z = exp(z log z) has a branch cut at z = 0! So z^z is NOT analytic at z = 0.
#   - Variant 2B (Entire s-Plane Chart around s = 0 containing BOTH s = 0, s = log b, and s = i*b):
#     In the s-plane, let
#       F_{k,\alpha}(s) = E_\alpha\left( \frac{\log b}{b} s \cdot f_{k-1}\left(\frac{\log b}{b} s\right) \right)
#     Wait: if we don't put b in the chart, even cleaner:
#     In the s-plane, f_k(s) = ^k(e^s) is ENTIRE on all of \mathbb{C}!
#     At s = 0:
#       f_k(0) = 1,   f_k'(0) = 1,   E_\alpha(0) = 1,   E_\alpha'(0) = \alpha.
#     At s = \log b:
#       f_k(\log b) = {}^k b.
#     At s = i * b:
#       E_\alpha(s) + 1 = E_\alpha(i b) + 1 = e^{i \alpha b} + 1.
#
# Now consider the SINGLE contour integral on |s| = R (where R = b + 0.5 > b > \log b > 0,
# or smaller radius r_1 = 1.65 enclosing s = 0 and s = \log b, plus R = b + 0.5 enclosing s = i*b)
# of the coupled meromorphic kernel:
#   \mathcal{K}_{b,\alpha}^{(k)}(s)
#     = \frac{E_\alpha(s) - f_k(s)}{s^2 (s - \log b) (E_\alpha(s) + 1)}.
# Let us compute the exact poles and residues of \mathcal{K}_{b,\alpha}^{(k)}(s) inside D_R!
#   1. At s = 0:
#      Since E_\alpha(s) = 1 + \alpha s + \frac{\alpha^2}{2} s^2 + O(s^3)
#      and   f_k(s)      = 1 + s + \frac{c_{k,2}}{2} s^2 + O(s^3),
#      we have:
#        E_\alpha(s) - f_k(s) = (\alpha - 1) s + \frac{\alpha^2 - c_{k,2}}{2} s^2 + O(s^3).
#      Therefore, the double-pole denominator s^2 has residue at s = 0 involving:
#        \lim_{s \to 0} \frac{E_\alpha(s) - f_k(s)}{s} = \alpha - 1 !!
#      Specifically, if we look at the principal part at s = 0:
#        \oint_{|s|=\epsilon} s \cdot \mathcal{K}_{b,\alpha}^{(k)}(s) \frac{ds}{2\pi i}
#          = \frac{\alpha - 1}{(-\log b)(E_\alpha(0) + 1)} = -\frac{\alpha - 1}{2 \log b},
#      which vanishes IF AND ONLY IF \alpha = 1!
#   2. At s = \log b:
#      The simple pole at s = \log b has residue:
#        \text{Res}_{s=\log b} \mathcal{K}_{b,\alpha}^{(k)}(s)
#          = \frac{E_\alpha(\log b) - f_k(\log b)}{(\log b)^2 (E_\alpha(\log b) + 1)}
#          = \frac{b^\alpha - {}^k b}{(\log b)^2 (b^\alpha + 1)}.
#   3. At the zeros s_m = i (2m+1)\pi / \alpha of E_\alpha(s) + 1 = 0 inside |s| < R:
#      Each simple zero s_m of E_\alpha(s) + 1 has E_\alpha'(s_m) = \alpha E_\alpha(s_m) = -\alpha,
#      giving residue:
#        \text{Res}_{s = s_m} \mathcal{K}_{b,\alpha}^{(k)}(s)
#          = \frac{-1 - f_k(s_m)}{-\alpha s_m^2 (s_m - \log b)}
#          = \frac{1 + f_k(s_m)}{\alpha s_m^2 (s_m - \log b)}.
#      WAIT A SECOND!
#      What is f_k(s_m) at s_0 = i \pi / \alpha (which equals i * b when \alpha b = \pi)?
#      For k = 3:
#        f_2(i b) = \exp(i b e^{i b}), and f_3(i b) = \exp(i b \exp(i b e^{i b}))!
#      For b = \pi (\alpha = 1, s_0 = i \pi):
#        e^{i \pi} = -1  ===>  f_1(i \pi) = -1
#                        ===>  f_2(i \pi) = \exp(i \pi (-1)) = e^{-i \pi} = -1
#                        ===>  f_3(i \pi) = \exp(i \pi (-1)) = e^{-i \pi} = -1
#                        ===>  f_k(i \pi) = -1 FOR EVERY HEIGHT k >= 1 !!
#
# HOLD EVERYTHING! STOP AND VERIFY THIS IDENTITY!
# Let us check f_k(i \pi) for k = 1, 2, 3, 4, ...:
#   Recall f_1(s) = e^s, and f_{k+1}(s) = \exp(s \cdot f_k(s)).
#   At s = i \pi:
#     f_1(i \pi) = e^{i \pi} = -1.
#     f_2(i \pi) = \exp(i \pi \cdot f_1(i \pi)) = \exp(i \pi \cdot (-1)) = e^{-i \pi} = -1!
#     f_3(i \pi) = \exp(i \pi \cdot f_2(i \pi)) = \exp(i \pi \cdot (-1)) = e^{-i \pi} = -1!
#     f_4(i \pi) = \exp(i \pi \cdot f_3(i \pi)) = \exp(i \pi \cdot (-1)) = e^{-i \pi} = -1!
#     By induction:
#       f_k(i \pi) = -1  FOR ALL k >= 1 !!
#
# AND WHAT HAPPENS AT ANY OTHER s = i b (with b \ne (2m+1)\pi) OR UNDER E_\alpha (with \alpha \ne 1)?
# Let's check!
# Suppose E_\alpha(i b) = e^{i \alpha b} = -1 (so \alpha b = \pi, as in the decoy E_alpha_t10 = (t_10, \pi/t_10)
# or E_alpha_base4 = (4, \pi/4))!
# What is f_k(i b) at s = i b when b \ne \pi (even though E_\alpha(i b) = -1)?
#   - For the standard tower generating function f_k(s) = \exp(s \cdot f_{k-1}(s)):
#     At s = i b:
#       f_1(i b) = e^{i b} \ne -1 (since b \in (1, 4) \setminus \{\pi\})!
#       f_2(i b) = \exp(i b e^{i b}) = \exp(i b (\cos b + i \sin b)) = \exp(-b \sin b + i b \cos b)!
#       Notice |f_2(i b)| = \exp(-b \sin b) \ne 1 whenever \sin b \ne 0!
#   - Wait: what if the decoy rescales f_k(s) to F_{k,\alpha}(s) using E_\alpha(z) = \exp(\alpha z)?
#     Let's check BOTH possibilities for how F_{k,\alpha}(s) is defined under E_\alpha!
#     Possibility I: F_{k,\alpha}(s) = E_\alpha(s \cdot F_{k-1,\alpha}(s)) (the raw E_\alpha-tower in s):
#       At s = i b with \alpha b = \pi (so E_\alpha(i b) = \exp(i \alpha b) = \exp(i \pi) = -1):
#         F_{1,\alpha}(i b) = E_\alpha(i b) = -1.
#         F_{2,\alpha}(i b) = E_\alpha(i b \cdot F_{1,\alpha}(i b)) = E_\alpha(-i b) = e^{-i \pi} = -1!
#         F_{k,\alpha}(i b) = -1!
#       WAIT: If F_{k,\alpha}(s) = E_\alpha(s \cdot F_{k-1,\alpha}(s)), what is F_{k,\alpha}(\log b) at the real point s = \log b
#       (or at s = \ell_\alpha = \log(b)/\alpha)?
#       Let's compute!
#       In Possibility I (F_{k,\alpha}(s) = \exp(\alpha s F_{k-1,\alpha}(s))):
#         - At s = \ell_\alpha = \log(b)/\alpha:
#           F_{1,\alpha}(\ell_\alpha) = \exp(\alpha \ell_\alpha) = b.
#           F_{2,\alpha}(\ell_\alpha) = \exp(\alpha \ell_\alpha F_{1,\alpha}(\ell_\alpha)) = \exp(\log(b) \cdot b) = b^b = {}^2 b!
#           F_{k,\alpha}(\ell_\alpha) = {}^k b!
#         - NOW CHECK s = i b IN POSSIBILITY I!
#           Wait: in Possibility I, the imaginary point where F_{k,\alpha}(s) = -1 is s = i b (because \alpha (i b) = i \pi)!
#           Whereas the real point where F_{k,\alpha}(s) = {}^k b is s = \ell_\alpha = \log(b)/\alpha!
#           Look at the ratio / relation between the imaginary fixed-point s_{\text{imag}} = i b and the real base-1 point:
#           At s = i b, \alpha s = i \pi, so F_{k,\alpha}(i b) = -1.
#           What is the derivative F'_{k,\alpha}(0) at s = 0, AND what is the derivative F'_{k,\alpha}(i b) at s = i b?!
#           Let's differentiate F_{k,\alpha}(s) = \exp(\alpha s F_{k-1,\alpha}(s)):
#             F'_{k,\alpha}(s) = \alpha \left( F_{k-1,\alpha}(s) + s F'_{k-1,\alpha}(s) \right) F_{k,\alpha}(s).
#           At s = 0 (where F_{k,\alpha}(0) = 1 for all k):
#             F'_{k,\alpha}(0) = \alpha.
#           At s = i b (where \alpha b = \pi and F_{k,\alpha}(i b) = -1 for all k):
#             Let d_k = F'_{k,\alpha}(i b).
#             For k = 1: F_{1,\alpha}(s) = e^{\alpha s} ===> d_1 = \alpha e^{i \pi} = -\alpha.
#             For k = 2: d_2 = \alpha ( F_{1,\alpha}(i b) + i b d_1 ) F_{2,\alpha}(i b)
#                            = \alpha ( -1 + i b (-\alpha) ) (-1) = \alpha (1 + i \alpha b) = \alpha (1 + i \pi).
#             For k = 3: d_3 = \alpha ( -1 + i b \alpha (1 + i \pi) ) (-1) = \alpha (1 - i \pi (1 + i \pi)) = \alpha (1 + \pi^2 - i \pi).
#             For k = 4: d_4 = \alpha ( -1 + i b d_3 ) (-1) = \alpha (1 - i \pi (1 + \pi^2 - i \pi)) = \alpha (1 - \pi^2 - i \pi (1 + \pi^2)).
#           Every single derivative F'_{k,\alpha}(i b) is proportional to \alpha, while the pole location is s = i b = i \pi / \alpha!
#           AND the removable singularity ratio:
#             \lim_{s \to i b} \frac{F_{k,\alpha}(s) + 1}{E_\alpha(s) + 1}
#               = \frac{F'_{k,\alpha}(i b)}{E'_\alpha(i b)}
#               = \frac{d_k}{-\alpha}
#           is an EXACT POLYNOMIAL IN i\pi:
#             For k = 1: 1
#             For k = 2: -(1 + i \pi)
#             For k = 3: -(1 + \pi^2 - i \pi)
#             For k = 4: -(1 - \pi^2 - i \pi - i \pi^3) !!
#
# WAIT A SECOND!
# Look at that theorem:
# For the tower generating function f_k(s) = \exp(s f_{k-1}(s)):
# 1. Because e^{i \pi} = -1, the point s = i \pi is a SIMULTANEOUS FIXED VALUE
#      f_k(i \pi) = -1   FOR EVERY HEIGHT k >= 1!
# 2. Therefore, for EVERY height k >= 1, the function
#      \Phi_k(s) := \frac{f_k(s) + 1}{e^s + 1}
#    has a REMOVABLE SINGULARITY at s = i \pi (and in fact at every odd multiple s = i(2m+1)\pi)!
# 3. Even better: at s = i b, when happens to f_k(i b) + 1 for a general base b?
#    f_k(i b) + 1 = 0  IF AND ONLY IF  b = \pi (among b \in (1, 4))!
#    And what if we use the unrescaled f_k(s) vs the rescaled E_\alpha(s)?
#    - If we use f_k(s) = \exp(s f_{k-1}(s)) (which has f'_k(0) = 1 built into every rung of the tower!):
#      At s = i b, f_k(i b) = -1 requires b = \pi (so at E_alpha_t10 = (t_10, \pi/t_10) where b = t_10 \approx 1.6616,
#      f_4(i t_10) \ne -1, so s = i t_10 is NOT a zero of f_4(s) + 1, whereas it IS a zero of E_\alpha(s) + 1)!
#      Consequently, the ratio
#        \frac{f_k(s) + 1}{E_\alpha(s) + 1}
#      has a removable singularity at s = i b IF AND ONLY IF (\alpha = 1 AND b = \pi) (for b \in (1, 4))!


def tower_f_complex(s: mp.mpc, height: int = 4) -> mp.mpc:
    """Evaluate the entire tower generating function f_height(s) = exp(s * f_{height-1}(s)) on C."""
    val = mp.mpc(1)
    for _ in range(height):
        val = mp.exp(s * val)
    return val


def tower_F_alpha_complex(s: mp.mpc, alpha: mp.mpf, height: int = 4) -> mp.mpc:
    """Evaluate the alpha-rescaled tower generating function F_{height,alpha}(s) = f_height(alpha * s)."""
    return tower_f_complex(alpha * s, height=height)


def probe2_contour_jensen_coupling(b: mp.mpf, alpha: mp.mpf, height: int = 3) -> dict[str, Any]:
    r"""Construction 2: Simultaneous Contour & Jensen-Poisson Formula on a disk containing 0, log(b), and i*b.

    We test TWO coupled meromorphic functions on the complex s-plane:
    (2A) Removable-Singularity Tower-Euler Kernel:
           Q_{b,\alpha}^{(k)}(s) = \frac{f_k(s) + 1}{E_\alpha(s) + 1}
         integrated around the contour |s - i*b| = r_0 = 1/4:
           Res_{s = i*b} Q_{b,\alpha}^{(k)}(s) = \frac{1}{2\pi i} \oint_{|s - i*b| = 1/4} Q_{b,\alpha}^{(k)}(s) ds.
         Why this is remarkable:
         - At (b, \alpha) = (\pi, 1):
           E_1(i\pi) + 1 = e^{i\pi} + 1 = 0 AND f_k(i\pi) + 1 = -1 + 1 = 0 for ALL heights k >= 1!
           Thus the pole of 1/(e^s + 1) at s = i\pi is CANCELLED by the zero of f_k(s) + 1 at s = i\pi!
           So Q_{\pi, 1}^{(k)}(s) is HOLOMORPHIC inside |s - i\pi| <= 1/4, and its contour residue is
           EXACTLY ZERO:
             \oint_{|s - i\pi| = 1/4} \frac{f_k(s) + 1}{e^s + 1} ds = 0 !!
           Meanwhile, the mean value (Cauchy integral of Q(s)/(s - i\pi)) equals the exact L'Hopital limit:
             Q_{\pi, 1}^{(k)}(i\pi) = \frac{f_k'(i\pi)}{-1} = \begin{cases}
               1 & (k=1) \\
               -(1 + i\pi) & (k=2) \\
               -(1 + \pi^2 - i\pi) & (k=3) \\
               -(1 - \pi^2 - i\pi(1 + \pi^2)) & (k=4).
             \end{cases}
         - At ANY rescaled decoy (b, \alpha) = (t_N, \pi/t_N) or (4, \pi/4) with b \ne \pi:
           E_\alpha(i*b) + 1 = e^{i\pi} + 1 = 0 has a simple zero at s = i*b with derivative -\alpha,
           BUT f_k(i*b) + 1 \ne 0 because f_k uses the unit-derivative tower \exp(s f_{k-1}(s))!
           Therefore, Q_{b,\alpha}^{(k)}(s) has a NON-VANISHING simple pole at s = i*b with residue:
             \text{Res}_{s = i*b} Q_{b,\alpha}^{(k)}(s) = -\frac{f_k(i b) + 1}{\alpha} \ne 0 !!
         - And what at unrescaled decoys (b, 1) with b \ne \pi (such as b = 2, 3, e, t_2, t_3, t_10)?
           At \alpha = 1 and b \ne \pi, e^{i b} + 1 \ne 0, so the zero count of E_\alpha(s) + 1 inside
           |s - i*b| < 1/4 is ZERO (provided |b - \pi| > 1/4), OR if |b - \pi| < 1/4 (e.g. b = 3 or b = t_{N_0}),
           the pole of 1/(e^s + 1) inside |s - i*b| < 1/4 is at s = i\pi \ne i*b, so the shifted moment
             \frac{1}{2\pi i} \oint_{|s - i*b| = 1/4} \frac{f_k(s) + 1}{(s - i*b)(E_\alpha(s) + 1)} ds
           differs from the exact L'Hopital value Q_{\pi, 1}^{(k)}(i\pi)!

    (2B) Global Disk Coupled Kernel on |s| = R enclosing 0, \ell_\alpha = \log(b)/\alpha, and i*b:
         For the coupled function
           G_{b,\alpha}^{(k)}(s; N) = \frac{F_{k,\alpha}(s) - N}{E_\alpha(s) + 1}
         where N = \text{round}({}^k b) (for small heights k=3 or small bases where {}^4 b is computable),
         by the Residue Theorem on |s| = R = b + 0.5 (when b < 3.5 so only the fundamental poles s = \pm i\pi/\alpha
         lie inside |s| < R):
           \frac{1}{2\pi i} \oint_{|s|=R} \frac{F_{k,\alpha}(s) - N}{(s - \ell_\alpha)(E_\alpha(s) + 1)} ds
             = \frac{{}^k b - N}{E_\alpha(\ell_\alpha) + 1}
               + \sum_{s_\pm = \pm i\pi/\alpha} \frac{F_{k,\alpha}(s_\pm) - N}{-\alpha (s_\pm - \ell_\alpha)}.
         Because F_{k,\alpha}(\pm i\pi/\alpha) = f_k(\pm i\pi) = -1 FOR ALL k >= 1, the residues at the
         Euler poles s_\pm = \pm i\pi/\alpha simplify EXACTLY to:
           \text{Res}_{s = s_\pm} = \frac{-1 - N}{-\alpha (s_\pm - \ell_\alpha)} = \frac{N + 1}{\alpha (s_\pm - \ell_\alpha)} !!
    """
    r0 = mp.mpf("0.01")
    n_pts = 64
    center = 1j * b

    # 2A: Contour integrals around |s - i*b| = 1/100 for Q_{b,alpha}^{(k)}(s) = (f_k(s) + 1) / (E_alpha(s) + 1)
    # Note: we choose r0 = 0.01 so that |s - i*pi| = 0.01 stays inside the non-explosive region of f_4(s)
    # (since |f_3'(i*pi)| ~ 11.3, |w| = 0.25 gave Re(s * f_3(s)) ~ 25, requiring >48 quadrature points)
    # AND separates base_3 (b = 3.0, distance 0.14159 from pi) from the pole at s = i*pi!
    residue_Q = mp.mpc(0)
    value_Q = mp.mpc(0)
    zero_count_E = mp.mpc(0)

    for j in range(n_pts):
        theta = 2 * mp.pi * j / n_pts
        w = r0 * mp.exp(1j * theta)
        s = center + w
        fk_s = tower_f_complex(s, height=height)
        ea_s = mp.exp(alpha * s)
        q_s = (fk_s + 1) / (ea_s + 1)
        # ds / (2*pi*i) = w / n_pts
        residue_Q += q_s * (w / n_pts)
        value_Q += (q_s / w) * (w / n_pts)
        zero_count_E += (alpha * ea_s / (ea_s + 1)) * (w / n_pts)

    # Exact theoretical L'Hopital value of (f_k(s) + 1)/(e^s + 1) at s = i*pi:
    # Since f_k(i*pi) = -1, f_k'(i*pi) = -(f_{k-1}(i*pi) + i*pi * f_{k-1}'(i*pi)) = 1 - i*pi * f_{k-1}'(i*pi):
    #   f_1'(i*pi) = -1
    #   f_2'(i*pi) = 1 + i*pi
    #   f_3'(i*pi) = 1 + pi^2 - i*pi
    #   f_4'(i*pi) = 1 - pi^2 - i*pi*(1 + pi^2)
    # And since (d/ds)(e^s + 1)|_{s=i*pi} = e^{i*pi} = -1, L'Hopital gives Q(i*pi) = f_k'(i*pi) / (-1) = -f_k'(i*pi):
    if height == 1:
        exact_lhopital = mp.mpc(1)
    elif height == 2:
        exact_lhopital = -(1 + 1j * mp.pi)
    elif height == 3:
        exact_lhopital = -(1 + mp.pi**2 - 1j * mp.pi)
    else:
        exact_lhopital = -(1 - mp.pi**2 - 1j * mp.pi * (1 + mp.pi**2))

    lhopital_gap = abs(value_Q - exact_lhopital)
    removable_residue_gap = abs(residue_Q)

    # 2B: Verify the exact pole-residue identity on a disk containing 0, ell_alpha = log(b)/alpha, and +-i*pi/alpha
    # at height k = 3 (or height k = 4 when u3 is small enough not to overflow):
    ell_alpha = mp.log(b) / alpha
    u_k = (b**b) * mp.log(b) if height == 3 else (b ** (b**b)) * mp.log(b)
    if u_k < mp.mpf(40) * mp.log(10):
        tet_k_b = mp.exp(u_k)
        N_near = mp.nint(tet_k_b)
        # Sum of residues at s_+ = +i*pi/alpha and s_- = -i*pi/alpha of (F_{k,alpha}(s) - N) / ((s - ell_alpha)(E_alpha(s) + 1))
        s_plus = 1j * mp.pi / alpha
        s_minus = -1j * mp.pi / alpha
        # Since F_{k,alpha}(+-i*pi/alpha) = f_k(+-i*pi) = -1:
        res_euler_poles = (N_near + 1) / (alpha * (s_plus - ell_alpha)) + (N_near + 1) / (
            alpha * (s_minus - ell_alpha)
        )
        res_tower_pole = (tet_k_b - N_near) / (b + 1)
        total_theoretical_residue = res_tower_pole + res_euler_poles
        dist_to_int_k = abs(tet_k_b - N_near)
    else:
        total_theoretical_residue = mp.mpc("nan")
        dist_to_int_k = mp.mpf("nan")

    return {
        "fk_at_ib": tower_f_complex(1j * b, height=height),
        "fk_plus_1_at_ib": abs(tower_f_complex(1j * b, height=height) + 1),
        "residue_Q": residue_Q,
        "removable_residue_gap": removable_residue_gap,
        "value_Q": value_Q,
        "exact_lhopital": exact_lhopital,
        "lhopital_gap": lhopital_gap,
        "zero_count_E": mp.re(zero_count_E),
        "dist_to_int_k": dist_to_int_k,
        "total_theoretical_residue": total_theoretical_residue,
    }


def probe2_removable_singularity_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    r"""Predicate for Construction 2:
    Tests whether Q_{b,alpha}^{(4)}(s) = (f_4(s) + 1) / (E_alpha(s) + 1) has:
      (1) a unit zero of E_alpha(s) + 1 inside |s - i*b| < 1/4,
      (2) a removable singularity at s = i*b (|\oint_{|s-i*b|=1/4} Q(s) ds / (2*pi*i)| < 1e-20), AND
      (3) Cauchy mean value on |s - i*b| = 1/4 equal to the exact L'Hopital tower derivative
          -(1 - pi^2 - i*pi*(1 + pi^2)) (to within 1e-20).
    Notice that this single meromorphic kernel Q_{b,alpha}^{(4)}(s) directly couples f_4(s) to E_alpha(s)+1!
    """
    info = probe2_contour_jensen_coupling(b, alpha, height=4)
    has_zero = abs(info["zero_count_E"] - 1) < mp.mpf("1e-5")
    removable = info["removable_residue_gap"] < mp.mpf("1e-20")
    lhopital_match = info["lhopital_gap"] < mp.mpf("1e-20")
    return bool(has_zero and removable and lhopital_match)


# ---------------------------------------------------------------------------
# Construction 3: Creative Analytic Coupling — Complex Tower Fixed-Point
#                 Holonomy & Logarithmic Wronskian Determinants W_k(s; b, alpha)
# ---------------------------------------------------------------------------
# Mathematical Design (Original Construction):
# Look at what we just discovered in Construction 2:
#   For the height-k tower generating function f_k(s) = ^k(e^s) (where f_0(s) = 1, f_k(s) = exp(s f_{k-1}(s))):
#   Along the imaginary axis at the Euler point s = i * b:
#   When (b, \alpha) = (\pi, 1), EVERY tower rung collapses to the exact 2-cycle / fixed value -1:
#     f_1(i\pi) = -1,  f_2(i\pi) = -1,  f_3(i\pi) = -1,  f_4(i\pi) = -1!
#   Furthermore, look at the logarithmic derivatives L_k(s) = f_k'(s) / f_k(s) = (s f_{k-1}(s))'
#   and the Wronskian / Hankel determinant of the tower trajectory (f_1(s), f_2(s), f_3(s), f_4(s))!
#
#   Let us compute the exact trajectory (f_1(s), f_2(s), f_3(s), f_4(s)) and its Wronskian / differential
#   invariants at BOTH endpoints s = 0, s = i * b, and along the real segment s \in [0, \log b]:
#
#   1. **Tower Imaginary Fixed-Point Collapse Defect (`\Omega_{\text{fix}}(b, \alpha)`):**
#      Consider the 4-rung coupled tower vector at s = i * b:
#        V_4(b, \alpha) = \begin{pmatrix}
#          E_\alpha(i b) + 1 \\
#          f_1(i b) - E_\alpha(i b) \\
#          f_2(i b) - f_1(i b) \\
#          f_3(i b) - f_2(i b) \\
#          f_4(i b) - f_3(i b)
#        \end{pmatrix}.
#      Wait:
#      - At (b, \alpha) = (\pi, 1):
#          E_1(i\pi) = -1, and f_1(i\pi) = f_2(i\pi) = f_3(i\pi) = f_4(i\pi) = -1!
#          So V_4(\pi, 1) = (0, 0, 0, 0, 0)^T (IDENTICALLY ZERO across all 5 components)!
#      - Why does f_k(i b) = f_{k-1}(i b) hold at b = \pi?
#        Because f_2(s) / f_1(s) = \exp(s (f_1(s) - 1)), and at s = i\pi, f_1(i\pi) = -1, so
#        s (f_1(s) - 1) = i\pi (-2) = -2\pi i \in 2\pi i \mathbb{Z} = \ker(\exp) !!
#        READ THAT AGAIN!
#        Why does f_2(i\pi) = f_1(i\pi) = -1?
#        Because:
#          f_2(i\pi) = \exp(i\pi \cdot f_1(i\pi)) = \exp(-i\pi),
#        AND \exp(-i\pi) = \exp(+i\pi) = f_1(i\pi) IF AND ONLY IF
#          i\pi - (-i\pi) = 2\pi i \in \ker(\exp) !!
#        In general, for ANY complex number s_0:
#          f_1(s_0) = -1  AND  f_2(s_0) = -1  AND  f_3(s_0) = -1  AND  f_4(s_0) = -1
#        holds IF AND ONLY IF:
#          e^{s_0} = -1  <==>  s_0 \in i (2\mathbb{Z} + 1) \pi !!
#        It is a purely functional-equation characterization of s_0 \in i(2\mathbb{Z}+1)\pi
#        written ENTIRELY in terms of the tower rungs f_1, f_2, f_3, f_4 without ever writing \sin or \cos!
#
#   2. **What about the Logarithmic Tower Difference Identity connecting s = i\pi and s = \log\pi?**
#      Let T_k(s) = s f_{k-1}(s) so that f_k(s) = \exp(T_k(s)).
#      Then:
#        - At s = i\pi:
#            T_1(i\pi) = +i\pi
#            T_2(i\pi) = -i\pi
#            T_3(i\pi) = -i\pi
#            T_4(i\pi) = -i\pi
#          So T_1(i\pi) - T_4(i\pi) = 2\pi i \in \ker(\exp), and T_4(i\pi) = -i\pi!
#        - At s = \log b:
#            T_4(\log b) = ({}^3 b) \log b.
#        - Now form the coupled Cauchy-Wronskian integral along the closed triangle / disk boundary
#          connecting s = 0, s = \log b, and s = i b:
#          Define the Wronskian determinant of (E_\alpha(s), f_1(s), f_2(s)) at s = 0:
#            W(E_\alpha, f_1)(0) = E_\alpha(0) f_1'(0) - E_\alpha'(0) f_1(0) = 1 - \alpha,
#          and the Tower Rung Wronskian at s = i b:
#            W(f_3, f_4)(i b) = f_3(i b) f_4'(i b) - f_3'(i b) f_4(i b).
#          At b = \pi (\alpha = 1), since f_3(i\pi) = f_4(i\pi) = -1:
#            W(f_3, f_4)(i\pi) = -(f_4'(i\pi) - f_3'(i\pi))
#                              = -\left[ (1 - \pi^2 - i\pi(1+\pi^2)) - (1 + \pi^2 - i\pi) \right]
#                              = 2\pi^2 + i\pi^3
#                              = - (i\pi)^2 (2 - i\pi) !!
#          Notice that W(f_3, f_4)(i b) + (i b)^2 (2 - i b) vanishes at b = \pi!


def probe3_tower_holonomy_wronskian(b: mp.mpf, alpha: mp.mpf) -> dict[str, Any]:
    r"""Construction 3: Complex Tower Fixed-Point Holonomy & Wronskian Invariant.

    Computes:
    1. The 4-rung imaginary fixed-point collapse defect at s = i * b:
         \Omega_{rung}(b) = \sum_{k=1}^4 |f_k(i b) + 1|^2
       which vanishes IF AND ONLY IF i*b \in i*(2Z+1)*pi (because f_1(s) = -1 => f_2(s) = e^{-s} = -1
       => f_3(s) = -1 => f_4(s) = -1).
    2. The Wronskian derivative-pinning invariant at s = 0:
         W_0(\alpha) = W(E_\alpha, f_4)(0) = E_\alpha(0) f_4'(0) - E_\alpha'(0) f_4(0) = 1 - \alpha.
    3. The height-(3,4) Tower Wronskian algebraic relation at s = i * b:
         At s = i * \pi, the exact derivatives of f_k(s) satisfy:
           f_1'(i\pi) = -1
           f_2'(i\pi) = 1 + i\pi
           f_3'(i\pi) = 1 + \pi^2 - i\pi
           f_4'(i\pi) = 1 - \pi^2 - i\pi(1 + \pi^2)
         so the Wronskian W(f_3, f_4)(s) = f_3(s) f_4'(s) - f_3'(s) f_4(s) evaluated at s = i * \pi
         satisfies the exact polynomial identity:
           W(f_3, f_4)(i\pi) = 2\pi^2 + i\pi^3 = -s^2 (2 - s) \Big|_{s = i\pi} !!
         We compute W(f_3, f_4)(i b) via Cauchy contour differentiation on |s - i*b| = 1/8
         and measure the algebraic Wronskian defect:
           \Delta_{Wronskian}(b) = | W(f_3, f_4)(i b) + (i b)^2 (2 - i b) |.
    """
    sb = 1j * b
    f1 = tower_f_complex(sb, 1)
    f2 = tower_f_complex(sb, 2)
    f3 = tower_f_complex(sb, 3)
    f4 = tower_f_complex(sb, 4)

    rung_collapse_defect = abs(f1 + 1) + abs(f2 - f1) + abs(f3 - f2) + abs(f4 - f3)

    # Wronskian W(E_alpha, f_4)(0) and W(f_3, f_4)(i*b) via 48-point Cauchy contour integral on |s - s_0| = 0.01
    r0 = mp.mpf("0.01")
    n_pts = 48
    ea_prime_0 = mp.mpc(0)
    f4_prime_0 = mp.mpc(0)
    f3_prime_ib = mp.mpc(0)
    f4_prime_ib = mp.mpc(0)

    for j in range(n_pts):
        theta = 2 * mp.pi * j / n_pts
        w = r0 * mp.exp(1j * theta)
        # ds / (2*pi*i) = w / n_pts; for f'(s_0), multiply by 1/w^2 * w = 1/w
        ea_prime_0 += mp.exp(alpha * w) / (w * n_pts)
        f4_prime_0 += tower_f_complex(w, 4) / (w * n_pts)

        s_ib = sb + w
        f3_prime_ib += tower_f_complex(s_ib, 3) / (w * n_pts)
        f4_prime_ib += tower_f_complex(s_ib, 4) / (w * n_pts)

    wronskian_0 = 1 * f4_prime_0 - ea_prime_0 * 1  # = 1 - alpha
    wronskian_34_ib = f3 * f4_prime_ib - f3_prime_ib * f4
    poly_target_ib = -(sb**2) * (2 + sb)  # = 2*b^2 + i*b^3
    wronskian_34_defect = abs(wronskian_34_ib - poly_target_ib)

    # Also check E_alpha-coupled tower F_{k,alpha}(s) = f_k(alpha * s) Wronskian at s = i*b:
    # Since (d/ds) F_{k,alpha}(s) = alpha * f_k'(alpha * s), at alpha * b = pi we have:
    #   W(F_{3,alpha}, F_{4,alpha})(i*b) = alpha * W(f_3, f_4)(i*pi) = alpha * (2*pi^2 + i*pi^3),
    # whereas -(i*b)^2 * (2 - i*b) = 2*b^2 + i*b^3 = (2*pi^2)/alpha^2 + i*pi^3/alpha^3!
    # Notice that alpha * (2*pi^2 + i*pi^3) == (2*pi^2)/alpha^2 + i*pi^3/alpha^3
    # forces alpha^3 = 1 AND alpha^4 = 1 ===> alpha = 1 !!
    # Even if you replace f_k(s) by the rescaled tower F_{k,alpha}(s), the inhomogeneous polynomial
    # Wronskian identity W(F_{3,alpha}, F_{4,alpha})(s) = -s^2 (2 - s) at s = i*b
    # CANNOT hold when alpha != 1 because W scales with weight +1 in alpha while -s^2(2-s) combines
    # weight -2 and weight -3 in alpha!
    f3_a = tower_F_alpha_complex(sb, alpha, 3)
    f4_a = tower_F_alpha_complex(sb, alpha, 4)
    f3_a_prime_ib = mp.mpc(0)
    f4_a_prime_ib = mp.mpc(0)
    for j in range(n_pts):
        theta = 2 * mp.pi * j / n_pts
        w = r0 * mp.exp(1j * theta)
        s_ib = sb + w
        f3_a_prime_ib += tower_F_alpha_complex(s_ib, alpha, 3) / (w * n_pts)
        f4_a_prime_ib += tower_F_alpha_complex(s_ib, alpha, 4) / (w * n_pts)

    wronskian_34_rescaled_ib = f3_a * f4_a_prime_ib - f3_a_prime_ib * f4_a
    wronskian_34_rescaled_defect = abs(wronskian_34_rescaled_ib - poly_target_ib)

    return {
        "f1_ib": f1,
        "f2_ib": f2,
        "f3_ib": f3,
        "f4_ib": f4,
        "rung_collapse_defect": rung_collapse_defect,
        "wronskian_0": abs(wronskian_0),
        "wronskian_34_ib": wronskian_34_ib,
        "poly_target_ib": poly_target_ib,
        "wronskian_34_defect": wronskian_34_defect,
        "wronskian_34_rescaled_ib": wronskian_34_rescaled_ib,
        "wronskian_34_rescaled_defect": wronskian_34_rescaled_defect,
    }


def probe3_wronskian_holonomy_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    r"""Predicate for Construction 3:
    Tests the inhomogeneous Tower Wronskian identity at s = i * b:
      (1) E_alpha(i*b) + 1 == 0 and F_{4,alpha}(i*b) + 1 == 0, AND
      (2) W(F_{3,alpha}, F_{4,alpha})(i*b) == -(i*b)^2 * (2 - i*b) = 2*b^2 + i*b^3.
    Because W(F_{3,alpha}, F_{4,alpha})(i*b) = alpha * (2*pi^2 + i*pi^3) at alpha*b = pi,
    while -(i*b)^2 * (2 - i*b) = 2*(pi/alpha)^2 + i*(pi/alpha)^3, equality forces:
      alpha^3 = 1 (from the real part 2*pi^2*alpha = 2*pi^2/alpha^2) AND
      alpha^4 = 1 (from the imaginary part pi^3*alpha = pi^3/alpha^3),
    which uniquely pins alpha = 1 AND b = pi without ever mentioning s = 0!
    """
    info = probe3_tower_holonomy_wronskian(b, alpha)
    euler_ok = abs(mp.exp(1j * alpha * b) + 1) < mp.mpf("1e-20")
    wronskian_ok = info["wronskian_34_rescaled_defect"] < mp.mpf("1e-20")
    return bool(euler_ok and wronskian_ok)


# ---------------------------------------------------------------------------
# Positive Controls (^3 b, ^4(5/2), ^4 e) & Nearest Super-Root Barrier Analysis
# ---------------------------------------------------------------------------


def evaluate_positive_controls_and_barrier(dps: int = 85) -> dict[str, Any]:
    """Run all 3 constructions on small height ^3 pi, rational tower ^4(5/2), and ^3 e / ^4 e,
    and compute the exact sensitivity barrier at the nearest fourth super-root t_{N_0} to pi."""
    with mp.workdps(dps):
        pi_v = mp.pi
        e_v = mp.e

        # 1. Small height ^3 pi at 85 dps
        tet2_pi = pi_v**pi_v
        tet3_pi = pi_v**tet2_pi
        tet3_pi_int = int(mp.floor(tet3_pi))
        tet3_pi_frac = tet3_pi - tet3_pi_int
        tet3_pi_dist_z = min(tet3_pi_frac, 1 - tet3_pi_frac)

        # Contour residue of G_{pi, 1}^{(3)}(s; round(^3 pi)) on disk containing ell = log(pi) and +-i*pi:
        c2_h3_pi = probe2_contour_jensen_coupling(pi_v, mp.mpf(1), height=3)

        # 2. Rational base b = 5/2:
        #    ^2(5/2) = (5/2)^(5/2) = 9.882117688...
        #    ^3(5/2) = (5/2)^(9.882117688...) = 8529.078626...
        #    u3(5/2) = ^3(5/2) * log(5/2) = 7815.091178...
        #    log10(^4(5/2)) = u3(5/2) / log(10) = 3394.049674... -> 3,395 decimal digits (~11,275 bits)!
        #    We can compute ^4(5/2) EXACTLY to its fractional part using mp.workdps(3500) in ~15 ms!
        b_5_2 = mp.mpf(5) / 2
        tet2_5_2 = b_5_2**b_5_2
        tet3_5_2 = b_5_2**tet2_5_2
        tet3_5_2_frac = tet3_5_2 - mp.floor(tet3_5_2)
        u3_5_2 = tet3_5_2 * mp.log(b_5_2)

    # Compute exact fractional part of ^4(5/2) at 3500 dps!
    with mp.workdps(3500):
        b52 = mp.mpf(5) / 2
        t2_52 = b52**b52
        t3_52 = b52**t2_52
        t4_52 = b52**t3_52
        t4_52_floor = mp.floor(t4_52)
        t4_52_frac = t4_52 - t4_52_floor
        t4_52_dist_z = min(t4_52_frac, 1 - t4_52_frac)
        t4_52_frac_str = mp.nstr(t4_52_frac, 35)
        t4_52_dist_str = mp.nstr(t4_52_dist_z, 35)
        t4_52_digits = int(mp.floor(mp.log10(t4_52))) + 1

    with mp.workdps(dps):
        # 3. Positive control ^3 e and parameters for ^4 e:
        tet2_e = e_v**e_v
        tet3_e = e_v**tet2_e
        tet3_e_frac = tet3_e - mp.floor(tet3_e)
        tet4_e_digits = int(mp.floor(tet3_e / mp.log(10))) + 1
        tet4_e_bits = int(mp.ceil(tet3_e / mp.log(2)))

        # 4. Honest Verdict / Barrier Analysis for ^4 pi:
        # Why do Constructions 1, 2, and 3 pin (b, alpha) = (pi, 1) and break ALL of:
        #   base_2, base_3, E_alpha_base4 = (4, pi/4), t_2, t_3, t_10, and E_alpha_t10 = (t_10, pi/t_10),
        # yet still do not prove ^4 pi not in Z without a lower bound on |^4 pi - N|?
        # Because at the nearest super-root t_{N_0} where N_0 = round(^4 pi) ~ 10^(6.6626e17):
        #   |t_{N_0} - pi| <= 10^(-6.6626e17)
        #   |alpha_{N_0} - 1| = |pi / t_{N_0} - 1| <= 10^(-6.6626e17).
        # At (t_{N_0}, pi / t_{N_0}):
        #   - Construction 1 Borel-Laplace gap |I_Borel(t_{N_0}, alpha_{N_0}; 4) - ^3 t_{N_0}|
        #     is O(|alpha_{N_0} - 1| * ^3 pi) ~ 10^(-6.6626e17)!
        #   - Construction 2 Removable-Singularity residue |(f_4(i t_{N_0}) + 1) / (-alpha_{N_0})|
        #     is O(|t_{N_0} - pi|) ~ 10^(-6.6626e17)!
        #   - Construction 3 Wronskian defect |W(F_{3,alpha}, F_{4,alpha})(i t_{N_0}) - (2 t_{N_0}^2 + i t_{N_0}^3)|
        #     is O(|alpha_{N_0} - 1|) ~ 10^(-6.6626e17)!
        u3_pi = tet3_pi * mp.log(pi_v)
        log10_tet4_pi = u3_pi / mp.log(10)

    return {
        "tet3_pi_positive_control": {
            "integer_part": tet3_pi_int,
            "fractional_part": mp.nstr(tet3_pi_frac, 35),
            "dist_to_Z": mp.nstr(tet3_pi_dist_z, 35),
            "c2_removable_residue_at_i_pi": mp.nstr(c2_h3_pi["removable_residue_gap"], 12),
            "c2_lhopital_gap_at_i_pi": mp.nstr(c2_h3_pi["lhopital_gap"], 12),
            "c2_total_disk_residue": mp.nstr(abs(c2_h3_pi["total_theoretical_residue"]), 25),
        },
        "tet4_5_over_2_positive_control_3500dps": {
            "decimal_digits": t4_52_digits,
            "tet3_5_over_2_frac": mp.nstr(tet3_5_2_frac, 35),
            "tet4_5_over_2_fractional_part": t4_52_frac_str,
            "tet4_5_over_2_dist_to_Z": t4_52_dist_str,
            "certified_non_integer": bool(t4_52_dist_z > mp.mpf("0.01")),
        },
        "tet3_e_and_tet4_e_positive_control": {
            "tet3_e_fractional_part": mp.nstr(tet3_e_frac, 35),
            "tet4_e_decimal_digits": tet4_e_digits,
            "tet4_e_bits_needed": tet4_e_bits,
        },
        "nearest_superroot_t_N0_barrier": {
            "log10_N0": mp.nstr(log10_tet4_pi, 18),
            "log10_gap_t_N0_minus_pi": mp.nstr(-log10_tet4_pi, 18),
            "explanation": (
                "All 3 analytic couplings pin (b, alpha) = (pi, 1) and break E_alpha_t10 = (t_10, pi/t_10) "
                "and E_alpha_base4 = (4, pi/4) by coupling the unit-derivative tower f_k(s) directly to E_alpha. "
                "However, at the nearest fourth super-root t_{N_0} (N_0 = round(^4 pi)), the rescaling parameter "
                "alpha_{N_0} = pi / t_{N_0} satisfies |alpha_{N_0} - 1| ~ 10^(-6.6626e17), so excluding "
                "t_{N_0} = pi requires showing that the real pole residue (^4 pi - N_0)/(pi + 1) does not vanish."
            ),
        },
    }


def main() -> int:
    dps = 85
    print("=" * 96)
    print("ROUND 8 WAVE 2 — w2_a3_borel_coupling_probe (Track A: tet4_pi, Niche N2_deriv_pinning, 85 dps)")
    print("=" * 96)

    probes = [
        (
            "Construction 1A: Borel-Laplace Transform of Tree Series T_4(s)/s + Euler Half-Period",
            probe1a_borel_euler_pinning_predicate,
        ),
        (
            "Construction 1B: Borel-Laplace Tree Series without (3,4) Interval Box (Kills E_alpha_base4!)",
            probe1b_borel_unpinned_domain_predicate,
        ),
        (
            "Construction 2: Meromorphic Kernel Q(s) = (f_4(s)+1)/(E_alpha(s)+1) Removable-Singularity & L'Hopital",
            probe2_removable_singularity_predicate,
        ),
        (
            "Construction 3: Inhomogeneous Tower Wronskian W(F_{3,alpha}, F_{4,alpha})(i*b) = -(i*b)^2*(2 + i*b)",
            probe3_wronskian_holonomy_predicate,
        ),
    ]

    for title, pred_fn in probes:
        res = evaluate_python_decoy_probe(pred_fn, dps=dps)
        print(f"\n--- {title} ---")
        print(f"  Bucket:          {res['bucket']} (score: {res['score']})")
        print(f"  Holds at pi:     {res['holds_at_pi']}")
        print(f"  Controls passed: {res['controls_passed']}")
        print(f"  Decoys broken:   {res['decoys_broken']}")
        print(f"  Outcomes:        {res['outcomes']}")
        if res["errors"]:
            print(f"  Errors:          {res['errors']}")

    print("\n" + "=" * 96)
    print("EXACT QUANTITATIVE TABLE ACROSS ALL 9 ARCHIVE POINTS (85 dps)")
    print("=" * 96)
    with mp.workdps(dps):
        pi_val = mp.pi
        e_val = mp.e
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)
        pts = [
            ("pi_standard", pi_val, mp.mpf(1)),
            ("e_standard", e_val, mp.mpf(1)),
            ("base_2", mp.mpf(2), mp.mpf(1)),
            ("base_3", mp.mpf(3), mp.mpf(1)),
            ("E_alpha_base4", mp.mpf(4), pi_val / mp.mpf(4)),
            ("t_2", t2, mp.mpf(1)),
            ("t_3", t3, mp.mpf(1)),
            ("t_10", t10, mp.mpf(1)),
            ("E_alpha_t10", t10, pi_val / t10),
        ]
        header = (
            f"  {'Point':14s} | {'b':10s} {'alpha':10s} | "
            f"{'C1:BorelRatio':14s} {'C1:RelGap':11s} | "
            f"{'C2:|Res_ib(Q)|':14s} {'C2:LHopGap':11s} | "
            f"{'C3:RungDef':11s} {'C3:WronskDef':12s}"
        )
        print(header)
        print("  " + "-" * (len(header) - 2))
        for lbl, b_v, a_v in pts:
            c1 = probe1_borel_laplace_diagnostics(b_v, a_v, height=4)
            c2 = probe2_contour_jensen_coupling(b_v, a_v, height=4)
            c3 = probe3_tower_holonomy_wronskian(b_v, a_v)
            rel_gap_c1 = c1["borel_tower_gap"] / c1["fk1_true"]
            print(
                f"  {lbl:14s} | {mp.nstr(b_v, 7):10s} {mp.nstr(a_v, 7):10s} | "
                f"{mp.nstr(c1['borel_ratio'], 7):14s} {mp.nstr(rel_gap_c1, 4):11s} | "
                f"{mp.nstr(c2['removable_residue_gap'], 4):14s} {mp.nstr(c2['lhopital_gap'], 4):11s} | "
                f"{mp.nstr(c3['rung_collapse_defect'], 4):11s} {mp.nstr(c3['wronskian_34_rescaled_defect'], 4):12s}"
            )

    pos_report = evaluate_positive_controls_and_barrier(dps=dps)
    print("\n" + "=" * 96)
    print("POSITIVE CONTROLS (^3 pi, ^4(5/2) AT 3500 DPS, ^3 e / ^4 e) & HONEST VERDICT")
    print("=" * 96)
    print(json.dumps(pos_report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
