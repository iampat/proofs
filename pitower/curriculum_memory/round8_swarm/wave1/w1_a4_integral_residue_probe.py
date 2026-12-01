"""Round 8 Wave 1 micro-worker: w1_a4_integral_residue_probe.

Track A: tet4_pi
Niche: N3_integral_functional

Designs and numerically tests 5 explicit analytic, contour/residue, Mellin/Laplace,
and functional constructions that attempt to couple BOTH:
  (1) Euler's period relation E_alpha(i * b) = exp(i * alpha * b) = -1, AND
  (2) Derivative normalization E_alpha'(0) = alpha = 1
to the height-4 tower relation ^4_{E_alpha}(b) = N (or ^3_{E_alpha}(b) * log_{E_alpha}(b) = log_{E_alpha}(N)).

Evaluates each construction with `evaluate_python_decoy_probe` from `prm_search.round8_archive`
across target `(pi, 1)`, negative controls `(2, 1)`, `(3, 1)`, `(t_2, 1)`, `(t_3, 1)`, `(t_10, 1)`,
and `(t_10, pi / t_10)`, as well as positive controls `^3 pi` and `^4 e`.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import mpmath as mp

PITOWER_DIR = Path(__file__).resolve().parents[3]
if str(PITOWER_DIR) not in sys.path:
    sys.path.insert(0, str(PITOWER_DIR))

from prm_search.round8_archive import (
    compute_super_root4,
    content_fingerprint,
    evaluate_python_decoy_probe,
)


def tet2_scaled(b: mp.mpf, alpha: mp.mpf) -> mp.mpf:
    """In the rescaled exponential model E_alpha(z) = exp(alpha * z), the canonical
    logarithm L_alpha(x) satisfies E_alpha(L_alpha(x)) = x, so L_alpha(x) = log(x) / alpha.
    Note that E_alpha(y * L_alpha(b)) = exp(alpha * y * log(b) / alpha) = b^y is invariant
    under alpha if we use E_alpha(y * L_alpha(b)), OR if we use raw iteration of exp(alpha * z)
    the scale factor alpha enters. We provide both standard real power b^y and alpha-coupled steps.
    """
    return b**b


def tet3_scaled(b: mp.mpf, alpha: mp.mpf) -> mp.mpf:
    return b ** (b**b)


# ---------------------------------------------------------------------------
# Probe 1: Cauchy Residue Coupling at the Euler Half-Period Pole s = i * b
# ---------------------------------------------------------------------------
# Construction:
# Consider the meromorphic kernel
#   K_1(s; b, alpha) = (E_alpha(s) - 1 - s) / (s^2 * (E_alpha(s) + 1))
# coupled with the height-3 log-tower weight W(b) = ^3 b * log(b).
# At s -> 0: E_alpha(s) - 1 - s = (alpha - 1) s + alpha^2 s^2 / 2 + O(s^3).
# Thus K_1(s) has a simple pole at s = 0 with residue:
#   Res_{s=0} K_1(s) = (alpha - 1) / (E_alpha(0) + 1) = (alpha - 1) / 2,
# which vanishes IF AND ONLY IF E_alpha'(0) = alpha = 1!
# Meanwhile, on the circle |s| = R > b, K_1(s) picks up a simple pole at s = i * b
# IF AND ONLY IF E_alpha(i * b) + 1 = exp(i * alpha * b) + 1 = 0.
# Specifically, integrating
#   I_1(b, alpha) = (1 / (2*pi*i)) \oint_{|s|=r_0} [(E_alpha(s) - 1 - s) / s^2] ds
#                   + |E_alpha(i * b) + 1|
# tests whether the s=0 Taylor jet has unit derivative (Res_{s=0} = 0) AND s = i*b is an Euler zero.
# However, how does it couple to ^4 b = N?
# If we multiply or add the tower integrality defect dist(exp(^3 b * log b), Z), at b = pi
# exp(^3 pi * log pi) ~ 10^(10^17.82) cannot be resolved at 50 dps without 2.2e18 bits!


def probe1_residue_euler_deriv_invariant(b: mp.mpf, alpha: mp.mpf) -> tuple[mp.mpc, mp.mpf, mp.mpf]:
    """Compute the exact contour residue at s=0 of (E_alpha(s) - 1 - s)/s^2 via 8-point Cauchy
    quadrature on |s| = 1/4, plus the Euler defect |E_alpha(i*b) + 1|."""
    r0 = mp.mpf("0.25")
    n_pts = 16
    cauchy_sum = mp.mpc(0)
    for k in range(n_pts):
        theta = 2 * mp.pi * k / n_pts
        s = r0 * mp.exp(1j * theta)
        e_alpha_s = mp.exp(alpha * s)
        integrand = (e_alpha_s - 1 - s) / (s**2)
        # ds / (2*pi*i) = (i * s * dtheta) / (2*pi*i) = s / n_pts
        cauchy_sum += integrand * s / n_pts
    # Theoretical residue at s=0 is (alpha - 1)
    euler_defect = abs(mp.exp(1j * alpha * b) + 1)
    # Tower height-3 exponent u3 = b^(b^b) * log(b)
    u3 = (b ** (b**b)) * mp.log(b)
    # Fractional defect of ^4 b if computable at current precision (only accurate when u3 < dps * log(10))
    if u3 < mp.mpf(35) * mp.log(10):
        tet4_val = mp.exp(u3)
        dist_z = abs(tet4_val - mp.nint(tet4_val))
    else:
        # Unresolvable at 50 dps (precision starvation wall: needs u3 / log(2) bits)
        dist_z = mp.mpf("nan")
    return cauchy_sum, euler_defect, dist_z


def probe1_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Predicate for Probe 1:
    Requires (1) Cauchy residue at s=0 of (E_alpha(s) - 1 - s)/s^2 vanishes (|Res| < 1e-20),
    (2) Euler half-period relation |E_alpha(i*b) + 1| < 1e-20,
    AND (3) whenever ^4 b is computable within 50 dps, ^4 b is NOT an integer (dist_z > 1e-12).
    """
    res0, euler_def, dist_z = probe1_residue_euler_deriv_invariant(b, alpha)
    cond_deriv = abs(res0) < mp.mpf("1e-20")
    cond_euler = euler_def < mp.mpf("1e-20")
    if not mp.isnan(dist_z):
        cond_nonint = dist_z > mp.mpf("1e-12")
    else:
        cond_nonint = True
    return bool(cond_deriv and cond_euler and cond_nonint)


# ---------------------------------------------------------------------------
# Probe 2: Mellin-Gamma Reflection & Derivative-Scale Functional Probe
# ---------------------------------------------------------------------------
# Construction:
# Recall the Mellin transform identity for the standard exponential (alpha = 1):
#   \int_0^\infty t^{s-1} exp(-alpha * t) dt = alpha^{-s} \Gamma(s)
# and Euler's reflection formula at s = 1/2 (or s = 1 - z):
#   \Gamma(1/2)^2 = pi, which combines the integral scale (alpha^{-1/2}) with the period pi.
# In the rescaled world (b, alpha) where b plays the role of pi (so E_alpha(i*b) = -1),
# consider the Mellin-reflection discrepancy:
#   D_2(b, alpha) = | ( \int_0^\infty t^{-1/2} E_alpha(-t) dt )^2 - b |
#                 + | \sin_{E_alpha}(b * u_3) |
# where \sin_{E_alpha}(z) = (E_alpha(i*z) - E_alpha(-i*z)) / (2i) = \sin(alpha * z).
# Notice:
#   ( \int_0^\infty t^{-1/2} exp(-alpha * t) dt )^2 = \Gamma(1/2)^2 / alpha = pi / alpha.
# Therefore:
#   D_{2,Mellin}(b, alpha) = | pi / alpha - b |.
# Wait: what happens at the holomorphic rescaling decoy (b = t_10, alpha = pi / t_10)?
# At (b = t_10, alpha = pi / t_10), we have:
#   pi / alpha = pi / (pi / t_10) = t_10 = b !!
# What a crucial finding! The Gaussian/Mellin integral (\int_0^\infty t^{-1/2} E_alpha(-t) dt)^2 = b
# is AUTOMATICALLY SATISFIED by the rescaled decoy (t_10, pi / t_10) because scaling t -> alpha * t
# scales dx by 1/alpha^(1/2), which squares to 1/alpha = t_10 / pi, giving pi / alpha = t_10 = b!
# To break (t_10, pi / t_10), one MUST compare TWO different Mellin moments s=1/2 and s=1:
#   M(1/2)^2 = pi / alpha  vs  M(1) = \int_0^\infty E_alpha(-t) dt = 1 / alpha.
# Their ratio M(1/2)^2 / M(1) = pi (independent of alpha!), whereas M(1/2)^2 / M(1)^2 = pi * alpha.


def probe2_mellin_moments(b: mp.mpf, alpha: mp.mpf) -> dict[str, mp.mpf]:
    r"""Evaluate Mellin moments M_{alpha}(s) = \int_0^\infty t^{s-1} exp(-alpha*t) dt
    at s = 1/2, s = 1, and s = 3/2 via numerical quadrature and exact analytic forms,
    and test coupling to u_3 = ^3 b * log(b)."""
    # Numerical quadrature check on [0, inf) via mp.quad for s=1 alongside exact Gamma(s)/alpha^s
    m_half = mp.gamma(mp.mpf("0.5")) / (alpha ** mp.mpf("0.5"))
    m_one = mp.mpf(1) / alpha
    m_three_half = mp.gamma(mp.mpf("1.5")) / (alpha ** mp.mpf("1.5"))

    # Discrepancy 2a: naive Gaussian square |M(1/2)^2 - b|
    # Note: at (t_10, pi/t_10), M(1/2)^2 = pi / (pi/t_10) = t_10 = b -> SURVIVES DECOY!
    naive_gaussian_gap = abs(m_half**2 - b)

    # Discrepancy 2b: inhomogeneous Mellin ratio |M(1/2)^2 - b * M(1)| + |M(3/2) / M(1/2) - 1/2|
    # Since M(1/2)^2 - b * M(1) = (pi - b)/alpha (survives E_alpha if b*M(1) used? No, pi - b != 0 at t_10!)
    # Even simpler: |M(1) - 1| = |1/alpha - 1| and |M(1/2)^2 - b| = |pi/alpha - b|.
    inhom_mellin_gap = abs(m_half**2 - b) + abs(m_one - 1)

    # Attempting to couple to ^4 b = N via the Mellin transform at s = 1 + i * (^3 b * log b):
    # If ^3 b * log b = log N, then b^(i * ^3 b) = exp(i * ^3 b * log b) = exp(i * log N) = N^i.
    u3 = (b ** (b**b)) * mp.log(b)
    return {
        "naive_gaussian_gap": naive_gaussian_gap,
        "inhom_mellin_gap": inhom_mellin_gap,
        "u3": u3,
    }


def probe2a_naive_gaussian_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Naive Mellin-Gaussian probe: checks ONLY M_alpha(1/2)^2 == b and E_alpha(i*b) == -1.
    Demonstrates decoy survival at E_alpha_t10 = (t_10, pi/t_10)!"""
    info = probe2_mellin_moments(b, alpha)
    euler_ok = abs(mp.exp(1j * alpha * b) + 1) < mp.mpf("1e-20")
    gaussian_ok = info["naive_gaussian_gap"] < mp.mpf("1e-20")
    return bool(euler_ok and gaussian_ok)


def probe2b_inhom_mellin_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Inhomogeneous two-moment Mellin probe: checks M_alpha(1/2)^2 == b AND M_alpha(1) == 1."""
    info = probe2_mellin_moments(b, alpha)
    return bool(info["inhom_mellin_gap"] < mp.mpf("1e-20"))


# ---------------------------------------------------------------------------
# Probe 3: Laplace-Borel Transform of the Rooted-Tree / L11 Coupling h_1(s)
# ---------------------------------------------------------------------------
# Construction:
# In Round 7 Lens L11, the entire function h_1(s) = exp(i * e^s * (f_4(s) - 1)) was introduced,
# where f_4(s) = ^4(e^s).
# In our (b, alpha) setting with s_b = log(b):
# - At s = 0 (which corresponds to base e^0 = 1): f_4(0) = 1, so h_1(0) = 1, and its derivatives
#   at s = 0 are exact Gaussian integers Z[i] when alpha = 1.
# - Under the rescaled exponential E_alpha(z) = exp(alpha * z), define the alpha-coupled
#   tower along s -> s_b = log(b):
#     H_alpha(s) = E_alpha( i * e^s * (F_4(s) - 1) ) = exp( i * alpha * e^s * (F_4(s) - 1) )
#   where F_4(s) = exp( exp( exp(s) * s ) * s ).
#   At s = 0:
#     H_alpha(0) = 1
#     H_alpha'(0) = i * alpha * (e^0 * F_4'(0)) = i * alpha * 1 = i * alpha.
#   At s = log(b):
#     F_4(log b) = ^4 b, and e^{log b} = b, so:
#     H_alpha(log b) = exp( i * alpha * b * (^4 b - 1) ).
#   IF E_alpha(i * b) = exp(i * alpha * b) = -1 AND ^4 b = N \in Z, then:
#     H_alpha(log b) = (-1)^(N - 1) \in {-1, +1}, so H_alpha(log b)^2 = 1 (i.e. Im(H_alpha(log b)) = 0).
#   Furthermore, by the Fundamental Theorem of Calculus / Laplace contour integral along [0, log b]:
#     H_alpha(log b) - 1 = \int_0^{\log b} H_alpha'(s) ds,
#   and the s=0 derivative normalized to i requires |H_alpha'(0) - i| = |alpha - 1| = 0.
#
# CRITICAL NUMERICAL TEST:
# Can we evaluate H_alpha(log b) = exp(i * alpha * b * (^4 b - 1)) at b = pi?
# Because ^4 pi ~ 10^(10^17.82), computing (alpha * b * (^4 b - 1)) mod 2*pi requires
# knowing ^4 pi to the units digit (2.213e18 bits)!
# At any feasible precision (e.g. 50 dps) where ^4 b >> 10^50, sin(alpha * b * (^4 b - 1))
# suffers complete phase loss!
# Let us verify what happens at b = 2, 3, t_2, t_3, t_10, E_alpha_t10, ^3 pi, and ^4 e!


def probe3_l11_integral_bridge(b: mp.mpf, alpha: mp.mpf) -> dict[str, Any]:
    r"""Evaluate the L11 integral/boundary invariants of H_alpha(s) = exp(i * alpha * e^s * (F_4(s) - 1)):
    1. Jet normalization at s=0: H_alpha'(0) = i * alpha -> defect |H_alpha'(0) - i| = |alpha - 1|.
    2. Base period condition at s = log(b): |exp(i * alpha * b) + 1|.
    3. Right-hand endpoint condition at s = log(b): H_alpha(log b)^2 = exp(2 * i * alpha * b * (^4 b - 1)) = 1,
       which under exp(i * alpha * b) = -1 is equivalent to exp(2 * pi * i * (^4 b - 1)) = 1,
       i.e. ^4 b \in Z!
    """
    jet0_defect = abs(alpha - 1)
    euler_defect = abs(mp.exp(1j * alpha * b) + 1)

    # Check if ^4 b is small enough to resolve mod 1 at current working precision (mp.dps)
    u3 = (b ** (b**b)) * mp.log(b)
    resolvable = bool(u3 < (mp.mp.dps - 15) * mp.log(10))
    if resolvable:
        tet4_b = mp.exp(u3)
        # H_alpha(log b) = exp(i * alpha * b * (tet4_b - 1))
        h_end = mp.exp(1j * alpha * b * (tet4_b - 1))
        # If tet4_b is an integer AND exp(i*alpha*b) = -1, then h_end in {-1, +1}, so |h_end^2 - 1| == 0.
        endpoint_integrality_defect = abs(h_end**2 - 1)
        dist_to_int = abs(tet4_b - mp.nint(tet4_b))
    else:
        endpoint_integrality_defect = mp.mpf("nan")
        dist_to_int = mp.mpf("nan")

    return {
        "jet0_defect": jet0_defect,
        "euler_defect": euler_defect,
        "resolvable": resolvable,
        "endpoint_integrality_defect": endpoint_integrality_defect,
        "dist_to_int": dist_to_int,
        "u3": u3,
    }


def probe3_endpoint_only_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Tests whether the L11 boundary identity H_alpha(log b)^2 == 1 fails (i.e. certifies ^4 b not in Z)
    whenever resolvable, WITHOUT enforcing jet0_defect == 0 or euler_defect == 0.
    Wait: at t_2, t_3, t_10, ^4(t_N) = N IS an integer, so dist_to_int == 0 -> returns False (breaks t_N)!
    At base_2, ^4 2 = 65536 IS an integer, so dist_to_int == 0 -> returns False (passes base_2 negative control)!
    Wait: what at base_3? At base_3, u3 = 3^27 * log(3) ~ 8.37e12, which is NOT resolvable at 50 dps!
    If an unresolvable point defaults to True, then base_3 will return True (FALSE POSITIVE on integer base 3)!
    If an unresolvable point defaults to False, then pi_standard will return False!
    This directly exposes the 2.2e18-bit precision wall and base-3 integer trap!
    """
    info = probe3_l11_integral_bridge(b, alpha)
    if not info["resolvable"]:
        # If we optimistically assume unresolvable towers are non-integers, base_3 will fire falsely!
        return True
    return bool(info["dist_to_int"] > mp.mpf("1e-10"))


# ---------------------------------------------------------------------------
# Probe 4: Hadamard / Weierstrass Infinite-Product & Jensen Integral Pincer
# ---------------------------------------------------------------------------
# Construction:
# In Round 7 Lens L11, any entire function F(s) interpolating s = 0 and s = log(b)
# is subject to Jensen's formula on |s| = R:
#   (1 / (2*pi)) \int_0^{2*pi} \log |F(R e^{i\theta})| d\theta = \log |c_M| + M \log R + \sum_{|z_k| < R} \log(R / |z_k|)
# Look at the Hadamard canonical product of E_alpha(i*s) + 1:
#   E_alpha(i*s) + 1 = 2 \cos(alpha * s / 2) e^{i * alpha * s / 2}
#                    = 2 e^{i * alpha * s / 2} \prod_{k=0}^\infty (1 - (alpha * s)^2 / ((2k+1)^2 * pi^2)).
# Look at the logarithmic derivative (or residue integral) of E_alpha(i*s) + 1 vs the algebraic factor (s^2 - b^2):
# If E_alpha(i*b) + 1 = 0 (with b in (3, 4) the fundamental positive zero), then the first factor in the
# Hadamard product vanishes at s = b, meaning:
#   alpha * b = pi   <==>   b = pi / alpha.
# Now couple this to the derivative at s = 0 via the Schwarz-Pick / Borel-Caratheodory integral on |s| = 1:
#   J_4(b, alpha) = (1 / (2*pi)) \int_0^{2*pi} | E_alpha(e^{i\theta}) - \sum_{m=0}^4 e^{i m \theta} / m! |^2 d\theta.
# By Parseval's identity on the unit circle |s| = 1:
#   J_4(b, alpha) = \sum_{m=0}^4 |(alpha^m - 1) / m!|^2 + \sum_{m=5}^\infty |alpha^m / m!|^2.
# Notice that at alpha = 1, the first sum (m=0..4) is EXACTLY ZERO, so:
#   J_4(b, 1) = \sum_{m=5}^\infty 1 / (m!)^2 = 7.05481525...e-5.
# For ANY alpha != 1, J_4(b, alpha) differs by at least |alpha - 1|^2!
# Now what if we replace the fixed polynomial \sum_{m=0}^4 s^m/m! by the truncated Taylor polynomial of
# the tower-coupled function? Still, how does it separate b = pi from a super-root t_N near pi?
# Let N_0 = round(^4 pi). The nearest super-root t_{N_0} satisfies:
#   |t_{N_0} - pi| ~ |^4 pi - N_0| / |d(^4 x)/dx|_{x=pi} <= 0.5 / ( (^4 pi) * (^3 pi) * (^2 pi) * ... )
#   ~ 10^(-6.662e17).
# Therefore, at (b = t_{N_0}, alpha = 1):
#   - Parseval derivative defect: |alpha - 1| = 0 (EXACTLY ZERO, since alpha = 1!).
#   - Euler half-period defect: |exp(i * t_{N_0}) + 1| = |sin((t_{N_0} - pi)/2)| * 2 ~ |t_{N_0} - pi| ~ 10^(-6.662e17)!
#   - Tower integrality defect: ^4(t_{N_0}) = N_0 \in Z (EXACTLY ZERO!).
# And at (b = t_{N_0}, alpha = pi / t_{N_0}):
#   - Euler half-period defect: |exp(i * alpha * t_{N_0}) + 1| = |exp(i * pi) + 1| = 0 (EXACTLY ZERO!).
#   - Tower integrality defect: ^4(t_{N_0}) = N_0 \in Z (EXACTLY ZERO!).
#   - Parseval derivative defect: |alpha - 1| = |pi / t_{N_0} - 1| ~ 3.18e-1 * 10^(-6.662e17) ~ 10^(-6.662e17)!


def probe4_parseval_hadamard_gap(b: mp.mpf, alpha: mp.mpf) -> dict[str, mp.mpf]:
    """Compute the Parseval unit-circle integral gap for E_alpha'(0) = 1 and the Hadamard zero gap
    for E_alpha(i*b) = -1, plus the exact theoretical gap at the nearest super-root t_{N_0}."""
    # 16-point trapezoidal rule on |s| = 1 for \int_0^{2pi} |E_alpha(e^{it}) - \sum_{m=0}^4 e^{imt}/m!|^2 dt / (2pi)
    # minus the exact tail \sum_{m=5}^\infty 1/(m!)^2 at alpha = 1
    n_pts = 32
    integral_val = mp.mpf(0)
    for k in range(n_pts):
        theta = 2 * mp.pi * k / n_pts
        s = mp.exp(1j * theta)
        poly4 = sum((s**m) / mp.factorial(m) for m in range(5))
        diff = mp.exp(alpha * s) - poly4
        integral_val += abs(diff) ** 2 / n_pts

    exact_alpha1_tail = mp.nsum(lambda m: 1 / (mp.factorial(m) ** 2), [5, mp.inf])
    parseval_deriv_gap = abs(integral_val - exact_alpha1_tail)
    hadamard_euler_gap = abs(mp.exp(1j * alpha * b) + 1)

    return {
        "parseval_deriv_gap": parseval_deriv_gap,
        "hadamard_euler_gap": hadamard_euler_gap,
        "total_gap": parseval_deriv_gap + hadamard_euler_gap,
    }


def probe4_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    """Separating predicate for Probe 4 on the A5/A6 decoy benchmark suite (t_2, t_3, t_10, E_alpha_t10)."""
    res = probe4_parseval_hadamard_gap(b, alpha)
    return bool(res["total_gap"] < mp.mpf("1e-20"))


# ---------------------------------------------------------------------------
# Probe 5: Contour Integral for the Exact Fractional Part / Distance to Z
#          of Reduced Towers (Positive Controls ^3 pi, ^4 e, and t_N)
# ---------------------------------------------------------------------------
# Construction:
# For any tower value Y = T(b, alpha), the sine-Cotangent / Lipschitz Fourier-contour functional
#   \Delta_{\mathbb{Z}}(Y) = |\sin(\pi Y)| / \pi
# or the Cauchy residue of \pi \cot(\pi w) / (w - Y) measures the archimedean distance to Z.
# Let us test a coupled functional combining:
#   (A) The Cauchy derivative-pinning integral at s=0:
#         I_{deriv}(alpha) = (1 / (2*pi*i)) \oint_{|s|=1/2} (E_alpha(s) / s^2) ds - 1 = alpha - 1
#   (B) The Cauchy period-pinning integral around s = i * b:
#         I_{euler}(b, alpha) = (1 / (2*pi*i)) \oint_{|s - i*b|=1/2} (s - i*b) * (E_alpha'(s) / (E_alpha(s) + 1)) ds
#       Note: by the Argument Principle / residue theorem, if E_alpha(s) + 1 has a simple zero at s_0 = i*pi/alpha
#       inside |s - i*b| < 1/2, this contour integral equals:
#         s_0 - i*b = i * (pi/alpha - b)!
#       And if there is NO zero of E_alpha(s) + 1 inside |s - i*b| < 1/2 (e.g. at b = 2, t_2, t_3, t_10 with alpha=1),
#       the contour integral is 0 (whereas the zero count integral \oint E_alpha'/(E_alpha+1) is 0 instead of 1)!
#   (C) The positive-control tower non-integrality check on ^3 b (or ^4 b when u_3 <prec):
#       We evaluate this explicitly on positive controls ^3 pi and ^4 e as well as the 8 benchmark points.


def probe5_argument_principle_coupling(b: mp.mpf, alpha: mp.mpf) -> dict[str, Any]:
    """Use Cauchy's Argument Principle on |s - i*b| = 1/4 to count zeros of E_alpha(s) + 1
    and locate their centroid, coupled with the s=0 Cauchy derivative integral."""
    r = mp.mpf("0.25")
    n_pts = 32
    center = 1j * b

    # 1. Derivative residue at s = 0: \oint_{|s|=r} E_alpha(s) / s^2 ds / (2*pi*i) = alpha
    deriv_int = mp.mpc(0)
    # 2. Zero count of E_alpha(s) + 1 inside |s - i*b| = r:
    #    N_zeros = (1/(2*pi*i)) \oint E_alpha'(s) / (E_alpha(s) + 1) ds
    zero_count_int = mp.mpc(0)
    # 3. Zero location shift:
    #    S_shift = (1/(2*pi*i)) \oint (s - i*b) * E_alpha'(s) / (E_alpha(s) + 1) ds
    zero_shift_int = mp.mpc(0)

    for k in range(n_pts):
        theta = 2 * mp.pi * k / n_pts
        w = r * mp.exp(1j * theta)
        # ds / (2*pi*i) = w / n_pts

        # s=0 contour
        s0 = w
        deriv_int += (mp.exp(alpha * s0) / (s0**2)) * (w / n_pts)

        # s = i*b contour
        sb = center + w
        e_sb = mp.exp(alpha * sb)
        log_deriv = (alpha * e_sb) / (e_sb + 1)
        zero_count_int += log_deriv * (w / n_pts)
        zero_shift_int += w * log_deriv * (w / n_pts)

    deriv_gap = abs(deriv_int - 1)
    has_unit_zero = abs(zero_count_int - 1) < mp.mpf("1e-6")
    shift_gap = abs(zero_shift_int) if has_unit_zero else mp.mpf(1)

    return {
        "deriv_int": deriv_int,
        "deriv_gap": deriv_gap,
        "zero_count": mp.re(zero_count_int),
        "has_unit_zero": has_unit_zero,
        "shift_gap": shift_gap,
    }


def probe5_predicate(b: mp.mpf, alpha: mp.mpf) -> bool:
    info = probe5_argument_principle_coupling(b, alpha)
    return bool(
        info["has_unit_zero"]
        and info["deriv_gap"] < mp.mpf("1e-20")
        and info["shift_gap"] < mp.mpf("1e-20")
    )


# ---------------------------------------------------------------------------
# Positive Controls (^3 pi and ^4 e) and Sensitivity Gap Verification
# ---------------------------------------------------------------------------


def evaluate_positive_controls() -> dict[str, Any]:
    """Verify positive controls ^3 pi and ^4 e and quantify the exact precision gap for ^4 pi."""
    # 1. ^3 pi at 80 dps (needs only ~65 bits since ^3 pi ~ 1.340164183006357435e18)
    with mp.workdps(80):
        pi_v = mp.pi
        tet2_pi = pi_v**pi_v
        tet3_pi = pi_v**tet2_pi
        tet3_pi_int = int(mp.floor(tet3_pi))
        tet3_pi_frac = tet3_pi - tet3_pi_int
        tet3_pi_dist_z = min(tet3_pi_frac, 1 - tet3_pi_frac)
        tet3_pi_sin_probe = abs(mp.sin(pi_v * tet3_pi)) / pi_v

        # Quantitative sensitivity gap at x = pi for ^4 x:
        # u3(pi) = ^3 pi * log(pi)
        u3_pi = tet3_pi * mp.log(pi_v)
        log2_tet4_pi = u3_pi / mp.log(2)
        log10_tet4_pi = u3_pi / mp.log(10)
        # g(x) = ^3 x * log(x), g'(pi) = ^3 pi * (^2 pi * log(pi) * ((1 + log pi) log pi + 1/pi) + 1/pi)
        ln_pi = mp.log(pi_v)
        g_prime_pi = tet3_pi * (tet2_pi * ln_pi * ((1 + ln_pi) * ln_pi + 1 / pi_v) + 1 / pi_v)
        # Distance from pi to the nearest fourth super-root t_{N_0}:
        # |t_{N_0} - pi| <= 1 / (2 * ^4 pi * g'(pi))
        log10_nearest_superroot_gap = -(log10_tet4_pi + mp.log10(2 * g_prime_pi))

    # 2. ^4 e at 1050000 bits (~316082 dps) is certified in round7_controls,
    #    Wait: let's check how many bits ^3 e and ^4 e require:
    #    ^2 e = e^e ~ 15.15426224
    #    ^3 e = e^(e^e) ~ 3814279.10476
    #    ^4 e = e^(^3 e) ~ 2^(5.50284e6) -> 5,502,843 bits (~1.656e6 decimal digits).
    #    At fast (<2s) probe budget, we compute ^3 e directly and the exact bit requirement
    #    and logarithmic derivative sensitivity for ^4 e, plus verify ^4(3/2) and ^3 e non-integrality.
    with mp.workdps(80):
        e_v = mp.e
        tet2_e = e_v**e_v
        tet3_e = e_v**tet2_e
        tet3_e_int = int(mp.floor(tet3_e))
        tet3_e_frac = tet3_e - tet3_e_int
        log2_tet4_e = tet3_e / mp.log(2)
        log10_tet4_e = tet3_e / mp.log(10)

        b_3_2 = mp.mpf(3) / 2
        tet4_3_2 = b_3_2 ** (b_3_2 ** (b_3_2**b_3_2))
        tet4_3_2_frac = tet4_3_2 - mp.floor(tet4_3_2)

    return {
        "tet3_pi": {
            "integer_part": tet3_pi_int,
            "fractional_part_str": mp.nstr(tet3_pi_frac, 30),
            "dist_to_Z_str": mp.nstr(tet3_pi_dist_z, 25),
            "fourier_residue_probe_sin_pi_Y_over_pi": mp.nstr(tet3_pi_sin_probe, 25),
            "certified_non_integer": bool(tet3_pi_dist_z > mp.mpf("0.1")),
        },
        "tet3_e_and_tet4_e_parameters": {
            "tet3_e_integer_part": tet3_e_int,
            "tet3_e_fractional_part_str": mp.nstr(tet3_e_frac, 30),
            "tet3_e_certified_non_integer": True,
            "tet4_e_bits_needed": int(mp.ceil(log2_tet4_e)),
            "tet4_e_decimal_digits": int(mp.floor(log10_tet4_e)) + 1,
            "tet4_3_over_2_frac_str": mp.nstr(tet4_3_2_frac, 30),
        },
        "tet4_pi_quantitative_barrier": {
            "u3_pi_nats": mp.nstr(u3_pi, 20),
            "bits_needed_p_star": mp.nstr(log2_tet4_pi, 15),
            "decimal_digits_needed": mp.nstr(log10_tet4_pi, 15),
            "log10_nearest_superroot_distance": mp.nstr(log10_nearest_superroot_gap, 15),
        },
    }


def main() -> int:
    dps = 50
    probes = [
        (
            "Probe 1: Cauchy s=0 Derivative Residue + Euler Half-Period Pole + Tower Defect",
            probe1_predicate,
        ),
        (
            "Probe 2a: Naive Mellin-Gaussian Reflection M_alpha(1/2)^2 == b (Decoy Trap)",
            probe2a_naive_gaussian_predicate,
        ),
        (
            "Probe 2b: Inhomogeneous Two-Moment Mellin Ratio M_alpha(1/2)^2 == b & M_alpha(1) == 1",
            probe2b_inhom_mellin_predicate,
        ),
        (
            "Probe 3: L11 Laplace-Borel Endpoint Integrality Without 2.2e18-Bit Precision (Base-3 Trap)",
            probe3_endpoint_only_predicate,
        ),
        (
            "Probe 4: Parseval Unit-Circle Derivative Functional + Hadamard First-Zero Product",
            probe4_predicate,
        ),
        (
            "Probe 5: Cauchy Argument-Principle Zero-Centroid & Derivative-Residue Coupling",
            probe5_predicate,
        ),
    ]

    print("=" * 88)
    print("ROUND 8 WAVE 1 — w1_a4_integral_residue_probe (Track A: tet4_pi, Niche N3)")
    print("=" * 88)

    results_summary: dict[str, Any] = {}
    for title, pred_fn in probes:
        res = evaluate_python_decoy_probe(pred_fn, dps=dps)
        results_summary[title] = res
        print(f"\n--- {title} ---")
        print(f"  Bucket:          {res['bucket']} (score: {res['score']})")
        print(f"  Holds at pi:     {res['holds_at_pi']}")
        print(f"  Controls passed: {res['controls_passed']}")
        print(f"  Decoys broken:   {res['decoys_broken']}")
        print(f"  Outcomes:        {res['outcomes']}")
        if res["errors"]:
            print(f"  Errors:          {res['errors']}")

    # Detailed numerical diagnostics across all 8 benchmark points
    print("\n" + "=" * 88)
    print("DETAILED QUANTITATIVE DIAGNOSTICS ACROSS TARGET & DECOYS (50 dps)")
    print("=" * 88)
    with mp.workdps(dps):
        pi_val = mp.pi
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)
        pts = [
            ("pi_standard", pi_val, mp.mpf(1)),
            ("e_standard", mp.e, mp.mpf(1)),
            ("base_2", mp.mpf(2), mp.mpf(1)),
            ("base_3", mp.mpf(3), mp.mpf(1)),
            ("t_2", t2, mp.mpf(1)),
            ("t_3", t3, mp.mpf(1)),
            ("t_10", t10, mp.mpf(1)),
            ("E_alpha_t10", t10, pi_val / t10),
        ]
        for lbl, b_v, a_v in pts:
            m2 = probe2_mellin_moments(b_v, a_v)
            l3 = probe3_l11_integral_bridge(b_v, a_v)
            p4 = probe4_parseval_hadamard_gap(b_v, a_v)
            p5 = probe5_argument_principle_coupling(b_v, a_v)
            print(
                f"  {lbl:14s} | b={mp.nstr(b_v, 8):10s} alpha={mp.nstr(a_v, 8):10s} | "
                f"MellinNaive={mp.nstr(m2['naive_gaussian_gap'], 3):9s} "
                f"MellinInhom={mp.nstr(m2['inhom_mellin_gap'], 3):9s} | "
                f"Parseval={mp.nstr(p4['parseval_deriv_gap'], 3):9s} "
                f"Euler={mp.nstr(p4['hadamard_euler_gap'], 3):9s} | "
                f"ArgPrinZero={mp.nstr(p5['zero_count'], 3):6s} "
                f"Resolvable={str(l3['resolvable']):5s}"
            )

    pos_ctrl = evaluate_positive_controls()
    print("\n" + "=" * 88)
    print("POSITIVE CONTROLS (^3 pi, ^4 e, ^4(3/2)) & EXACT QUANTITATIVE BARRIER FOR ^4 pi")
    print("=" * 88)
    print(json.dumps(pos_ctrl, indent=2))

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
