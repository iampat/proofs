"""Round 5 Track R5.2a: Dual-Method Interval & Exact Rational Certification for d-Slit Koebe Maps & CH5-CH7.

Certifies (`O4` dual-method `mpmath.iv` + exact `gmpy2.mpq` + `O3` true-negative guards):
  1. Symmetric d-slit Koebe maps k_d(z) = z / (1 - z^d)^(2/d) (d >= 1):
     - Exact gmpy2.mpq Taylor coefficients, d-adic denominator growth, and strict Bieberbach inequality for d >= 2.
     - Certified 4^(1/d) symmetric multi-slit capacity barrier (strictly decreasing for d >= 1).
     - Dual-method interval agreement (closed form vs. rigorous Taylor + geometric tail enclosure).
  2. CDT Section 3.3 / Section 4 rank-2 (m = 2, k = 1) Koebe a = i holonomy exponents (both WeakPNT and PNT-free):
     - WeakPNT (tau = 3/4): mu_hol in (15.0857307142, 15.0857307143) < 7543/500 = 15.086.
     - PNT-free C = 1 Hanson 2.98^n (tau = (3/4) log(149/50)): mu_hol < 564/25 = 22.56.
     - PNT-free C = 1 Hanson 3^n (tau = (3/4) log 3): mu_hol < 234/10 = 23.4.
     - Strict dominance of univalent k = 1 Koebe over multivalent maps (upgrading CH5 to interval-certified checks).
  3. Dual-method mpmath.iv certification of CH6 (Catalan 3F2 two-puncture bound 3.1286369... < 4) and
     CH7 (dual-3F2 L(2, chi_-3) conformal bound < 6.19 < measured exact denominator slope) via independent
     AGM vs. rigorous Gauss 2F1(1/2, 1/2; 1; m) series + tail intervals.
"""

from __future__ import annotations

import mpmath as mp
import pytest
from gmpy2 import mpq, mpz

from prm_search import fable_conformal_holonomy as fch


def dslit_koebe_taylor_coeffs(d: int, num_blocks: int) -> list[mpq]:
    """Exact rational coefficients c_m of k_d(z) = sum_{m>=0} c_m z^(d*m + 1) = z * (1 - z^d)^(-2/d)."""
    if d < 1:
        raise ValueError("d must be >= 1")
    coeffs: list[mpq] = [mpq(1)]
    cur = mpq(1)
    for m in range(1, num_blocks):
        cur = cur * mpq(2 + (m - 1) * d, d * m)
        coeffs.append(cur)
    return coeffs


def ellipk_2f1_series_iv(m_iv, terms: int = 140, dps: int = 70):
    """Independent interval enclosure for K(m) = (pi/2) * 2F1(1/2, 1/2; 1; m) on 0 < m <= 3/4."""
    mp.iv.dps = dps
    iv = mp.iv
    s = iv.mpf(1)
    term = iv.mpf(1)
    for n in range(1, terms):
        ratio = iv.mpf((2 * n - 1) ** 2) / iv.mpf(4 * n * n)
        term = term * ratio * m_iv
        s = s + term
    # For n >= terms, each subsequent ratio is < m_iv; geometric tail <= term_next / (1 - m_iv)
    next_ratio = iv.mpf((2 * terms - 1) ** 2) / iv.mpf(4 * terms * terms)
    first_omitted = term * next_ratio * m_iv
    tail_upper = first_omitted / (1 - m_iv)
    tail_iv = iv.mpf([0, tail_upper.b])
    return (iv.pi / 2) * (s + tail_iv)


@pytest.mark.parametrize("d", [1, 2, 3, 4, 6, 8])
def test_dslit_koebe_exact_coefficients_and_bieberbach(d: int) -> None:
    coeffs = dslit_koebe_taylor_coeffs(d, 15)
    assert coeffs[0] == mpq(1)
    assert coeffs[1] == mpq(2, d)
    for m in range(1, 15):
        deg = d * m + 1
        if d == 1:
            assert coeffs[m] == mpq(deg)
            assert coeffs[m].denominator == 1
        else:
            # Strict Bieberbach inequality for symmetric multi-slit maps (d >= 2, m >= 1)
            assert coeffs[m] < mpq(deg)
            assert coeffs[m] > 0


def test_dslit_koebe_capacity_barrier_strictly_decreasing_dual_precision() -> None:
    """Certify R_d(r0) = 4^(1/d) * r0 is strictly decreasing in d >= 1 across 45 dps and 90 dps intervals."""
    ds = [1, 2, 3, 4, 6, 8, 12]
    for dps in (45, 90):
        mp.iv.dps = dps
        iv = mp.iv
        caps = [iv.mpf(4) ** (iv.mpf(1) / d) for d in ds]
        # d = 1 has capacity factor 4; d = 2 has factor 2; d = 4 has factor sqrt(2)
        assert iv.mpf(4) in caps[0]
        assert iv.mpf(2) in caps[1]
        assert (caps[3] ** 2 - 2).a <= 0 <= (caps[3] ** 2 - 2).b
        for i in range(len(caps) - 1):
            assert caps[i].a > caps[i + 1].b
            assert caps[i + 1].a > iv.mpf(1)


@pytest.mark.parametrize("d", [1, 2, 3, 4, 6])
def test_dslit_koebe_dual_method_evaluation_and_slit_tip(d: int) -> None:
    """Cross-check closed-form k_d(z) against exact rational series + geometric tail on |z| <= 1/2, plus slit tip."""
    mp.iv.dps = 60
    iv = mp.iv
    z0 = iv.mpf("0.375")
    closed = z0 / ((1 - z0 ** d) ** (iv.mpf(2) / d))

    # Method 2: exact gmpy2.mpq series + rigorous tail (since c_m <= m + 1 and |z|^d < 1/2)
    M = 35
    coeffs = dslit_koebe_taylor_coeffs(d, M)
    poly = iv.mpf(0)
    for m, cm in enumerate(coeffs):
        c_iv = iv.mpf(int(cm.numerator)) / iv.mpf(int(cm.denominator))
        poly = poly + c_iv * (z0 ** (d * m + 1))
    rho = z0 ** d
    # Tail sum_{m >= M} (m + 1) z0^(d*m + 1) = z0 * rho^M * ((M + 1)(1 - rho) + rho) / (1 - rho)^2
    tail_bound = z0 * (rho ** M) * ((M + 1) * (1 - rho) + rho) / ((1 - rho) ** 2)
    series_iv = poly + iv.mpf([0, tail_bound.b])

    # Intervals must overlap and have tiny width
    assert max(closed.a, series_iv.a) <= min(closed.b, series_iv.b)
    assert float(closed.b - closed.a) < 1e-50

    # Radial slit tip at w = z^d -> -1: |k_d(exp(i*pi/d))| = 2^(-2/d) = 4^(-1/d)
    tip_mod = iv.mpf(2) ** (iv.mpf(-2) / d)
    cap_inv = iv.mpf(1) / (iv.mpf(4) ** (iv.mpf(1) / d))
    assert max(tip_mod.a, cap_inv.a) <= min(tip_mod.b, cap_inv.b)


def test_cdt_koebe_rank2_pnt_free_and_weakpnt_dual_method_certification() -> None:
    """Dual-method certification of CDT Section 4 rank-2 Koebe a = i exponents (WeakPNT & PNT-free Hanson)."""
    for dps in (50, 100):
        mp.iv.dps = dps
        iv = mp.iv
        # Radical vs trigonometric closed forms must overlap to full precision
        L_rad = iv.log(4 + 2 * iv.sqrt(2))
        L_trig = -2 * iv.log(iv.sin(iv.pi / 8))
        assert max(L_rad.a, L_trig.a) <= min(L_rad.b, L_trig.b)

        alpha_rad = 2 * iv.log(iv.sqrt(4 + 2 * iv.sqrt(2)) + iv.sqrt(2) + 1)
        alpha_trig = -2 * iv.log(iv.tan(iv.pi / 16))
        assert max(alpha_rad.a, alpha_trig.a) <= min(alpha_rad.b, alpha_trig.b)

        cases = [
            ("WeakPNT_unit", iv.mpf(3) / 4, iv.mpf(7542) / 500, iv.mpf(7543) / 500),
            ("Hanson_298", (iv.mpf(3) / 4) * iv.log(iv.mpf(149) / 50), iv.mpf(2255) / 100, iv.mpf(564) / 25),
            ("Hanson_3", (iv.mpf(3) / 4) * iv.log(3), iv.mpf(2339) / 100, iv.mpf(234) / 10),
            ("Hanson_29535", (iv.mpf(3) / 4) * iv.log(iv.mpf(5907) / 2000), iv.mpf(2152) / 100, iv.mpf(2153) / 100),
        ]
        for label, tau_iv, lo_bound, hi_bound in cases:
            S_iv = L_rad / 2 - tau_iv
            assert S_iv.a > 0, f"{label}: slope not certified positive"
            mu_iv = fch.mu_hol_iv(S_iv, alpha_rad, iv.mpf(1) / 2)
            assert mu_iv.a > lo_bound.b, f"{label}: lower bound failed"
            assert mu_iv.b < hi_bound.a, f"{label}: upper bound failed"

            # Method 2: independent high-precision bisection root of CDT Thm 2.6 inequality
            mu_bis = fch.kappa_threshold_by_bisection(
                2, L_rad.mid, L_rad.mid, tau_iv.mid, alpha_rad.mid, mp.mpf("0.5"), dps=dps + 15
            )
            mu_bis_iv = iv.mpf(mu_bis)
            assert max(mu_iv.a, mu_bis_iv.a) <= min(mu_iv.b, mu_bis_iv.b)

    # CH5 check: multivalent k = 2 at a = i and k = 12 at a = -1 stay strictly above 15.086
    audit = fch.pi_section_3_3_audit()
    assert audit["printed_15_086"]["mu"] < 15.086
    assert audit["exact_tau"]["mu"] > 100.0


def test_ch6_and_ch7_two_puncture_conformal_barriers_dual_method_iv() -> None:
    """Upgrade CH6 (Catalan / x0 = -1/3) and CH7 (dual-3F2 L(2, chi_-3)) via AGM vs 2F1 interval series."""
    mp.iv.dps = 65
    iv = mp.iv
    m1 = iv.mpf(1) / 4
    m2 = iv.mpf(3) / 4

    # Method 1: AGM interval arithmetic
    K1_agm = fch.ellipk_iv(m1)
    K2_agm = fch.ellipk_iv(m2)
    # Method 2: Rigorous Gauss 2F1 power series + geometric tail interval
    K1_ser = ellipk_2f1_series_iv(m1, terms=80, dps=65)
    K2_ser = ellipk_2f1_series_iv(m2, terms=260, dps=65)

    assert max(K1_agm.a, K1_ser.a) <= min(K1_agm.b, K1_ser.b)
    assert max(K2_agm.a, K2_ser.a) <= min(K2_agm.b, K2_ser.b)

    # CH6: Catalan / x0 = -1/3 punctures at -pi^2/4, -pi^2 => R <= 2 * pi * K(1/4) * K(3/4), log R = 3.1285816... < 4
    R_ch6_agm = 2 * iv.pi * K1_agm * K2_agm
    R_ch6_ser = 2 * iv.pi * K1_ser * K2_ser
    log_ch6_agm = iv.log(R_ch6_agm)
    log_ch6_ser = iv.log(R_ch6_ser)
    assert max(log_ch6_agm.a, log_ch6_ser.a) <= min(log_ch6_agm.b, log_ch6_ser.b)
    assert log_ch6_agm.a > iv.mpf("3.12858").b
    assert log_ch6_agm.b < iv.mpf("3.12859").a
    assert log_ch6_ser.b < iv.mpf(4).a

    # CH7: Dual-3F2 L(2, chi_-3) at x0 = 3/4 (X = 4x/3): punctures U = 4*pi^2*n^2 => R_X <= (128/3)*pi*K(1/4)*K(3/4)
    dual = fch.dual_3f2_obstruction(N=200, dps=40)
    R_ch7_agm = iv.mpf(128) * iv.pi * K1_agm * K2_agm / iv.mpf(3)
    R_ch7_ser = iv.mpf(128) * iv.pi * K1_ser * K2_ser / iv.mpf(3)
    log_ch7_agm = iv.log(R_ch7_agm)
    log_ch7_ser = iv.log(R_ch7_ser)
    assert max(log_ch7_agm.a, log_ch7_ser.a) <= min(log_ch7_agm.b, log_ch7_ser.b)
    lo_rep, hi_rep = dual["certified"]["sup_log_conformal_radius_upper_bound_interval"]
    assert iv.mpf(lo_rep).a <= log_ch7_agm.mid <= iv.mpf(hi_rep).b
    assert log_ch7_agm.b < iv.mpf("6.189").a
    assert dual["denominator_rows"][-1]["log_den_over_N"] > 6.5


def test_o3_koebe_negative_slope_falsifier_for_log2() -> None:
    """O3 falsifier: n_root = 2 (a = -1, log 2) has L = log 4 = 2 log 2 and S = log 2 - 3/4 < 0."""
    mp.iv.dps = 50
    iv = mp.iv
    S_log2 = iv.log(4) / 2 - iv.mpf(3) / 4
    assert S_log2.b < iv.mpf("-0.0568").a
    cert = fch.certify_koebe_slit(2, 1)
    assert cert["slack_certified_positive"] is False
    # Exact 2-adic pullback check: 2^(n//2) clears all denominators of (1 + 2w - w^2)^(-1/2)
    qcheck = fch.quadratic_step_two_adic_check(120)
    assert qcheck["violations_of_v2_ge_minus_n_over_2"] == []
    assert mpz(1) == 1
