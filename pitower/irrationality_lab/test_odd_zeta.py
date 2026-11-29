"""Tests for Ball-Rivoal / Zudilin well-poised & rational-shift probes (Round 4)."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import mpmath as mp
from gmpy2 import mpq

from contracts.schemas import IRRATIONALITY_DIR
from irrationality_lab.intervals import intervals_overlap
from irrationality_lab.odd_zeta_ball_probes import (
    RV01WellPoisedParams,
    Zeta3DerivativeParams,
    Zeta3WellPoised7F6Params,
    certify_catalan_iv,
    certify_l2_chi_m3_iv,
    certify_rv96_shifted_catalan_family,
    certify_target_iv,
    certify_zeta3_apery_dual_iv,
    certify_zeta3_iv,
    certify_zeta3_rv01_wp_iv,
    certify_zudilin_2003_catalan_recursion,
    certify_l2_third_shifted_zeilberger,
    derive_shifted_beukers_zeilberger,
    evaluate_catalan_3f2_shifted,
    evaluate_catalan_well_poised_alt,
    evaluate_character_twisted_wp,
    evaluate_l2_jacobi_x3_probe,
    evaluate_l2_mod3_polynomial_integral,
    evaluate_mod_d_symmetric_well_poised,
    evaluate_zeta3_7f6_well_poised,
    evaluate_zeta3_derivative_series,
)
from irrationality_lab.period_probes import DATED_2026_BASELINES


def test_pure_iv_constant_enclosures() -> None:
    """Verify Euler-Maclaurin pure mpmath.iv target enclosures match mpmath values."""
    dps = 70
    z3_iv = certify_zeta3_iv(dps=dps)
    g_iv = certify_catalan_iv(dps=dps)
    l2_iv = certify_l2_chi_m3_iv(dps=dps)

    assert z3_iv is certify_target_iv("zeta(3)", dps=dps) or intervals_overlap(
        z3_iv, certify_target_iv("zeta(3)", dps=dps)
    )
    assert intervals_overlap(g_iv, certify_target_iv("catalan_G", dps=dps))
    assert intervals_overlap(l2_iv, certify_target_iv("L(2, chi_-3)", dps=dps))

    mp.mp.dps = dps + 30
    z3_ref = mp.zeta(3)
    g_ref = mp.catalan
    l2_ref = (mp.zeta(2, mp.mpf(1) / 3) - mp.zeta(2, mp.mpf(2) / 3)) / 9

    for iv_val, ref_val in [(z3_iv, z3_ref), (g_iv, g_ref), (l2_iv, l2_ref)]:
        assert iv_val.a <= ref_val <= iv_val.b
        assert abs(iv_val.b - iv_val.a) < mp.mpf("1e-60")


def test_zeta3_apery_derivative_and_7f6_exact() -> None:
    """Verify Apery G_n'(t) dual identity, 7F6(1) cancellation, and derivative prime elimination."""
    apery = certify_zeta3_apery_dual_iv(dps=80)
    assert apery.eliminates_irrationality is True
    assert apery.mu_hat_iv is not None
    assert abs(apery.mu_hat_iv.b - mp.mpf("13.4178202333537658")) < mp.mpf("1e-12")

    apery_forms = [
        evaluate_zeta3_derivative_series(Zeta3DerivativeParams(1, 1, 0, 1, 0, 1), n=n_v, dps=70)
        for n_v in range(1, 5)
    ]
    assert all(f.q_raw.denominator == 1 for f in apery_forms)
    assert [int(f.q_raw) // 2 for f in apery_forms] == [5, 73, 1445, 33001]
    assert [f.q_int for f in apery_forms] == [5, 292, 52020, 9504288]

    f_62222 = evaluate_zeta3_7f6_well_poised(Zeta3WellPoised7F6Params(6, 2, 2, 2, 2), n=12, dps=80)
    assert f_62222.tau_iv.a > 0
    assert 17 in f_62222.eliminated_primes_up_to_max

    f_41111 = evaluate_zeta3_7f6_well_poised(
        Zeta3WellPoised7F6Params(4, 1, 1, 1, 1, shifts=(1, 1, 1, 1)), n=8, dps=70
    )
    assert f_41111.tau_iv.a > 0
    assert f_41111.mu_hat_iv is not None and f_41111.mu_hat_iv.b < mp.mpf("12.1")

    f_deriv = evaluate_zeta3_derivative_series(Zeta3DerivativeParams(3, 3, 0, 2, 0, 4), n=16, dps=80)
    assert f_deriv.tau_iv.a > 0
    for prime_w in (11, 23, 37, 41, 43, 47):
        assert prime_w in f_deriv.eliminated_primes_up_to_max


def test_zeta3_rv01_well_poised_and_scale_invariance() -> None:
    """Reproduce RV01 well-poised zeta(3) bound and scale invariance via mpmath.iv."""
    base = RV01WellPoisedParams(16, 17, 19, 15, 12, 11, 9, 13)
    res = certify_zeta3_rv01_wp_iv(base, dps=80)
    assert res.eliminates_irrationality is True
    assert res.mu_hat_iv is not None
    assert abs(res.mu_hat_iv.b - mp.mpf("5.513890626853008")) < mp.mpf("1e-12")
    assert res.parameters["omega1_segments_count"] == 5
    assert res.parameters["omega2_segments_count"] == 17

    scaled = RV01WellPoisedParams(32, 34, 38, 30, 24, 22, 18, 26)
    res_scaled = certify_zeta3_rv01_wp_iv(scaled, dps=80)
    assert res_scaled.mu_hat_iv is not None
    assert intervals_overlap(res.mu_hat_iv, res_scaled.mu_hat_iv)


def test_catalan_zudilin_2003_and_rv96_shifts() -> None:
    """Verify Zudilin (2003) Catalan recursion, quadrature agreement, and 2-adic barrier."""
    order, polys = derive_shifted_beukers_zeilberger(Fraction(1, 2), Fraction(1, 2))
    assert order == 2
    max_deg = max(p.degree() for p in polys)
    char_norm = [int(polys[k].LC()) / int(polys[order].LC()) if polys[k].degree() == max_deg else 0 for k in range(order, -1, -1)]
    assert char_norm == [1.0, 11.0, -1.0]

    zud = certify_zudilin_2003_catalan_recursion(max_n=30, dps=80)
    assert zud.asymptotics.eliminates_irrationality is False
    assert zud.asymptotics.tau_iv.b < 0
    assert float(zud.asymptotics.parameters["v2_slope_observed_max_n"]) > 3.5
    assert zud.linear_forms[-1].v2_denom_over_n > 3.5

    mp.mp.dps = 60
    for nv in (0, 1, 2):
        def _ig(u: mp.mpf, v: mp.mpf, _nv: int = nv) -> mp.mpf:
            x, y = 1 - u * u, v * v
            return 4 * (x**_nv) * (u ** (2 * _nv + 2)) * (v ** (2 * _nv + 2)) * ((1 - y) ** _nv) / ((1 - x * y) ** (_nv + 1))

        num_val = mp.quad(_ig, [0, 1], [0, 1])
        if nv == 0:
            q_r, p_r = mpq(-8), mpq(-8)
        else:
            lf = zud.linear_forms[nv - 1]
            q_r, p_r = lf.q_raw, lf.p_raw
        form_val = mp.mpf(int(q_r.numerator)) / int(q_r.denominator) * mp.catalan - (
            mp.mpf(int(p_r.numerator)) / int(p_r.denominator)
        )
        assert abs(num_val - form_val) < mp.mpf("1e-45")

    assert 11 in zud.linear_forms[29].eliminated_primes_up_to_max

    # Check higher 5-param shifted RV96 Catalan family (2,1,1,2,1) -> Apery [1,-34,1] char poly, pi=0, v2/n > 5
    fam_21121 = certify_rv96_shifted_catalan_family(2, 1, 1, 2, 1, max_n=25, dps=65)
    assert fam_21121["char_poly_normalized"] == ["1", "-34", "1"]
    f25 = fam_21121["max_n_form"]
    assert float(f25["tau_iv"][1]) < 0
    assert f25["v2_over_n"] > 5.0
    assert 37 in f25["eliminated_primes"]


def test_catalan_well_poised_and_3f2_pure_forms() -> None:
    """Verify alternating half-int well-poised pi-cancellation and fast DLMF 15.3.6 3F2(1) forms."""
    alt2 = evaluate_catalan_well_poised_alt(2, 1, 0, (0, 0), n=2, dps=70)
    assert alt2.tau_iv.a > 0
    assert 3 in alt2.eliminated_primes_up_to_max

    alt4 = evaluate_catalan_well_poised_alt(2, 1, 0, (0, 0), n=4, dps=70)
    assert alt4.tau_iv.b < 0
    assert alt4.v2_denom_over_n >= 3.0

    expected_3f2 = {
        (0, 0, 0, 0, 0): (mpq(2), mpq(0)),
        (0, 0, 0, 0, 1): (mpq(3), mpq(3, 2)),
        (0, 0, 1, 1, 1): (mpq(-18), mpq(-18)),
        (1, 0, 0, 1, 1): (mpq(-9, 4), mpq(-27, 8)),
    }
    for tup, (eq_q, eq_p) in expected_3f2.items():
        val_iv, form = evaluate_catalan_3f2_shifted(*tup, dps=65)
        assert form is not None
        assert form.q_raw == eq_q
        assert form.p_raw == eq_p
        g_iv = certify_catalan_iv(dps=65)
        exact_iv = (mp.iv.mpf(int(eq_q.numerator)) / int(eq_q.denominator)) * g_iv - (
            mp.iv.mpf(int(eq_p.numerator)) / int(eq_p.denominator)
        )
        assert intervals_overlap(val_iv, exact_iv)


def test_l2_chi_m3_zeilberger_5basis_and_mod3_wp() -> None:
    """Verify L(2, chi_-3) Zeilberger recurrences, pure 5-basis integral, and prime-3 elimination."""
    polys_13, asym_13, _ = certify_l2_third_shifted_zeilberger(Fraction(1, 3), Fraction(1, 3), max_n=12, dps=70)
    assert len(polys_13) == 3
    assert asym_13.tau_iv.b < 0
    assert asym_13.eliminates_irrationality is False

    # Pure x^3 5-basis verification against numerical 2D quadrature
    qr, pr, basis = evaluate_l2_mod3_polynomial_integral([mpq(1), mpq(-1)], [mpq(1), mpq(-1)], u_power=3)
    assert basis[2] == 0 and basis[3] == 0 and basis[4] == 0
    mp.mp.dps = 65
    num_val = mp.quad(lambda x, y: (1 - x**3) * (1 - y**3) / (1 + x * y + x * x * y * y), [0, 1], [0, 1])
    l2_ref = (mp.zeta(2, mp.mpf(1) / 3) - mp.zeta(2, mp.mpf(2) / 3)) / 9
    exact_val = (mp.mpf(int(qr.numerator)) / int(qr.denominator)) * l2_ref - (
        mp.mpf(int(pr.numerator)) / int(pr.denominator)
    )
    assert abs(num_val - exact_val) < mp.mpf("1e-55")

    # Mod-3 symmetric well-poised completely eliminates prime 3 (v3 = 0) across n=1..4
    for n_v, expect_pos in [(1, True), (2, True), (3, True), (4, False)]:
        fm = evaluate_mod_d_symmetric_well_poised(3, 2 * n_v, n_v, 0, (0, 0), n_param=n_v, dps=65)
        assert fm.v3_denom_over_n == 0.0
        assert (fm.tau_iv.a > 0) is expect_pos
        if n_v >= 2:
            assert 3 in fm.eliminated_primes_up_to_max

    chi4 = evaluate_character_twisted_wp(3, 8, 8, 0, 0, n_param=4, dps=60)
    assert chi4.tau_iv.b < 0
    assert chi4.v3_denom_over_n >= 3.5
    assert 5 in chi4.eliminated_primes_up_to_max

    jac2 = evaluate_l2_jacobi_x3_probe(2, alpha=Fraction(1, 3), dps=65)
    assert jac2.tau_iv.a > 0


def test_r4_odd_zeta_frontier_contract_and_o4() -> None:
    """Validate committed r4_odd_zeta_frontier.json integrity, O4/O5 honesty, and baselines."""
    frontier_path = IRRATIONALITY_DIR / "r4_odd_zeta_frontier.json"
    assert frontier_path.is_file(), f"Missing {frontier_path}"
    data = json.loads(frontier_path.read_text(encoding="utf-8"))

    assert data["agent"] == "hydrogen-odd-zeta-r4"
    assert data["status"] == "certified_honest_frontier"
    assert data["evidence_class"] == "certified_computation"
    assert data["novelty_tag"] == "numerical"
    assert data["breakthrough_claimed"] is False
    assert data["any_2026_baseline_beaten"] is False
    assert data["dated_2026_baselines"] == DATED_2026_BASELINES

    best_rv01 = data["summary_findings"]["zeta3_rv01_best_ray"]
    assert mp.mpf(best_rv01["mu_hat_iv"][1]) > mp.mpf(DATED_2026_BASELINES["zeta(3)"]["bound"])
    assert data["summary_findings"]["catalan_asymptotic_tau_positive"] is False
    assert data["summary_findings"]["l2_chi_m3_asymptotic_tau_positive"] is False

    m2 = data["milestone2_optimization"]
    assert m2["zeta3"]["rv01_candidates_evaluated"] >= 500
    assert len(m2["zeta3"]["rv01_top_distinct_rays"]) >= 3
    assert len(m2["catalan_G"]["rv96_shifted_zeilberger_n25"]) == 4
    assert m2["catalan_G"]["catalan_3f2_pure_G_count"] >= 15
    assert len(m2["l2_chi_m3"]["rv96_third_shifted_zeilberger_families"]) == 4
    assert len(m2["l2_chi_m3"]["mod3_well_poised_best_by_n"]) == 6
