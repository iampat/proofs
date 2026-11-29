"""Tests for Round 5 R5.2b modular & elliptic q-uniformization holonomy explorer."""

from __future__ import annotations

import json
import math
from fractions import Fraction

import mpmath as mp
from gmpy2 import mpq

from contracts.schemas import IRRATIONALITY_DIR
from prm_search.modular_holonomy_explorer import (
    _iv_hi,
    _iv_lo,
    _iv_mid_float,
    bost_charles_debiased_2d_np,
    build_uniformizer_catalog,
    check_disc_winding_and_poles,
    cusps_gamma0,
    cusps_gamma1,
    eval_eta_quotient_tau_mp,
    evaluate_o3_modular_holonomy_candidate,
    ford_circle_energy_iv,
    ford_circle_energy_quad_iv,
    hyp2f1_half_half_1_series,
    lcm_upto,
    qseries_add,
    qseries_compose,
    qseries_eta_quotient,
    qseries_inv,
    qseries_mul,
    qseries_rescale_q,
    qseries_scale,
    reproduce_cdt_thm_5_1_iv,
    scan_genus0_eta_hauptmoduln,
    v_p_mpq,
    verify_polylog_denominator_preservation,
    x0_6_atkin_lehner,
    zagier_seq_c_qseries,
)


def test_exact_qseries_denominator_preservation_all_levels() -> None:
    """Composing Li_1, Li_2, C_G and powers j<=3 with integral z(q) in qZ[[q]] preserves lcm[1..n]^2."""
    catalog = build_uniformizer_catalog()
    N = 60
    uids = [
        "X2_lambda",
        "X0_2_h_CDT",
        "X0_3_u3",
        "X0_4_u4a_zudilin",
        "X0_6_xc_CDT",
        "X0_6_xb_W2",
        "X0_6_xa",
        "X0_8_neg4_t8a_zagierE",
        "X0_8_4_t8b_quad_lam",
        "X0_8_4_t8c",
        "X0_9_u9",
        "X4_X0_16_w_theta",
    ]
    for uid in uids:
        z_ser = catalog[uid].qseries(N)
        res = verify_polylog_denominator_preservation(z_ser, max_n=50, max_power=3)
        assert res["is_z_integral"] is True, uid
        assert res["all_zero_violations"] is True, (uid, res)


def test_x2_lambda_x1_3_cubic_and_x4_identities() -> None:
    """Verify Legendre lambda, Borwein cubic (c/a)^3, X_0(8)<->X(4), and Zagier Seq C identities."""
    catalog = build_uniformizer_catalog()
    N = 55

    # X(2) lambda(q) = 16q - 128q^2 + 704q^3 - 3072q^4 + ... and v_2 floor at odd squares
    lam = catalog["X2_lambda"].qseries(N)
    assert [int(lam[k]) for k in range(1, 6)] == [16, -128, 704, -3072, 11488]
    for k in (1, 9, 25, 49):
        assert v_p_mpq(lam[k], 2) == 4

    # X_1(3) ~ X_0(3): Borwein cubic ratio (c/a)^3 = 27*u3 / (1 + 27*u3) in 27*q*Z[[q]]
    u3 = catalog["X0_3_u3"].qseries(N)
    t3_num = qseries_scale(u3, 27, N)
    t3_den = qseries_add([mpq(1)] + [mpq(0)] * (N - 1), t3_num, N)
    t3 = qseries_mul(t3_num, qseries_inv(t3_den, N), N)
    assert all(c.denominator == 1 for c in t3)
    assert t3[1] == 27
    # Decoy 729*u3/(1+27*u3) is also integral at inf, even though it has a triple pole inside |q|<1
    t3_decoy = catalog["X0_3_j_twist_decoy"].qseries(N)
    assert t3_decoy == qseries_scale(t3, 27, N)

    # X(4) ~ X_0(16) Hauptmodul w = 2*t16b = 2*t16a/(1+2*t16a) = 2*t16c/(1-2*t16c)
    w_x4 = catalog["X4_X0_16_w_theta"].qseries(N)
    assert [int(w_x4[k]) for k in range(1, 18)] == [
        2, 0, 0, 0, -4, 0, 0, 0, 10, 0, 0, 0, -20, 0, 0, 0, 36
    ]
    t16a = qseries_eta_quotient(((1, -2), (2, 1), (8, -1), (16, 2)), N, shift=1)
    t16c = qseries_eta_quotient(((1, 2), (2, -5), (4, 2), (8, -1), (16, 2)), N, shift=1)
    two_t16a = qseries_scale(t16a, 2, N)
    two_t16c = qseries_scale(t16c, 2, N)
    one = [mpq(1)] + [mpq(0)] * (N - 1)
    assert qseries_mul(two_t16a, qseries_inv(qseries_add(one, two_t16a, N), N), N) == w_x4
    assert qseries_mul(two_t16c, qseries_inv(qseries_add(one, qseries_scale(two_t16c, -1, N), N), N), N) == w_x4

    # Quadratic pullback identity: w_X4(q)^2 == 4 * t8b(q^2)
    t8b_4 = catalog["X0_8_4_t8b_quad_lam"].qseries(N)
    w_sq = qseries_mul(w_x4, w_x4, N)
    t8b_4_q2 = [mpq(0)] * N
    for k in range(N):
        if 2 * k < N:
            t8b_4_q2[2 * k] = t8b_4[k]
    assert w_sq == t8b_4_q2

    # Zagier Sequence C check
    zc = zagier_seq_c_qseries(55)
    assert [int(c) for c in zc["GA_y"][:6]] == [2, 33, 314, 3950, 54127, 777585]
    assert all(c.denominator == 1 for c in zc["HA_x"][:51])
    assert all((zc["HB_x"][n] * lcm_upto(n) ** 2).denominator == 1 for n in range(1, 51))
    assert all((zc["HC_x"][n] * lcm_upto(n) ** 2).denominator == 1 for n in range(1, 51))


def test_two_adic_blowup_and_rescaling_invariance() -> None:
    """Rescaling w_{X(4)}(q/2) -> Z[1/2][[q]] injects 2^{-n}; Zudilin 2F1 at u4a blows up by 16^{-n}."""
    catalog = build_uniformizer_catalog()
    N = 50
    w_x4 = catalog["X4_X0_16_w_theta"].qseries(N)
    w_half = qseries_rescale_q(w_x4, mpq(1, 2))
    assert w_half[1] == 1
    assert w_half[5] == mpq(-1, 8)
    assert v_p_mpq(w_half[9], 2) == -8
    assert v_p_mpq(w_half[25], 2) == -24
    assert qseries_rescale_q(w_half, mpq(2)) == w_x4

    # Zudilin 2F1(1/2, 1/2; 1; -16 u4a) is integral while _2F_1(1/2, 1/2; 1; u4a) has v_2(4k) ~ -4k
    u4a = catalog["X0_4_u4a_zudilin"].qseries(N)
    f21 = hyp2f1_half_half_1_series(N)
    a_int = qseries_compose(f21, qseries_scale(u4a, -16, N), N)
    a_bad = qseries_compose(f21, u4a, N)
    assert all(c.denominator == 1 for c in a_int[:41])
    assert v_p_mpq(a_bad[4], 2) == -14
    assert v_p_mpq(a_bad[8], 2) == -30


def test_cusps_and_genus0_eta_hauptmodul_enumeration() -> None:
    """Verify cusp counts & degree-1 eta-quotient Hauptmodul enumeration across N in {2,3,4,6,8,9,16}."""
    expected_counts = {2: 1, 3: 1, 4: 2, 6: 3, 8: 3, 9: 1, 16: 3}
    for lvl, expected in expected_counts.items():
        res = scan_genus0_eta_hauptmoduln(lvl, emax=24 if lvl <= 4 else (16 if lvl <= 8 else 12))
        assert len(res) == expected, (lvl, res)

    assert len(cusps_gamma0(4)) == 3
    assert len(cusps_gamma0(8)) == 4
    assert len(cusps_gamma0(16)) == 6
    g1_8 = cusps_gamma1(8)
    assert len(g1_8) == 6
    assert sorted(w for _, w in g1_8) == [1, 1, 2, 4, 8, 8]


def test_cdt_thm_5_1_and_atkin_lehner_dual_method_iv() -> None:
    """Reproduce CDT Thm 5.1 at >=110 dps with dual interval methods and verify Atkin-Lehner involutions."""
    res = reproduce_cdt_thm_5_1_iv(dps=110, n_bc_quad=1024)
    p51 = res["paper_eq_5_1_certification"]
    assert p51["admissible"] is True
    assert p51["dual_method_agree"] is True
    S_val = float(p51["S_iv"][0])
    Q_val = float(p51["Q_inf_iv"][0])
    mu_lo = float(p51["mu_hol_iv"][0])
    mu_hi = float(p51["mu_hol_iv"][1])
    assert 0.0003776 < S_val < 0.0003778
    assert 13.9937 < Q_val < 13.9938
    assert 24780.9 < mu_lo <= mu_hi < 24781.0

    # Independent Def A.4.2 pullback root & winding check
    assert abs(res["winding_around_minus_1_over_72"] - 1.0) < 1e-6
    assert 11613.0 < float(res["inv_abs_rho_iv"][0]) < 11614.0
    assert 11.84 < res["I_bc_direct_debiased"] < 11.845
    assert float(res["rho_residual_abs"]) < 1e-120

    # Atkin-Lehner W_2, W_3, W_6 on X_0(6) plus W_3 on X_0(3) and W_9 on X_0(9)
    mp.mp.dps = 60
    tau = mp.mpc("0.21", "0.37")
    xc_specs = ((1, 4), (2, -8), (3, -4), (6, 8))
    xc = eval_eta_quotient_tau_mp(xc_specs, tau)
    assert abs(eval_eta_quotient_tau_mp(xc_specs, (2 * tau + 1) / (6 * tau + 4)) - x0_6_atkin_lehner(xc, "W2")) < mp.mpf("1e-35")
    assert abs(eval_eta_quotient_tau_mp(xc_specs, (3 * tau + 1) / (6 * tau + 3)) - x0_6_atkin_lehner(xc, "W3")) < mp.mpf("1e-35")
    assert abs(eval_eta_quotient_tau_mp(xc_specs, -1 / (6 * tau)) - x0_6_atkin_lehner(xc, "W6")) < mp.mpf("1e-35")

    u3_specs = ((1, -12), (3, 12))
    assert abs(eval_eta_quotient_tau_mp(u3_specs, tau) * eval_eta_quotient_tau_mp(u3_specs, -1 / (3 * tau)) - mp.mpf(1) / 729) < mp.mpf("1e-35")
    u9_specs = ((1, -3), (9, 3))
    assert abs(eval_eta_quotient_tau_mp(u9_specs, tau) * eval_eta_quotient_tau_mp(u9_specs, -1 / (9 * tau)) - mp.mpf(1) / 27) < mp.mpf("1e-35")


def test_ford_circle_energy_dual_method_iv_and_x0_8_witness() -> None:
    """Closed-form Ford-circle energy agrees with 110 dps quadrature & 2D debiased Bost-Charles."""
    catalog = build_uniformizer_catalog()
    for uid, lvl, scale, r in [
        ("X0_4_u4a_zudilin", 4, 1, 0.8),
        ("X0_8_neg4_t8a_zagierE", 8, 4, 0.92),
        ("X4_X0_16_w_theta", 16, 2, 0.95),
    ]:
        I_ford = ford_circle_energy_iv(lvl, Fraction(scale), Fraction(str(r)), dps=110)
        I_quad = ford_circle_energy_quad_iv(lvl, Fraction(scale), Fraction(str(r)), dps=110)
        assert max(_iv_lo(I_ford), _iv_lo(I_quad)) <= min(_iv_hi(I_ford), _iv_hi(I_quad))

        I_2d = bost_charles_debiased_2d_np(catalog[uid].eta_specs, float(catalog[uid].scale), r, n_pts=384)
        assert abs(_iv_mid_float(I_ford) - I_2d) < 0.02

    # Explicit interior witness 4*t8b((1+i)/4) == +i
    mp.mp.dps = 50
    val = 4 * eval_eta_quotient_tau_mp(((2, 4), (4, -12), (8, 8)), mp.mpc(1, 1) / 4)
    assert abs(val - mp.mpc(0, 1)) < mp.mpf("1e-35")


def test_o3_decoy_filter_rejects_all_pathologies() -> None:
    """Hard O3 decoy filter catches interior poles, multi-sheet winding, unaccounted 2-adics, and S <= 0."""
    catalog = build_uniformizer_catalog()

    # 1. X_0(3) triple pole at q_ell = -exp(-pi/sqrt(3))
    s3 = catalog["X0_3_j_twist_decoy"]
    p3 = check_disc_winding_and_poles(s3.eta_specs, float(s3.scale), float(s3.mobius_denom), 0.5)
    assert p3["has_interior_pole"] is True
    assert p3["pole_winding"] == 3.0
    v3 = evaluate_o3_modular_holonomy_candidate("X0_3_j_twist_decoy", 364.5, 4.0, 2.0, 14, interior_pole_count=3)
    assert v3["accepted"] is False and v3["status"] == "REJECTED_INTERIOR_POLE"

    # 2. X_0(9) zeta_3-cusp twist interior simple/triple pole before r=0.7
    s9 = catalog["X0_9_zeta3_twist_decoy"]
    p9 = check_disc_winding_and_poles(s9.eta_specs, float(s9.scale), float(s9.mobius_denom), 0.7)
    assert p9["has_interior_pole"] is True
    v9 = evaluate_o3_modular_holonomy_candidate("X0_9_zeta3_twist_decoy", 2.1, 2.0, 0.0, 14, interior_pole_count=1)
    assert v9["accepted"] is False and v9["status"] == "REJECTED_INTERIOR_POLE"

    # 3. Excess overconvergent preimage winding
    vw = evaluate_o3_modular_holonomy_candidate(
        "excess_winding_decoy", 4.0, 1.0, 0.0, 14, overconvergent_winding=3, max_allowed_overconvergent_winding=1
    )
    assert vw["accepted"] is False and vw["status"] == "REJECTED_EXCESS_OVERCONVERGENT_PREIMAGES"

    # 4. Zudilin unaccounted 4*log(2) slope penalty
    vz = evaluate_o3_modular_holonomy_candidate(
        "zudilin_unaccounted", 25.0, 2.0, 15.0, 14, unaccounted_padic_slope=4.0 * math.log(2.0)
    )
    assert vz["accepted"] is False and vz["status"] == "REJECTED_UNACCOUNTED_PADIC_DENOMINATORS"

    # 5. Nonpositive slack S <= 0 for Catalan G
    vs = evaluate_o3_modular_holonomy_candidate("catalan_x0_8_m14", 3.7056, 2.0, 3.3652, 14)
    assert vs["accepted"] is False and vs["status"] == "REJECTED_NONPOSITIVE_SLACK"


def test_committed_r5_modular_holonomy_json_contract() -> None:
    """Validate persisted r5_modular_holonomy.json against O3-O5 and strict schema invariants."""
    path = IRRATIONALITY_DIR / "r5_modular_holonomy.json"
    assert path.exists(), f"Missing {path}"

    def _reject_nan(val: str) -> None:
        raise ValueError(f"Non-standard JSON constant {val!r}")

    data = json.loads(path.read_text(encoding="utf-8"), parse_constant=_reject_nan)
    assert data["deliverable_id"] == "R5.2b"
    assert data["round"] == 5
    assert data["breakthrough_claimed"] is False
    assert data["evidence_class"] == "certified computation"
    assert data["precision_dps"] >= 100

    # O5 ledger checks
    ledger = data["o5_claims_ledger"]
    assert len(ledger) >= 4
    for row in ledger:
        assert row["external_human_gate"] is False
        assert row["literature_check"] == "2026-11-28"
        assert row["novelty_tag"]

    # Catalan G sharpest result still has strictly negative S under O3 due to Schwarz cap
    cat = data["catalan_G_level_4_8_16_exploration"]
    sharp = cat["sharpest_catalan_m14"]
    assert sharp["uid"] == "X0_8_neg4_t8a_zagierE"
    assert sharp["dual_iv_agree"] is True
    assert float(sharp["S_iv"][1]) < 0.0

    # All 10 integral q-series passed lcm[1..n]^2 with zero violations up to n=50
    sa = cat["series_audits_N80_n50"]
    assert len(sa) == 10
    assert all(entry["denominator_preservation"]["all_zero_violations"] is True for entry in sa.values())

    # O3 audits contain the CDT Thm 5.1 true positive and all true-negative decoy rejections
    o3 = cat["o3_decoy_audits"]
    assert o3[0]["name"] == "CDT_Thm_5_1_L2_chi_minus3" and o3[0]["accepted"] is True
    assert all(item["accepted"] is False for item in o3[1:])
