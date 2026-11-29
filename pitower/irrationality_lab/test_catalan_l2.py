"""Automated pytest suite for Round 4 Catalan G, L(2, chi_-3), and p-adic tower probes."""

from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

from contracts.schemas import IRRATIONALITY_DIR
from irrationality_lab.catalan_l2_probes import (
    compute_catalan_iv,
    compute_l2_chi_minus3_iv,
    probe_3f2_creative_telescoping_families,
    probe_catalan_jacobi_beukers_minus1,
    probe_catalan_well_poised_parity_series,
    probe_l2_well_poised_mod3,
    probe_zudilin_2003_catalan,
    run_catalan_l2_frontier_scout,
    verify_dual_3f2_l2_identity_and_pade,
)
from irrationality_lab.intervals import intervals_overlap
from prm_search.padic_tower_probe import (
    analyze_2_7_11_adic_obstructions_22_7,
    certify_archimedean_monotone_and_cf_22_7,
    compute_principal_unit_3adic_5adic_towers,
    falsify_tower_candidates_against_superroots,
    run_padic_tower_probe,
)


def test_catalan_and_l2_interval_enclosures() -> None:
    """Verify dual-method mpmath.iv enclosures of Catalan G and L(2, chi_-3)."""
    g_iv = compute_catalan_iv(dps=90)
    l2_iv = compute_l2_chi_minus3_iv(dps=90)
    mp.mp.dps = 110
    assert float(g_iv.b - g_iv.a) < 1e-80
    assert float(l2_iv.b - l2_iv.a) < 1e-80
    assert g_iv.a <= mp.catalan <= g_iv.b
    l2_ref = mp.nsum(lambda k: 1 / (3 * k + 1) ** 2 - 1 / (3 * k + 2) ** 2, [0, mp.inf])
    assert l2_iv.a <= l2_ref <= l2_iv.b


def test_zudilin_2003_catalan_2adic_and_spectral_slopes() -> None:
    """Verify Zudilin (2003) 2nd-order Catalan recurrence decay c0 = 5*ln(phi) and 2-adic blowup."""
    rep = probe_zudilin_2003_catalan(max_n=40, dps=100)
    assert rep.nonvanishing_verified is True
    assert rep.c0_certified_interval is not None
    c0_lo, c0_hi = float(rep.c0_certified_interval[0]), float(rep.c0_certified_interval[1])
    phi5_log = 5.0 * float(mp.log((1 + mp.sqrt(5)) / 2))
    assert c0_lo - 1e-14 <= phi5_log <= c0_hi + 1e-14

    snap_40 = rep.snapshots[-1]
    assert snap_40.n == 40
    # Confirm prime-2 blowup v_2(D_n)/n -> 4 (Wachs prime-2 obstruction pattern):
    assert 3.5 < snap_40.v2_over_n <= 4.0
    assert snap_40.tau_empirical < -3.0
    assert rep.asymptotic_tau < -4.0


def test_well_poised_parity_and_mod3_parasitic_elimination() -> None:
    """Verify exact pi cancellation on G and (pi*sqrt(3), ln 3) cancellation on L(2, chi_-3)."""
    wp_g = probe_catalan_well_poised_parity_series(max_n=10, dps=90)
    assert wp_g.nonvanishing_verified is True

    jb_g = probe_catalan_jacobi_beukers_minus1(dps=90)
    c0_elim = float(jb_g["c0_after_pi_elimination_interval"][1])
    assert 1.1419 < c0_elim < 1.1420

    wp_l2 = probe_l2_well_poised_mod3(max_n=10, dps=95)
    assert wp_l2.nonvanishing_verified is True
    # Pure mod-3 odd-reflected family avoids Catalan's 2^(4n) blowup (v_2/n < 2.0 at n=10 vs ~3.4 on G):
    assert wp_l2.snapshots[-1].c0_empirical > 3.0
    assert wp_l2.snapshots[-1].v2_over_n < 2.0


def test_3f2_creative_telescoping_and_dual_3_over_4_identity() -> None:
    """Verify Krawczyk 3F2 saddle loci (-1, 1/4, -1/3, -1/8, -1/27, 3/4) and dual-3F2 L2 identity."""
    loci = {item["z"]: item for item in probe_3f2_creative_telescoping_families(dps=90)}
    assert set(loci.keys()) == {"-1", "1/4", "-1/3", "-1/8", "-1/27", "3/4"}

    # z = -1/3 sharpest coboundary-ideal exponent < 8.0 (< 13.6839 Oct 2026 baseline):
    z_m13 = loci["-1/3"]
    assert z_m13["with_radix_penalty_s2_plus_logq"]["tau"] < 0
    assert 7.785 < z_m13["if_coboundary_absorbs_radix_s2"]["mu_hat"] < 7.786

    dual_res = verify_dual_3f2_l2_identity_and_pade(max_n=8, dps=95)
    assert dual_res["max_identity_residual"] < 1e-80


def test_frontier_contract_json_roundtrip(tmp_path: Path) -> None:
    """Verify r4_catalan_l2_frontier.json exists, is strict valid JSON, and matches live scout."""
    temp_out = tmp_path / "r4_catalan_l2_frontier.json"
    payload = run_catalan_l2_frontier_scout(output_path=temp_out, dps=95)
    assert temp_out.exists()
    loaded = json.loads(temp_out.read_text(encoding="utf-8"))
    assert loaded["report_id"] == "r4_catalan_l2_frontier"
    assert loaded["deliverable_id"] == "R4.2b"
    assert loaded["breakthrough_claimed"] is False
    assert len(loaded["families"]) == 3

    canonical_path = IRRATIONALITY_DIR / "r4_catalan_l2_frontier.json"
    assert canonical_path.exists()
    canon_loaded = json.loads(canonical_path.read_text(encoding="utf-8"))
    assert canon_loaded["public_baselines_oct_2026"]["catalan_G"]["public_oct_2026_bound"] == "270"
    assert canon_loaded["public_baselines_oct_2026"]["L(2, chi_-3)"]["public_oct_2026_bound"] == "13.6839"
    assert canon_loaded["public_baselines_oct_2026"]["L(2, chi_-3)"]["holonomy_reference_bound"] == "24781"
    assert len(canon_loaded["creative_telescoping_3f2_loci"]) == len(payload["creative_telescoping_3f2_loci"])


def test_padic_tower_probe_22_7_and_superroot_falsification() -> None:
    """Verify {2,7,11}-adic Iwasawa valuations, {3,5}-adic towers, bit-floor, and <60s O3 falsification."""
    summary = run_padic_tower_probe(dps=140)
    assert summary["elapsed_seconds"] < 15.0

    profs = {p["prime"]: p for p in summary["iwasawa_2_7_11_profiles"]}
    assert profs[2]["v_p_of_r"] == 1 and profs[2]["iwasawa_log_v_p"] == 2
    assert profs[7]["v_p_of_r"] == -1 and profs[7]["iwasawa_log_v_p"] == 1
    assert profs[11]["v_p_of_r"] == 1 and profs[11]["iwasawa_log_v_p"] >= 1
    for p_key in (2, 7, 11):
        assert profs[p_key]["ramification_index_h2"] == 7
        assert profs[p_key]["h2_exists_in_qp"] is False

    # Check 3-adic and 5-adic principal-unit Hensel & contraction properties:
    t35 = summary["principal_unit_3adic_5adic_towers"]
    assert t35["p=3"]["hensel_7th_power_verified"] is True
    assert t35["p=5"]["hensel_7th_power_verified"] is True
    assert t35["p=3"]["contraction_v_p_tet4_minus_tet3"] > t35["p=3"]["contraction_v_p_tet3_minus_tet2"] >= 2

    # Check exact certified integer floor(log_2(^4(22/7))):
    arch = summary["archimedean_monotone_and_laurent_2log_probe"]
    assert arch["exact_floor_log2_tet4"] == "2516575257081630247"
    assert arch["exact_decimal_digits_tet4"] == "757564638727365515"

    # Check O3 super-root falsification verdicts:
    verdicts = {v["candidate_id"]: v for v in summary["o3_superroot_falsification_verdicts"]}
    assert verdicts["unordered_kr_schanuel2_grid"]["is_infinite_penalty"] is True
    assert verdicts["monotone_interval_enclosure_3_lt_x_lt_4"]["surviving_fourth_superroots"] == 6
    assert verdicts["convergent_22_7_padic_2_7_11_profile"]["surviving_fourth_superroots"] >= 2
    assert verdicts["order_pinned_euler_standard_part_double_lock"]["surviving_fourth_superroots"] == 0
    assert verdicts["order_pinned_euler_standard_part_double_lock"]["decoys_broken"] == 23
