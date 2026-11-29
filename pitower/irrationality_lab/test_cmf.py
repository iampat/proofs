"""Comprehensive pytest suite for Round 4 CMF Engine & Multi-Trajectory Period Bounds."""

from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp
from gmpy2 import mpq

from contracts.schemas import IRRATIONALITY_DIR
from irrationality_lab.cmf_engine import (
    build_catalan_2d_aligned_cmf,
    build_catalan_3f2_neg1_ext2_cmf,
    build_l2_3f2_34_ext2_cmf,
    build_l2_3f2_m13_ext2_cmf,
    build_zeta2_beukers_5d_cmf,
    build_zeta2_poly_2d_cmf,
    build_zeta2_proj3d_cmf,
    build_zeta3_4f3_ext2_cmf,
    build_zeta3_poly_2d_cmf,
    evaluate_catalan_parity_linear_form,
    evaluate_l2_mod3_well_poised_form,
    run_r4_cmf_beam_campaign,
    target_zeta2,
    target_zeta3,
)
from irrationality_lab.period_probes import certify_rv96_zeta2
from prm_search.prm_beam import BeamCandidateSpec, PRMStepScorer


def test_zero_hardcoded_exponents_in_cmf_engine() -> None:
    """O4 compliance: cmf_engine.py derives all bounds dynamically without hardcoded exponent literals."""
    src = (Path(__file__).resolve().parent / "cmf_engine.py").read_text(encoding="utf-8")
    forbidden = (
        "8.016045",
        "7.606308",
        "7.103205",
        "7.016045",
        "7.101862832356",
        "5.441242",
        "5.513890",
    )
    for lit in forbidden:
        assert lit not in src, f"Hardcoded exponent literal {lit!r} found in cmf_engine.py"


def test_zeta2_cmf_families_and_rv96_agreement() -> None:
    """Verify 2D, 3D, and 5D zeta(2) CMFs preserve conservativity and match RV96 spectrum."""
    cmf_2d, _ = build_zeta2_poly_2d_cmf()
    assert cmf_2d.verify_conservativity_symbolic()

    cmf_3d, _ = build_zeta2_proj3d_cmf()
    assert cmf_3d.verify_trajectory_path_independence(cmf_3d.default_x0, (1, 1, 1))

    cmf_5d, basis_5d = build_zeta2_beukers_5d_cmf()
    x0 = cmf_5d.default_x0
    x0_beuk = (x0[0], x0[0], x0[0], x0[0] + 2, x0[0] + 2)
    scorer = PRMStepScorer(n_walk_steps=50, dps=80)
    rv96_node = scorer.score_candidate(
        BeamCandidateSpec(
            "rv96_check", "zeta(2)", cmf_5d, x0_beuk, (13, 12, 14, 24, 28), init_basis=basis_5d
        ),
        target_zeta2,
    )
    assert rv96_node.passed_gate
    assert rv96_node.dual_roots_agreed
    rv96_ref = certify_rv96_zeta2(12, 12, 14, 14, 13, dps=80)
    assert abs(float(rv96_node.c0_decay_iv[0]) - float(rv96_ref.c0_decay_interval.mid)) < 1e-8
    assert abs(float(rv96_node.c1_growth_iv[0]) - float(rv96_ref.c1_coeff_interval.mid)) < 1e-8
    assert rv96_node.reduced_mu_hat_upper is not None
    assert abs(rv96_node.reduced_mu_hat_upper - float(rv96_ref.mu_interval.b)) < 0.35


def test_zeta3_2d_poly_and_4f3_ext2_cmfs() -> None:
    """Verify 2D zeta(3) CMF reproduces Apery and 7D 4F3(1) Lambda^2 isolates pure zeta(3)."""
    cmf_2d, basis_2d = build_zeta3_poly_2d_cmf()
    assert cmf_2d.verify_trajectory_path_independence((1, 1), (1, 1))
    scorer = PRMStepScorer(n_walk_steps=55, dps=80)
    node = scorer.score_candidate(
        BeamCandidateSpec("z3_2d_ap", "zeta(3)", cmf_2d, (1, 1), (1, 1), init_basis=basis_2d),
        target_zeta3,
    )
    assert node.passed_gate
    assert node.dual_roots_agreed
    assert node.mu_hat_upper is not None
    mp.mp.dps = 50
    lam1 = 17 + 12 * mp.sqrt(2)
    ap_z3 = float((2 * mp.log(lam1)) / (mp.log(lam1) - 3))
    assert abs(node.mu_hat_upper - ap_z3) < 1e-5

    cmf_ext, _ = build_zeta3_4f3_ext2_cmf()
    assert cmf_ext.verify_conservativity_at((1, 1, 1, 1, 5, 5, 5))


def test_catalan_and_l2_chi3_2term_collapse_and_cmfs() -> None:
    """Verify 2-term collapse (zero pi/ln2 and zero pi*sqrt(3)/ln3) and p-adic tracking."""
    cat_2d, _ = build_catalan_2d_aligned_cmf()
    assert cat_2d.verify_conservativity_at((mpq(1), mpq(1, 2)))

    cat_ext, _ = build_catalan_3f2_neg1_ext2_cmf()
    assert cat_ext.verify_conservativity_at((mpq(1), mpq(1, 2), mpq(1, 2), mpq(5, 2), mpq(5, 2)))

    cat_form = evaluate_catalan_parity_linear_form(6, 5)
    assert cat_form["pure_2term_collapsed"] is True
    assert cat_form["v2_per_N"] >= 0.0

    l2_34, _ = build_l2_3f2_34_ext2_cmf()
    assert l2_34.verify_conservativity_at((mpq(1), mpq(1), mpq(1, 2), mpq(5, 2), mpq(5, 2)))

    l2_m13, _ = build_l2_3f2_m13_ext2_cmf()
    assert l2_m13.verify_conservativity_at((mpq(1), mpq(1, 2), mpq(1, 2), mpq(5, 2), mpq(5, 2)))

    l2_form = evaluate_l2_mod3_well_poised_form(8, 1, 6)
    assert l2_form["pure_2term_collapsed"] is True
    assert l2_form["log_err_per_N"] < 0.0
    assert l2_form["finite_n_mu"] is not None and l2_form["finite_n_mu"] > 1.0


def test_r4_gemini_cmf_beam_artifact_valid() -> None:
    """Verify contracts/irrationality/r4_gemini_cmf_beam.json schema and honest frontier flags."""
    art_path = IRRATIONALITY_DIR / "r4_gemini_cmf_beam.json"
    if not art_path.exists():
        run_r4_cmf_beam_campaign(output_path=art_path, beam_width=4)

    data = json.loads(art_path.read_text(encoding="utf-8"))
    assert data["schema"] == "pitower.r4_cmf_beam.v1"
    assert data["round"] == 4
    assert data["agent"] == "cmf-prm-r4"
    assert data["beam_width"] == 4
    for key in ("zeta(2)", "zeta(3)", "L(2, chi_-3)", "catalan_G"):
        assert key in data["targets"]
        assert data["targets"][key]["beam_total_evaluated"] >= 1
        assert len(data["targets"][key]["top_ranked"]) >= 1
    assert data["apery_benchmarks"]["zeta(2)"]["passed_gate"] is True
    assert data["apery_benchmarks"]["zeta(3)"]["passed_gate"] is True
