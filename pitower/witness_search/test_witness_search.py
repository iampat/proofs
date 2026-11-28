"""Comprehensive pytest suite for `witness_search/`."""

from __future__ import annotations

import math
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp

from contracts.schemas import (
    ObstructionEntry,
    append_obstruction,
    load_candidate,
)
from witness_search.evaluator import (
    compute_margin,
    compute_pi_tower_constants,
    evaluate_auxiliary_squeeze,
    pade_approximant_exp,
    pade_approximant_series,
    pslq_integer_relation,
    siegel_lemma_solve,
    verify_inequalities_iv,
    verify_non_vanishing_iv,
)
from witness_search.evolver import (
    EvolutionConfig,
    EvolutionEngine,
    run_rung1_calibration,
    run_rung4_batch,
    run_rung4_exploratory_batch,
)
from witness_search.tracks import (
    TrackAGenome,
    TrackBGenome,
    TrackCGenome,
    evaluate_track_a,
    evaluate_track_b,
    evaluate_track_c,
)


def test_compute_margin_and_infinite_vanishing_penalty() -> None:
    # Standard negative margin (analytic upper bound < integrality lower bound)
    m_neg = compute_margin(-4.5, 0.0, non_vanishing_certificate="iv > 0")
    assert m_neg.margin == pytest.approx(-4.5)
    assert m_neg.effective_margin() == pytest.approx(-4.5)
    assert m_neg.is_infinite_penalty is False
    assert m_neg.vanished_identically is False

    # Identical vanishing without certificate -> +inf penalty
    m_inf = compute_margin(-10.0, 0.0, vanished_identically=True, non_vanishing_certificate=None)
    assert m_inf.vanished_identically is True
    assert m_inf.is_infinite_penalty is True
    assert m_inf.margin is None
    assert math.isinf(m_inf.effective_margin()) and m_inf.effective_margin() > 0

    # Identical vanishing WITH verified non-vanishing certificate lifts the +inf penalty
    m_cert = compute_margin(
        -10.0,
        0.0,
        vanished_identically=True,
        non_vanishing_certificate="zero_estimate_verified",
    )
    assert m_cert.is_infinite_penalty is False
    assert m_cert.effective_margin() == pytest.approx(-10.0)


def test_evaluate_auxiliary_squeeze_detects_zero_vanishing() -> None:
    res_zero = evaluate_auxiliary_squeeze(
        mp.mpf(0),
        log_analytic_upper_bound=-5.0,
        log_integrality_lower_bound=0.0,
        non_vanishing_certificate=None,
    )
    assert res_zero.metrics.vanished_identically is True
    assert res_zero.metrics.is_infinite_penalty is True
    assert math.isinf(res_zero.effective_margin)

    res_nz = evaluate_auxiliary_squeeze(
        mp.mpf("0.125"),
        log_analytic_upper_bound=math.log(0.25),
        log_integrality_lower_bound=0.0,
        non_vanishing_certificate="iv_verified",
    )
    assert res_nz.metrics.vanished_identically is False
    assert res_nz.effective_margin < 0.0


def test_siegel_lemma_solver_exact_and_bounded() -> None:
    # Vanishing constraints H(0)=0, H(1)=0, H'(0)=0, H'(1)=0 for degree-4 polynomial (5 unknowns, 4 eqs)
    A = [
        [1, 0, 0, 0, 0],
        [1, 1, 1, 1, 1],
        [0, 1, 0, 0, 0],
        [0, 1, 2, 3, 4],
    ]
    sol = siegel_lemma_solve(A)
    assert sol.residual_exact_zero is True
    assert any(c != 0 for c in sol.coefficients)
    # Exact check A * c == 0
    mat = sp.Matrix(A)
    vec = sp.Matrix(list(sol.coefficients))
    assert list(mat * vec) == [0, 0, 0, 0]
    # Expected primitive solution is t^2*(1-t)^2 -> (0, 0, 1, -2, 1)
    assert sol.coefficients == (0, 0, 1, -2, 1)
    assert sol.max_norm <= sol.siegel_theoretical_bound

    # Underdetermined rational matrix (2x5) -> LLL picks short vector
    A_rat = [
        [sp.Rational(1, 2), sp.Rational(1, 3), 1, 0, -1],
        [0, 1, -1, 2, 1],
    ]
    sol_rat = siegel_lemma_solve(A_rat)
    assert sol_rat.residual_exact_zero is True
    assert sol_rat.basis_dim == 3
    assert sol_rat.max_norm <= sol_rat.siegel_theoretical_bound


def test_pslq_integer_relation_finds_exact_and_diophantine_relations() -> None:
    with mp.workdps(80):
        # Exact relation: 3*1 - 2*pi + 2*pi = ... use sqrt(2): (sqrt(2))^2 - 2 = 0
        s2 = mp.sqrt(2)
        sol = pslq_integer_relation([mp.mpf(1), s2, s2**2], maxcoeff=100, dps=80)
        assert sol.residual_approx < 1e-40
        assert sol.coefficients in ((2, 0, -1), (1, 0, -2)) or abs(
            sol.coefficients[0] + sol.coefficients[2] * 2
        ) == 0

        # Transcendental approximation on [1, pi]: returns small non-zero integer pair
        sol_pi = pslq_integer_relation([mp.mpf(1), mp.pi], maxcoeff=500, dps=80)
        assert any(c != 0 for c in sol_pi.coefficients)
        assert sol_pi.residual_approx < 0.01


def test_pade_approximant_exp_and_series() -> None:
    consts = compute_pi_tower_constants(dps=120)
    u = consts.pi * consts.ln_pi  # exp(u) = pi^pi = tet2
    res = pade_approximant_exp(7, 7, eval_point=u, dps=120)
    assert res.remainder_abs is not None
    assert res.hermite_error_bound is not None
    assert res.remainder_abs <= res.hermite_error_bound
    assert res.hermite_error_bound < 1e-4
    assert res.approx_ratio_str is not None
    assert abs(float(res.approx_ratio_str) - float(consts.tet2)) < 1e-4

    # Generic Taylor series Padé for exp(u) matches closed-form [3/3]
    exp_taylor = [sp.Rational(1, sp.factorial(k)) for k in range(7)]
    ser = pade_approximant_series(exp_taylor, 3, 3)
    closed = pade_approximant_exp(3, 3)
    assert ser.p_coeffs_rational == closed.p_coeffs_rational
    assert ser.q_coeffs_rational == closed.q_coeffs_rational


def test_rung1_track_a_tet2_squeezes_pass_500dps() -> None:
    for family in ("euler_polynomial_squeeze", "pade_exp_squeeze", "siegel_linear_form"):
        genome = TrackAGenome(
            family=family,  # type: ignore[arg-type]
            target="tet2_pi",
            power_m=4,
            degree_L=7,
            degree_M=7,
            euler_power_k=1,
            siegel_dim=5,
        )
        cand = evaluate_track_a(genome, rung=1, generation=0, cert_dps=500)
        assert cand.pi_identity.uses_pi_identity is True
        assert cand.pi_identity.residual_expr_sympy == "exp(I*x) + 1"
        assert cand.fitness.effective_margin() < 0.0
        assert cand.fitness.non_vanishing_certificate is not None
        assert cand.decoy_test_hook["uses_only_transcendence"] is False
        assert cand.decoy_test_hook["step_depends_on_euler_period"] is True

        ok, failures = verify_inequalities_iv(cand.inequalities, precision_dps=500)
        assert ok, f"500-dps audit failed for {family}: {failures}"


def test_rung1_track_c_tet3_squeezes_pass_500dps() -> None:
    for family in ("euler_trig_fractional_squeeze", "continued_fraction_convergent_bound"):
        genome = TrackCGenome(
            family=family,  # type: ignore[arg-type]
            target="tet3_pi",
            power_m=5,
            cf_depth=10,
        )
        cand = evaluate_track_c(genome, rung=1, generation=0, cert_dps=500)
        assert cand.pi_identity.uses_pi_identity is True
        assert cand.fitness.effective_margin() < 0.0
        assert cand.fitness.non_vanishing_certificate is not None
        ok, failures = verify_inequalities_iv(cand.inequalities, precision_dps=500)
        assert ok, f"500-dps audit failed for Track C {family}: {failures}"


def test_track_b_algebraic_independence_and_euler_necessity() -> None:
    # With Euler period: restricted 5-tuple Tower-Schanuel achieves margin = 4 - 5 = -1.0 < 0
    cand_with = evaluate_track_b(
        TrackBGenome(hypothesis_family="restricted_tower_schanuel_5", include_euler_period=True),
        rung=4,
    )
    assert cand_with.fitness.effective_margin() == pytest.approx(-1.0)
    assert cand_with.pi_identity.uses_pi_identity is True
    ok, failures = verify_inequalities_iv(cand_with.inequalities, precision_dps=500)
    assert ok, f"Track B inequalities failed: {failures}"

    # Without Euler period: rank drops from 5 to 4 -> excess 0 -> margin = 0.0 (fails!)
    cand_without = evaluate_track_b(
        TrackBGenome(hypothesis_family="restricted_tower_schanuel_5", include_euler_period=False),
        rung=4,
    )
    assert cand_without.fitness.effective_margin() == pytest.approx(0.0)
    assert cand_without.pi_identity.uses_pi_identity is False

    # Unconditional rational consecutive exclusion & unconditional height enclosure
    cand_rat = evaluate_track_b(
        TrackBGenome(hypothesis_family="rational_consecutive_exclusion", include_euler_period=True),
        rung=4,
    )
    assert cand_rat.fitness.effective_margin() < 0.0

    cand_height = evaluate_track_b(
        TrackBGenome(hypothesis_family="unconditional_height_enclosure", include_euler_period=True),
        rung=4,
    )
    assert cand_height.fitness.effective_margin() < 0.0
    ok_h, fail_h = verify_inequalities_iv(cand_height.inequalities, precision_dps=500)
    assert ok_h, f"Height enclosure inequalities failed: {fail_h}"


def test_track_a_and_c_rung4_honest_obstructions_and_zero_penalty() -> None:
    # Track A without zero estimate triggers +inf penalty
    cand_inf = evaluate_track_a(
        TrackAGenome(
            family="hermite_pade_tower",
            target="tet4_pi",
            degree_L=4,
            degree_M=4,
            include_zero_estimate=False,
        ),
        rung=4,
    )
    assert cand_inf.fitness.is_infinite_penalty is True
    assert math.isinf(cand_inf.fitness.effective_margin())

    # Track C on tet4_pi quantifies positive sublinear barrier & passes 500-dps inequalities
    cand_c4 = evaluate_track_c(
        TrackCGenome(family="continued_fraction_convergent_bound", target="tet4_pi", cf_depth=8),
        rung=4,
    )
    assert cand_c4.fitness.effective_margin() > 0.0
    ok_c4, fail_c4 = verify_inequalities_iv(cand_c4.inequalities, precision_dps=500)
    assert ok_c4, f"Track C Rung 4 inequalities failed: {fail_c4}"


def test_evolution_engine_bounds_obstruction_feedback_and_contracts(tmp_path: Path) -> None:
    # Bound check: > 25 generations must raise ValueError
    with pytest.raises(ValueError, match="generations"):
        EvolutionConfig(rung=4, generations=26)

    # Seed an obstruction log to verify negative-constraint ingestion
    obs_log = tmp_path / "obstruction_log.jsonl"
    append_obstruction(
        ObstructionEntry(
            entry_id="obs_test_01",
            candidate_id="cand_prev_01",
            rung=4,
            track="A_auxiliary_squeeze",
            failure_category="ASYMPTOTIC_SQUEEZE_FAILURE",
            asymptotic_detail="Cauchy growth exceeded Siegel decay.",
            negative_constraint="Reduce Cauchy radius R and avoid zero_estimate omissions.",
            margin=1e18,
        ),
        obs_log,
    )

    out_r1 = tmp_path / "r1_candidates"
    res_r1 = run_rung1_calibration(
        generations=3,
        output_dir=out_r1,
        obstruction_log_path=obs_log,
        seed=7,
    )
    assert res_r1.generations_run == 3
    assert res_r1.best_margin is not None and res_r1.best_margin < 0.0
    assert len(res_r1.emitted_candidate_paths) >= 2
    assert len(res_r1.constraints_loaded) == 1

    targets_emitted = set()
    for p in res_r1.emitted_candidate_paths:
        assert p.exists()
        loaded = load_candidate(p)
        assert loaded.rung == 1
        assert loaded.pi_identity.uses_pi_identity is True
        assert loaded.fitness.effective_margin() < 0.0
        targets_emitted.add(loaded.target)
    assert "tet2_pi" in targets_emitted
    assert "tet3_pi" in targets_emitted

    # Verify Rung 4 bounded batch runs cleanly and emits valid contract records
    out_r4 = tmp_path / "r4_candidates"
    res_r4 = run_rung4_batch(
        generations=3,
        obstruction_log_path=obs_log,
        output_dir=out_r4,
        seed=11,
        batch_id=1,
    )
    assert res_r4.generations_run == 3
    assert len(res_r4.emitted_candidate_paths) >= 3
    assert len(res_r4.constraints_loaded) == 1
    for p in res_r4.emitted_candidate_paths:
        loaded = load_candidate(p)
        assert loaded.rung == 4
        assert loaded.pi_identity.uses_pi_identity is True


def test_rung1_emitted_candidates_pass_redteam_gatekeeper(tmp_path: Path) -> None:
    """Verify emitted Rung 1 calibration candidates pass redteam_filter.gatekeeper (read-only)."""
    from redteam_filter.gatekeeper import evaluate_candidate

    res = run_rung1_calibration(generations=4, output_dir=tmp_path / "cands", seed=42)
    assert len(res.emitted_candidates) >= 2
    for cand in res.emitted_candidates:
        verdict = evaluate_candidate(cand, save=False)
        assert verdict.status == "REDTEAM_PASSED", (
            f"Candidate {cand.candidate_id} rejected: {verdict.status} | "
            f"{verdict.failure_mode} | {verdict.interval_audit.summary}"
        )
        assert verdict.decoy_gate_passed is True
        assert verdict.interval_audit.all_passed is True
        assert verdict.elapsed_seconds < 5.0


def test_rung4_exploratory_batch1_triggers_expected_redteam_obstructions(tmp_path: Path) -> None:
    """Verify Batch 1 exploratory probes trigger MISSING_PI_IDENTITY, ZERO_ESTIMATE, and barrier profiles."""
    from redteam_filter.gatekeeper import evaluate_candidate

    res = run_rung4_exploratory_batch(generations=6, output_dir=tmp_path / "b1", seed=101)
    assert res.generations_run == 6
    assert len(res.emitted_candidates) >= 5

    statuses = {}
    for cand in res.emitted_candidates:
        verdict = evaluate_candidate(cand, save=False)
        statuses[cand.candidate_id] = (cand.track, cand.fitness.margin, verdict.status)

    verdict_set = {v[2] for v in statuses.values()}
    assert "REJECTED_MISSING_PI_IDENTITY" in verdict_set, f"Missing decoy rejection in {statuses}"
    assert "REJECTED_ZERO_ESTIMATE" in verdict_set, f"Missing zero-estimate rejection in {statuses}"
    assert "REDTEAM_PASSED" in verdict_set, f"Missing valid barrier probes in {statuses}"

    # Verify barrier probes have positive margins (honest obstructions)
    passed_margins = [v[1] for v in statuses.values() if v[2] == "REDTEAM_PASSED" and v[1] is not None]
    assert all(m > 0.0 for m in passed_margins), f"Expected positive barrier margins, got {passed_margins}"


def test_rung4_constrained_batch2_emits_all_valid_euler_reductions(tmp_path: Path) -> None:
    """Verify Batch 2 emits all 6 Euler-anchored negative-margin reductions passing gatekeeper."""
    from redteam_filter.gatekeeper import evaluate_candidate

    obs_log = tmp_path / "obstruction_log.jsonl"
    append_obstruction(
        ObstructionEntry(
            entry_id="obs_b1_pi",
            candidate_id="b1_decoy",
            rung=4,
            track="B_algebraic_independence",
            failure_category="MISSING_PI_IDENTITY",
            asymptotic_detail="Omitted exp(i*pi)+1=0.",
            negative_constraint="Require exp(I*x)+1 identity; avoid six_exp rank deficits.",
        ),
        obs_log,
    )
    append_obstruction(
        ObstructionEntry(
            entry_id="obs_b1_ze",
            candidate_id="b1_ze",
            rung=4,
            track="A_auxiliary_squeeze",
            failure_category="ZERO_ESTIMATE_FAILURE",
            asymptotic_detail="Vanished identically without certificate.",
            negative_constraint="Enforce non-vanishing zero_estimate certificate; reduce Cauchy radius.",
        ),
        obs_log,
    )

    res = run_rung4_batch(
        generations=6,
        obstruction_log_path=obs_log,
        output_dir=tmp_path / "b2",
        seed=104,
        batch_id=2,
    )
    assert res.generations_run == 6
    assert res.best_margin is not None and res.best_margin < 0.0
    assert len(res.constraints_loaded) == 2

    emitted_families: set[str] = set()
    for cand in res.emitted_candidates:
        verdict = evaluate_candidate(cand, save=False)
        assert verdict.status == "REDTEAM_PASSED", (
            f"Batch 2 candidate {cand.candidate_id} failed gatekeeper: "
            f"{verdict.status} | {verdict.failure_mode} | {verdict.interval_audit.summary}"
        )
        fam = str(cand.parameters.get("hypothesis_family") or cand.parameters.get("family"))
        emitted_families.add(fam)

    expected_reductions = {
        "restricted_tower_schanuel_5",
        "alg_indep_tet3_single_step5",
        "unconditional_log_transcendence_tet4_int",
        "rational_consecutive_exclusion",
        "unconditional_height_enclosure",
        "linear_form_in_logs_cf_bridge",
    }
    missing = expected_reductions - emitted_families
    assert not missing, f"Missing expected Batch 2 reductions: {missing} (got {emitted_families})"
