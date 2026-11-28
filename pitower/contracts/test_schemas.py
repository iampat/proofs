"""Unit tests for PiTower inter-worker contract schemas (Round 1 + Round 2 compatibility)."""

from __future__ import annotations

from pathlib import Path

from contracts.schemas import (
    CANDIDATES_DIR,
    LEAN_RESULTS_DIR,
    VERDICTS_DIR,
    CandidateRecord,
    DecoyTestOutcome,
    DiophantineReport,
    FitnessMetrics,
    InequalityCheckSpec,
    IntervalAuditOutcome,
    LeanResult,
    ObstructionEntry,
    PiIdentitySpec,
    RedteamVerdict,
    append_obstruction,
    export_json_schemas,
    load_candidate,
    load_diophantine_report,
    load_lean_result,
    load_obstructions,
    load_verdict,
    save_candidate,
    save_diophantine_report,
    save_lean_result,
    save_verdict,
)


def test_roundtrip_all_contracts(tmp_path: Path) -> None:
    cand = CandidateRecord(
        candidate_id="cand_test_r2_001",
        rung=7,
        track="V_nesterenko_modular",
        target="tet4_pi",
        title="Test Nesterenko modular bridge",
        hypothesis_statement="tetration(pi, 4) is not an integer under modular lift",
        counter_assumption="tetration(pi, 4) = N in Z",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=True,
            identity_name="euler_identity_pinned",
            analytic_expression="exp(i*pi) + 1 = 0 and 3 < pi < 4",
            residual_expr_sympy="exp(I*x) + 1",
            role_in_proof="Anchors minimal positive half-period of exp(i*x) at x=pi.",
        ),
        pi_identity_family="nesterenko_modular",
        branch_pinning_condition="3 < x < 4",
        synthesized_program_source="def build(x): return x",
        fitness=FitnessMetrics(
            margin=-1.25,
            log_analytic_upper_bound=-2.0,
            log_integrality_lower_bound=-0.75,
            non_vanishing_certificate="interval_lower_bound > 0",
        ),
        inequalities=[
            InequalityCheckSpec(
                name="tet2_between_36_37",
                lhs_expr="tet2",
                rhs_expr="36",
                relation=">",
            )
        ],
    )
    cpath = save_candidate(cand, tmp_path / "candidates")
    assert load_candidate(cpath).rung == 7

    verdict = RedteamVerdict(
        candidate_id="cand_test_r2_001",
        status="REJECTED_AMBIGUOUS_PERIOD_BRANCH",
        decoy_gate_passed=False,
        decoy_outcomes=[
            DecoyTestOutcome(
                decoy_name="odd_pi_3pi",
                decoy_family="odd_multiple_pi",
                decoy_value_approx="9.42477796",
                target_integer_N=None,
                euler_residual_abs="0.0",
                proof_broke_on_decoy=False,
                reason="exp(i*3*pi) + 1 == 0 survived without branch pin",
            )
        ],
        interval_audit=IntervalAuditOutcome(
            precision_dps=2000, all_passed=True, checks_run=1, summary="OK"
        ),
        elapsed_seconds=0.12,
    )
    vpath = save_verdict(verdict, tmp_path / "verdicts")
    assert load_verdict(vpath).status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH"

    lean_res = LeanResult(
        result_id="rung5_tet2_nonint",
        rung=5,
        module_path="PiTower/Verified/Tet2Tet3NonInt.lean",
        theorem_names=["tet2_pi_not_int"],
        status="LEAN_PROVED",
        lake_build_ok=True,
        zero_sorry_verified=True,
    )
    lpath = save_lean_result(lean_res, tmp_path / "lean_results")
    assert load_lean_result(lpath).zero_sorry_verified is True

    dio = DiophantineReport(
        report_id="cf_tet3_10k",
        rung=7,
        experiment_type="continued_fraction_scan",
        precision_dps=12000,
        target_quantity="tetration(pi, 3)",
        summary="Extracted 10,000 partial quotients of tet3_pi",
        metrics={"num_quotients": 10000, "max_partial_quotient": 41209},
        certified_norm_lower_bound="10^5000",
    )
    dpath = save_diophantine_report(dio, tmp_path / "diophantine")
    assert load_diophantine_report(dpath).precision_dps == 12000

    obs = ObstructionEntry(
        entry_id="obs_r2_001",
        candidate_id="cand_bad_r2_001",
        rung=7,
        track="V_nesterenko_modular",
        failure_category="AMBIGUOUS_PERIOD_BRANCH",
        asymptotic_detail="Candidate survived odd-multiple decoy 3*pi.",
        negative_constraint="Require branch pinning 3 < x < 4 alongside exp(i*x) + 1 = 0.",
    )
    log_path = tmp_path / "obstruction_log.jsonl"
    append_obstruction(obs, log_path)
    loaded = load_obstructions(log_path)
    assert len(loaded) == 1 and loaded[0].failure_category == "AMBIGUOUS_PERIOD_BRANCH"

    exported = export_json_schemas(tmp_path / "schemas")
    assert len(exported) == 6


def test_round1_backward_compatibility() -> None:
    """All existing Round 1 JSON artifacts must validate cleanly under Round 2 schemas."""
    cand_files = sorted(CANDIDATES_DIR.glob("*.json"))
    verdict_files = sorted(VERDICTS_DIR.glob("*.json"))
    lean_files = sorted(LEAN_RESULTS_DIR.glob("*.json"))
    assert len(cand_files) >= 22
    assert len(verdict_files) >= 22
    assert len(lean_files) >= 8
    for p in cand_files:
        load_candidate(p)
    for p in verdict_files:
        load_verdict(p)
    for p in lean_files:
        load_lean_result(p)
