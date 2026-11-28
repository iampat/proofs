"""Unit tests for PiTower inter-worker contract schemas."""

from __future__ import annotations

from pathlib import Path

from contracts.schemas import (
    CandidateRecord,
    DecoyTestOutcome,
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
    load_lean_result,
    load_obstructions,
    load_verdict,
    save_candidate,
    save_lean_result,
    save_verdict,
)


def test_roundtrip_all_contracts(tmp_path: Path) -> None:
    cand = CandidateRecord(
        candidate_id="cand_test_001",
        rung=1,
        track="A_auxiliary_squeeze",
        target="tet2_pi",
        title="Test Euler-period squeeze",
        hypothesis_statement="tetration(pi, 2) is not an integer",
        counter_assumption="tetration(pi, 2) = N in Z",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=True,
            identity_name="euler_identity",
            analytic_expression="exp(i*pi) + 1 = 0",
            residual_expr_sympy="exp(I*x) + 1",
            role_in_proof="Anchors period of exp(i*x) at x=pi.",
        ),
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
    assert load_candidate(cpath).candidate_id == "cand_test_001"

    verdict = RedteamVerdict(
        candidate_id="cand_test_001",
        status="REDTEAM_PASSED",
        decoy_gate_passed=True,
        decoy_outcomes=[
            DecoyTestOutcome(
                decoy_name="T_power_T_eq_2",
                decoy_family="T_power_T_eq_2",
                decoy_value_approx="1.5596104694623693",
                target_integer_N=2,
                euler_residual_abs="1.421",
                proof_broke_on_decoy=True,
                reason="Euler residual exp(i*T) + 1 != 0",
            )
        ],
        interval_audit=IntervalAuditOutcome(
            precision_dps=500, all_passed=True, checks_run=1, summary="OK"
        ),
        elapsed_seconds=0.12,
    )
    vpath = save_verdict(verdict, tmp_path / "verdicts")
    assert load_verdict(vpath).status == "REDTEAM_PASSED"

    lean_res = LeanResult(
        result_id="rung2_consecutive",
        rung=2,
        module_path="PiTower/Verified/ConsecutiveExclusion.lean",
        theorem_names=["consecutive_tetration_pi_not_both_int"],
        status="LEAN_PROVED",
        lake_build_ok=True,
        zero_sorry_verified=True,
    )
    lpath = save_lean_result(lean_res, tmp_path / "lean_results")
    assert load_lean_result(lpath).zero_sorry_verified is True

    obs = ObstructionEntry(
        entry_id="obs_001",
        candidate_id="cand_bad_001",
        rung=4,
        track="A_auxiliary_squeeze",
        failure_category="ASYMPTOTIC_SQUEEZE_FAILURE",
        asymptotic_detail="Cauchy upper bound grows faster than Siegel lower bound.",
        negative_constraint="Require analytic decay rate exceeding Siegel height exponent.",
    )
    log_path = tmp_path / "obstruction_log.jsonl"
    append_obstruction(obs, log_path)
    loaded = load_obstructions(log_path)
    assert len(loaded) == 1 and loaded[0].entry_id == "obs_001"

    exported = export_json_schemas(tmp_path / "schemas")
    assert len(exported) == 5
