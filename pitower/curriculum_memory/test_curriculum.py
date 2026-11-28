"""Unit tests for curriculum_memory (isolated via tmp_path)."""

from __future__ import annotations

import json
from pathlib import Path

from contracts.schemas import (
    CandidateRecord,
    DecoyTestOutcome,
    FitnessMetrics,
    IntervalAuditOutcome,
    LeanResult,
    PiIdentitySpec,
    RedteamVerdict,
    load_obstructions,
    save_candidate,
    save_lean_result,
    save_verdict,
)
from curriculum_memory.memory import (
    audit_verified_lean_dir,
    index_verified_lemmas,
    ingest_verdict,
    load_verified_lemmas,
    record_lean_obstruction,
    sync_contracts_to_memory,
    synthesize_negative_constraints,
)
from curriculum_memory.report_generator import generate_discovery_report
from curriculum_memory.runner import (
    MAX_RUNG4_GENERATIONS,
    build_arg_parser,
    run_rung1,
    run_rung2,
    run_rung3,
    run_rung4,
)


def _make_candidate(
    candidate_id: str,
    *,
    rung: int = 4,
    track: str = "A_auxiliary_squeeze",
    target: str = "tet4_pi",
    uses_pi: bool = True,
    residual: str = "exp(I*x) + 1",
    margin: float | None = 2.5,
    log_upper: float | None = 5.0,
    log_lower: float | None = 2.5,
    vanished: bool = False,
    is_inf: bool = False,
    hook: dict | None = None,
) -> CandidateRecord:
    return CandidateRecord(
        candidate_id=candidate_id,
        rung=rung,
        track=track,  # type: ignore[arg-type]
        target=target,  # type: ignore[arg-type]
        title=f"Candidate {candidate_id}",
        hypothesis_statement=f"{target} is not an integer",
        counter_assumption=f"{target} = N in Z",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=uses_pi,
            identity_name="euler_identity" if uses_pi else "none",
            analytic_expression="exp(i*pi) + 1 = 0" if uses_pi else "none",
            residual_expr_sympy=residual if uses_pi else "",
            role_in_proof="Euler period anchors pi." if uses_pi else "None.",
        ),
        fitness=FitnessMetrics(
            margin=margin,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=log_lower,
            vanished_identically=vanished,
            is_infinite_penalty=is_inf,
            non_vanishing_certificate=None if vanished else "interval > 0",
        ),
        decoy_test_hook=hook or {},
    )


def _make_verdict(
    candidate_id: str,
    *,
    status: str = "REDTEAM_PASSED",
    decoy_passed: bool = True,
    decoy_outcomes: list[DecoyTestOutcome] | None = None,
    interval_passed: bool = True,
    interval_failures: list[dict] | None = None,
    failure_mode: str | None = None,
    trace: str | None = None,
) -> RedteamVerdict:
    return RedteamVerdict(
        candidate_id=candidate_id,
        status=status,  # type: ignore[arg-type]
        decoy_gate_passed=decoy_passed,
        decoy_outcomes=decoy_outcomes or [],
        interval_audit=IntervalAuditOutcome(
            precision_dps=500,
            all_passed=interval_passed,
            checks_run=max(1, len(interval_failures or [])),
            failures=interval_failures or [],
            summary="OK" if interval_passed else "Interval bound failed",
        ),
        failure_mode=failure_mode,
        counterexample_trace=trace,
        elapsed_seconds=0.15,
    )


def test_append_only_obstruction_logging_and_classification(tmp_path: Path) -> None:
    log_path = tmp_path / "obstruction_log.jsonl"

    # 1. Passing candidate should not write to log
    c_pass = _make_candidate("c_pass", rung=1, target="tet2_pi", margin=-1.5, log_upper=-2.0, log_lower=-0.5)
    v_pass = _make_verdict("c_pass", status="REDTEAM_PASSED")
    assert ingest_verdict(v_pass, c_pass, log_path=log_path) is None
    assert not log_path.exists()

    # 2. Missing pi identity
    c_nopi = _make_candidate("c_nopi", uses_pi=False, hook={"uses_only_transcendence": True})
    v_nopi = _make_verdict(
        "c_nopi",
        status="REJECTED_MISSING_PI_IDENTITY",
        decoy_passed=False,
        failure_mode="Omitted Euler identity exp(i*pi) + 1 = 0",
        trace="Survived T^T = 2",
    )
    e1 = ingest_verdict(v_nopi, c_nopi, log_path=log_path)
    assert e1 is not None and e1.failure_category == "MISSING_PI_IDENTITY"
    first_line = log_path.read_text(encoding="utf-8").splitlines()[0]

    # 3. Decoy survival (declared pi identity, yet survived on decoy)
    c_decoy = _make_candidate("c_decoy", track="B_algebraic_independence", uses_pi=True)
    v_decoy = _make_verdict(
        "c_decoy",
        status="REJECTED_MISSING_PI_IDENTITY",
        decoy_passed=False,
        decoy_outcomes=[
            DecoyTestOutcome(
                decoy_name="t_100",
                decoy_family="fourth_super_root",
                decoy_value_approx="1.789",
                target_integer_N=100,
                euler_residual_abs="1.25",
                proof_broke_on_decoy=False,
                reason="Argument still holds at fourth super-root t_100",
            )
        ],
    )
    e2 = ingest_verdict(v_decoy, c_decoy, log_path=log_path)
    assert e2 is not None and e2.failure_category == "DECOY_SURVIVAL"
    assert "t_100" in e2.asymptotic_detail
    assert "t_100" in e2.negative_constraint

    # 4. Asymptotic squeeze failure
    c_asym = _make_candidate("c_asym", track="A_auxiliary_squeeze", margin=3.2, log_upper=8.0, log_lower=4.8)
    v_asym = _make_verdict(
        "c_asym",
        status="REJECTED_INTERVAL_FAILURE",
        interval_passed=False,
        interval_failures=[{"name": "cauchy_vs_siegel", "reason": "upper bound exceeds lower bound"}],
        failure_mode="asymptotic squeeze margin >= 0",
    )
    e3 = ingest_verdict(v_asym, c_asym, log_path=log_path)
    assert e3 is not None and e3.failure_category == "ASYMPTOTIC_SQUEEZE_FAILURE"

    # 5. Zero estimate failure
    c_zero = _make_candidate("c_zero", vanished=True, is_inf=True, margin=None)
    v_zero = _make_verdict("c_zero", status="REJECTED_ZERO_ESTIMATE", interval_passed=False)
    e4 = ingest_verdict(v_zero, c_zero, log_path=log_path)
    assert e4 is not None and e4.failure_category == "ZERO_ESTIMATE_FAILURE"

    # 6. Interval violation (Track C)
    c_iv = _make_candidate("c_iv", track="C_sublinear_fractional", margin=-0.2)
    v_iv = _make_verdict(
        "c_iv",
        status="REJECTED_INTERVAL_FAILURE",
        interval_passed=False,
        interval_failures=[{"name": "cf_convergent_gap", "reason": "500-dps enclosure overlaps"}],
    )
    e5 = ingest_verdict(v_iv, c_iv, log_path=log_path)
    assert e5 is not None and e5.failure_category == "INTERVAL_VIOLATION"

    # Verify append-only property: exact first line preserved and 5 total lines
    lines = log_path.read_text(encoding="utf-8").splitlines()
    assert len(lines) == 5
    assert lines[0] == first_line
    loaded = load_obstructions(log_path)
    assert len(loaded) == 5

    # Verify negative constraint synthesis grouped by track and failure category
    all_constraints = synthesize_negative_constraints(log_path=log_path)
    assert len(all_constraints) == 5
    assert any("A_auxiliary_squeeze | MISSING_PI_IDENTITY" in c for c in all_constraints)
    assert any("B_algebraic_independence | DECOY_SURVIVAL" in c for c in all_constraints)
    assert any("C_sublinear_fractional | INTERVAL_VIOLATION" in c for c in all_constraints)

    track_a_only = synthesize_negative_constraints(log_path=log_path, track="A_auxiliary_squeeze")
    assert len(track_a_only) == 3
    assert all("A_auxiliary_squeeze" in c for c in track_a_only)


def test_verified_lemma_indexing_and_sorry_rejection(tmp_path: Path) -> None:
    verified_dir = tmp_path / "formal_lean" / "PiTower" / "Verified"
    verified_dir.mkdir(parents=True)
    lean_results_dir = tmp_path / "contracts" / "lean_results"
    lean_results_dir.mkdir(parents=True)

    # Clean unconditional Rung 2 file
    (verified_dir / "ConsecutiveExclusion.lean").write_text(
        """
import PiTower.Verified.Defs

theorem consecutive_tetration_pi_not_both_int (n : Nat) :
    Not ((Exists fun a : Int => tetration Real.pi n = a) ∧
         (Exists fun b : Int => tetration Real.pi (n + 1) = b)) := by
  trivial

theorem tet3_and_tet4_pi_not_both_int :
    Not ((Exists fun a : Int => tetration Real.pi 3 = a) ∧
         (Exists fun b : Int => tetration Real.pi 4 = b)) :=
  consecutive_tetration_pi_not_both_int 3
""",
        encoding="utf-8",
    )

    # Clean conditional Rung 3 file
    (verified_dir / "SchanuelImpliesTet4.lean").write_text(
        """
def SchanuelConjecture : Prop := True

theorem schanuel_implies_transcendental_tet4 (hS : SchanuelConjecture) :
    Transcendental Rat (tetration Real.pi 4) := by
  trivial

theorem schanuel_implies_not_int_tet4 (hS : SchanuelConjecture) :
    Not (Exists fun N : Int => tetration Real.pi 4 = N) := by
  trivial
""",
        encoding="utf-8",
    )

    # Dirty file containing `sorry` MUST be excluded and caught by audit
    (verified_dir / "BadDraft.lean").write_text(
        """
theorem bogus_theorem : True := by
  sorry
""",
        encoding="utf-8",
    )

    audit = audit_verified_lean_dir(verified_dir)
    assert audit["clean"] is False
    assert any(v["token"] == "sorry" for v in audit["violations"])

    save_lean_result(
        LeanResult(
            result_id="rung3_schanuel",
            rung=3,
            module_path="PiTower/Verified/SchanuelImpliesTet4.lean",
            theorem_names=[
                "schanuel_implies_transcendental_tet4",
                "schanuel_implies_not_int_tet4",
            ],
            status="LEAN_PROVED",
            lake_build_ok=True,
            zero_sorry_verified=True,
            explicit_hypotheses=["SchanuelConjecture"],
        ),
        lean_results_dir,
    )

    # Also test LEAN_BLOCKED recording
    blocked = LeanResult(
        result_id="rung4_blocked",
        candidate_id="cand_r4_001",
        rung=4,
        module_path="PiTower/Staging/Blocked.lean",
        theorem_names=["weak_four_exp_reduction"],
        status="LEAN_BLOCKED",
        lake_build_ok=False,
        zero_sorry_verified=False,
        notes="Missing Roy subgroup lemma in Mathlib",
    )
    obs = record_lean_obstruction(blocked, log_path=tmp_path / "obs.jsonl")
    assert obs is not None and obs.failure_category == "LEAN_PROOF_BLOCKED"

    index_path = tmp_path / "verified_lemmas.json"
    indexed = index_verified_lemmas(
        lean_results_dir=lean_results_dir,
        verified_lean_dir=verified_dir,
        output_path=index_path,
    )
    names = {e.theorem_name for e in indexed}
    assert "consecutive_tetration_pi_not_both_int" in names
    assert "tet3_and_tet4_pi_not_both_int" in names
    assert "schanuel_implies_transcendental_tet4" in names
    assert "schanuel_implies_not_int_tet4" in names
    assert "bogus_theorem" not in names

    by_name = {e.theorem_name: e for e in indexed}
    assert by_name["consecutive_tetration_pi_not_both_int"].unconditional is True
    assert by_name["schanuel_implies_not_int_tet4"].unconditional is False
    assert "SchanuelConjecture" in by_name["schanuel_implies_not_int_tet4"].hypotheses

    reloaded = load_verified_lemmas(index_path)
    assert len(reloaded) == len(indexed)


def test_sync_contracts_idempotent(tmp_path: Path) -> None:
    c_dir = tmp_path / "candidates"
    v_dir = tmp_path / "verdicts"
    obs_log = tmp_path / "obstruction_log.jsonl"
    lem_path = tmp_path / "verified_lemmas.json"

    cand = _make_candidate("c_sync_1", uses_pi=False)
    save_candidate(cand, c_dir)
    save_verdict(
        _make_verdict("c_sync_1", status="REJECTED_MISSING_PI_IDENTITY", decoy_passed=False),
        v_dir,
    )
    cand_b = _make_candidate(
        "c_sync_b_deficit",
        rung=4,
        track="B_algebraic_independence",
        target="tet4_pi",
        margin=1.0,
        log_upper=1.0,
        log_lower=0.0,
    )
    save_candidate(cand_b, c_dir)
    save_verdict(_make_verdict("c_sync_b_deficit", status="REDTEAM_PASSED"), v_dir)

    first = sync_contracts_to_memory(
        candidates_dir=c_dir,
        verdicts_dir=v_dir,
        lean_results_dir=tmp_path / "lean_results",
        verified_lean_dir=tmp_path / "Verified",
        log_path=obs_log,
        lemmas_path=lem_path,
    )
    assert first["new_obstructions_logged"] == 2
    assert len(load_obstructions(obs_log)) == 2

    second = sync_contracts_to_memory(
        candidates_dir=c_dir,
        verdicts_dir=v_dir,
        lean_results_dir=tmp_path / "lean_results",
        verified_lean_dir=tmp_path / "Verified",
        log_path=obs_log,
        lemmas_path=lem_path,
    )
    assert second["new_obstructions_logged"] == 0
    assert len(load_obstructions(obs_log)) == 2


def test_rung1_through_rung4_runner_and_report_generation(tmp_path: Path) -> None:
    c_dir = tmp_path / "candidates"
    v_dir = tmp_path / "verdicts"
    obs_log = tmp_path / "obstruction_log.jsonl"
    hist_path = tmp_path / "evolution_history.json"
    lem_path = tmp_path / "verified_lemmas.json"
    lr_dir = tmp_path / "lean_results"
    fl_dir = tmp_path / "formal_lean"
    verified_dir = fl_dir / "PiTower" / "Verified"
    verified_dir.mkdir(parents=True)

    # Rung 1 isolated execution
    r1_good = _make_candidate("r1_good", rung=1, target="tet2_pi", margin=-1.2, log_upper=-2.0, log_lower=-0.8)
    r1_bad = _make_candidate("r1_bad", rung=1, target="tet2_pi", uses_pi=False)
    save_candidate(r1_good, c_dir)
    save_candidate(r1_bad, c_dir)

    def fake_gatekeeper(cand: CandidateRecord) -> RedteamVerdict:
        if cand.pi_identity.uses_pi_identity:
            v = _make_verdict(
                cand.candidate_id,
                status="REDTEAM_PASSED",
                decoy_outcomes=[
                    DecoyTestOutcome(
                        decoy_name="T_power_T_eq_2",
                        decoy_family="T_power_T_eq_2",
                        decoy_value_approx="1.5596",
                        target_integer_N=2,
                        euler_residual_abs="1.42",
                        proof_broke_on_decoy=True,
                        reason="Euler residual non-zero",
                    )
                ],
            )
        else:
            v = _make_verdict(
                cand.candidate_id,
                status="REJECTED_MISSING_PI_IDENTITY",
                decoy_passed=False,
                failure_mode="Missing exp(i*pi) + 1 = 0",
            )
        save_verdict(v, v_dir)
        return v

    res1 = run_rung1(
        candidates_dir=c_dir,
        verdicts_dir=v_dir,
        obstruction_log_path=obs_log,
        evolution_history_path=hist_path,
        prove_tet3_fn=lambda: {"ok": True, "tet2_bounds": [36, 37], "tet3_bounds": [1340164183006357435, 1340164183006357436]},
        calibration_fn=lambda: {
            "candidates": [r1_good, r1_bad],
            "curve": [
                {"generation": 0, "best_margin": 0.4, "mean_margin": 1.2, "evaluated": 10, "emitted": 1},
                {"generation": 1, "best_margin": -1.2, "mean_margin": -0.3, "evaluated": 10, "emitted": 2},
            ],
        },
        gatekeeper_fn=fake_gatekeeper,
    )
    assert res1.passed is True
    assert "r1_good" in res1.details["passed_candidate_ids"]
    assert "r1_bad" in res1.details["rejected_candidate_ids"]
    assert len(load_obstructions(obs_log)) == 1

    # Rung 2 & Rung 3 isolated execution
    (verified_dir / "ConsecutiveExclusion.lean").write_text(
        "theorem consecutive_tetration_pi_not_both_int (n : Nat) : True := trivial\n"
        "theorem tet3_and_tet4_pi_not_both_int : True := trivial\n",
        encoding="utf-8",
    )
    (verified_dir / "SchanuelImpliesTet4.lean").write_text(
        "def SchanuelConjecture : Prop := True\n"
        "theorem schanuel_implies_transcendental_tet4 (hS : SchanuelConjecture) : True := trivial\n"
        "theorem schanuel_implies_not_int_tet4 (hS : SchanuelConjecture) : True := trivial\n",
        encoding="utf-8",
    )

    res2 = run_rung2(
        formal_lean_dir=fl_dir,
        lean_results_dir=lr_dir,
        lemmas_path=lem_path,
        lake_build_fn=lambda _: (True, "Build completed successfully."),
    )
    assert res2.passed is True

    res3 = run_rung3(
        formal_lean_dir=fl_dir,
        lean_results_dir=lr_dir,
        lemmas_path=lem_path,
        lake_build_fn=lambda _: (True, "Build completed successfully."),
    )
    assert res3.passed is True

    # Rung 4 bounded batch (requesting 99 gens must be capped at 25)
    r4_cand = _make_candidate("r4_squeeze_01", rung=4, target="tet4_pi", margin=14.2, log_upper=20.0, log_lower=5.8)
    save_candidate(r4_cand, c_dir)
    captured_args: dict = {}

    def fake_rung4_batch(generations: int, obstruction_log_path: Path, negative_constraints: list[str]):
        captured_args["generations"] = generations
        captured_args["constraints"] = negative_constraints
        return {
            "candidates": [r4_cand],
            "curve": [
                {"generation": 0, "best_margin": 18.0, "mean_margin": 25.0, "evaluated": 12, "emitted": 1},
                {"generation": 1, "best_margin": 14.2, "mean_margin": 19.5, "evaluated": 12, "emitted": 1},
            ],
        }

    res4 = run_rung4(
        generations=99,
        candidates_dir=c_dir,
        verdicts_dir=v_dir,
        obstruction_log_path=obs_log,
        evolution_history_path=hist_path,
        lean_results_dir=lr_dir,
        verified_lean_dir=verified_dir,
        lemmas_path=lem_path,
        batch_fn=fake_rung4_batch,
        gatekeeper_fn=fake_gatekeeper,
    )
    assert res4.passed is True
    assert captured_args["generations"] == MAX_RUNG4_GENERATIONS
    assert len(captured_args["constraints"]) >= 1
    # r4_squeeze_01 passed decoy gate but had margin >= 0 on Track A, so asymptotic obstruction logged
    assert len(load_obstructions(obs_log)) == 2

    hist_data = json.loads(hist_path.read_text(encoding="utf-8"))
    assert hist_data["rung1"]["candidates_passed"] == 1
    assert len(hist_data["rung4_batches"]) == 1
    assert hist_data["rung4_batches"][0]["generations_executed"] == 25

    # Generate discovery report and verify all key sections
    report_path = tmp_path / "DISCOVERY_REPORT.md"
    generate_discovery_report(
        output_path=report_path,
        lemmas_path=lem_path,
        obstruction_log_path=obs_log,
        evolution_history_path=hist_path,
        verdicts_dir=v_dir,
        lean_results_dir=lr_dir,
        verified_lean_dir=verified_dir,
    )
    report_text = report_path.read_text(encoding="utf-8")
    assert "consecutive_tetration_pi_not_both_int" in report_text
    assert "schanuel_implies_not_int_tet4" in report_text
    assert "SchanuelConjecture" in report_text
    assert "3.1 Rung 1 Calibration Curve" in report_text
    assert "3.2 Rung 4 Open Discovery Batches" in report_text
    assert "T_power_T_eq_2" in report_text
    assert "ASYMPTOTIC_SQUEEZE_FAILURE" in report_text
    assert "MISSING_PI_IDENTITY" in report_text


def test_cli_arg_parser() -> None:
    parser = build_arg_parser()
    args = parser.parse_args(["--rung", "1", "--rung", "2", "--generations", "10", "--json"])
    assert args.rung == [1, 2]
    assert args.generations == 10
    assert args.json is True
