"""Pytest suite for Round 2 MAP-Elites program archive & AST synthesizer."""

from __future__ import annotations

import math
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp

from contracts.schemas import (
    DiophantineReport,
    ObstructionEntry,
    append_obstruction,
    load_candidate,
    save_diophantine_report,
)
from witness_search.ast_synthesizer import (
    MAX_AST_GENERATIONS,
    KernelGenome,
    load_synthesizer_context,
    run_rung7_batch1_exploratory,
    run_rung7_batch2_constrained,
    run_rung8_track_v_moonshot,
    synthesize_and_evaluate_kernel,
    transform_kernel_source_ast,
)
from witness_search.evaluator import verify_inequalities_iv
from witness_search.program_pool import (
    MapElitesProgramPool,
    classify_complexity_tier,
    execute_kernel_program,
    validate_kernel_ast,
)


def test_validate_kernel_ast_rejects_unsafe_constructs() -> None:
    unsafe_os = "import os\ndef evaluate_kernel(x_sym, consts=None):\n    return {'residual_expr': x_sym}\n"
    ok_os, err_os = validate_kernel_ast(unsafe_os)
    assert ok_os is False
    assert err_os is not None and "os" in err_os

    unsafe_open = (
        "import sympy as sp\n"
        "def evaluate_kernel(x_sym, consts=None):\n"
        "    f = open('/etc/passwd')\n"
        "    return {'residual_expr': x_sym}\n"
    )
    ok_open, err_open = validate_kernel_ast(unsafe_open)
    assert ok_open is False
    assert err_open is not None and "open" in err_open

    unsafe_dunder = (
        "import sympy as sp\n"
        "def evaluate_kernel(x_sym, consts=None):\n"
        "    return {'residual_expr': x_sym.__class__}\n"
    )
    ok_d, _ = validate_kernel_ast(unsafe_dunder)
    assert ok_d is False

    missing_fn = "import sympy as sp\ndef foo(x):\n    return x\n"
    ok_m, _ = validate_kernel_ast(missing_fn)
    assert ok_m is False


def test_execute_kernel_program_rejects_hardcoded_pi() -> None:
    hardcoded_pi = (
        "import sympy as sp\n"
        "def evaluate_kernel(x_sym, consts=None):\n"
        "    if isinstance(x_sym, sp.Basic):\n"
        "        return {'residual_expr': x_sym - sp.pi, 'uses_pi_identity': True}\n"
        "    return {'residual_value': 0, 'branch_pin_satisfied': True}\n"
    )
    with pytest.raises(ValueError, match="hardcodes literal"):
        execute_kernel_program(hardcoded_pi)


def test_ast_transformer_mutates_residual_and_branch_pin_cleanly() -> None:
    ctx = load_synthesizer_context()
    genome = KernelGenome(
        track="B_algebraic_independence",
        target="tet4_pi",
        family="unpinned_euler_period_probe",
        pi_identity_family="euler_period_unpinned",
        branch_pin_mode="none",
        residual_variant=0,
    )
    entry = synthesize_and_evaluate_kernel(genome, ctx, rung=7)
    assert entry.candidate.branch_pinning_condition is None

    # Mutate Python AST directly to inject branch pin + variant 4 non-periodic Gamma/Euler residual
    mutated_src = transform_kernel_source_ast(
        entry.source,
        residual_variant=4,
        branch_pin_mode="interval_3_4",
        extra_checks=[
            {
                "name": "pi_gt_three",
                "lhs_expr": "x",
                "rhs_expr": "3",
                "relation": ">",
                "parameter_sweep": {},
                "description": "AST-injected lower pin",
            }
        ],
    )
    ok, err = validate_kernel_ast(mutated_src)
    assert ok, err
    res = execute_kernel_program(mutated_src)
    assert res.branch_pinning_condition == "3 < x < 4"
    assert res.residual_at_pi_abs < 1e-80
    assert "gamma" in res.residual_expr_sympy
    assert any(spec.name == "pi_gt_three" for spec in res.inequalities)
    tier, count = classify_complexity_tier(mutated_src)
    assert tier in ("tier_1_compact", "tier_2_moderate", "tier_3_rich")
    assert count > 100


def test_map_elites_pool_niche_replacement() -> None:
    ctx = load_synthesizer_context()
    pool = MapElitesProgramPool()
    g1 = KernelGenome(
        track="B_algebraic_independence",
        target="tet4_pi",
        family="waldschmidt_roy_subgroup_probe",
        pi_identity_family="euler_period_pinned",
        branch_pin_mode="interval_3_4",
    )
    e1 = synthesize_and_evaluate_kernel(g1, ctx, rung=7)
    assert pool.add(e1) is True
    assert len(pool) == 1

    # Better margin in same niche replaces elite
    g2 = KernelGenome(
        track="B_algebraic_independence",
        target="tet4_pi",
        family="linIndep_tet3_step5",
        pi_identity_family="euler_period_pinned",
        branch_pin_mode="interval_3_4",
    )
    e2 = synthesize_and_evaluate_kernel(g2, ctx, rung=7)
    if e2.complexity_tier == e1.complexity_tier:
        assert pool.add(e2) is True
        assert pool.get(e2.niche_key) is e2


def test_rung7_batch1_exploratory_emits_unpinned_probe_and_passes_iv(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="generations"):
        run_rung7_batch1_exploratory(generations=MAX_AST_GENERATIONS + 1, emit=False)

    out_dir = tmp_path / "b1"
    res = run_rung7_batch1_exploratory(generations=5, output_dir=out_dir, seed=701)
    assert res.rung == 7
    assert res.generations_run == 5
    assert len(res.emitted_candidates) >= 5
    assert res.niche_coverage["total_niches"] >= 3

    unpinned = [
        c for c in res.emitted_candidates
        if c.pi_identity_family == "euler_period_unpinned" and c.branch_pinning_condition is None
    ]
    assert len(unpinned) == 1
    probe = unpinned[0]
    assert probe.synthesized_program_source is not None
    # Verify unpinned probe actually evaluates cleanly on 3*pi with branch_pin_satisfied=True
    ns: dict[str, object] = {}
    exec(compile(probe.synthesized_program_source, "<test>", "exec"), ns, ns)
    fn = ns["evaluate_kernel"]
    with mp.workdps(120):
        out_3pi = fn(3 * mp.pi, mp)  # type: ignore[operator]
        assert out_3pi["residual_abs"] < mp.mpf("1e-80")
        assert out_3pi["branch_pin_satisfied"] is True


def test_rung7_batch2_constrained_ingests_obstructions_and_diophantine(tmp_path: Path) -> None:
    obs_log = tmp_path / "obstruction_log.jsonl"
    append_obstruction(
        ObstructionEntry(
            entry_id="obs_ambig_01",
            candidate_id="astB_unpinned_euler_period_probe_g00",
            rung=7,
            track="B_algebraic_independence",
            failure_category="AMBIGUOUS_PERIOD_BRANCH",
            asymptotic_detail="Survived on odd multiples 3*pi, 5*pi, -pi.",
            negative_constraint="Require branch_pinning_condition='3 < x < 4' or non-periodic identity.",
        ),
        obs_log,
    )

    dio_dir = tmp_path / "diophantine"
    save_diophantine_report(
        DiophantineReport(
            report_id="cf_tet3_deep_scan",
            rung=7,
            experiment_type="continued_fraction_scan",
            precision_dps=25000,
            target_quantity="tet3_pi",
            summary="25k-digit CF scan of tet3_pi",
            metrics={"Q_max": "1e10000", "largest_a_k": 98765},
            top_convergents=[{"k": 42, "a_k": 98765, "log10_q_k": 21.4}],
            certified_norm_lower_bound="1e10000",
        ),
        directory=dio_dir,
    )
    save_diophantine_report(
        DiophantineReport(
            report_id="pslq_pi_tower_relations",
            rung=7,
            experiment_type="pslq_relation_bound",
            precision_dps=2000,
            target_quantity="{1, pi, tet2_pi, tet3_pi}",
            summary="2000-dps PSLQ bound",
            certified_norm_lower_bound="1e120",
        ),
        directory=dio_dir,
    )

    out_dir = tmp_path / "b2"
    res = run_rung7_batch2_constrained(
        generations=5,
        obstruction_log_path=obs_log,
        diophantine_dir=dio_dir,
        output_dir=out_dir,
        seed=702,
    )
    assert res.rung == 7
    assert res.best_margin is not None and res.best_margin < 0.0
    assert len(res.constraints_loaded) == 1

    families_seen = {c.parameters["family"] for c in res.emitted_candidates}
    expected = {
        "linIndep_tet3_step5",
        "tet5_not_in_poly_pi",
        "schanuel_3tuple_consequence",
        "deep_cf_baker_mahler_bridge",
        "prime_power_splitting_bridge",
    }
    assert expected.issubset(families_seen)

    for cand in res.emitted_candidates:
        assert cand.branch_pinning_condition == "3 < x < 4"
        assert cand.synthesized_program_source is not None
        ok_ast, err_ast = validate_kernel_ast(cand.synthesized_program_source)
        assert ok_ast, err_ast

        # Every pinned kernel must reject 3*pi, 5*pi, -pi in numeric mode
        ns: dict[str, object] = {}
        exec(compile(cand.synthesized_program_source, "<test>", "exec"), ns, ns)
        fn = ns["evaluate_kernel"]
        with mp.workdps(120):
            for odd_mult in (3 * mp.pi, 5 * mp.pi, -mp.pi):
                out_m = fn(odd_mult, mp)  # type: ignore[operator]
                broke = (not out_m["branch_pin_satisfied"]) or (out_m["residual_abs"] > mp.mpf("1e-5"))
                assert broke, f"{cand.candidate_id} failed to break on odd multiple"

        loaded = load_candidate(out_dir / f"{cand.candidate_id}.json")
        assert loaded.candidate_id == cand.candidate_id

    cf_bridge = next(c for c in res.emitted_candidates if c.parameters["family"] == "deep_cf_baker_mahler_bridge")
    assert cf_bridge.parameters["deep_cf_spikes_loaded"] == 1
    assert cf_bridge.parameters["deep_cf_q_max"] == "1e10000"
    assert cf_bridge.parameters["pslq_norm_lower_bound"] == "1e120"
    assert cf_bridge.fitness.effective_margin() < 0.0
    ok_2k, fail_2k = verify_inequalities_iv(cf_bridge.inequalities, precision_dps=2000)
    assert ok_2k, fail_2k


def test_rung8_track_v_moonshot_emits_reductions_and_modular_decoupling(tmp_path: Path) -> None:
    out_dir = tmp_path / "r8"
    res = run_rung8_track_v_moonshot(generations=4, output_dir=out_dir, seed=801)
    assert res.rung == 8
    assert res.best_margin is not None and res.best_margin < 0.0
    assert all(c.track == "V_nesterenko_modular" for c in res.emitted_candidates)

    neg = [c for c in res.emitted_candidates if c.fitness.effective_margin() < 0.0]
    barriers = [
        c for c in res.emitted_candidates
        if c.parameters.get("obstruction_category") == "MODULAR_DECOUPLING"
    ]
    assert len(neg) >= 2
    assert len(barriers) == 1
    assert barriers[0].fitness.effective_margin() > 0.0

    for cand in res.emitted_candidates:
        assert cand.branch_pinning_condition == "3 < x < 4"
        assert cand.synthesized_program_source is not None
        ok_iv, fail_iv = verify_inequalities_iv(cand.inequalities, precision_dps=500)
        assert ok_iv, fail_iv
