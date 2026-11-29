"""Unit tests for prm_search.r4_frontier_synthesizer (< 2s deterministic gate)."""

from __future__ import annotations

import time

from prm_search.r4_frontier_synthesizer import (
    discover_and_audit_r4_irrationality_reports,
    discover_and_validate_r4_lean_results,
    synthesize_o3_tower_decoys,
    synthesize_round4_frontier,
)


def test_r4_lean_results_discovery_and_validation() -> None:
    """Verify all contracts/lean_results/r4_*.json validate cleanly with zero sorry and existing files."""
    certs = discover_and_validate_r4_lean_results()
    assert len(certs) >= 5
    for c in certs:
        assert c.status == "LEAN_PROVED"
        assert c.lake_build_ok
        assert c.zero_sorry_verified
        assert c.module_exists_on_disk, f"Missing on-disk Lean module: {c.module_path}"
        assert c.rung == 10
        assert c.theorem_count >= 1


def test_r4_irrationality_intervals_and_pareto_extraction() -> None:
    """Verify all contracts/irrationality/r4_*.json interval enclosures and Pareto extraction."""
    files, intervals, trajectories = discover_and_audit_r4_irrationality_reports()
    assert len(files) >= 1
    assert len(intervals) >= 10
    for ic in intervals:
        assert ic.is_valid_order, f"Inverted interval at {ic.report_file}:{ic.json_path}"
        assert ic.within_tolerance, f"Wide interval at {ic.report_file}:{ic.json_path}: width={ic.width}"
    assert len(trajectories) >= 5


def test_o3_tower_decoy_synthesis_across_9_invariants() -> None:
    """Verify Wave 1 + Wave 2 O3 decoy synthesis across all 9 tower invariants."""
    o3 = synthesize_o3_tower_decoys()
    assert o3.total_invariants_tested == 9
    assert o3.killed_by_o3_or_barrier_count == 7
    assert o3.surviving_23_decoys_count == 2
    assert o3.all_killed_have_neg_inf_reward
    assert o3.all_survivors_couple_euler_and_order
    assert set(o3.surviving_invariant_ids) == {
        "order_pinned_euler_holonomy_envelope",
        "double_lock_pfaffian_jensen_coupled",
    }


def test_full_r4_frontier_synthesizer_under_2s() -> None:
    """Verify synthesize_round4_frontier executes in < 2s and passes all integrity gates."""
    t0 = time.perf_counter()
    report = synthesize_round4_frontier()
    elapsed = time.perf_counter() - t0
    assert elapsed < 2.0, f"Frontier synthesizer exceeded 2s budget: {elapsed:.3f}s"
    assert report.lean_all_valid_and_zero_sorry
    assert report.lean_total_theorems_proved >= 40
    assert report.all_intervals_valid
    assert report.max_interval_width <= 1e-6
    assert "catalan_G" in report.pareto_best_by_target
    assert "L(2, chi_-3)" in report.pareto_best_by_target
