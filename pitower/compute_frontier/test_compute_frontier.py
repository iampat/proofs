"""Unit tests for Track V (`T5.1`) super-exponential calibration ladder and brute-force cost model."""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import pytest

from compute_frontier.ladder_check import (
    COMPUTE_FRONTIER_DIR,
    DEFAULT_GUARD_HIGH_BITS,
    DEFAULT_GUARD_LOW_BITS,
    DEFAULT_REPORT_PATH,
    FAST_RUNGS,
    SingleGuardEval,
    compute_pi_cost_model,
    evaluate_rung_at_guard,
    load_ladder_report,
    reconcile_dual_guard_evaluations,
    run_ladder_verification,
)
from contracts.schemas import ComputeLadderReport


def test_pi_brute_force_cost_model_metrics() -> None:
    """Verify the quantitative cost model for ${}^4\\pi$ and its markdown documentation."""
    cost = compute_pi_cost_model()

    # p* = ceil(tet3(pi) * log2(pi)) ~ 2.21328e18 bits (666,262,452,970,848,504 decimal digits)
    assert cost.p_star_bits_ceil == 2_213_275_961_092_431_623
    assert cost.total_decimal_digits_pi == 666_262_452_970_848_504

    # Condition-number / super-root Jacobian gap ~ 67.08 bits
    assert abs(cost.gap_to_round2_superroot_bits - 67.076092) < 1e-4
    assert round(cost.gap_to_round2_superroot_bits, 2) == 67.08

    # Raw operand size ~ 276.66 PB (245.72 PiB) and multi-exabyte working RAM
    assert abs(cost.operand_petabytes_si - 276.659495) < 1e-3
    assert round(cost.operand_petabytes_si, 2) == 276.66
    assert cost.working_ram_exabytes_range[0] >= 2.2
    assert cost.working_ram_exabytes_range[1] >= 3.3

    # Scale ratio vs 314-trillion-digit StorageReview/Micron pi record ~ 2,122x
    assert abs(cost.scale_ratio_vs_314t_record - 2121.8549) < 0.01
    assert round(cost.scale_ratio_vs_314t_record) == 2122

    doc_path: Path = COMPUTE_FRONTIER_DIR / "BRUTE_FORCE_COST_MODEL.md"
    assert doc_path.exists(), "BRUTE_FORCE_COST_MODEL.md must exist"
    doc_text = doc_path.read_text(encoding="utf-8")
    for required_token in (
        "2,213,275,961,092,431,623",
        "666,262,452,970,848,504",
        "67.08",
        "276.66",
        "2,122",
        "314",
        "Table-Maker's Dilemma",
        "\\mathbb{Z}/m\\mathbb{Z}",
    ):
        assert required_token in doc_text, f"Missing {required_token!r} in BRUTE_FORCE_COST_MODEL.md"


def test_guard_disagreement_detection() -> None:
    """Verify that any dual-guard disagreement or degenerate prefix fails immediately."""
    spec_5_2 = FAST_RUNGS[0]
    low_eval = evaluate_rung_at_guard(spec_5_2, DEFAULT_GUARD_LOW_BITS)
    high_eval = evaluate_rung_at_guard(spec_5_2, DEFAULT_GUARD_HIGH_BITS)

    # Matching evaluations must succeed cleanly
    valid = reconcile_dual_guard_evaluations(low_eval, high_eval, spec=spec_5_2)
    assert valid.prefixes_agree is True
    assert valid.non_integer_certified is True

    # 1. Identical guard precisions must be rejected
    with pytest.raises(ValueError, match="Guard precisions must be distinct"):
        reconcile_dual_guard_evaluations(low_eval, replace(high_eval, guard_bits=low_eval.guard_bits))

    # 2. Integer decimal digit count disagreement must fail immediately
    with pytest.raises(ValueError, match="integer decimal digit count disagreement"):
        reconcile_dual_guard_evaluations(
            low_eval,
            replace(high_eval, total_decimal_digits=high_eval.total_decimal_digits + 1),
        )

    # 3. Binary exponent K disagreement must fail immediately
    with pytest.raises(ValueError, match="binary exponent K disagreement"):
        reconcile_dual_guard_evaluations(
            low_eval,
            replace(high_eval, k_bits=high_eval.k_bits + 1),
        )

    # 4. Fractional-part prefix disagreement must fail immediately
    corrupted_prefix = high_eval.frac_prefix[:-1] + ("9" if high_eval.frac_prefix[-1] != "9" else "8")
    with pytest.raises(ValueError, match="fractional-part disagreement"):
        reconcile_dual_guard_evaluations(
            low_eval,
            replace(high_eval, frac_prefix=corrupted_prefix),
        )

    # 5. Degenerate all-zero or all-nine fractional prefix cannot certify non-integrality
    zero_eval_low = SingleGuardEval(
        base_label="synthetic",
        guard_bits=256,
        working_precision_bits=1024,
        k_bits=100,
        total_decimal_digits=31,
        frac_prefix="0." + ("0" * 32),
        elapsed_seconds=0.01,
    )
    zero_eval_high = replace(zero_eval_low, guard_bits=1024)
    with pytest.raises(ValueError, match="does not certify non-integrality"):
        reconcile_dual_guard_evaluations(zero_eval_low, zero_eval_high)


def test_fast_three_rung_dual_guard_execution() -> None:
    """Execute the fast 3-rung dual-guard calibration ladder (`5/2`, `27/10`, `e`)."""
    report, eval_map = run_ladder_verification(full=False, parallel=True)
    assert report.all_rungs_verified is True
    assert len(report.rungs) == 3

    expected = [
        ("5/2", 3_407, "0.26501519"),
        ("27/10", 866_028, "0.57142477"),
        ("e", 1_656_521, "0.22120299"),
    ]
    for rung_res, (label, exp_digits, exp_prefix) in zip(report.rungs, expected, strict=True):
        assert rung_res.base_label == label
        assert rung_res.total_decimal_digits == exp_digits
        assert rung_res.guard_precision_low_bits == DEFAULT_GUARD_LOW_BITS
        assert rung_res.guard_precision_high_bits == DEFAULT_GUARD_HIGH_BITS
        assert rung_res.guard_precision_low_bits != rung_res.guard_precision_high_bits
        assert rung_res.frac_prefix_low == rung_res.frac_prefix_high
        assert rung_res.frac_prefix_low.startswith(exp_prefix)
        assert rung_res.prefixes_agree is True
        assert rung_res.non_integer_certified is True
        assert (label, DEFAULT_GUARD_LOW_BITS) in eval_map
        assert (label, DEFAULT_GUARD_HIGH_BITS) in eval_map


def test_validated_four_rung_report_artifact() -> None:
    """Validate `t5_1_ladder_report.json` against `ComputeLadderReport` across all 4 rungs."""
    assert DEFAULT_REPORT_PATH.exists(), (
        f"Expected 4-rung report at {DEFAULT_REPORT_PATH}; run `python -m compute_frontier.ladder_check --full`"
    )
    report: ComputeLadderReport = load_ladder_report(DEFAULT_REPORT_PATH)
    assert report.schema_version == "3.0"
    assert report.deliverable_id == "T5.1"
    assert report.all_rungs_verified is True
    assert report.p_star_bits_pi == "2213275961092431623"
    assert abs(float(report.gap_to_round2_superroot_bits) - 67.08) < 0.05
    assert abs(float(report.operand_bytes_pb) - 276.66) < 0.05
    assert abs(float(report.scale_ratio_vs_314t_record) - 2121.9) < 1.0

    expected_four_rungs = [
        ("5/2", 3_407, "0.26501519"),
        ("27/10", 866_028, "0.57142477"),
        ("e", 1_656_521, "0.22120299"),
        ("14/5", 43_617_952, "0.50574803"),
    ]
    assert len(report.rungs) == 4
    for rung, (label, exp_digits, exp_prefix) in zip(report.rungs, expected_four_rungs, strict=True):
        assert rung.base_label == label
        assert rung.total_decimal_digits == exp_digits
        assert rung.guard_precision_low_bits == DEFAULT_GUARD_LOW_BITS
        assert rung.guard_precision_high_bits == DEFAULT_GUARD_HIGH_BITS
        assert rung.frac_prefix_low == rung.frac_prefix_high
        assert rung.frac_prefix_low.startswith(exp_prefix)
        assert rung.prefixes_agree is True
        assert rung.non_integer_certified is True
