"""Unit tests for the Round 8 MAP-Elites stepping-stone archive and fast filter."""

from __future__ import annotations

import shutil
from pathlib import Path

import mpmath as mp
import pytest

from prm_search.round8_archive import (
    ArchiveEntry,
    Round8Archive,
    content_fingerprint,
    evaluate_lean_staging_candidate,
    evaluate_python_decoy_probe,
)
from scripts.fast_staging_check import FORMAL_DIR


def test_python_decoy_probe_rejects_int_control_and_rewards_e_alpha_separation() -> None:
    # A bogus predicate that also fires on base 2 MUST land in Bucket 0.
    res_bogus = evaluate_python_decoy_probe(lambda b, _a: b > 1, dps=30)
    assert res_bogus["bucket"] == 0
    assert res_bogus["controls_passed"] is False

    # A predicate that uses Euler's period AND exp'(0) = 1:
    # holds at (pi, 1), fails at base 2, base 3, t_2, t_3, t_10, and E_alpha(t_10)!
    def exact_pi_and_deriv(base: mp.mpf, alpha: mp.mpf) -> bool:
        euler_ok = abs(mp.exp(1j * alpha * base) + 1) < mp.mpf("1e-20")
        deriv_ok = abs(alpha - 1) < mp.mpf("1e-20")
        return bool(euler_ok and deriv_ok)

    res_sep = evaluate_python_decoy_probe(exact_pi_and_deriv, dps=35)
    assert res_sep["bucket"] == 2
    assert res_sep["controls_passed"] is True
    assert "E_alpha_t10" in res_sep["decoys_broken"]
    assert "t_2" in res_sep["decoys_broken"]


def test_map_elites_cell_cap_dedup_and_cross_niche_sampling(tmp_path: Path) -> None:
    arch = Round8Archive(
        archive_path=tmp_path / "archive.jsonl",
        eval_log_path=tmp_path / "eval_log.jsonl",
        max_per_cell=3,
    )
    for idx, score in enumerate([1.0, 4.0, 2.0, 5.0], start=1):
        e = ArchiveEntry(
            entry_id=f"w1_item_{idx}",
            wave=1,
            worker_model="gemini-4-argon",
            track="A_tet4_pi",
            target="tet4_pi",
            niche="N1_backward_reduction",
            kind="lean_staging",
            title=f"Stepping stone {idx}",
            bucket=1,
            score=score,
            fingerprint=content_fingerprint(f"unique body {idx}"),
        )
        res = arch.ingest(e)
        assert res["accepted"] is True

    # Cell cap of 3 should have evicted the lowest-score item (w1_item_1, score 1.0).
    kept_ids = {e.entry_id for e in arch.load_archive()}
    assert kept_ids == {"w1_item_2", "w1_item_3", "w1_item_4"}

    # Exact duplicate fingerprint must be rejected into Bucket 0.
    dup = ArchiveEntry(
        entry_id="w1_dup",
        wave=1,
        worker_model="gemini-4-hydrogen",
        track="A_tet4_pi",
        target="tet4_pi",
        niche="N1_backward_reduction",
        kind="lean_staging",
        title="Duplicate body",
        bucket=1,
        score=99.0,
        fingerprint=content_fingerprint("unique body 2"),
    )
    res_dup = arch.ingest(dup)
    assert res_dup["accepted"] is False
    assert res_dup["reason"] == "duplicate"

    # Add a cross-niche stepping stone and verify sampling returns both frontier and cross-niche.
    cross = ArchiveEntry(
        entry_id="w1_cousin_1",
        wave=1,
        worker_model="gemini-3.8-flash",
        track="B_cousins",
        target="t2_irrational",
        niche="N4_diophantine_cousin",
        kind="python_probe",
        title="Super-root 2 stepping stone",
        bucket=1,
        score=3.5,
        fingerprint=content_fingerprint("cousin body"),
    )
    assert arch.ingest(cross)["accepted"] is True
    ctx = arch.sample_worker_context(target="tet4_pi", niche="N3_integral_functional", seed=42)
    assert len(ctx["frontier"]) == 2
    assert any(item["entry_id"] == "w1_cousin_1" for item in ctx["cross_niche"])


@pytest.mark.skipif(
    shutil.which("lake") is None or not (FORMAL_DIR / ".lake" / "build").is_dir(),
    reason="Lean/Lake prebuilt cache unavailable in Python-only CI runner",
)
def test_evaluate_lean_staging_candidate_fast_cached() -> None:
    lean_src = """
import PiTower.Verified.Defs

namespace PiTower.Staging.ArchiveSmoke

theorem tet4_pos_smoke : 0 < PiTower.tetration Real.pi 4 := by
  exact PiTower.tetration_pos Real.pi_pos 4

end PiTower.Staging.ArchiveSmoke
"""
    entry, check = evaluate_lean_staging_candidate(
        lean_src,
        entry_id="smoke_lean_1",
        wave=0,
        worker_model="gemini-4-neon",
        track="A_tet4_pi",
        target="tet4_pi",
        niche="N1_backward_reduction",
        title="Smoke test staging check",
        timeout_seconds=30,
    )
    assert check["ok"] is True, check
    assert entry.bucket == 1
    assert entry.lean_verified is True
    assert "PiTower.Staging.ArchiveSmoke.tet4_pos_smoke" in entry.lean_theorems
