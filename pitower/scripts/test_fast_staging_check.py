"""Unit tests for the fast cached Staging Lean checker (`scripts/fast_staging_check.py`)."""

from __future__ import annotations

import shutil
import pytest

from scripts.fast_staging_check import (
    FORMAL_DIR,
    check_lean_source,
    extract_public_theorem_names,
    find_forbidden_tokens,
    find_raw_gate4_tokens,
    parse_print_axioms_output,
)


def test_parse_print_axioms_handles_wrapped_multiline_output() -> None:
    sample = (
        "'PiTower.Staging.LongNamespace.very_long_theorem_name' depends on axioms: [propext,\n"
        " Classical.choice,\n"
        " Quot.sound]\n"
        "'PiTower.Staging.Short.pure_thm' does not depend on any axioms\n"
    )
    parsed = parse_print_axioms_output(sample)
    assert parsed == {
        "PiTower.Staging.LongNamespace.very_long_theorem_name": [
            "propext",
            "Classical.choice",
            "Quot.sound",
        ],
        "PiTower.Staging.Short.pure_thm": [],
    }


def test_find_raw_gate4_tokens_catches_comment_tokens() -> None:
    src = "-- zero sorry here\ntheorem ok : True := trivial\n"
    assert find_forbidden_tokens(src) == []
    hits = find_raw_gate4_tokens(src)
    assert len(hits) == 1
    assert "sorry" in hits[0]


def test_forbidden_token_scanner_ignores_comments_and_catches_code() -> None:
    clean_with_comments = """
-- sorry axiom native_decide inside line comment
/- nested /- sorry -/ axiom -/
theorem ok_thm : 1 + 1 = 2 := by rfl
"""
    assert find_forbidden_tokens(clean_with_comments) == []

    dirty = """
theorem bad_thm : False := by
  sorry
"""
    hits = find_forbidden_tokens(dirty)
    assert len(hits) == 1
    assert "sorry" in hits[0]


def test_extract_public_theorem_names_handles_namespaces_and_private() -> None:
    src = """
namespace Foo.Bar
private theorem hidden_one : True := trivial
theorem pub_one : True := trivial
section
lemma pub_two : True := trivial
end
end Foo.Bar
theorem root_thm : True := trivial
"""
    assert extract_public_theorem_names(src) == [
        "Foo.Bar.pub_one",
        "Foo.Bar.pub_two",
        "root_thm",
    ]


@pytest.mark.skipif(
    shutil.which("lake") is None or not (FORMAL_DIR / ".lake" / "build").is_dir(),
    reason="Lean/Lake prebuilt cache unavailable in Python-only CI runner",
)
def test_fast_cached_lean_check_imports_verified_and_checks_axioms() -> None:
    good = """
import PiTower.Verified.MinimalHypotheses

namespace PiTower.Staging.CacheSmokeTest

theorem smoke_check_reduction :
    LinearIndependent ℚ ![1, Real.pi, PiTower.tetration Real.pi 2, PiTower.tetration Real.pi 3] →
    PiTower.SchanuelAtPiTower 4 →
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = N :=
  PiTower.linIndep_tet3_and_step5_implies_not_int_tet4

end PiTower.Staging.CacheSmokeTest
"""
    res = check_lean_source(good, timeout_seconds=30)
    assert res["ok"] is True, res
    assert res["stage"] == "passed"
    assert res["forbidden_axioms"] == []
    assert "PiTower.Staging.CacheSmokeTest.smoke_check_reduction" in res["axioms_by_theorem"]
    assert res["elapsed_ms"] < 20000.0

    bad = """
theorem broken_sorry : 1 = 2 := by sorry
"""
    res_bad = check_lean_source(bad, timeout_seconds=30)
    assert res_bad["ok"] is False
    assert res_bad["stage"] == "forbidden_tokens"
