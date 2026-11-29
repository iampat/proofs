"""Smoke test for the Round 4 Extended PRM & trajectory package."""

from pathlib import Path
import json


def test_live_frontier_json_valid() -> None:
    p = Path(__file__).resolve().parent / "live_frontier.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["round"] >= 4
    assert data["branch"].startswith("pitower/round-")
