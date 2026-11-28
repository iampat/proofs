"""PiTower Redteam Filter — deterministic fake-pi decoy gate and 500-digit interval auditor."""

from __future__ import annotations

import importlib
from typing import Any

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "DecoyConstant": ("redteam_filter.decoy_bases", "DecoyConstant"),
    "evaluate_decoy_gate": ("redteam_filter.decoy_bases", "evaluate_decoy_gate"),
    "get_decoy_suite": ("redteam_filter.decoy_bases", "get_decoy_suite"),
    "audit_intervals": ("redteam_filter.interval_audit", "audit_intervals"),
    "evaluate_iv_expression": ("redteam_filter.interval_audit", "evaluate_iv_expression"),
    "prove_tet2_and_tet3_nonint": ("redteam_filter.prove_tet3_nonint", "prove_tet2_and_tet3_nonint"),
    "evaluate_candidate": ("redteam_filter.gatekeeper", "evaluate_candidate"),
    "evaluate_candidate_file": ("redteam_filter.gatekeeper", "evaluate_candidate_file"),
    "evaluate_candidates_dir": ("redteam_filter.gatekeeper", "evaluate_candidates_dir"),
}

__all__ = sorted(_LAZY_EXPORTS.keys())


def __getattr__(name: str) -> Any:
    if name in _LAZY_EXPORTS:
        mod_name, attr_name = _LAZY_EXPORTS[name]
        mod = importlib.import_module(mod_name)
        return getattr(mod, attr_name)
    raise AttributeError(f"module 'redteam_filter' has no attribute {name!r}")
