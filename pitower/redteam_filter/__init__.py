"""PiTower Redteam Filter — hardened fake-pi decoy gate, sandbox gate, and 500–2000-digit interval auditor."""

from __future__ import annotations

import importlib
from typing import Any

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "DecoyConstant": ("redteam_filter.decoy_bases", "DecoyConstant"),
    "O3SuperRootFalsificationResult": ("redteam_filter.decoy_bases", "O3SuperRootFalsificationResult"),
    "SuperRootFalsificationOutcome": ("redteam_filter.decoy_bases", "SuperRootFalsificationOutcome"),
    "check_o3_superroot_falsification": ("redteam_filter.decoy_bases", "check_o3_superroot_falsification"),
    "evaluate_decoy_gate": ("redteam_filter.decoy_bases", "evaluate_decoy_gate"),
    "get_decoy_suite": ("redteam_filter.decoy_bases", "get_decoy_suite"),
    "is_round3_candidate": ("redteam_filter.decoy_bases", "is_round3_candidate"),
    "audit_intervals": ("redteam_filter.interval_audit", "audit_intervals"),
    "evaluate_branch_pin_iv": ("redteam_filter.interval_audit", "evaluate_branch_pin_iv"),
    "evaluate_iv_expression": ("redteam_filter.interval_audit", "evaluate_iv_expression"),
    "resolve_precision_dps": ("redteam_filter.interval_audit", "resolve_precision_dps"),
    "prove_tet2_and_tet3_nonint": ("redteam_filter.prove_tet3_nonint", "prove_tet2_and_tet3_nonint"),
    "SandboxAuditResult": ("redteam_filter.sandbox_gate", "SandboxAuditResult"),
    "audit_program_ast": ("redteam_filter.sandbox_gate", "audit_program_ast"),
    "run_sandbox_gate": ("redteam_filter.sandbox_gate", "run_sandbox_gate"),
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
