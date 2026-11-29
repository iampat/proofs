"""Track V: Brute-Force Computational Cost Model & Regression Ladder (`T5.1`)."""

from __future__ import annotations

from typing import Any

__all__ = [
    "ALL_RUNGS",
    "BruteForceCostMetrics",
    "DEFAULT_GUARD_HIGH_BITS",
    "DEFAULT_GUARD_LOW_BITS",
    "DEFAULT_REPORT_PATH",
    "FAST_RUNGS",
    "FULL_RUNG_14_5",
    "LadderRungEntry",
    "RungSpec",
    "SingleGuardEval",
    "compute_pi_cost_model",
    "evaluate_rung_at_guard",
    "load_ladder_report",
    "reconcile_dual_guard_evaluations",
    "run_ladder_verification",
    "save_ladder_report",
]


def __getattr__(name: str) -> Any:
    if name in __all__:
        from compute_frontier import ladder_check

        return getattr(ladder_check, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
