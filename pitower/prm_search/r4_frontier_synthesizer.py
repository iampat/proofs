"""Deterministic Cross-Track Round 4 Pareto Aggregator & Frontier Synthesizer (< 2s).

Discovers, validates, and synthesizes:
  1. All `contracts/lean_results/r4_*.json` formal verification certificates via
     `contracts.schemas.LeanResult` (verifying `status == "LEAN_PROVED"`,
     `lake_build_ok`, `zero_sorry_verified`, and on-disk module existence).
  2. All `contracts/irrationality/r4_*.json` CMF, hypergeometric, and period-measure
     frontier reports (auditing all certified `[lo, hi]` interval enclosures for
     `lo <= hi` and tight width, extracting `(sigma, tau, mu_hat, v2_over_n, v3_over_n)`
     trajectories, and computing the Pareto frontier per target constant).
  3. All 9 O3 decoy-tested tower invariants from `mahler_functional_probe` and
     `double_lock_coupling_probe` against the 23 `redteam_filter` super-root decoys.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import time
from typing import Any

from contracts.schemas import IRRATIONALITY_DIR, LEAN_RESULTS_DIR, REPO_ROOT, LeanResult
from prm_search.double_lock_coupling_probe import evaluate_double_lock_candidates_against_decoys
from prm_search.mahler_functional_probe import evaluate_candidate_invariants_against_decoys

MAX_ALLOWED_INTERVAL_WIDTH = 1e-6


@dataclass(frozen=True)
class LeanCertificateSummary:
    """Validated summary of one `contracts/lean_results/r4_*.json` certificate."""

    file_name: str
    result_id: str
    rung: int
    module_path: str
    module_exists_on_disk: bool
    status: str
    lake_build_ok: bool
    zero_sorry_verified: bool
    unconditional: bool
    theorem_count: int
    theorem_names: tuple[str, ...]


@dataclass(frozen=True)
class IntervalEnclosureCheck:
    """Validation result for a 2-element `[lo, hi]` certified interval in an r4 report."""

    report_file: str
    json_path: str
    lo_str: str
    hi_str: str
    width: float
    is_valid_order: bool
    within_tolerance: bool


@dataclass(frozen=True)
class PeriodTrajectoryPoint:
    """Extracted `(sigma, tau, mu_hat)` trajectory entry from an `r4_*.json` period report."""

    report_file: str
    family_id: str
    target_constant: str
    is_conditional_projection: bool
    sigma: float | None
    tau: float | None
    mu_hat: float | None
    v2_over_n: float | None
    v3_over_n: float | None


@dataclass(frozen=True)
class O3TowerDecoySummary:
    """Aggregated O3 super-root decoy falsification summary across Wave 1 & Wave 2 probes."""

    total_invariants_tested: int
    killed_by_o3_or_barrier_count: int
    surviving_23_decoys_count: int
    surviving_invariant_ids: tuple[str, ...]
    killed_invariant_ids: tuple[str, ...]
    all_killed_have_neg_inf_reward: bool
    all_survivors_couple_euler_and_order: bool


@dataclass(frozen=True)
class Round4FrontierSynthesisReport:
    """Complete deterministic cross-track Pareto & verification synthesis for Round 4."""

    elapsed_seconds: float
    lean_certificates_count: int
    lean_total_theorems_proved: int
    lean_all_valid_and_zero_sorry: bool
    lean_certificates: tuple[LeanCertificateSummary, ...]
    irrationality_reports_count: int
    irrationality_report_files: tuple[str, ...]
    intervals_checked_count: int
    max_interval_width: float
    all_intervals_valid: bool
    interval_checks: tuple[IntervalEnclosureCheck, ...]
    trajectory_points_count: int
    pareto_best_by_target: dict[str, dict[str, Any]]
    o3_tower_decoy_summary: O3TowerDecoySummary


def _expand_module_paths(module_path: str) -> tuple[str, ...]:
    """Expand brace or comma-grouped module_path strings like 'dir/{A,B}.lean'."""
    if "{" in module_path and "}" in module_path:
        pre, rest = module_path.split("{", 1)
        mid, post = rest.split("}", 1)
        return tuple(f"{pre}{part.strip()}{post}" for part in mid.split(",") if part.strip())
    if "," in module_path:
        return tuple(part.strip() for part in module_path.split(",") if part.strip())
    return (module_path.strip(),)


def discover_and_validate_r4_lean_results(
    lean_dir: Path = LEAN_RESULTS_DIR,
    repo_root: Path = REPO_ROOT,
) -> tuple[LeanCertificateSummary, ...]:
    """Discover and validate all `r4_*.json` certificates in `contracts/lean_results/`."""
    if not lean_dir.exists():
        return ()

    summaries: list[LeanCertificateSummary] = []
    for path in sorted(lean_dir.glob("r4_*.json")):
        raw = json.loads(path.read_text(encoding="utf-8"))
        cert = LeanResult.model_validate(raw)
        expanded = _expand_module_paths(cert.module_path)
        all_exist = bool(expanded) and all((repo_root / rel).exists() for rel in expanded)
        summaries.append(
            LeanCertificateSummary(
                file_name=path.name,
                result_id=cert.result_id,
                rung=cert.rung,
                module_path=cert.module_path,
                module_exists_on_disk=all_exist,
                status=cert.status,
                lake_build_ok=cert.lake_build_ok,
                zero_sorry_verified=cert.zero_sorry_verified,
                unconditional=(len(cert.explicit_hypotheses) == 0),
                theorem_count=len(cert.theorem_names),
                theorem_names=tuple(cert.theorem_names),
            )
        )
    return tuple(summaries)


def _collect_intervals_recursive(
    obj: Any,
    report_file: str,
    prefix: str,
    out: list[IntervalEnclosureCheck],
    max_tol: float = MAX_ALLOWED_INTERVAL_WIDTH,
) -> None:
    """Recursively find and validate `[lo, hi]` interval fields ending with `_interval`."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            sub_path = f"{prefix}.{k}" if prefix else k
            if (
                k.endswith("_interval")
                and isinstance(v, list)
                and len(v) == 2
                and all(isinstance(x, (str, int, float)) for x in v)
            ):
                lo_s, hi_s = str(v[0]), str(v[1])
                try:
                    lo_f = float(lo_s)
                    hi_f = float(hi_s)
                    width = hi_f - lo_f
                    valid_order = bool(lo_f <= hi_f + 1e-18)
                    within_tol = bool(valid_order and abs(width) <= max_tol)
                except ValueError:
                    width = float("inf")
                    valid_order = False
                    within_tol = False
                out.append(
                    IntervalEnclosureCheck(
                        report_file=report_file,
                        json_path=sub_path,
                        lo_str=lo_s,
                        hi_str=hi_s,
                        width=max(0.0, width) if math.isfinite(width) else width,
                        is_valid_order=valid_order,
                        within_tolerance=within_tol,
                    )
                )
            else:
                _collect_intervals_recursive(v, report_file, sub_path, out, max_tol=max_tol)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _collect_intervals_recursive(item, report_file, f"{prefix}[{idx}]", out, max_tol=max_tol)


def _as_optional_float(val: Any) -> float | None:
    if val is None or isinstance(val, bool):
        return None
    try:
        f = float(val)
        return f if math.isfinite(f) else None
    except (TypeError, ValueError):
        return None


def _extract_trajectories_from_report(
    raw: dict[str, Any],
    report_file: str,
) -> list[PeriodTrajectoryPoint]:
    """Extract period trajectory records from any `contracts/irrationality/r4_*.json` schema."""
    pts: list[PeriodTrajectoryPoint] = []

    # Case 1: `families` list (e.g. r4_catalan_l2_frontier.json or r4_odd_zeta_frontier.json)
    families = raw.get("families")
    if isinstance(families, list):
        for fam in families:
            if not isinstance(fam, dict):
                continue
            fam_id = str(fam.get("family_id") or fam.get("name") or "unknown_family")
            target = str(fam.get("target_constant") or raw.get("target_constant") or "unknown")
            sigma = _as_optional_float(fam.get("asymptotic_sigma") or fam.get("sigma"))
            tau = _as_optional_float(fam.get("asymptotic_tau") or fam.get("tau"))
            mu_hat = _as_optional_float(fam.get("asymptotic_mu_hat") or fam.get("mu_hat"))
            snaps = fam.get("snapshots")
            v2_n: float | None = None
            v3_n: float | None = None
            if isinstance(snaps, list) and snaps and isinstance(snaps[-1], dict):
                last = snaps[-1]
                v2_n = _as_optional_float(last.get("v2_over_n"))
                v3_n = _as_optional_float(last.get("v3_over_n"))
                if sigma is None:
                    sigma = _as_optional_float(last.get("sigma_empirical") or last.get("sigma"))
                if tau is None:
                    tau = _as_optional_float(last.get("tau_empirical") or last.get("tau"))
                if mu_hat is None:
                    mu_hat = _as_optional_float(last.get("mu_hat_empirical") or last.get("mu_hat"))
            pts.append(
                PeriodTrajectoryPoint(
                    report_file=report_file,
                    family_id=fam_id,
                    target_constant=target,
                    is_conditional_projection=False,
                    sigma=sigma,
                    tau=tau,
                    mu_hat=mu_hat,
                    v2_over_n=v2_n,
                    v3_over_n=v3_n,
                )
            )

    # Case 2: `creative_telescoping_3f2_loci` list
    loci = raw.get("creative_telescoping_3f2_loci")
    if isinstance(loci, list):
        for loc in loci:
            if not isinstance(loc, dict):
                continue
            tmpl = str(loc.get("hypergeometric_template") or "3F2_locus")
            target = str(loc.get("target_family") or "unknown")
            uncond = loc.get("with_radix_penalty_s2_plus_logq")
            if isinstance(uncond, dict):
                pts.append(
                    PeriodTrajectoryPoint(
                        report_file=report_file,
                        family_id=f"{tmpl} [unconditional radix]",
                        target_constant=target,
                        is_conditional_projection=False,
                        sigma=_as_optional_float(uncond.get("sigma")),
                        tau=_as_optional_float(uncond.get("tau")),
                        mu_hat=_as_optional_float(uncond.get("mu_hat")),
                        v2_over_n=None,
                        v3_over_n=None,
                    )
                )
            cond = loc.get("if_coboundary_absorbs_radix_s2")
            if isinstance(cond, dict):
                pts.append(
                    PeriodTrajectoryPoint(
                        report_file=report_file,
                        family_id=f"{tmpl} [if coboundary absorbs radix]",
                        target_constant=target,
                        is_conditional_projection=True,
                        sigma=_as_optional_float(cond.get("sigma")),
                        tau=_as_optional_float(cond.get("tau")),
                        mu_hat=_as_optional_float(cond.get("mu_hat")),
                        v2_over_n=None,
                        v3_over_n=None,
                    )
                )

    # Case 3: `trajectories`, `beam_results`, `benchmarks`, or top-level benchmark record
    for list_key in ("trajectories", "beam_results", "benchmarks", "results", "candidates"):
        items = raw.get(list_key)
        if isinstance(items, list):
            for item in items:
                if not isinstance(item, dict):
                    continue
                fam_id = str(
                    item.get("trajectory_id")
                    or item.get("family_id")
                    or item.get("benchmark_name")
                    or item.get("name")
                    or list_key
                )
                target = str(item.get("target_constant") or item.get("target") or raw.get("target_constant") or "unknown")
                pts.append(
                    PeriodTrajectoryPoint(
                        report_file=report_file,
                        family_id=fam_id,
                        target_constant=target,
                        is_conditional_projection=bool(item.get("is_conditional", False)),
                        sigma=_as_optional_float(item.get("sigma")),
                        tau=_as_optional_float(item.get("tau")),
                        mu_hat=_as_optional_float(
                            item.get("mu_hat") or item.get("certified_upper_bound") or item.get("mu_upper_bound")
                        ),
                        v2_over_n=_as_optional_float(item.get("v2_over_n") or item.get("v2_slope")),
                        v3_over_n=_as_optional_float(item.get("v3_over_n") or item.get("v3_slope")),
                    )
                )

    return pts


def discover_and_audit_r4_irrationality_reports(
    irr_dir: Path = IRRATIONALITY_DIR,
) -> tuple[tuple[str, ...], tuple[IntervalEnclosureCheck, ...], tuple[PeriodTrajectoryPoint, ...]]:
    """Discover and audit all `contracts/irrationality/r4_*.json` files."""
    if not irr_dir.exists():
        return (), (), ()

    files: list[str] = []
    intervals: list[IntervalEnclosureCheck] = []
    trajectories: list[PeriodTrajectoryPoint] = []

    for path in sorted(irr_dir.glob("r4_*.json")):
        files.append(path.name)
        raw = json.loads(path.read_text(encoding="utf-8"))
        _collect_intervals_recursive(raw, path.name, "", intervals)
        if isinstance(raw, dict):
            trajectories.extend(_extract_trajectories_from_report(raw, path.name))

    return tuple(files), tuple(intervals), tuple(trajectories)


def compute_pareto_frontier_by_target(
    trajectories: tuple[PeriodTrajectoryPoint, ...],
) -> dict[str, dict[str, Any]]:
    """Group trajectories by target_constant and select best unconditional and conditional points."""
    by_target: dict[str, dict[str, Any]] = {}
    for pt in trajectories:
        t = pt.target_constant
        entry = by_target.setdefault(
            t,
            {
                "total_trajectories": 0,
                "best_unconditional_mu_hat": None,
                "best_unconditional_family": None,
                "best_unconditional_tau": None,
                "best_conditional_mu_hat": None,
                "best_conditional_family": None,
            },
        )
        entry["total_trajectories"] += 1

        if not pt.is_conditional_projection:
            if pt.tau is not None and (entry["best_unconditional_tau"] is None or pt.tau > entry["best_unconditional_tau"]):
                entry["best_unconditional_tau"] = pt.tau
                if entry["best_unconditional_family"] is None:
                    entry["best_unconditional_family"] = pt.family_id
            if pt.mu_hat is not None and pt.mu_hat > 1.0:
                if entry["best_unconditional_mu_hat"] is None or pt.mu_hat < entry["best_unconditional_mu_hat"]:
                    entry["best_unconditional_mu_hat"] = pt.mu_hat
                    entry["best_unconditional_family"] = pt.family_id
        else:
            if pt.mu_hat is not None and pt.mu_hat > 1.0:
                if entry["best_conditional_mu_hat"] is None or pt.mu_hat < entry["best_conditional_mu_hat"]:
                    entry["best_conditional_mu_hat"] = pt.mu_hat
                    entry["best_conditional_family"] = pt.family_id

    return by_target


def synthesize_o3_tower_decoys() -> O3TowerDecoySummary:
    """Aggregate Wave 1 Mahler/p-adic/holonomy and Wave 2 Double-Lock O3 decoy evaluations."""
    w1 = evaluate_candidate_invariants_against_decoys()
    w2 = evaluate_double_lock_candidates_against_decoys()

    surviving_ids: list[str] = []
    killed_ids: list[str] = []
    all_killed_neg_inf = True
    all_survivors_coupled = True

    for inv in w1:
        if inv.survives_redteam_23:
            surviving_ids.append(inv.invariant_id)
            if not (inv.uses_defining_pi_identity and inv.uses_order_branch_pin):
                all_survivors_coupled = False
        else:
            killed_ids.append(inv.invariant_id)
            if not (math.isinf(inv.prm_step_reward) and inv.prm_step_reward < 0):
                all_killed_neg_inf = False

    for inv2 in w2:
        if inv2.survives_redteam_23:
            surviving_ids.append(inv2.invariant_id)
            if not (inv2.couples_order and inv2.couples_integer_part and inv2.couples_euler_period):
                all_survivors_coupled = False
        else:
            killed_ids.append(inv2.invariant_id)
            if not (math.isinf(inv2.prm_step_reward) and inv2.prm_step_reward < 0):
                all_killed_neg_inf = False

    return O3TowerDecoySummary(
        total_invariants_tested=len(w1) + len(w2),
        killed_by_o3_or_barrier_count=len(killed_ids),
        surviving_23_decoys_count=len(surviving_ids),
        surviving_invariant_ids=tuple(surviving_ids),
        killed_invariant_ids=tuple(killed_ids),
        all_killed_have_neg_inf_reward=all_killed_neg_inf,
        all_survivors_couple_euler_and_order=all_survivors_coupled,
    )


def synthesize_round4_frontier(
    lean_dir: Path = LEAN_RESULTS_DIR,
    irr_dir: Path = IRRATIONALITY_DIR,
    repo_root: Path = REPO_ROOT,
) -> Round4FrontierSynthesisReport:
    """Run the full deterministic Round 4 cross-track Pareto & contract synthesizer (< 2s)."""
    t0 = time.perf_counter()

    lean_certs = discover_and_validate_r4_lean_results(lean_dir=lean_dir, repo_root=repo_root)
    lean_total_thms = sum(c.theorem_count for c in lean_certs)
    lean_all_ok = all(
        c.status == "LEAN_PROVED"
        and c.lake_build_ok
        and c.zero_sorry_verified
        and c.module_exists_on_disk
        for c in lean_certs
    )

    irr_files, interval_checks, trajectories = discover_and_audit_r4_irrationality_reports(irr_dir=irr_dir)
    max_width = max((ic.width for ic in interval_checks), default=0.0)
    all_iv_ok = all(ic.is_valid_order and ic.within_tolerance for ic in interval_checks)
    pareto = compute_pareto_frontier_by_target(trajectories)
    o3_summary = synthesize_o3_tower_decoys()

    elapsed = round(time.perf_counter() - t0, 4)

    return Round4FrontierSynthesisReport(
        elapsed_seconds=elapsed,
        lean_certificates_count=len(lean_certs),
        lean_total_theorems_proved=lean_total_thms,
        lean_all_valid_and_zero_sorry=lean_all_ok,
        lean_certificates=lean_certs,
        irrationality_reports_count=len(irr_files),
        irrationality_report_files=irr_files,
        intervals_checked_count=len(interval_checks),
        max_interval_width=max_width,
        all_intervals_valid=all_iv_ok,
        interval_checks=interval_checks,
        trajectory_points_count=len(trajectories),
        pareto_best_by_target=pareto,
        o3_tower_decoy_summary=o3_summary,
    )


if __name__ == "__main__":
    report = synthesize_round4_frontier()
    print(json.dumps(asdict(report), indent=2))
