"""Strict Pydantic v2 contract schemas for inter-worker immutable JSON/JSONL exchange.

Directory ownership rules (Round 1 + Round 2 backward-compatible):
- Coordinator owns `contracts/` schemas, `README.md`, `Makefile`, `.github/`.
- `@program-evolver` / `@witness-evolver` writes candidate JSON records into `contracts/candidates/<candidate_id>.json`.
- `@redteam-critic-r2` writes verdict JSON records into `contracts/verdicts/<candidate_id>.json`.
- `@lean-numerical` and `@lean-transcendence` write Lean certificate records into `contracts/lean_results/<result_id>.json`.
- `@diophantine-lab` writes Diophantine/PSLQ report JSONs into `contracts/diophantine/<report_id>.json`.
- `@obstruction-curator-r2` appends JSONL records to `curriculum_memory/obstruction_log.jsonl`.
"""

from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Literal

from pydantic import BaseModel, Field, field_validator, model_validator

REPO_ROOT = Path(__file__).resolve().parent.parent
CONTRACTS_DIR = REPO_ROOT / "contracts"
CANDIDATES_DIR = CONTRACTS_DIR / "candidates"
VERDICTS_DIR = CONTRACTS_DIR / "verdicts"
LEAN_RESULTS_DIR = CONTRACTS_DIR / "lean_results"
DIOPHANTINE_DIR = CONTRACTS_DIR / "diophantine"
IRRATIONALITY_DIR = CONTRACTS_DIR / "irrationality"
SCHEMAS_DIR = CONTRACTS_DIR / "schemas"

TrackType = Literal[
    "A_auxiliary_squeeze",
    "B_algebraic_independence",
    "C_sublinear_fractional",
    "V_nesterenko_modular",
]

TargetType = Literal[
    "tet2_pi",
    "tet3_pi",
    "tet4_pi",
    "tet5_pi",
    "consecutive_exclusion",
    "schanuel_tet4",
    "general_tetration",
    "hermite_lindemann",
    "gelfond_schneider",
    "obstruction_meta",
]

VerdictStatus = Literal[
    "REDTEAM_PASSED",
    "REJECTED_MISSING_PI_IDENTITY",
    "REJECTED_AMBIGUOUS_PERIOD_BRANCH",
    "REJECTED_INTERVAL_FAILURE",
    "REJECTED_ZERO_ESTIMATE",
    "REJECTED_SANDBOX_TIMEOUT",
    "REJECTED_MALFORMED",
]

FailureCategory = Literal[
    "MISSING_PI_IDENTITY",
    "AMBIGUOUS_PERIOD_BRANCH",
    "ASYMPTOTIC_SQUEEZE_FAILURE",
    "ZERO_ESTIMATE_FAILURE",
    "INTERVAL_VIOLATION",
    "LEAN_PROOF_BLOCKED",
    "DECOY_SURVIVAL",
    "SANDBOX_TIMEOUT",
    "MODULAR_DECOUPLING",
]


def utc_now_iso() -> str:
    """Return an ISO-8601 UTC timestamp."""
    return datetime.now(timezone.utc).isoformat()


class PiIdentitySpec(BaseModel):
    """Explicit specification of the defining analytic identity of pi invoked by a candidate."""

    uses_pi_identity: bool = Field(
        description="Whether this candidate explicitly invokes a defining analytic identity of pi."
    )
    identity_name: str = Field(
        description="Name of the identity, e.g. 'euler_period_identity', 'euler_identity', 'nesterenko_modular', or 'none'."
    )
    analytic_expression: str = Field(
        description="Human-readable defining identity, e.g. 'exp(i*pi) = -1 ∧ 3 < pi < 4'."
    )
    residual_expr_sympy: str = Field(
        default="",
        description="SymPy expression in variable `x` that vanishes at x=pi (e.g. 'exp(I*x) + 1'). Empty if none.",
    )
    role_in_proof: str = Field(
        description="Exact explanation of where the proof breaks if the defining identity fails."
    )
    required_for_validity: bool = Field(
        default=True,
        description="True if the proof step genuinely depends on residual_expr(x) == 0.",
    )


class InequalityCheckSpec(BaseModel):
    """An intermediate inequality or non-zero claim to be audited at high-precision interval arithmetic."""

    name: str
    lhs_expr: str = Field(
        description="Expression in base `x`, tetrations `tet2, tet3, tet4`, and parameters."
    )
    rhs_expr: str = Field(
        description="Right-hand side expression."
    )
    relation: Literal["<", "<=", ">", ">=", "!="]
    parameter_sweep: dict[str, list[int | float]] = Field(
        default_factory=dict,
        description="Parameter grid to sweep during interval fuzzing.",
    )
    description: str = ""


class FitnessMetrics(BaseModel):
    """Smooth scalar fitness evaluation for evolutionary search."""

    margin: float | None = Field(
        default=None,
        description="log_analytic_upper_bound(A_m) - log_integrality_lower_bound(A_m). None when penalized +inf.",
    )
    log_analytic_upper_bound: float | None = None
    log_integrality_lower_bound: float | None = None
    vanished_identically: bool = False
    is_infinite_penalty: bool = False
    non_vanishing_certificate: str | None = None

    @field_validator("margin", "log_analytic_upper_bound", "log_integrality_lower_bound", mode="before")
    @classmethod
    def _reject_non_finite_json(cls, v: Any) -> Any:
        if isinstance(v, float) and (math.isnan(v) or math.isinf(v)):
            return None
        return v

    def effective_margin(self) -> float:
        """Return +inf when penalized or missing, otherwise finite margin."""
        if self.is_infinite_penalty or self.margin is None:
            return math.inf
        return self.margin


class CandidateRecord(BaseModel):
    """Immutable candidate witness or reduction record emitted by @program-evolver / @witness-evolver."""

    schema_version: str = "1.1"
    candidate_id: str
    rung: int = Field(ge=1, le=12)
    round: int | None = Field(default=None, ge=1, le=10)
    track: TrackType
    target: TargetType
    created_at: str = Field(default_factory=utc_now_iso)
    generation: int = Field(default=0, ge=0)
    parent_id: str | None = None
    title: str
    hypothesis_statement: str
    counter_assumption: str = Field(
        description="Explicit counter-assumption, e.g. 'tetration(pi, 4) = N in Z (tetration(pi, 3)*ln(pi) = ln(N))'."
    )
    pi_identity: PiIdentitySpec
    pi_identity_family: str | None = Field(
        default=None,
        description="Optional classification, e.g. 'euler_period_pinned', 'nesterenko_modular', 'elliptic_agm'.",
    )
    branch_pinning_condition: str | None = Field(
        default=None,
        description="Optional analytic/interval branch pin distinguishing pi from odd multiples (2k+1)*pi, e.g. '3 < x < 4'.",
    )
    synthesized_program_source: str | None = Field(
        default=None,
        description="Optional executable Python/SymPy proof-kernel source synthesized in Round 2 Track III.",
    )
    auxiliary_expression: str | None = None
    parameters: dict[str, Any] = Field(default_factory=dict)
    fitness: FitnessMetrics
    proof_sketch_steps: list[str] = Field(default_factory=list)
    inequalities: list[InequalityCheckSpec] = Field(default_factory=list)
    lean_statement_hint: str | None = None
    decoy_test_hook: dict[str, Any] = Field(
        default_factory=dict,
        description="Machine-checkable specification for decoy-base substitution (including odd-multiple (2k+1)*pi checks).",
    )


class DecoyTestOutcome(BaseModel):
    """Result of substituting a single fake-pi decoy constant into a candidate."""

    decoy_name: str
    decoy_family: Literal[
        "T_power_T_eq_2",
        "third_super_root",
        "fourth_super_root",
        "near_pi_fourth_super_root",
        "ultra_near_pi_fourth_super_root",
        "odd_multiple_pi",
        "algebraic_base",
        "liouville_base",
    ]
    decoy_value_approx: str
    target_integer_N: int | None = None
    euler_residual_abs: str = Field(description="|exp(i*alpha) + 1| at the decoy alpha.")
    proof_broke_on_decoy: bool
    reason: str


class IntervalAuditOutcome(BaseModel):
    """Result of high-precision mpmath.iv interval arithmetic auditing (500 to 2000+ dps)."""

    precision_dps: int = 500
    all_passed: bool
    checks_run: int
    failures: list[dict[str, Any]] = Field(default_factory=list)
    summary: str = ""


class RedteamVerdict(BaseModel):
    """Deterministic falsification verdict emitted by @redteam-critic."""

    schema_version: str = "1.1"
    candidate_id: str
    status: VerdictStatus
    decoy_gate_passed: bool
    decoy_outcomes: list[DecoyTestOutcome] = Field(default_factory=list)
    interval_audit: IntervalAuditOutcome
    failure_mode: str | None = None
    counterexample_trace: str | None = None
    elapsed_seconds: float
    checked_at: str = Field(default_factory=utc_now_iso)


class LeanResult(BaseModel):
    """Formal verification certificate emitted by @lean-numerical / @lean-transcendence."""

    schema_version: str = "1.1"
    result_id: str
    candidate_id: str | None = None
    rung: int = Field(ge=1, le=12)
    module_path: str
    theorem_names: list[str]
    status: Literal["LEAN_PROVED", "LEAN_STAGED", "LEAN_BLOCKED"]
    lake_build_ok: bool
    zero_sorry_verified: bool
    explicit_hypotheses: list[str] = Field(default_factory=list)
    notes: str = ""
    checked_at: str = Field(default_factory=utc_now_iso)


class ObstructionEntry(BaseModel):
    """Append-only obstruction entry stored in curriculum_memory/obstruction_log.jsonl."""

    schema_version: str = "1.1"
    entry_id: str
    candidate_id: str
    rung: int = Field(ge=1, le=12)
    track: TrackType
    failure_category: FailureCategory
    asymptotic_detail: str
    negative_constraint: str
    margin: float | None = None
    recorded_at: str = Field(default_factory=utc_now_iso)

    @field_validator("margin", mode="before")
    @classmethod
    def _clean_margin(cls, v: Any) -> Any:
        if isinstance(v, float) and (math.isnan(v) or math.isinf(v)):
            return None
        return v


class VerifiedLemmaEntry(BaseModel):
    """Index entry for a verified Lean 4 theorem in PiTower/Verified/."""

    lemma_id: str
    rung: int = Field(ge=1, le=12)
    module_path: str
    theorem_name: str
    statement_summary: str
    unconditional: bool
    hypotheses: list[str] = Field(default_factory=list)
    verified_at: str = Field(default_factory=utc_now_iso)


class DiophantineReport(BaseModel):
    """High-precision Diophantine / continued-fraction / PSLQ report emitted by @diophantine-lab."""

    schema_version: str = "1.0"
    report_id: str
    rung: int = Field(default=7, ge=1, le=12)
    experiment_type: Literal[
        "continued_fraction_scan",
        "pslq_relation_bound",
        "prime_power_modular_probe",
    ]
    precision_dps: int = Field(ge=100)
    target_quantity: str
    summary: str
    metrics: dict[str, Any] = Field(default_factory=dict)
    top_convergents: list[dict[str, Any]] = Field(default_factory=dict if False else list)
    certified_norm_lower_bound: str | None = None
    created_at: str = Field(default_factory=utc_now_iso)


class IrrationalityBenchmarkReport(BaseModel):
    """Round 3 Track III certified irrationality-measure benchmark/replication report."""

    schema_version: str = "3.0"
    report_id: str
    deliverable_id: Literal["T3.1", "T3.2a", "T3.3"]
    benchmark_name: str
    name: str | None = None
    target_constant: str = "pi"
    parameters: dict[str, Any] = Field(default_factory=dict)
    exact_forms_verified_up_to_n: int = Field(ge=1)
    padic_denominator_check_passed: bool
    three_term_degeneracy_rejected: bool = True
    saddle_point_exponent_interval: list[str] = Field(min_length=2, max_length=2)
    recurrence_root_exponent_interval: list[str] = Field(min_length=2, max_length=2)
    certified_upper_bound: str
    mu_upper_bound: str | None = None
    published_reference_bound: str
    reproduced_within_tolerance: bool
    precision_dps: int = Field(ge=100)
    notes: str = ""
    created_at: str = Field(default_factory=utc_now_iso)

    @model_validator(mode="after")
    def _populate_cross_audit_aliases(self) -> "IrrationalityBenchmarkReport":
        if self.name is None:
            self.name = self.benchmark_name
        if self.mu_upper_bound is None:
            self.mu_upper_bound = self.certified_upper_bound
        return self


class ComputeLadderRungResult(BaseModel):
    """Two-precision fractional-part verification record for one Track V ladder base."""

    base_label: str
    total_decimal_digits: int = Field(ge=1)
    guard_precision_low_bits: int = Field(ge=32)
    guard_precision_high_bits: int = Field(ge=32)
    frac_prefix_low: str
    frac_prefix_high: str
    prefixes_agree: bool
    non_integer_certified: bool


class ComputeLadderReport(BaseModel):
    """Round 3 Track V (`T5.1`) brute-force precision & two-precision ladder certificate."""

    schema_version: str = "3.0"
    report_id: str
    deliverable_id: Literal["T5.1"] = "T5.1"
    p_star_bits_pi: str
    gap_to_round2_superroot_bits: str
    operand_bytes_pb: str
    scale_ratio_vs_314t_record: str
    rungs: list[ComputeLadderRungResult]
    all_rungs_verified: bool
    created_at: str = Field(default_factory=utc_now_iso)


class DeadlockLogEntry(BaseModel):
    """Protocol 3 Lean Deadlock Breaker tracking entry (`contracts/deadlock_log.jsonl`)."""

    schema_version: str = "3.0"
    entry_id: str
    track: Literal["I", "II", "IV"]
    theorem_name: str
    module_path: str
    started_at: str
    stopped_at: str
    strategies_attempted: list[str] = Field(min_length=1)
    handoff_number_in_track: int = Field(ge=1, le=3)
    delegate_thread_link: str | None = None
    resolution: Literal["compiling_proof", "sublemma_decomposition", "refutation_amendment", "pending"]
    recorded_at: str = Field(default_factory=utc_now_iso)


def _write_json_strict(path: Path, data: dict[str, Any]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n"
    path.write_text(text, encoding="utf-8")
    return path


def save_candidate(record: CandidateRecord, directory: Path | None = None) -> Path:
    target_dir = directory or CANDIDATES_DIR
    return _write_json_strict(target_dir / f"{record.candidate_id}.json", record.model_dump())


def load_candidate(path: Path) -> CandidateRecord:
    return CandidateRecord.model_validate_json(path.read_text(encoding="utf-8"))


def save_verdict(verdict: RedteamVerdict, directory: Path | None = None) -> Path:
    target_dir = directory or VERDICTS_DIR
    return _write_json_strict(target_dir / f"{verdict.candidate_id}.json", verdict.model_dump())


def load_verdict(path: Path) -> RedteamVerdict:
    return RedteamVerdict.model_validate_json(path.read_text(encoding="utf-8"))


def save_lean_result(result: LeanResult, directory: Path | None = None) -> Path:
    target_dir = directory or LEAN_RESULTS_DIR
    return _write_json_strict(target_dir / f"{result.result_id}.json", result.model_dump())


def load_lean_result(path: Path) -> LeanResult:
    return LeanResult.model_validate_json(path.read_text(encoding="utf-8"))


def save_diophantine_report(report: DiophantineReport, directory: Path | None = None) -> Path:
    target_dir = directory or DIOPHANTINE_DIR
    return _write_json_strict(target_dir / f"{report.report_id}.json", report.model_dump())


def load_diophantine_report(path: Path) -> DiophantineReport:
    return DiophantineReport.model_validate_json(path.read_text(encoding="utf-8"))


def append_obstruction(entry: ObstructionEntry, log_path: Path) -> Path:
    log_path.parent.mkdir(parents=True, exist_ok=True)
    line = json.dumps(entry.model_dump(), sort_keys=True, allow_nan=False) + "\n"
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(line)
    return log_path


def load_obstructions(log_path: Path) -> list[ObstructionEntry]:
    if not log_path.exists():
        return []
    entries: list[ObstructionEntry] = []
    for raw in log_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if line:
            entries.append(ObstructionEntry.model_validate_json(line))
    return entries


def export_json_schemas(output_dir: Path | None = None) -> list[Path]:
    """Export JSON Schema files for all contract models."""
    target = output_dir or SCHEMAS_DIR
    target.mkdir(parents=True, exist_ok=True)
    models: dict[str, type[BaseModel]] = {
        "candidate_record.schema.json": CandidateRecord,
        "redteam_verdict.schema.json": RedteamVerdict,
        "lean_result.schema.json": LeanResult,
        "obstruction_entry.schema.json": ObstructionEntry,
        "verified_lemma_entry.schema.json": VerifiedLemmaEntry,
        "diophantine_report.schema.json": DiophantineReport,
    }
    written: list[Path] = []
    for filename, model in models.items():
        path = _write_json_strict(target / filename, model.model_json_schema())
        written.append(path)
    return written


if __name__ == "__main__":
    paths = export_json_schemas()
    for p in paths:
        print(f"Exported schema: {p}")
