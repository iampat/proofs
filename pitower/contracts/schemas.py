"""Strict Pydantic v2 contract schemas for inter-worker immutable JSON/JSONL exchange.

Directory ownership rules:
- Coordinator owns `contracts/` schemas, `README.md`, `Makefile`.
- `@witness-evolver` writes candidate JSON records into `contracts/candidates/<candidate_id>.json`.
- `@redteam-critic` writes verdict JSON records into `contracts/verdicts/<candidate_id>.json`.
- `@lean-formalizer` writes Lean certificate records into `contracts/lean_results/<result_id>.json`.
- `@obstruction-curator` appends JSONL records to `curriculum_memory/obstruction_log.jsonl`.
"""

from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Literal

from pydantic import BaseModel, Field, field_validator

REPO_ROOT = Path(__file__).resolve().parent.parent
CONTRACTS_DIR = REPO_ROOT / "contracts"
CANDIDATES_DIR = CONTRACTS_DIR / "candidates"
VERDICTS_DIR = CONTRACTS_DIR / "verdicts"
LEAN_RESULTS_DIR = CONTRACTS_DIR / "lean_results"
SCHEMAS_DIR = CONTRACTS_DIR / "schemas"

TrackType = Literal[
    "A_auxiliary_squeeze",
    "B_algebraic_independence",
    "C_sublinear_fractional",
]

TargetType = Literal[
    "tet2_pi",
    "tet3_pi",
    "tet4_pi",
    "consecutive_exclusion",
    "schanuel_tet4",
    "general_tetration",
]

VerdictStatus = Literal[
    "REDTEAM_PASSED",
    "REJECTED_MISSING_PI_IDENTITY",
    "REJECTED_INTERVAL_FAILURE",
    "REJECTED_ZERO_ESTIMATE",
    "REJECTED_MALFORMED",
]

FailureCategory = Literal[
    "MISSING_PI_IDENTITY",
    "ASYMPTOTIC_SQUEEZE_FAILURE",
    "ZERO_ESTIMATE_FAILURE",
    "INTERVAL_VIOLATION",
    "LEAN_PROOF_BLOCKED",
    "DECOY_SURVIVAL",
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
        description="Name of the identity, e.g. 'euler_period_identity', 'euler_identity', or 'none'."
    )
    analytic_expression: str = Field(
        description="Human-readable defining identity, e.g. 'exp(i*pi) = -1' or 'exp(2*i*pi) = 1'."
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
    """An intermediate inequality or non-zero claim to be audited at 500-digit interval arithmetic."""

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
    """Immutable candidate witness or reduction record emitted by @witness-evolver."""

    schema_version: str = "1.0"
    candidate_id: str
    rung: int = Field(ge=1, le=4)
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
    auxiliary_expression: str | None = None
    parameters: dict[str, Any] = Field(default_factory=dict)
    fitness: FitnessMetrics
    proof_sketch_steps: list[str] = Field(default_factory=list)
    inequalities: list[InequalityCheckSpec] = Field(default_factory=list)
    lean_statement_hint: str | None = None
    decoy_test_hook: dict[str, Any] = Field(
        default_factory=dict,
        description=(
            "Machine-checkable specification for decoy-base substitution. Supports keys like "
            "'claim_type' ('non_integer_tet2'|'non_integer_tet3'|'non_integer_tet4'|'conditional_reduction'|'consecutive_exclusion'), "
            "'explicit_pi_residual_expr' (e.g. 'exp(I*x) + 1'), 'residual_tolerance', "
            "'uses_only_transcendence', 'step_depends_on_euler_period', 'symbolic_vanishing_expr'."
        ),
    )


class DecoyTestOutcome(BaseModel):
    """Result of substituting a single fake-pi decoy constant into a candidate."""

    decoy_name: str
    decoy_family: Literal[
        "T_power_T_eq_2",
        "third_super_root",
        "fourth_super_root",
        "near_pi_fourth_super_root",
    ]
    decoy_value_approx: str
    target_integer_N: int | None = None
    euler_residual_abs: str = Field(description="|exp(i*alpha) + 1| at the decoy alpha.")
    proof_broke_on_decoy: bool
    reason: str


class IntervalAuditOutcome(BaseModel):
    """Result of 500-digit mpmath.iv interval arithmetic auditing."""

    precision_dps: int = 500
    all_passed: bool
    checks_run: int
    failures: list[dict[str, Any]] = Field(default_factory=list)
    summary: str = ""


class RedteamVerdict(BaseModel):
    """Deterministic falsification verdict emitted by @redteam-critic."""

    schema_version: str = "1.0"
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
    """Formal verification certificate emitted by @lean-formalizer."""

    schema_version: str = "1.0"
    result_id: str
    candidate_id: str | None = None
    rung: int = Field(ge=1, le=4)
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

    schema_version: str = "1.0"
    entry_id: str
    candidate_id: str
    rung: int = Field(ge=1, le=4)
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
    rung: int = Field(ge=1, le=4)
    module_path: str
    theorem_name: str
    statement_summary: str
    unconditional: bool
    hypotheses: list[str] = Field(default_factory=list)
    verified_at: str = Field(default_factory=utc_now_iso)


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
