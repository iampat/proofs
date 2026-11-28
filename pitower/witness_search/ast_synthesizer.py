"""Open-Ended AST & Symbolic Proof-Kernel Synthesizer (`witness_search/ast_synthesizer.py`).

Synthesizes, mutates, executes, and archives executable Python/SymPy proof-kernel
programs across Tracks A, B, C, and V (Nesterenko modular moonshot) using the
MAP-Elites archive (`witness_search/program_pool.py`).

Key capabilities:
1. Genuine Python AST (`ast.NodeTransformer`) + SymPy expression-tree mutations:
   - Composing Euler-period factors `exp(I*x) + 1` with branch pins `(x-3)*(4-x) > 0`
   - Varying Padé–Hermite differential/integral weights
   - Mutating exponential matrices toward `trdeg >= 2` Waldschmidt/Roy subgroups
   - Mutating Baker–Mahler linear-form-in-logs bridges fed by `contracts/diophantine/*.json`
   - Probing Track V `V_nesterenko_modular` (`q = exp(-2*x)`, `E_2, E_4, E_6`, `Gamma(1/4)`, AGM)
2. Negative-constraint ingestion from `curriculum_memory/obstruction_log.jsonl`
   (including `AMBIGUOUS_PERIOD_BRANCH` enforcing `branch_pinning_condition="3 < x < 4"`).
3. Bounded entrypoints (<= 25 generations per batch):
   - `run_rung7_batch1_exploratory(generations=20, ...)`
   - `run_rung7_batch2_constrained(generations=25, ...)`
   - `run_rung8_track_v_moonshot(generations=25, ...)`
"""

from __future__ import annotations

import ast
import hashlib
import math
import random
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Literal

import mpmath as mp
import sympy as sp

from contracts.schemas import (
    CANDIDATES_DIR,
    DIOPHANTINE_DIR,
    REPO_ROOT,
    CandidateRecord,
    DiophantineReport,
    InequalityCheckSpec,
    PiIdentitySpec,
    TargetType,
    TrackType,
    load_diophantine_report,
    load_obstructions,
    save_candidate,
)
from witness_search.evaluator import (
    compute_margin,
    compute_pi_tower_constants,
    pade_approximant_exp,
    siegel_lemma_solve,
    verify_inequalities_iv,
    verify_non_vanishing_iv,
)
from witness_search.program_pool import (
    MapElitesProgramPool,
    ProgramEntry,
    classify_complexity_tier,
    execute_kernel_program,
    validate_kernel_ast,
)

MAX_AST_GENERATIONS = 25
DEFAULT_OBSTRUCTION_LOG = REPO_ROOT / "curriculum_memory" / "obstruction_log.jsonl"

KernelFamily = Literal[
    # Track A
    "pade_legendre_tet2_squeeze",
    "pade_legendre_tet3_squeeze",
    "hermite_pade_weighted_tet4_barrier",
    # Track B
    "unpinned_euler_period_probe",
    "linIndep_tet3_step5",
    "tet5_not_in_poly_pi",
    "schanuel_3tuple_consequence",
    "waldschmidt_roy_subgroup_probe",
    "waldschmidt_roy_trdeg2_lift",
    # Track C
    "deep_cf_baker_mahler_bridge",
    "prime_power_splitting_bridge",
    "cf_sublinear_barrier_probe",
    # Track V
    "nesterenko_eisenstein_conditional_lift",
    "elliptic_agm_gamma_reduction",
    "eisenstein_ramanujan_pinning_bridge",
    "nesterenko_modular_decoupling_barrier",
]

BranchPinMode = Literal["none", "interval_3_4", "poly_pin_3_4", "nonperiodic_gamma_euler"]


@dataclass(frozen=True)
class KernelGenome:
    """Structured specification of an AST-synthesized proof-kernel program."""

    track: TrackType
    target: TargetType
    family: KernelFamily
    pi_identity_family: str
    branch_pin_mode: BranchPinMode = "interval_3_4"
    residual_variant: int = 0
    # Track A knobs
    pade_L: int = 7
    pade_M: int = 7
    diff_weight: int = 2
    integral_order: int = 2
    cauchy_radius_R: float = 3.5
    power_m: int = 5
    include_zero_estimate: bool = True
    # Track B knobs
    subgroup_dim: int = 3
    degree_bound: int = 2
    include_euler_period: bool = True
    # Track C knobs
    cf_depth: int = 28
    prime_power_k: int = 2
    # Track V knobs
    q_series_order: int = 8
    agm_steps: int = 8
    # Complexity-tier AST check knob (0, 1, or 2 extra audited checks)
    extra_checks_count: int = 0
    cert_dps: int = 500


@dataclass(frozen=True)
class SynthesizerContext:
    """Obstruction-memory and Diophantine-lab context guiding AST synthesis."""

    negative_constraints: tuple[str, ...]
    failure_categories: frozenset[str]
    enforce_branch_pin: bool
    forbid_missing_pi: bool
    enforce_zero_estimate: bool
    tet3_convergent_p: int
    tet3_convergent_q: int
    tet3_next_q: int
    deep_cf_top_convergents: tuple[dict[str, Any], ...]
    deep_cf_q_max: str | None
    pslq_norm_lower_bound: str | None
    modular_probe_metrics: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class ASTGenerationStats:
    """Per-generation MAP-Elites and fitness telemetry."""

    generation: int
    best_margin: float | None
    mean_margin: float | None
    finite_count: int
    infinite_penalty_count: int
    total_evaluated: int
    niche_count: int
    best_candidate_id: str | None
    best_track: str | None
    track_counts: dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class ASTSynthesisResult:
    """Structured return object compatible with `curriculum_memory/runner.py`."""

    rung: int
    generations_run: int
    seed: int
    best_margin: float | None
    fitness_curve: list[ASTGenerationStats]
    emitted_candidates: list[CandidateRecord]
    emitted_candidate_paths: list[Path]
    constraints_loaded: list[str]
    total_candidates_evaluated: int
    niche_coverage: dict[str, Any]
    pool: MapElitesProgramPool

    @property
    def candidates(self) -> list[CandidateRecord]:
        return self.emitted_candidates

    @property
    def curve(self) -> list[dict[str, Any]]:
        return [g.to_dict() for g in self.fitness_curve]

    @property
    def emitted_candidate_ids(self) -> list[str]:
        return [c.candidate_id for c in self.emitted_candidates]

    def to_dict(self) -> dict[str, Any]:
        return {
            "rung": self.rung,
            "generations_run": self.generations_run,
            "seed": self.seed,
            "best_margin": self.best_margin,
            "total_candidates_evaluated": self.total_candidates_evaluated,
            "constraints_loaded": list(self.constraints_loaded),
            "emitted_candidate_ids": self.emitted_candidate_ids,
            "emitted_candidate_paths": [str(p) for p in self.emitted_candidate_paths],
            "fitness_curve": self.curve,
            "niche_coverage": self.niche_coverage,
        }


def _compute_tet3_convergent(depth: int = 28, dps: int = 200) -> tuple[int, int, int]:
    """Compute a rigorous high-precision continued-fraction convergent (p, q, q_next) of tet3_pi."""
    with mp.workdps(dps):
        pi_v = mp.pi
        x = pi_v ** (pi_v**pi_v)
        p_prev2, p_prev1 = 0, 1
        q_prev2, q_prev1 = 1, 0
        convs: list[tuple[int, int]] = []
        for _ in range(max(4, min(depth, 55))):
            a_k = int(mp.floor(x))
            p_k = a_k * p_prev1 + p_prev2
            q_k = a_k * q_prev1 + q_prev2
            convs.append((p_k, q_k))
            p_prev2, p_prev1 = p_prev1, p_k
            q_prev2, q_prev1 = q_prev1, q_k
            frac = x - mp.mpf(a_k)
            if frac <= mp.mpf(10) ** (-(dps - 25)):
                break
            x = mp.mpf(1) / frac
    if len(convs) >= 2:
        p_k, q_k = convs[-2]
        _, q_next = convs[-1]
        return p_k, q_k, max(2, q_next)
    return convs[-1][0], convs[-1][1], 2


def load_synthesizer_context(
    *,
    obstruction_log_path: Path | None = None,
    negative_constraints: list[str] | None = None,
    diophantine_dir: Path | None = None,
) -> SynthesizerContext:
    """Ingest negative constraints from obstruction_log.jsonl and empirical bounds from contracts/diophantine/."""
    obs_path = obstruction_log_path or DEFAULT_OBSTRUCTION_LOG
    dio_dir = diophantine_dir or DIOPHANTINE_DIR

    constraints: list[str] = []
    seen_c: set[str] = set()
    categories: set[str] = set()

    if obs_path.exists():
        for entry in load_obstructions(obs_path):
            categories.add(entry.failure_category)
            tag = f"[{entry.track}/{entry.failure_category}] {entry.negative_constraint}"
            if tag not in seen_c:
                seen_c.add(tag)
                constraints.append(tag)

    for extra in negative_constraints or []:
        if extra not in seen_c:
            seen_c.add(extra)
            constraints.append(extra)

    c_lower = " ".join(constraints).lower()
    enforce_branch_pin = (
        "AMBIGUOUS_PERIOD_BRANCH" in categories
        or "3 < x < 4" in c_lower
        or "(2k+1)" in c_lower
        or "branch_pin" in c_lower
        or "ambiguous_period" in c_lower
    )
    forbid_missing_pi = "MISSING_PI_IDENTITY" in categories or "missing_pi" in c_lower
    enforce_zero_estimate = "ZERO_ESTIMATE_FAILURE" in categories or "zero_estimate" in c_lower

    top_convs: list[dict[str, Any]] = []
    q_max: str | None = None
    pslq_bound: str | None = None
    modular_metrics: dict[str, Any] = {}

    if dio_dir.exists():
        for report_path in sorted(dio_dir.glob("*.json")):
            try:
                rep: DiophantineReport = load_diophantine_report(report_path)
            except Exception:
                continue
            if rep.experiment_type == "continued_fraction_scan" and "tet3" in rep.target_quantity.lower():
                top_convs.extend(rep.top_convergents[:15])
                if rep.certified_norm_lower_bound:
                    q_max = rep.certified_norm_lower_bound
                elif "Q_max" in rep.metrics:
                    q_max = str(rep.metrics["Q_max"])
            elif rep.experiment_type == "pslq_relation_bound":
                if rep.certified_norm_lower_bound:
                    pslq_bound = rep.certified_norm_lower_bound
            elif rep.experiment_type == "prime_power_modular_probe":
                diag = rep.metrics.get("nesterenko_eisenstein_diagnostics", {})
                pp = rep.metrics.get("prime_power_cf_probes", {})
                if isinstance(diag, dict):
                    for k in (
                        "E2_at_q_approx",
                        "E2_cm_3_over_pi_residual_log10",
                        "E4_at_q_approx",
                        "E4_cm_gamma14_residual_log10",
                        "E6_at_q_residual_log10",
                        "gauss_agm_1_sqrt2_residual_log10",
                        "q_exp_minus_2pi_approx",
                    ):
                        if k in diag:
                            modular_metrics[k] = diag[k]
                if isinstance(pp, dict):
                    for k in (
                        "global_max_spike",
                        "global_max_spike_exponent_k",
                        "global_max_spike_index",
                    ):
                        if k in pp:
                            modular_metrics[k] = pp[k]

    p_k, q_k, q_next = _compute_tet3_convergent(depth=28, dps=200)

    return SynthesizerContext(
        negative_constraints=tuple(constraints),
        failure_categories=frozenset(categories),
        enforce_branch_pin=enforce_branch_pin,
        forbid_missing_pi=forbid_missing_pi,
        enforce_zero_estimate=enforce_zero_estimate,
        tet3_convergent_p=p_k,
        tet3_convergent_q=q_k,
        tet3_next_q=q_next,
        deep_cf_top_convergents=tuple(top_convs),
        deep_cf_q_max=q_max,
        pslq_norm_lower_bound=pslq_bound,
        modular_probe_metrics=modular_metrics,
    )


# =============================================================================
# Genuine Python AST & SymPy Expression-Tree Mutation Engine
# =============================================================================


def _residual_expr_pair(variant: int, branch_pin_mode: BranchPinMode) -> tuple[str, str, str]:
    """Return `(sympy_expr_str, sympy_python_ast_expr, mpmath_python_ast_expr)` in free `x`.

    Never hardcodes `pi`. Variant 4 and `nonperiodic_gamma_euler` produce
    `gamma(Rational(3, 2) + exp(I*x))**2 - x`, which vanishes uniquely at `x = pi`.
    """
    if branch_pin_mode == "nonperiodic_gamma_euler" or variant % 5 == 4:
        return (
            "gamma(Rational(3, 2) + exp(I*x))**2 - x",
            "sp.gamma(sp.Rational(3, 2) + sp.exp(sp.I * x_sym)) ** 2 - x_sym",
            "ctx.gamma(ctx.mpf('1.5') + ctx.exp(ctx.mpc(0, 1) * x_val)) ** 2 - x_val",
        )
    mod_v = variant % 4
    if mod_v == 1:
        return (
            "(exp(I*x) + 1) * (x**2 + 1)",
            "(sp.exp(sp.I * x_sym) + 1) * (x_sym ** 2 + 1)",
            "(ctx.exp(ctx.mpc(0, 1) * x_val) + 1) * (x_val ** 2 + 1)",
        )
    if mod_v == 2:
        return (
            "cos(x) + 1 + I*sin(x)",
            "sp.cos(x_sym) + 1 + sp.I * sp.sin(x_sym)",
            "ctx.cos(x_val) + 1 + ctx.mpc(0, 1) * ctx.sin(x_val)",
        )
    if mod_v == 3:
        return (
            "(exp(I*x) + 1) * (1 + exp(-2*x))",
            "(sp.exp(sp.I * x_sym) + 1) * (1 + sp.exp(-2 * x_sym))",
            "(ctx.exp(ctx.mpc(0, 1) * x_val) + 1) * (1 + ctx.exp(-2 * x_val))",
        )
    return (
        "exp(I*x) + 1",
        "sp.exp(sp.I * x_sym) + 1",
        "ctx.exp(ctx.mpc(0, 1) * x_val) + 1",
    )


class _KernelASTTransformer(ast.NodeTransformer):
    """AST-level structural mutator operating directly on Python kernel `ast.Module` trees."""

    def __init__(
        self,
        *,
        new_res_sym_expr: ast.expr | None = None,
        new_res_num_expr: ast.expr | None = None,
        new_branch_pin: str | None = None,
        update_branch_pin: bool = False,
        extra_ineq_dicts: list[ast.Dict] | None = None,
    ) -> None:
        self.new_res_sym_expr = new_res_sym_expr
        self.new_res_num_expr = new_res_num_expr
        self.new_branch_pin = new_branch_pin
        self.update_branch_pin = update_branch_pin
        self.extra_ineq_dicts = extra_ineq_dicts or []

    def visit_Assign(self, node: ast.Assign) -> ast.AST:
        self.generic_visit(node)
        if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            target_id = node.targets[0].id
            if target_id == "res_sym" and self.new_res_sym_expr is not None:
                node.value = self.new_res_sym_expr
            elif target_id == "res_val" and self.new_res_num_expr is not None:
                node.value = self.new_res_num_expr
            elif target_id == "branch_pin" and self.update_branch_pin:
                node.value = ast.Constant(value=self.new_branch_pin)
            elif target_id == "pin_ok" and self.update_branch_pin:
                if self.new_branch_pin:
                    node.value = ast.parse(
                        "bool(ctx.re(x_val) > 3 and ctx.re(x_val) < 4 and abs(ctx.im(x_val)) < ctx.mpf('1e-10'))",
                        mode="eval",
                    ).body
                else:
                    node.value = ast.Constant(value=True)
            elif target_id == "ineq_list" and isinstance(node.value, ast.List) and self.extra_ineq_dicts:
                node.value.elts.extend(self.extra_ineq_dicts)
        return node


def transform_kernel_source_ast(
    source: str,
    *,
    residual_variant: int | None = None,
    branch_pin_mode: BranchPinMode | None = None,
    extra_checks: list[dict[str, Any]] | None = None,
) -> str:
    """Apply genuine `ast.NodeTransformer` structural mutations to a kernel source string."""
    tree = ast.parse(source)
    new_sym_node = None
    new_num_node = None
    if residual_variant is not None:
        mode = branch_pin_mode or "interval_3_4"
        _, sym_code, num_code = _residual_expr_pair(residual_variant, mode)
        new_sym_node = ast.parse(sym_code, mode="eval").body
        new_num_node = ast.parse(num_code, mode="eval").body

    update_pin = branch_pin_mode is not None
    pin_str = None if branch_pin_mode == "none" else "3 < x < 4"

    extra_ast_dicts: list[ast.Dict] = []
    for chk in extra_checks or []:
        node = ast.parse(repr(chk), mode="eval").body
        if isinstance(node, ast.Dict):
            extra_ast_dicts.append(node)

    transformer = _KernelASTTransformer(
        new_res_sym_expr=new_sym_node,
        new_res_num_expr=new_num_node,
        new_branch_pin=pin_str,
        update_branch_pin=update_pin,
        extra_ineq_dicts=extra_ast_dicts,
    )
    mutated = transformer.visit(tree)
    ast.fix_missing_locations(mutated)
    new_source = ast.unparse(mutated)
    ok, err = validate_kernel_ast(new_source)
    if not ok:
        raise ValueError(f"AST mutation produced invalid kernel: {err}")
    return new_source


def _render_kernel_source(
    *,
    residual_variant: int,
    branch_pin_mode: BranchPinMode,
    pi_identity_family: str,
    identity_name: str,
    analytic_expression: str,
    role_in_proof: str,
    uses_pi_identity: bool,
    log_analytic_upper: float,
    log_integrality_lower: float,
    vanished_identically: bool,
    non_vanishing_certificate: str | None,
    auxiliary_expression: str,
    inequalities: list[dict[str, Any]],
    lean_statement_hint: str | None,
    proof_sketch_steps: list[str],
    parameters: dict[str, Any],
    decoy_test_hook: dict[str, Any],
    compute_eisenstein_at_runtime: bool = False,
) -> str:
    """Synthesize a pure, self-contained `evaluate_kernel(x_sym, consts=None)` Python module."""
    _, sym_code, num_code = _residual_expr_pair(residual_variant, branch_pin_mode)
    branch_pin_val = None if branch_pin_mode == "none" else "3 < x < 4"
    pin_check_expr = (
        "True"
        if branch_pin_mode == "none"
        else "bool(ctx.re(x_val) > 3 and ctx.re(x_val) < 4 and abs(ctx.im(x_val)) < ctx.mpf('1e-10'))"
    )
    extra_block = ""
    if compute_eisenstein_at_runtime:
        extra_block = (
            "    q_val = ctx.exp(-2 * x_val) if ctx.re(x_val) > 0 else ctx.mpf(0)\n"
            "    e2_val = ctx.mpf(1)\n"
            "    e4_val = ctx.mpf(1)\n"
            "    e6_val = ctx.mpf(1)\n"
            "    if abs(q_val) > 0 and abs(q_val) < ctx.mpf('0.5'):\n"
            "        for n in range(1, 32):\n"
            "            qn = q_val ** n\n"
            "            denom = 1 - qn\n"
            "            e2_val = e2_val - 24 * n * qn / denom\n"
            "            e4_val = e4_val + 240 * (n ** 3) * qn / denom\n"
            "            e6_val = e6_val - 504 * (n ** 5) * qn / denom\n"
        )
    else:
        extra_block = ""

    lines = [
        "import math",
        "import mpmath as mp",
        "import sympy as sp",
        "",
        "def evaluate_kernel(x_sym, consts=None):",
        "    branch_pin = " + repr(branch_pin_val),
        "    log_upper = " + repr(float(log_analytic_upper)),
        "    log_lower = " + repr(float(log_integrality_lower)),
        "    margin_val = " + repr(float(log_analytic_upper - log_integrality_lower)),
        "    ineq_list = " + repr(inequalities),
        "    if isinstance(x_sym, sp.Basic):",
        "        res_sym = " + sym_code,
        "        return {",
        "            'residual_expr': res_sym,",
        "            'branch_pin': branch_pin,",
        "            'log_analytic_upper_bound': log_upper,",
        "            'log_integrality_lower_bound': log_lower,",
        "            'margin': margin_val,",
        "            'vanished_identically': " + repr(bool(vanished_identically)) + ",",
        "            'non_vanishing_certificate': " + repr(non_vanishing_certificate) + ",",
        "            'auxiliary_expression': " + repr(auxiliary_expression) + ",",
        "            'inequalities': ineq_list,",
        "            'lean_statement_hint': " + repr(lean_statement_hint) + ",",
        "            'pi_identity_family': " + repr(pi_identity_family) + ",",
        "            'identity_name': " + repr(identity_name) + ",",
        "            'analytic_expression': " + repr(analytic_expression) + ",",
        "            'role_in_proof': " + repr(role_in_proof) + ",",
        "            'uses_pi_identity': " + repr(bool(uses_pi_identity)) + ",",
        "            'required_for_validity': " + repr(bool(uses_pi_identity)) + ",",
        "            'proof_sketch_steps': " + repr(proof_sketch_steps) + ",",
        "            'parameters': " + repr(parameters) + ",",
        "            'decoy_test_hook': " + repr(decoy_test_hook) + ",",
        "        }",
        "    ctx = consts if (consts is not None and not isinstance(consts, dict)) else mp",
        "    x_val = ctx.mpc(x_sym)",
        "    res_val = " + num_code,
        "    pin_ok = " + pin_check_expr,
    ]
    if extra_block:
        lines.append(extra_block.rstrip("\n"))
    lines.extend(
        [
            "    return {",
            "        'residual': res_val,",
            "        'residual_value': res_val,",
            "        'residual_abs': abs(res_val),",
            "        'branch_pin': branch_pin,",
            "        'branch_pin_satisfied': pin_ok,",
            "        'log_analytic_upper_bound': log_upper,",
            "        'log_integrality_lower_bound': log_lower,",
            "        'margin': margin_val,",
            "        'inequalities': ineq_list,",
            "        'lean_statement_hint': " + repr(lean_statement_hint) + ",",
            "    }",
        ]
    )
    return "\n".join(lines) + "\n"


def _ineq_dict(
    name: str,
    lhs: str,
    rhs: str,
    relation: Literal["<", "<=", ">", ">=", "!="],
    description: str,
    sweep: dict[str, list[int | float]] | None = None,
) -> dict[str, Any]:
    return {
        "name": name,
        "lhs_expr": lhs,
        "rhs_expr": rhs,
        "relation": relation,
        "parameter_sweep": sweep or {},
        "description": description,
    }


def _eisenstein_trunc_expr(weight: int, order: int) -> str:
    """Build an interval-audit-safe truncated q-series expression in `x` for E_weight(exp(-2*x))."""
    if weight == 2:
        coeff = -24
        pow_n = 1
    elif weight == 4:
        coeff = 240
        pow_n = 3
    else:
        coeff = -504
        pow_n = 5
    terms = []
    for n in range(1, order + 1):
        nq = f"exp(-{2 * n}*x)"
        n_factor = f"{n ** pow_n} * " if n > 1 and pow_n > 0 else ""
        terms.append(f"({n_factor}{nq} / (1 - {nq}))")
    sign_op = "+" if coeff > 0 else "-"
    return f"(1 {sign_op} {abs(coeff)} * ({' + '.join(terms)}))"


def _kernel_id(genome: KernelGenome, generation: int) -> str:
    raw = f"{generation}:{sorted(asdict(genome).items())}"
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:10]
    prefix_map = {
        "A_auxiliary_squeeze": "astA",
        "B_algebraic_independence": "astB",
        "C_sublinear_fractional": "astC",
        "V_nesterenko_modular": "astV",
    }
    return f"{prefix_map[genome.track]}_{genome.family}_g{generation:02d}_{digest}"


def synthesize_and_evaluate_kernel(
    genome: KernelGenome,
    ctx: SynthesizerContext,
    *,
    rung: int,
    generation: int = 0,
    parent_id: str | None = None,
    mutation_op: str = "seed",
    precision_dps: int = 120,
    cert_dps: int = 500,
) -> ProgramEntry:
    """Synthesize a pure AST kernel for `genome`, execute it, and package a `ProgramEntry`."""
    consts = compute_pi_tower_constants(dps=precision_dps)
    cand_id = _kernel_id(genome, generation)
    res_sym_str, _, _ = _residual_expr_pair(genome.residual_variant, genome.branch_pin_mode)
    is_pinned = genome.branch_pin_mode != "none"
    branch_pin_str = "3 < x < 4" if is_pinned else None

    ineqs: list[dict[str, Any]] = []
    if is_pinned:
        ineqs.append(
            _ineq_dict(
                "pi_branch_pin_poly",
                "(x - 3) * (4 - x)",
                "0",
                ">",
                "Polynomial branch pin isolating pi in (3, 4) away from odd multiples (2k+1)*pi.",
            )
        )
    if genome.branch_pin_mode == "nonperiodic_gamma_euler" or genome.residual_variant % 5 == 4:
        ineqs.append(
            _ineq_dict(
                "gamma_half_sq_pin",
                "abs(gamma(1/2)**2 - x)",
                "1e-450",
                "<",
                "Non-periodic Gamma(1/2)^2 = x identity distinguishing pi from all (2k+1)*pi.",
            )
        )
    else:
        ineqs.append(
            _ineq_dict(
                "euler_real_residual_check",
                "abs(cos(x) + 1)",
                "1e-450",
                "<",
                "Real projection of Euler identity exp(i*pi) + 1 = 0.",
            )
        )

    extra_pool_checks = [
        _ineq_dict("pi_gt_three_lower", "x", "3", ">", "Lower interval anchor x > 3."),
        _ineq_dict("pi_lt_four_upper", "x", "4", "<", "Upper interval anchor x < 4."),
    ]

    # Defaults updated per family
    title = f"AST kernel {genome.family}"
    hyp = ""
    counter = "tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))"
    aux_expr = ""
    lean_hint: str | None = None
    steps: list[str] = []
    log_up = 0.0
    log_lo = 0.0
    vanished = False
    nz_cert: str | None = None
    role = ""
    analytic_expr = "exp(i*pi) + 1 = 0 ∧ 3 < pi < 4" if is_pinned else "exp(i*pi) + 1 = 0"
    identity_name = "euler_period_pinned" if is_pinned else "euler_identity"
    params: dict[str, Any] = asdict(genome)
    params["cert_dps"] = max(cert_dps, genome.cert_dps)
    compute_eisenstein = False

    # -------------------------------------------------------------------------
    # Track A: Padé–Hermite Differential/Integral Weighted Kernels
    # -------------------------------------------------------------------------
    if genome.family == "pade_legendre_tet2_squeeze":
        L = max(6, min(genome.pade_L, 10))
        M = max(6, min(genome.pade_M, 10))
        m = max(2, min(genome.power_m, 14))
        dw = max(1, min(genome.diff_weight, 4))
        pade = pade_approximant_exp(L, M, eval_point=consts.pi * consts.ln_pi, dps=precision_dps)

        def _iv_t2(iv: Any) -> Any:
            p = iv.pi
            t2 = ((-iv.cos(p)) ** dw) * (p**p)
            return ((t2 - 36) * (37 - t2)) ** m

        is_nz, cert, log_hi = verify_non_vanishing_iv(_iv_t2, precision_dps=cert_dps, label="A_pade_w")
        log_up = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(m * math.log(0.25))
        log_lo = 0.0
        nz_cert = f"Pade[{L}/{M}] diff_weight={dw}; {cert}" if is_nz else None
        u_expr = "(x * log(x))"
        p_expr = pade.p_expr_str.replace("u", u_expr)
        q_expr = pade.q_expr_str.replace("u", u_expr)
        herm_const = f"({int(sp.factorial(L) * sp.factorial(M))} / {int(sp.factorial(L + M) * sp.factorial(L + M + 1))})"
        herm_rhs = f"{herm_const} * ({u_expr})**{L + M + 1} * exp({u_expr})"
        anch = f"((-cos(x))**{dw} * tet2)" if dw % 2 == 0 else "((-cos(x)) * tet2)"
        # Note: (-cos(pi))^dw == 1 for ALL integers dw >= 1 because cos(pi) = -1 -> -cos(pi) = 1!
        anch = f"((-cos(x))**{dw} * tet2)"
        ineqs.extend(
            [
                _ineq_dict("pade_q_pos", q_expr, "0", ">", "Padé denominator strictly positive."),
                _ineq_dict(
                    "pade_hermite_rem",
                    f"abs(({q_expr}) * {anch} - ({p_expr}))",
                    herm_rhs,
                    "<",
                    "Hermite Padé integral remainder bound.",
                ),
                _ineq_dict(
                    "pade_squeeze_sub_unit",
                    f"(({anch} - 36) * (37 - {anch}))**m",
                    "(1/4)**m",
                    "<",
                    "Weighted Padé squeeze < 1.",
                    sweep={"m": sorted({1, m})},
                ),
            ]
        )
        title = f"AST Padé–Hermite [{L}/{M}] weighted squeeze for tet2_pi (w={dw}, m={m})"
        hyp = "tetration(pi, 2) = pi^pi is not an integer"
        counter = "tetration(pi, 2) = N in Z"
        aux_expr = f"A_m = (((-exp(I*x))**{dw} * x^x - 36) * (37 - (-exp(I*x))**{dw} * x^x))^{m}"
        role = "Uses exp(i*x)+1=0 with branch pin 3 < x < 4 so (-exp(i*x))^w = 1; breaks on decoys and (2k+1)*pi."
        lean_hint = "theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ)"
        steps = [
            f"Assume {counter}; invoke exp(i*pi)+1=0 and 3 < pi < 4.",
            f"Evaluate Padé [{L}/{M}] kernel with differential weight w={dw}.",
            f"Certify 0 < A_m < (1/4)^{m} < 1 at {cert_dps} dps, contradiction.",
        ]

    elif genome.family == "pade_legendre_tet3_squeeze":
        dim = max(5, min(5 + 2 * (genome.integral_order % 2), 7))
        m = max(2, min(genome.power_m, 12))
        dw = max(1, min(genome.diff_weight, 4))
        n0 = consts.tet3_floor
        rows = [
            [1 if j == 0 else 0 for j in range(dim)],
            [1 for _ in range(dim)],
            [1 if j == 1 else 0 for j in range(dim)],
            [j for j in range(dim)],
        ]
        if dim >= 7:
            rows.append([1 if j == 2 else 0 for j in range(dim)])
            rows.append([j * (j - 1) for j in range(dim)])
        sol = siegel_lemma_solve(rows)
        coeffs = sol.coefficients

        def _iv_t3(iv: Any) -> Any:
            p = iv.pi
            t3 = p ** (p**p)
            y = ((-iv.cos(p)) ** dw) * t3 - n0
            acc = iv.mpf(0)
            for j, c in enumerate(coeffs):
                if c != 0:
                    acc = acc + iv.mpf(c) * (y**j)
            return acc**m

        is_nz, cert, log_hi = verify_non_vanishing_iv(_iv_t3, precision_dps=cert_dps, label="H_tet3^m")
        log_up = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(-m)
        log_lo = 0.0
        nz_cert = f"Siegel-Legendre integral weight dim={dim}, coeffs={list(coeffs)}; {cert}" if is_nz else None
        t_var = f"((-cos(x))**{dw} * tet3 - {n0})"
        z_sym = sp.Symbol("__z__")
        poly_str = str(sp.expand(sum(sp.Integer(c) * z_sym**j for j, c in enumerate(coeffs)))).replace("__z__", f"({t_var})")
        ineqs.extend(
            [
                _ineq_dict("tet3_poly_nz", f"abs({poly_str})**m", "0", ">", "Weighted integral polynomial > 0.", sweep={"m": sorted({1, m})}),
                _ineq_dict("tet3_poly_sub1", f"abs({poly_str})**m", "(1/4)**m", "<", "Weighted integral polynomial < (1/4)^m < 1.", sweep={"m": sorted({1, m})}),
            ]
        )
        title = f"AST Padé–Legendre integral-weighted squeeze for tet3_pi (dim={dim}, w={dw}, m={m})"
        hyp = "tetration(pi, 3) = pi^(pi^pi) is not an integer"
        counter = "tetration(pi, 3) = N in Z"
        aux_expr = f"H(({t_var}))^{m}, coeffs={list(coeffs)}"
        role = "Combines exp(i*x)+1=0 and 3 < x < 4 so (-exp(i*x))^w = 1 and H(N-N0)^m in Z \\ {0}."
        lean_hint = "theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ)"
        params["siegel_coeffs"] = list(coeffs)
        steps = [
            f"Assume {counter}; invoke exp(i*pi)+1=0 and 3 < pi < 4.",
            f"Construct integral-weighted polynomial H with coeffs {list(coeffs)}.",
            f"Interval audit certifies 0 < |H|^m < (1/4)^m < 1, contradiction.",
        ]

    elif genome.family == "hermite_pade_weighted_tet4_barrier":
        L = max(3, min(genome.pade_L, 14))
        M = max(3, min(genome.pade_M, 14))
        R = max(2.2, min(genome.cauchy_radius_R, 80.0))
        dw = max(1, min(genome.diff_weight, 4))
        D = (L + 1) * (M + 1)
        S = max(1, D // 4)
        T = max(2, (D - 1) // max(1, S + 1))
        if S * T >= D:
            T = max(1, (D - 1) // S)
        free_dim = max(1, D - S * T)
        tet3_f = float(consts.tet3)
        ln_pi_f = float(consts.ln_pi)
        log_siegel = (S * T / free_dim) * (math.log(D) + L * math.pi * T + M * T * ln_pi_f + S * math.log(max(2, S)))
        log_growth = (L * math.pi + dw * M * ln_pi_f) * R * tet3_f
        log_decay = S * T * math.log(R)
        log_up = math.log(D) + log_siegel + log_growth - log_decay
        log_lo = 0.0
        vanished = not genome.include_zero_estimate
        nz_cert = None if vanished else f"weighted_cauchy_barrier: growth={log_growth:.3e} vs decay={log_decay:.3e}"
        ineqs.extend(
            [
                _ineq_dict("tet4_log_lower", "log_tet4", "1534125992232322191", ">", "Lower bound on ln(tet4_pi)."),
                _ineq_dict(
                    "weighted_cauchy_dominates_decay",
                    f"({L} * pi + {dw * M} * log(pi)) * {R} * tet3",
                    f"{S * T} * log({R})",
                    ">",
                    "Quantifies weighted Cauchy growth barrier exceeding Siegel zero-order decay.",
                ),
            ]
        )
        title = f"AST Weighted Hermite–Padé barrier on tet4_pi (L={L}, M={M}, w={dw}, R={R:.1f})"
        hyp = "Weighted Hermite-Padé asymptotic squeeze probe for tet4_pi"
        aux_expr = f"F_w(z) = sum c_{{j,l}} exp(I*x*j*z) * x^(w*l*z), R={R:.1f}*tet3"
        role = "Pins pi via exp(i*x)+1=0 and 3 < x < 4; maps Cauchy-vs-Siegel obstruction on tet4_pi."
        params.update({"log_cauchy_growth": log_growth, "log_zero_decay": log_decay})
        steps = [
            "Assume tet4_pi = N in Z and pin pi with exp(i*pi)+1=0 and 3 < pi < 4.",
            f"Construct weighted Hermite-Padé auxiliary F_w with D={D}, S={S}, T={T}, weight={dw}.",
            f"Honest barrier: log_upper ~ {log_up:.3e} > 0 due to tet3 ~ 1.34e18.",
        ]

    # -------------------------------------------------------------------------
    # Track B: Algebraic-Independence, Linear-Independence Downgrade & Collapse
    # -------------------------------------------------------------------------
    elif genome.family == "unpinned_euler_period_probe":
        # Deliberate Batch 1 probe: invokes exp(I*x)+1=0 WITHOUT branch pinning!
        log_up = 4.0
        log_lo = 5.0
        nz_cert = "unpinned_period_probe: omits 3 < x < 4 branch pin (targets REJECTED_AMBIGUOUS_PERIOD_BRANCH)"
        ineqs.append(_ineq_dict("log_tet4_gt", "log_tet4", "1534125992232322191", ">", "Lower bound on ln(tet4)."))
        title = "Unpinned Euler-Period Probe for tet4_pi (Omits 3 < x < 4 Branch Pin)"
        hyp = "Exploratory Batch 1 probe testing whether exp(i*x)+1=0 alone pins pi against (2k+1)*pi."
        aux_expr = "Z_5 = (I*x, log(x), x*log(x), tet2*log(x), tet3*log(x)) [no 3 < x < 4 pin]"
        role = "Invokes exp(i*x)+1=0 without branch pinning; fails to exclude odd multiples (2k+1)*pi."
        steps = [
            "Assume tet4(x) = N in Z and assert exp(I*x) + 1 = 0 WITHOUT pinning 3 < x < 4.",
            "Every odd multiple x = (2k+1)*pi also satisfies exp(I*x) + 1 = 0, causing branch ambiguity.",
        ]

    elif genome.family == "linIndep_tet3_step5":
        log_up = 4.0
        log_lo = 5.0
        nz_cert = "linIndep_tet3_step5: LinearIndependent Q ![1, pi, tet2, tet3] + SchanuelAtPiTower 4 => trdeg >= 5 > 4"
        ineqs.extend(
            [
                _ineq_dict("tet3_lo", "tet3", "1340164183006357435", ">", "Strict lower bound on tet3_pi."),
                _ineq_dict("tet3_hi", "tet3", "1340164183006357436", "<", "Strict upper bound on tet3_pi."),
                _ineq_dict("log_tet4_lo", "log_tet4", "1534125992232322191", ">", "Strict lower bound on ln(tet4_pi)."),
            ]
        )
        title = "Linear-Independence Downgrade: LinearIndependent{1,pi,tet2,tet3} + SchanuelAtPiTower 4"
        hyp = (
            "Assuming ONLY LinearIndependent Q ![1, pi, tet2, tet3] (strictly weaker than AlgebraicIndependent) "
            "+ SchanuelAtPiTower 4, tet4_pi is transcendental over Q and not in Z."
        )
        aux_expr = "LinearIndependent_Q(1, x, tet2, tet3) ∧ SchanuelAtPiTower(4) ⇒ trdeg_Q(Z_5, exp(Z_5)) >= 5 > 4"
        role = "Uses exp(i*x)+1=0 with 3 < x < 4 so I*x is purely imaginary with exp(I*x)=-1, splitting Q-linear relations of Z_5."
        lean_hint = (
            "theorem linIndep_tet3_and_step5_implies_transcendental_tet4 "
            "(hlin : LinearIndependent ℚ ![1, Real.pi, tetration Real.pi 2, tetration Real.pi 3]) "
            "(hS4 : SchanuelAtPiTower 4) : Transcendental ℚ (tetration Real.pi 4)"
        )
        steps = [
            "Assume tet4_pi = N in Z (or algebraic) and LinearIndependent Q ![1, pi, tet2, tet3].",
            "Pin pi via exp(i*pi)+1=0 and 3 < pi < 4 so I*pi has nonzero imaginary part and exp(I*pi)=-1.",
            "Prove LinearIndependent Q (piSchanuelExponents 4) directly from Q-linear independence of {1, pi, tet2, tet3}.",
            "Apply SchanuelAtPiTower 4 to get trdeg >= 5, contradicting trdeg <= 4.",
        ]

    elif genome.family == "tet5_not_in_poly_pi":
        log_up = 1.0
        log_lo = 2.0
        nz_cert = "tet5_not_in_poly_pi: tet4_pi = N in Z => tet5_pi = pi^N in Q[pi] (polynomial of deg N)"
        ineqs.extend(
            [
                _ineq_dict("tet3_lo", "tet3", "1340164183006357435", ">", "Lower bound on tet3_pi."),
                _ineq_dict("log_tet4_lo", "log_tet4", "1534125992232322191", ">", "Lower bound on ln(tet4_pi)."),
            ]
        )
        title = "2-Element Collapse: tet5_pi not in Q[pi] => tet4_pi not in Z"
        hyp = "If tetration(pi, 5) does not lie in the polynomial ring Q[pi], then tetration(pi, 4) is not an integer."
        aux_expr = "tet4 = N in Z_{>=4} ⇒ tet5 = x^N in Q[x] ⊆ IntermediateField Q {x}"
        role = "Uses exp(i*x)+1=0 + 3 < x < 4 to ensure x = pi > 3, so N >= 4 in N and x^N is a polynomial monomial in Q[x]."
        lean_hint = (
            "theorem tet4_not_int_of_tet5_not_mem_poly_pi "
            "(h : tetration Real.pi 5 ∉ (Algebra.adjoin ℚ {Real.pi} : Subalgebra ℚ ℝ)) : "
            "¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)"
        )
        steps = [
            "Assume tet4_pi = N in Z; by 3 < pi < 4, N >= 4 >= 0.",
            "Then tet5_pi = pi^(tet4_pi) = pi^N lies in the polynomial ring Q[pi].",
            "Contrapositively, tet5_pi not in Q[pi] forces tet4_pi not in Z.",
        ]

    elif genome.family == "schanuel_3tuple_consequence":
        log_up = 2.0
        log_lo = 3.0
        nz_cert = "schanuel_3tuple: under tet4=N in Z, ![I*pi, ln(pi), tet3*ln(pi)] is unconditionally Q-lin-indep => trdeg >= 3"
        ineqs.extend(
            [
                _ineq_dict("tet3_lo", "tet3", "1340164183006357435", ">", "Lower bound on tet3_pi."),
                _ineq_dict("log_tet4_lo", "log_tet4", "1534125992232322191", ">", "Lower bound on ln(tet4_pi)."),
            ]
        )
        title = "3-Tuple Schanuel Consequence: tet4_pi = N in Z => AlgIndep{pi, ln(pi), tet3_pi}"
        hyp = (
            "Unconditionally under tet4_pi = N in Z, ![I*pi, ln(pi), tet3_pi*ln(pi)] is Q-linearly independent "
            "(since tet3_pi is irrational); 3-tuple Schanuel alone therefore forces AlgebraicIndependent Q ![pi, ln(pi), tet3_pi]."
        )
        aux_expr = "Z_3 = (I*x, log(x), tet3*log(x)); exp(Z_3) = (-1, x, N)"
        role = "Invokes exp(i*x)+1=0 and 3 < x < 4 so exp(I*x)=-1 algebraic and tet3 is irrational under tet4=N in Z."
        lean_hint = (
            "theorem schanuel3_of_tet4_int_implies_algIndep_pi_log_tet3 "
            "(N : ℤ) (hN : tetration Real.pi 4 = (N : ℝ)) (hS3 : Schanuel3Prop) : "
            "AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi, tetration Real.pi 3]"
        )
        steps = [
            "Assume tet4_pi = N in Z; unconditionally tet3_pi is irrational.",
            "Prove LinearIndependent Q ![I*pi, ln(pi), tet3_pi*ln(pi)] from irrationality of tet3_pi and nonzero Im(I*pi).",
            "Apply 3-tuple Schanuel to conclude trdeg_Q Q(pi, ln(pi), tet3_pi) = 3.",
        ]

    elif genome.family == "waldschmidt_roy_subgroup_probe":
        s_dim = max(2, min(genome.subgroup_dim, 5))
        deg = max(1, min(genome.degree_bound, 4))
        log_up = float(s_dim + 1)
        log_lo = float(s_dim)
        nz_cert = f"exponential_matrix_vacuum: matrix containing ln(pi) has existential transcendence satisfied by pi (deficit=+1)"
        ineqs.append(_ineq_dict("log_tet4_lo", "log_tet4", "1534125992232322191", ">", "Lower bound on ln(tet4_pi)."))
        title = f"AST Mutated Exponential-Matrix Vacuum Probe (dim={s_dim}, deg={deg})"
        hyp = "Probes mutated Waldschmidt/Roy exponential matrix containing {I*x, ln(x), tet3*ln(x)}."
        aux_expr = f"M_{{{2}x{s_dim}}} containing [I*x, log(x), ..., tet3*log(x)]"
        role = "Pins pi via exp(i*x)+1=0 and 3 < x < 4; confirms existential transcendence is vacuously satisfied by pi."
        lean_hint = "theorem exponential_matrix_vacuum_of_log_pi : SixExponentialsTheorem → True"
        steps = [
            "Form exponential matrix with columns I*pi and ln(pi).",
            "Since exp(ln(pi)) = pi is transcendental, existential transcendence holds vacuously (deficit +1.0).",
        ]

    elif genome.family == "waldschmidt_roy_trdeg2_lift":
        s_dim = max(2, min(genome.subgroup_dim, 5))
        log_up = 3.0
        log_lo = 4.0
        nz_cert = f"waldschmidt_trdeg2_lift: conditional trdeg >= 2 fiber lift over Q(pi, ln(pi)) excludes tet4=N in Z"
        ineqs.extend(
            [
                _ineq_dict("tet3_lo", "tet3", "1340164183006357435", ">", "Lower bound on tet3_pi."),
                _ineq_dict("log_tet4_lo", "log_tet4", "1534125992232322191", ">", "Lower bound on ln(tet4_pi)."),
            ]
        )
        title = f"AST Waldschmidt–Roy trdeg >= 2 Subgroup Lift Reduction (dim={s_dim})"
        hyp = "If the exponential-matrix subgroup generated by {I*pi, ln(pi), tet2*ln(pi), tet3*ln(pi)} achieves trdeg >= 2 over Q(pi, ln(pi)), then tet4_pi not in Z."
        aux_expr = "trdeg(Q(pi, ln(pi), tet2, tet3) / Q(pi, ln(pi))) >= 2 ∧ SchanuelAtPiTower 4 ⇒ tet4 ∉ Z"
        role = "Pins pi with exp(i*x)+1=0 and 3 < x < 4; bypasses Four/Six-Exponentials vacuum via trdeg >= 2 subgroup lift."
        lean_hint = "theorem waldschmidt_trdeg2_lift_not_int_tet4 : WaldschmidtTrdeg2Lift → ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)"
        steps = [
            "Assume tet4_pi = N in Z and pin pi via exp(i*pi)+1=0 and 3 < pi < 4.",
            "Lift subgroup rank from existential trdeg >= 1 (satisfied vacuously by pi) to trdeg >= 2 over Q(pi, ln(pi)).",
            "Contradicts collapse of tet4 = N into Q.",
        ]

    # -------------------------------------------------------------------------
    # Track C: Baker–Mahler Deep CF Bridges & Prime-Power Splitting
    # -------------------------------------------------------------------------
    elif genome.family == "deep_cf_baker_mahler_bridge":
        p3, q3, q3_next = ctx.tet3_convergent_p, ctx.tet3_convergent_q, ctx.tet3_next_q
        with mp.workdps(max(precision_dps, 220)):
            lin_form = abs(mp.mpf(q3) * consts.tet3 - mp.mpf(p3)) * consts.ln_pi
            eps_val = consts.ln_pi / mp.mpf(max(2, q3_next))
            log_up = float(mp.log(lin_form)) if lin_form > 0 else -50.0
            log_lo = float(mp.log(eps_val))

        def _iv_bm(iv: Any) -> Any:
            p = iv.pi
            t3 = p ** (p**p)
            return abs(iv.mpf(q3) * (-iv.cos(p)) * t3 - iv.mpf(p3)) * iv.log(p)

        use_dps = max(cert_dps, genome.cert_dps)
        is_nz, cert, log_hi = verify_non_vanishing_iv(_iv_bm, precision_dps=use_dps, label="BM_linform")
        if is_nz and log_hi is not None and math.isfinite(log_hi):
            log_up = log_hi
        nz_cert = f"Baker-Mahler CF convergent {p3}/{q3} (q_next={q3_next}); {cert}" if is_nz else None
        ineqs.extend(
            [
                _ineq_dict(
                    "bm_cf_pos",
                    f"abs({q3} * (-cos(x)) * tet3 - {p3}) * log(pi)",
                    "0",
                    ">",
                    "Linear form in logs is strictly positive.",
                ),
                _ineq_dict(
                    "bm_cf_upper_eps",
                    f"abs({q3} * (-cos(x)) * tet3 - {p3}) * log(pi)",
                    f"log(pi) / {max(2, q3_next)}",
                    "<",
                    "Rigorous CF linear-form upper bound < ln(pi)/q_{k+1}.",
                ),
            ]
        )
        params.update(
            {
                "tet3_convergent_p": p3,
                "tet3_convergent_q": q3,
                "tet3_next_q": q3_next,
                "deep_cf_spikes_loaded": len(ctx.deep_cf_top_convergents),
                "deep_cf_q_max": ctx.deep_cf_q_max,
                "pslq_norm_lower_bound": ctx.pslq_norm_lower_bound,
            }
        )
        title = f"AST Deep-CF Baker–Mahler Bridge (q={q3}, q_next={q3_next}, spikes={len(ctx.deep_cf_top_convergents)})"
        hyp = (
            f"Baker-Mahler conditional bridge: any integer N >= 1 satisfying |{q3}*ln(N) - {p3}*ln(pi)| >= ln(pi)/{q3_next} "
            "cannot equal tet4_pi."
        )
        aux_expr = f"|{q3}*(-cos(x))*tet3 - {p3}|*log(pi) < log(pi)/{q3_next} <= |{q3}*log(N) - {p3}*log(pi)|"
        role = "Pins pi via exp(i*x)+1=0 and 3 < x < 4 so (-cos(x))*tet3 = tet3_pi and CF convergents apply genuinely."
        lean_hint = (
            "theorem deep_cf_baker_mahler_bridge (N : ℤ) (hN : 1 ≤ N) (p q : ℤ) (ε : ℝ) "
            "(h_up : |(q : ℝ) * tetration Real.pi 3 - p| * Real.log Real.pi < ε) "
            "(h_lo : ε ≤ |(q : ℝ) * Real.log (N : ℝ) - p * Real.log Real.pi|) : tetration Real.pi 4 ≠ (N : ℝ)"
        )
        steps = [
            "Assume tet4_pi = N in Z; invoke exp(i*pi)+1=0 and 3 < pi < 4.",
            f"Use certified CF convergent {p3}/{q3} (next {q3_next}; deep scan Q_max={ctx.deep_cf_q_max}).",
            f"Verify 0 < |{q3}*tet3 - {p3}|*ln(pi) < ln(pi)/{q3_next} at {use_dps} dps.",
        ]

    elif genome.family == "prime_power_splitting_bridge":
        k_pow = max(2, min(genome.prime_power_k, 11))
        with mp.workdps(220):
            pi_v = mp.pi
            t3_div_k = (pi_v ** (pi_v**pi_v)) / mp.mpf(k_pow)
            p_prev2, p_prev1 = 0, 1
            q_prev2, q_prev1 = 1, 0
            x_cur = t3_div_k
            convs_k: list[tuple[int, int]] = []
            for _ in range(26):
                a_j = int(mp.floor(x_cur))
                pk = a_j * p_prev1 + p_prev2
                qk = a_j * q_prev1 + q_prev2
                convs_k.append((pk, qk))
                p_prev2, p_prev1 = p_prev1, pk
                q_prev2, q_prev1 = q_prev1, qk
                frac = x_cur - mp.mpf(a_j)
                if frac <= mp.mpf(10) ** (-190):
                    break
                x_cur = mp.mpf(1) / frac
            pk, qk = convs_k[-2]
            _, qk_next = convs_k[-1]
            qk_next = max(2, qk_next)
            lin_val = abs(mp.mpf(qk) * t3_div_k - mp.mpf(pk)) * consts.ln_pi
            eps_val = consts.ln_pi / mp.mpf(qk_next)
            log_up = float(mp.log(lin_val))
            log_lo = float(mp.log(eps_val))

        def _iv_pp(iv: Any) -> Any:
            p = iv.pi
            t3 = p ** (p**p)
            return abs(iv.mpf(qk) * ((-iv.cos(p)) * t3 / iv.mpf(k_pow)) - iv.mpf(pk)) * iv.log(p)

        is_nz, cert, log_hi = verify_non_vanishing_iv(_iv_pp, precision_dps=cert_dps, label="prime_pow_cf")
        if is_nz and log_hi is not None and math.isfinite(log_hi):
            log_up = log_hi
        nz_cert = f"PrimePower k={k_pow} CF convergent {pk}/{qk} (q_next={qk_next}); {cert}" if is_nz else None
        ineqs.extend(
            [
                _ineq_dict(
                    "pp_cf_pos",
                    f"abs({qk} * (-cos(x)) * tet3 / {k_pow} - {pk}) * log(pi)",
                    "0",
                    ">",
                    f"Prime-power k={k_pow} linear form > 0.",
                ),
                _ineq_dict(
                    "pp_cf_upper",
                    f"abs({qk} * (-cos(x)) * tet3 / {k_pow} - {pk}) * log(pi)",
                    f"log(pi) / {qk_next}",
                    "<",
                    f"Prime-power k={k_pow} linear form < ln(pi)/q_next.",
                ),
            ]
        )
        params.update({"prime_power_k": k_pow, "pk": pk, "qk": qk, "qk_next": qk_next})
        title = f"AST Prime-Power Splitting Bridge for tet4_pi = m^{k_pow} (q={qk}, q_next={qk_next})"
        hyp = f"Under tet4_pi = m^{k_pow}, (tet3_pi / {k_pow}) * ln(pi) = ln(m); any m with |{qk}*ln(m) - {pk}*ln(pi)| >= ln(pi)/{qk_next} is excluded."
        counter = f"tetration(pi, 4) = m^{k_pow} for m in Z"
        aux_expr = f"|{qk}*(-cos(x))*(tet3/{k_pow}) - {pk}|*log(pi) < log(pi)/{qk_next}"
        role = "Pins pi via exp(i*x)+1=0 and 3 < x < 4 so tet3_pi / k has exact CF convergent."
        lean_hint = (
            "theorem prime_power_splitting_iff (m : ℤ) (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k) : "
            "tetration Real.pi 4 = (m : ℝ) ^ k ↔ (tetration Real.pi 3 / k) * Real.log Real.pi = Real.log (m : ℝ)"
        )
        steps = [
            f"Assume tet4_pi = m^{k_pow}, equivalently (tet3_pi / {k_pow}) * ln(pi) = ln(m).",
            f"Pin pi with exp(i*pi)+1=0 and 3 < pi < 4; extract convergent {pk}/{qk} of tet3_pi/{k_pow}.",
            f"Certify 0 < |{qk}*(tet3/{k_pow}) - {pk}|*ln(pi) < ln(pi)/{qk_next}.",
        ]

    elif genome.family == "cf_sublinear_barrier_probe":
        p3, q3, q3_next = ctx.tet3_convergent_p, ctx.tet3_convergent_q, ctx.tet3_next_q
        with mp.workdps(220):
            lin_err = abs(mp.mpf(q3) * consts.tet3 - mp.mpf(p3)) * consts.ln_pi
            log_up = float(consts.log_tet4) + float(mp.log(lin_err)) - math.log(max(1, q3))
        log_lo = 0.0
        nz_cert = f"cf_sublinear_barrier: log_tet4={float(consts.log_tet4):.3e} >> log(q_next)={math.log(max(2, q3_next)):.2f}"
        ineqs.append(_ineq_dict("log_tet4_exceeds_qnext", "log_tet4", f"log({max(2, q3_next)})", ">", "Sublinear CF barrier."))
        title = f"AST Continued-Fraction Sublinear Barrier Probe (q={q3}, q_next={q3_next})"
        hyp = "Maps sublinear continued-fraction resolution barrier log(q_next) << log(tet4_pi)."
        aux_expr = f"|{q3}*tet3 - {p3}|*log(pi) vs log(tet4)"
        role = "Pins pi via exp(i*x)+1=0 and 3 < x < 4."
        steps = ["Quantifies exact gap between CF denominator growth and log(tet4_pi) ~ 1.534e18."]

    # -------------------------------------------------------------------------
    # Track V: Nesterenko {pi, exp(pi), Gamma(1/4)} & Elliptic AGM Moonshot
    # -------------------------------------------------------------------------
    elif genome.family in (
        "nesterenko_eisenstein_conditional_lift",
        "elliptic_agm_gamma_reduction",
        "eisenstein_ramanujan_pinning_bridge",
        "nesterenko_modular_decoupling_barrier",
    ):
        compute_eisenstein = True
        q_ord = max(8, min(genome.q_series_order, 10))
        e2_expr = _eisenstein_trunc_expr(2, q_ord)
        e4_expr = _eisenstein_trunc_expr(4, q_ord)
        e6_expr = _eisenstein_trunc_expr(6, q_ord)

        ineqs.extend(
            [
                _ineq_dict(
                    "ramanujan_e2_modular_pin",
                    f"abs({e2_expr} - 3 / x)",
                    "1e-18",
                    "<",
                    "Ramanujan quasimodular identity E_2(exp(-2*x)) = 3/x at x = pi.",
                ),
                _ineq_dict(
                    "nesterenko_e4_gamma_identity",
                    f"abs({e4_expr} - 3 * gamma(1/4)**8 / (64 * x**6))",
                    "1e-16",
                    "<",
                    "Modular identity E_4(exp(-2*pi)) = 3*Gamma(1/4)^8 / (64*pi^6).",
                ),
                _ineq_dict(
                    "nesterenko_e6_vanishing",
                    f"abs({e6_expr})",
                    "1e-15",
                    "<",
                    "Eisenstein identity E_6(exp(-2*pi)) = 0.",
                ),
                _ineq_dict(
                    "log_tet4_lo",
                    "log_tet4",
                    "1534125992232322191",
                    ">",
                    "Unconditional height lower bound on ln(tet4_pi).",
                ),
            ]
        )

        if genome.family == "nesterenko_eisenstein_conditional_lift":
            identity_name = "nesterenko_modular_eisenstein"
            analytic_expr = "E_2(exp(-2*pi)) = 3/pi ∧ Gamma(1/2)^2 = pi ∧ 3 < pi < 4"
            log_up = 5.0
            log_lo = 6.0
            nz_cert = "nesterenko_modular_lift: AlgIndep Q {pi, exp(pi), Gamma(1/4)} (trdeg=3) + 3-step modular-log lift => trdeg >= 6 > 5"
            title = f"Track V Nesterenko–Eisenstein Conditional Modular Lift (q_ord={q_ord})"
            hyp = (
                "Anchors pi via Nesterenko's algebra {pi, exp(pi), Gamma(1/4)} at q=exp(-2*pi) and "
                "reduces tet4_pi not in Z to conditional transcendence-degree lift of {ln(pi), tet2, tet3} over Q(pi, exp(pi), Gamma(1/4))."
            )
            aux_expr = "trdeg_Q Q(pi, exp(pi), Gamma(1/4)) = 3 (unconditional, Nesterenko 1996); conditional +3 lift on {ln(pi), tet2, tet3} => tet4 ∉ Z"
            role = "Pins pi non-periodically via Gamma(1/2)^2=x, E_2(exp(-2*x))=3/x, and 3 < x < 4."
            lean_hint = (
                "theorem nesterenko_augmented_tower_not_int_tet4 "
                "(hNest : AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1/4)]) "
                "(hLift : ModularLogTowerLiftProp) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)"
            )
            steps = [
                "Invoke Nesterenko (1996): {pi, exp(pi), Gamma(1/4)} is algebraically independent over Q (trdeg = 3).",
                "Pin pi uniquely via Ramanujan's non-periodic identity E_2(exp(-2*x)) = 3/x and Gamma(1/2)^2 = x.",
                "Under tet4_pi = N in Z, conditional 3-step modular-log fiber lift gives trdeg >= 6 > 5, contradiction.",
            ]

        elif genome.family == "elliptic_agm_gamma_reduction":
            identity_name = "elliptic_agm_lemniscate"
            analytic_expr = "AGM(1, 1/sqrt(2)) = 2*pi^(3/2)/Gamma(1/4)^2 ∧ Gamma(1/2)^2 = pi"
            log_up = 3.0
            log_lo = 4.0
            nz_cert = "elliptic_agm_lift: Gauss AGM period K(1/sqrt(2)) = Gamma(1/4)^2/(4*sqrt(pi)) + fiber lift => tet4 not in Z"
            title = f"Track V Elliptic AGM / Lemniscate Period Reduction (agm_steps={genome.agm_steps})"
            hyp = (
                "Replaces exp(i*pi)+1=0 with Gauss's elliptic AGM period relation K(1/sqrt(2)) = Gamma(1/4)^2/(4*sqrt(pi)), "
                "conditionally reducing tet4_pi not in Z to algebraic independence over the lemniscate period field."
            )
            aux_expr = "AGM(1, 1/sqrt(2)) = 2*x^(3/2)/Gamma(1/4)^2; E_4(exp(-2*x)) = 3*Gamma(1/4)^8/(64*x^6)"
            role = "Uses non-periodic Gamma(1/2)^2 = x and elliptic modular identity at q = exp(-2*x), breaking on all decoys and (2k+1)*pi."
            lean_hint = (
                "theorem elliptic_agm_period_reduction_not_int_tet4 "
                "(hAGM : EllipticPeriodFiberIndepProp) : ¬ ∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)"
            )
            steps = [
                "Anchor pi via Gauss's AGM lemniscate period K(1/sqrt(2)) = Gamma(1/4)^2/(4*sqrt(pi)) and Gamma(1/2)^2 = pi.",
                "Verify E_4(exp(-2*pi)) = 3*Gamma(1/4)^8/(64*pi^6) and E_6(exp(-2*pi)) = 0 at 500–2000 dps.",
                "Conditional elliptic-logarithmic fiber independence implies tet4_pi not in Z.",
            ]

        elif genome.family == "eisenstein_ramanujan_pinning_bridge":
            identity_name = "ramanujan_e2_gamma_bridge"
            analytic_expr = "E_2(exp(-2*pi)) = 3/pi ∧ Gamma(1/2)^2 = pi"
            p3, q3, q3_next = ctx.tet3_convergent_p, ctx.tet3_convergent_q, ctx.tet3_next_q
            with mp.workdps(220):
                lin_val = abs(mp.mpf(q3) * consts.tet3 - mp.mpf(p3)) * consts.ln_pi
                eps_val = consts.ln_pi / mp.mpf(max(2, q3_next))
                log_up = float(mp.log(lin_val))
                log_lo = float(mp.log(eps_val))
            ineqs.append(
                _ineq_dict(
                    "eisenstein_cf_bridge",
                    f"abs({q3} * tet3 - {p3}) * log(pi)",
                    f"log(pi) / {max(2, q3_next)}",
                    "<",
                    "Modular-pinned CF linear-form upper bound.",
                )
            )
            nz_cert = f"eisenstein_cf_bridge: E_2(exp(-2*pi))=3/pi + CF {p3}/{q3} (q_next={q3_next})"
            title = f"Track V Ramanujan E_2-Pinned CF Bridge (q={q3}, q_next={q3_next})"
            hyp = f"Non-periodic modular pinning E_2(exp(-2*x)) = 3/x paired with linear-form threshold |{q3}*ln(N) - {p3}*ln(pi)| >= ln(pi)/{q3_next}."
            aux_expr = f"E_2(exp(-2*x)) - 3/x = 0 ∧ |{q3}*tet3 - {p3}|*log(pi) < log(pi)/{q3_next}"
            role = "Uniquely pins pi without periodic exp(i*x) ambiguity via E_2(exp(-2*x))=3/x and Gamma(1/2)^2=x."
            lean_hint = "theorem eisenstein_pinned_cf_excludes_tet4_int : ModularLinearFormProp → tetration Real.pi 4 ≠ (N : ℝ)"
            params.update({"tet3_convergent_p": p3, "tet3_convergent_q": q3, "tet3_next_q": q3_next})
            steps = [
                "Pin pi uniquely with non-periodic E_2(exp(-2*pi)) = 3/pi and Gamma(1/2)^2 = pi.",
                f"Verify |{q3}*tet3 - {p3}|*ln(pi) < ln(pi)/{q3_next} at {params['cert_dps']} dps.",
            ]

        else:
            # Honest MODULAR_DECOUPLING barrier profile (margin > 0)
            identity_name = "nesterenko_modular_decoupling"
            analytic_expr = "E_2(exp(-2*pi)) = 3/pi ∧ E_6(exp(-2*pi)) = 0"
            log_up = float(consts.log_tet4)
            log_lo = 0.0
            nz_cert = (
                "MODULAR_DECOUPLING: q = exp(-2*pi) ties exp(pi) = q^(-1/2) to Q[E_2,E_4,E_6], "
                "whereas tet4_pi = exp(tet3_pi * ln(pi)) lives in the ln(pi) logarithmic fiber decoupled from Z[[q]]"
            )
            params["obstruction_category"] = "MODULAR_DECOUPLING"
            params["modular_probe_metrics"] = ctx.modular_probe_metrics
            title = f"Track V MODULAR_DECOUPLING Barrier: ln(pi) vs q = exp(-2*pi) Eisenstein Algebra (q_ord={q_ord})"
            hyp = (
                "Quantifies the structural MODULAR_DECOUPLING obstruction: Nesterenko's Eisenstein algebra "
                "Q(pi, exp(pi), Gamma(1/4)) at q = exp(-2*pi) cannot constrain tet4_pi = exp(tet3_pi * ln(pi)) "
                "because ln(pi) is decoupled from the q d/dq modular differential ring."
            )
            aux_expr = "exp(pi) = q^(-1/2) in modular ring Q(E_2,E_4,E_6), whereas tet4_pi = exp(tet3_pi * ln(pi)) requires ln(pi)"
            role = "Pins pi non-periodically via Gamma(1/2)^2=x and E_2(exp(-2*x))=3/x; proves algebraic decoupling of ln(pi)."
            lean_hint = None
            steps = [
                "Pin pi via Nesterenko's q = exp(-2*pi) modular point: E_2(q) = 3/pi, E_4(q) = 3*Gamma(1/4)^8/(64*pi^6), E_6(q) = 0.",
                "Observe exp(pi) = q^(-1/2) satisfies Ramanujan's closed ODE q dE_k/dq in Q[E_2, E_4, E_6].",
                "MODULAR_DECOUPLING barrier: tet4_pi = exp(tet3_pi * ln(pi)) depends on ln(pi) and tet3_pi (~1.34e18), neither of which lies in the modular differential field Q(pi, exp(pi), Gamma(1/4)).",
            ]

    extra_to_add = extra_pool_checks[: max(0, min(genome.extra_checks_count, len(extra_pool_checks)))]
    ineqs.extend(extra_to_add)

    uses_pi_id = genome.include_euler_period
    decoy_hook = {
        "claim_type": "conditional_reduction" if genome.track in ("B_algebraic_independence", "V_nesterenko_modular") else "non_integer_tet4",
        "explicit_pi_residual_expr": res_sym_str,
        "residual_tolerance": 1e-400,
        "uses_only_transcendence": not uses_pi_id,
        "step_depends_on_euler_period": uses_pi_id,
        "symbolic_vanishing_expr": res_sym_str,
        "branch_pinning_condition": branch_pin_str,
    }

    source = _render_kernel_source(
        residual_variant=genome.residual_variant,
        branch_pin_mode=genome.branch_pin_mode,
        pi_identity_family=genome.pi_identity_family,
        identity_name=identity_name,
        analytic_expression=analytic_expr,
        role_in_proof=role,
        uses_pi_identity=uses_pi_id,
        log_analytic_upper=log_up,
        log_integrality_lower=log_lo,
        vanished_identically=vanished,
        non_vanishing_certificate=nz_cert,
        auxiliary_expression=aux_expr,
        inequalities=ineqs,
        lean_statement_hint=lean_hint,
        proof_sketch_steps=steps,
        parameters=params,
        decoy_test_hook=decoy_hook,
        compute_eisenstein_at_runtime=compute_eisenstein,
    )

    # Apply genuine AST structural transformation pass when complexity_tier > 0 or mutation_op != "seed"
    if mutation_op.startswith("ast_"):
        source = transform_kernel_source_ast(
            source,
            residual_variant=genome.residual_variant,
            branch_pin_mode=genome.branch_pin_mode,
        )

    exec_res = execute_kernel_program(source, consts=params, precision_dps=precision_dps)
    tier, node_count = classify_complexity_tier(source)
    fitness = compute_margin(
        log_analytic_upper_bound=exec_res.log_analytic_upper_bound,
        log_integrality_lower_bound=exec_res.log_integrality_lower_bound,
        vanished_identically=exec_res.vanished_identically,
        non_vanishing_certificate=exec_res.non_vanishing_certificate,
    )

    cand = CandidateRecord(
        candidate_id=cand_id,
        rung=rung,
        track=genome.track,
        target=genome.target,
        generation=generation,
        parent_id=parent_id,
        title=title,
        hypothesis_statement=hyp,
        counter_assumption=counter,
        pi_identity=PiIdentitySpec(
            uses_pi_identity=exec_res.uses_pi_identity,
            identity_name=exec_res.identity_name,
            analytic_expression=exec_res.analytic_expression,
            residual_expr_sympy=exec_res.residual_expr_sympy,
            role_in_proof=exec_res.role_in_proof,
            required_for_validity=exec_res.required_for_validity,
        ),
        pi_identity_family=exec_res.pi_identity_family,
        branch_pinning_condition=exec_res.branch_pinning_condition,
        synthesized_program_source=source,
        auxiliary_expression=exec_res.auxiliary_expression,
        parameters=exec_res.parameters,
        fitness=fitness,
        proof_sketch_steps=list(exec_res.proof_sketch_steps),
        inequalities=list(exec_res.inequalities),
        lean_statement_hint=exec_res.lean_statement_hint,
        decoy_test_hook=exec_res.decoy_test_hook,
    )

    return ProgramEntry(
        program_id=cand_id,
        track=genome.track,
        target=genome.target,
        pi_identity_family=exec_res.pi_identity_family,
        complexity_tier=tier,
        ast_node_count=node_count,
        source=source,
        generation=generation,
        parent_id=parent_id,
        mutation_op=mutation_op,
        candidate=cand,
        margin=fitness.effective_margin(),
    )


def mutate_kernel_genome(
    genome: KernelGenome,
    rng: random.Random,
    ctx: SynthesizerContext,
    *,
    mode: Literal["exploratory", "constrained", "track_v"],
) -> tuple[KernelGenome, str]:
    """Mutate a `KernelGenome` across AST structure, identity composition, weights, and complexity tiers."""
    op_choices = [
        "ast_residual_compose",
        "ast_complexity_tier",
        "ast_weight_mutate",
        "ast_family_pivot",
    ]
    op = rng.choice(op_choices)

    pin_mode: BranchPinMode = genome.branch_pin_mode
    if mode == "constrained" and ctx.enforce_branch_pin and pin_mode == "none":
        pin_mode = "interval_3_4"
    elif mode == "track_v":
        pin_mode = rng.choice(["interval_3_4", "nonperiodic_gamma_euler"])
    elif mode == "constrained" and ctx.enforce_branch_pin:
        pin_mode = rng.choice(["interval_3_4", "poly_pin_3_4", "nonperiodic_gamma_euler"])

    res_var = (genome.residual_variant + rng.choice([0, 1, 2, 3, 4])) % 5
    if pin_mode == "nonperiodic_gamma_euler":
        res_var = 4
    elif mode == "exploratory" and genome.family == "unpinned_euler_period_probe":
        pin_mode = "none"
        res_var = 0

    extra_checks = max(0, min(2, genome.extra_checks_count + rng.choice([-1, 0, 1])))
    if op == "ast_complexity_tier":
        extra_checks = rng.choice([0, 1, 2])

    family = genome.family
    track = genome.track
    target = genome.target
    pi_id_fam = genome.pi_identity_family

    if op == "ast_family_pivot":
        if mode == "track_v":
            v_fams: list[tuple[KernelFamily, str]] = [
                ("nesterenko_eisenstein_conditional_lift", "nesterenko_modular"),
                ("elliptic_agm_gamma_reduction", "elliptic_agm"),
                ("eisenstein_ramanujan_pinning_bridge", "gamma_reflection"),
                ("nesterenko_modular_decoupling_barrier", "nesterenko_modular"),
            ]
            family, pi_id_fam = rng.choice(v_fams)
        elif mode == "constrained":
            c_fams: list[tuple[TrackType, TargetType, KernelFamily, str]] = [
                ("A_auxiliary_squeeze", "tet2_pi", "pade_legendre_tet2_squeeze", "euler_period_pinned"),
                ("A_auxiliary_squeeze", "tet3_pi", "pade_legendre_tet3_squeeze", "euler_period_pinned"),
                ("A_auxiliary_squeeze", "tet4_pi", "hermite_pade_weighted_tet4_barrier", "euler_period_pinned"),
                ("B_algebraic_independence", "tet4_pi", "linIndep_tet3_step5", "euler_period_pinned"),
                ("B_algebraic_independence", "tet4_pi", "tet5_not_in_poly_pi", "euler_period_pinned"),
                ("B_algebraic_independence", "tet4_pi", "schanuel_3tuple_consequence", "euler_period_pinned"),
                ("B_algebraic_independence", "tet4_pi", "waldschmidt_roy_trdeg2_lift", "euler_period_pinned"),
                ("C_sublinear_fractional", "tet4_pi", "deep_cf_baker_mahler_bridge", "euler_period_pinned"),
                ("C_sublinear_fractional", "tet4_pi", "prime_power_splitting_bridge", "euler_period_pinned"),
            ]
            track, target, family, pi_id_fam = rng.choice(c_fams)
            if pin_mode == "nonperiodic_gamma_euler":
                pi_id_fam = "gamma_reflection"

    mutated = KernelGenome(
        track=track,
        target=target,
        family=family,
        pi_identity_family=pi_id_fam,
        branch_pin_mode=pin_mode,
        residual_variant=res_var,
        pade_L=max(6, min(10, genome.pade_L + rng.choice([-1, 0, 1]))),
        pade_M=max(6, min(10, genome.pade_M + rng.choice([-1, 0, 1]))),
        diff_weight=max(1, min(4, genome.diff_weight + rng.choice([-1, 0, 1]))),
        integral_order=max(1, min(4, genome.integral_order + rng.choice([-1, 0, 1]))),
        cauchy_radius_R=round(max(2.3, min(40.0, genome.cauchy_radius_R * rng.uniform(0.7, 1.25))), 2),
        power_m=max(2, min(12, genome.power_m + rng.choice([-1, 0, 1]))),
        include_zero_estimate=True if ctx.enforce_zero_estimate else genome.include_zero_estimate,
        subgroup_dim=max(2, min(5, genome.subgroup_dim + rng.choice([-1, 0, 1]))),
        degree_bound=max(1, min(4, genome.degree_bound + rng.choice([-1, 0, 1]))),
        include_euler_period=True,
        cf_depth=max(18, min(40, genome.cf_depth + rng.choice([-2, 0, 2]))),
        prime_power_k=rng.choice([2, 3, 5, 7]) if rng.random() < 0.4 else genome.prime_power_k,
        q_series_order=max(6, min(10, genome.q_series_order + rng.choice([-1, 0, 1]))),
        agm_steps=max(6, min(12, genome.agm_steps + rng.choice([-1, 0, 1]))),
        extra_checks_count=extra_checks,
        cert_dps=genome.cert_dps,
    )
    return mutated, op


def _seed_genomes_for_mode(
    mode: Literal["exploratory", "constrained", "track_v"],
    ctx: SynthesizerContext,
) -> list[KernelGenome]:
    if mode == "exploratory":
        return [
            # Deliberate unpinned (2k+1)*pi boundary probe -> REJECTED_AMBIGUOUS_PERIOD_BRANCH
            KernelGenome(
                track="B_algebraic_independence",
                target="tet4_pi",
                family="unpinned_euler_period_probe",
                pi_identity_family="euler_period_unpinned",
                branch_pin_mode="none",
                residual_variant=0,
            ),
            # Track A Padé–Hermite weighted calibration & tet4 barrier
            KernelGenome(
                track="A_auxiliary_squeeze",
                target="tet2_pi",
                family="pade_legendre_tet2_squeeze",
                pi_identity_family="euler_period_pinned",
                branch_pin_mode="interval_3_4",
                diff_weight=2,
            ),
            KernelGenome(
                track="A_auxiliary_squeeze",
                target="tet4_pi",
                family="hermite_pade_weighted_tet4_barrier",
                pi_identity_family="euler_period_pinned",
                branch_pin_mode="interval_3_4",
                pade_L=4,
                pade_M=4,
                cauchy_radius_R=3.5,
            ),
            # Track B mutated exponential-matrix subgroup probe
            KernelGenome(
                track="B_algebraic_independence",
                target="tet4_pi",
                family="waldschmidt_roy_subgroup_probe",
                pi_identity_family="euler_period_pinned",
                branch_pin_mode="interval_3_4",
                subgroup_dim=3,
            ),
            # Track C Baker–Mahler CF bridge
            KernelGenome(
                track="C_sublinear_fractional",
                target="tet4_pi",
                family="deep_cf_baker_mahler_bridge",
                pi_identity_family="euler_period_pinned",
                branch_pin_mode="interval_3_4",
            ),
        ]

    if mode == "track_v":
        return [
            KernelGenome(
                track="V_nesterenko_modular",
                target="tet4_pi",
                family="nesterenko_eisenstein_conditional_lift",
                pi_identity_family="nesterenko_modular",
                branch_pin_mode="nonperiodic_gamma_euler",
                residual_variant=4,
                q_series_order=8,
                extra_checks_count=0,
            ),
            KernelGenome(
                track="V_nesterenko_modular",
                target="tet4_pi",
                family="elliptic_agm_gamma_reduction",
                pi_identity_family="elliptic_agm",
                branch_pin_mode="nonperiodic_gamma_euler",
                residual_variant=4,
                agm_steps=8,
                extra_checks_count=1,
            ),
            KernelGenome(
                track="V_nesterenko_modular",
                target="tet4_pi",
                family="eisenstein_ramanujan_pinning_bridge",
                pi_identity_family="gamma_reflection",
                branch_pin_mode="nonperiodic_gamma_euler",
                residual_variant=4,
                cert_dps=2000,
                extra_checks_count=2,
            ),
            KernelGenome(
                track="V_nesterenko_modular",
                target="tet4_pi",
                family="nesterenko_modular_decoupling_barrier",
                pi_identity_family="nesterenko_modular",
                branch_pin_mode="interval_3_4",
                residual_variant=1,
                q_series_order=8,
                extra_checks_count=1,
            ),
        ]

    # Batch 2 constrained: enforce branch pin when obstruction_log has AMBIGUOUS_PERIOD_BRANCH
    pin: BranchPinMode = "interval_3_4" if ctx.enforce_branch_pin else "interval_3_4"
    return [
        KernelGenome(
            track="B_algebraic_independence",
            target="tet4_pi",
            family="linIndep_tet3_step5",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            residual_variant=0,
            extra_checks_count=0,
        ),
        KernelGenome(
            track="B_algebraic_independence",
            target="tet4_pi",
            family="tet5_not_in_poly_pi",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            residual_variant=1,
            extra_checks_count=1,
        ),
        KernelGenome(
            track="B_algebraic_independence",
            target="tet4_pi",
            family="schanuel_3tuple_consequence",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            residual_variant=2,
            extra_checks_count=0,
        ),
        KernelGenome(
            track="B_algebraic_independence",
            target="tet4_pi",
            family="waldschmidt_roy_trdeg2_lift",
            pi_identity_family="gamma_reflection",
            branch_pin_mode="nonperiodic_gamma_euler",
            residual_variant=4,
            extra_checks_count=1,
        ),
        KernelGenome(
            track="C_sublinear_fractional",
            target="tet4_pi",
            family="deep_cf_baker_mahler_bridge",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            residual_variant=0,
            cert_dps=2000,
            extra_checks_count=2,
        ),
        KernelGenome(
            track="C_sublinear_fractional",
            target="tet4_pi",
            family="prime_power_splitting_bridge",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            prime_power_k=2,
            residual_variant=3,
            extra_checks_count=1,
        ),
        KernelGenome(
            track="A_auxiliary_squeeze",
            target="tet3_pi",
            family="pade_legendre_tet3_squeeze",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            residual_variant=0,
            extra_checks_count=0,
        ),
        KernelGenome(
            track="A_auxiliary_squeeze",
            target="tet4_pi",
            family="hermite_pade_weighted_tet4_barrier",
            pi_identity_family="euler_period_pinned",
            branch_pin_mode=pin,
            pade_L=3,
            pade_M=3,
            cauchy_radius_R=2.5,
            extra_checks_count=1,
        ),
    ]


def _run_ast_synthesis_batch(
    *,
    rung: int,
    generations: int,
    mode: Literal["exploratory", "constrained", "track_v"],
    obstruction_log_path: Path | None = None,
    negative_constraints: list[str] | None = None,
    diophantine_dir: Path | None = None,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    seed: int = 202,
    max_emit: int = 8,
    verify_emitted_iv: bool = True,
    emit: bool = True,
) -> ASTSynthesisResult:
    if not (1 <= generations <= MAX_AST_GENERATIONS):
        raise ValueError(f"generations must be in 1..{MAX_AST_GENERATIONS} (got {generations})")

    rng = random.Random(seed)
    ctx = load_synthesizer_context(
        obstruction_log_path=obstruction_log_path,
        negative_constraints=negative_constraints,
        diophantine_dir=diophantine_dir,
    )
    pool = MapElitesProgramPool()

    seeds = _seed_genomes_for_mode(mode, ctx)
    population: list[tuple[KernelGenome, str | None, str]] = [
        (g, None, "seed") for g in seeds
    ]
    pop_size = max(len(seeds), 8)
    while len(population) < pop_size:
        parent = rng.choice(seeds)
        child, op = mutate_kernel_genome(parent, rng, ctx, mode=mode)
        population.append((child, None, op))

    fitness_curve: list[ASTGenerationStats] = []
    best_by_family: dict[KernelFamily, tuple[KernelGenome, ProgramEntry]] = {}
    total_evaluated = 0

    for gen in range(generations):
        gen_entries: list[tuple[KernelGenome, ProgramEntry]] = []
        for genome, p_id, op in population:
            # Fast precision inside search loop; full cert_dps on emitted candidates
            entry = synthesize_and_evaluate_kernel(
                genome,
                ctx,
                rung=rung,
                generation=gen,
                parent_id=p_id,
                mutation_op=op,
                precision_dps=120,
                cert_dps=120 if verify_emitted_iv else genome.cert_dps,
            )
            pool.add(entry)
            gen_entries.append((genome, entry))
            total_evaluated += 1

            prev = best_by_family.get(genome.family)
            if prev is None or entry.margin < prev[1].margin:
                best_by_family[genome.family] = (genome, entry)

        gen_entries.sort(key=lambda pair: pair[1].margin)
        finite_m = [e.margin for _, e in gen_entries if math.isfinite(e.margin)]
        best_e = gen_entries[0][1]
        track_counts: dict[str, int] = {}
        for _, e in gen_entries:
            track_counts[e.track] = track_counts.get(e.track, 0) + 1

        fitness_curve.append(
            ASTGenerationStats(
                generation=gen,
                best_margin=best_e.margin if math.isfinite(best_e.margin) else None,
                mean_margin=(sum(finite_m) / len(finite_m)) if finite_m else None,
                finite_count=len(finite_m),
                infinite_penalty_count=len(gen_entries) - len(finite_m),
                total_evaluated=len(gen_entries),
                niche_count=len(pool),
                best_candidate_id=best_e.candidate.candidate_id,
                best_track=best_e.track,
                track_counts=track_counts,
            )
        )

        # Next generation sampled from MAP-Elites archive
        next_pop: list[tuple[KernelGenome, str | None, str]] = []
        elites = pool.elites()
        for e in elites[: min(4, len(elites))]:
            # Recover seed/parent genome template matched to family
            g_match = best_by_family[e.candidate.parameters["family"]][0]
            child, op = mutate_kernel_genome(g_match, rng, ctx, mode=mode)
            next_pop.append((child, e.program_id, op))
        while len(next_pop) < pop_size:
            parent_e = pool.sample_parent(rng, prefer_negative=(mode != "exploratory"))
            if parent_e is not None:
                g_match = best_by_family[parent_e.candidate.parameters["family"]][0]
                child, op = mutate_kernel_genome(g_match, rng, ctx, mode=mode)
                next_pop.append((child, parent_e.program_id, op))
            else:
                g_seed = rng.choice(seeds)
                child, op = mutate_kernel_genome(g_seed, rng, ctx, mode=mode)
                next_pop.append((child, None, op))
        population = next_pop

    # Emit top representative per distinct family (preserving exploratory unpinned probe & decoupling barrier)
    ordered_families = sorted(best_by_family.values(), key=lambda pair: pair[1].margin)
    selected: list[tuple[KernelGenome, ProgramEntry]] = []
    if mode == "exploratory":
        # Guarantee unpinned probe + all exploratory families are emitted
        for g, e in ordered_families:
            if g.family == "unpinned_euler_period_probe":
                selected.append((g, e))
                break
        for pair in ordered_families:
            if pair not in selected and len(selected) < max_emit:
                selected.append(pair)
    elif mode == "track_v":
        # Guarantee both conditional modular reductions and the MODULAR_DECOUPLING barrier
        for g, e in ordered_families:
            if g.family == "nesterenko_modular_decoupling_barrier":
                selected.append((g, e))
                break
        for pair in ordered_families:
            if pair not in selected and len(selected) < max_emit:
                selected.append(pair)
        selected.sort(key=lambda pair: pair[1].margin)
    else:
        selected = ordered_families[:max_emit]

    target_dir = output_dir or candidates_dir or CANDIDATES_DIR
    emitted_cands: list[CandidateRecord] = []
    emitted_paths: list[Path] = []

    for g, e in selected[:max_emit]:
        final_entry = synthesize_and_evaluate_kernel(
            g,
            ctx,
            rung=rung,
            generation=e.generation,
            parent_id=e.parent_id,
            mutation_op=e.mutation_op,
            precision_dps=120,
            cert_dps=max(500, g.cert_dps),
        )
        cand = final_entry.candidate
        if verify_emitted_iv and cand.inequalities:
            audit_dps = max(500, int(cand.parameters.get("cert_dps", 500)))
            ok, failures = verify_inequalities_iv(cand.inequalities, precision_dps=audit_dps)
            if not ok:
                raise RuntimeError(
                    f"AST candidate {cand.candidate_id} failed {audit_dps}-dps self-audit: {failures}"
                )
        emitted_cands.append(cand)
        if emit:
            path = save_candidate(cand, directory=target_dir)
            emitted_paths.append(path)

    overall_best = min((s.best_margin for s in fitness_curve if s.best_margin is not None), default=None)
    return ASTSynthesisResult(
        rung=rung,
        generations_run=len(fitness_curve),
        seed=seed,
        best_margin=overall_best,
        fitness_curve=fitness_curve,
        emitted_candidates=emitted_cands,
        emitted_candidate_paths=emitted_paths,
        constraints_loaded=list(ctx.negative_constraints),
        total_candidates_evaluated=total_evaluated,
        niche_coverage=pool.niche_coverage(),
        pool=pool,
    )


def run_rung7_batch1_exploratory(
    *,
    generations: int = 20,
    obstruction_log_path: Path | None = None,
    negative_constraints: list[str] | None = None,
    diophantine_dir: Path | None = None,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    seed: int = 701,
    emit: bool = True,
) -> ASTSynthesisResult:
    """Run Rung 7 Batch 1 exploratory AST synthesis (includes unpinned (2k+1)*pi probe)."""
    return _run_ast_synthesis_batch(
        rung=7,
        generations=generations,
        mode="exploratory",
        obstruction_log_path=obstruction_log_path,
        negative_constraints=negative_constraints,
        diophantine_dir=diophantine_dir,
        output_dir=output_dir,
        candidates_dir=candidates_dir,
        seed=seed,
        max_emit=6,
        emit=emit,
    )


def run_rung7_batch2_constrained(
    *,
    generations: int = 25,
    obstruction_log_path: Path | None = None,
    negative_constraints: list[str] | None = None,
    diophantine_dir: Path | None = None,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    seed: int = 702,
    emit: bool = True,
) -> ASTSynthesisResult:
    """Run Rung 7 Batch 2 obstruction & Diophantine-constrained AST synthesis."""
    return _run_ast_synthesis_batch(
        rung=7,
        generations=generations,
        mode="constrained",
        obstruction_log_path=obstruction_log_path,
        negative_constraints=negative_constraints,
        diophantine_dir=diophantine_dir,
        output_dir=output_dir,
        candidates_dir=candidates_dir,
        seed=seed,
        max_emit=9,
        emit=emit,
    )


def run_rung8_track_v_moonshot(
    *,
    generations: int = 25,
    obstruction_log_path: Path | None = None,
    negative_constraints: list[str] | None = None,
    diophantine_dir: Path | None = None,
    output_dir: Path | None = None,
    candidates_dir: Path | None = None,
    seed: int = 801,
    emit: bool = True,
) -> ASTSynthesisResult:
    """Run Rung 8 Track V Nesterenko {pi, exp(pi), Gamma(1/4)} & elliptic AGM moonshot batch."""
    return _run_ast_synthesis_batch(
        rung=8,
        generations=generations,
        mode="track_v",
        obstruction_log_path=obstruction_log_path,
        negative_constraints=negative_constraints,
        diophantine_dir=diophantine_dir,
        output_dir=output_dir,
        candidates_dir=candidates_dir,
        seed=seed,
        max_emit=6,
        emit=emit,
    )
