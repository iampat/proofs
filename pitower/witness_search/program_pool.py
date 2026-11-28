"""MAP-Elites Symbolic Program Archive (`witness_search/program_pool.py`).

Indexes synthesized executable Python/SymPy proof-kernel programs across a
three-dimensional niche grid:
    (track, pi_identity_family, complexity_tier)

Every kernel program defines a pure function `evaluate_kernel(x_sym, consts=None)`
restricted to safe `sympy`/`mpmath`/`math` AST nodes (no `os`/`sys`/`subprocess`/
`open`/dunder access) and parameterized by free variable `x` (never hardcoding
literal `pi` inside symbolic residuals so fake-pi and `(2k+1)*pi` decoys
substitute genuinely).
"""

from __future__ import annotations

import ast
import math
import random
from dataclasses import asdict, dataclass, field
from typing import Any

import mpmath as mp
import sympy as sp

from contracts.schemas import CandidateRecord, InequalityCheckSpec, TargetType, TrackType

COMPLEXITY_TIERS: tuple[str, ...] = (
    "tier_1_compact",
    "tier_2_moderate",
    "tier_3_rich",
)

ALLOWED_KERNEL_MODULES: frozenset[str] = frozenset({"math", "mpmath", "sympy"})

FORBIDDEN_KERNEL_NAMES: frozenset[str] = frozenset(
    {
        "os",
        "sys",
        "subprocess",
        "socket",
        "pathlib",
        "importlib",
        "builtins",
        "ctypes",
        "shutil",
        "pickle",
        "marshal",
        "tempfile",
        "threading",
        "multiprocessing",
        "open",
        "eval",
        "exec",
        "compile",
        "__import__",
        "getattr",
        "setattr",
        "delattr",
        "hasattr",
        "globals",
        "locals",
        "vars",
        "dir",
        "breakpoint",
        "input",
        "memoryview",
    }
)

_ALLOWED_AST_NODES: tuple[type[ast.AST], ...] = (
    ast.Module,
    ast.FunctionDef,
    ast.arguments,
    ast.arg,
    ast.Import,
    ast.ImportFrom,
    ast.alias,
    ast.Return,
    ast.Assign,
    ast.AugAssign,
    ast.AnnAssign,
    ast.Expr,
    ast.If,
    ast.For,
    ast.Pass,
    ast.Break,
    ast.Continue,
    ast.BoolOp,
    ast.BinOp,
    ast.UnaryOp,
    ast.IfExp,
    ast.Compare,
    ast.Call,
    ast.Constant,
    ast.Attribute,
    ast.Subscript,
    ast.Slice,
    ast.Name,
    ast.List,
    ast.Tuple,
    ast.Dict,
    ast.Set,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
    ast.comprehension,
    ast.Load,
    ast.Store,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.Div,
    ast.FloorDiv,
    ast.Mod,
    ast.Pow,
    ast.UAdd,
    ast.USub,
    ast.Not,
    ast.And,
    ast.Or,
    ast.Eq,
    ast.NotEq,
    ast.Lt,
    ast.LtE,
    ast.Gt,
    ast.GtE,
    ast.Is,
    ast.IsNot,
    ast.In,
    ast.NotIn,
)

def _safe_import(
    name: str,
    globals: Any = None,
    locals: Any = None,
    fromlist: tuple[str, ...] = (),
    level: int = 0,
) -> Any:
    """Restricted `__import__` allowing only pure math/symbolic modules."""
    root = name.split(".")[0]
    if level != 0 or root not in ALLOWED_KERNEL_MODULES:
        raise ImportError(f"Import of module {name!r} is forbidden in kernel sandbox.")
    return __import__(name, globals, locals, fromlist, level)


_SAFE_BUILTINS: dict[str, Any] = {
    "__import__": _safe_import,
    "abs": abs,
    "all": all,
    "any": any,
    "bool": bool,
    "complex": complex,
    "dict": dict,
    "enumerate": enumerate,
    "float": float,
    "int": int,
    "isinstance": isinstance,
    "len": len,
    "list": list,
    "max": max,
    "min": min,
    "pow": pow,
    "range": range,
    "round": round,
    "set": set,
    "sorted": sorted,
    "str": str,
    "sum": sum,
    "tuple": tuple,
    "zip": zip,
    "True": True,
    "False": False,
    "None": None,
}

_SAFE_SYMPY_LOCALS: dict[str, Any] = {
    "x": sp.Symbol("x"),
    "I": sp.I,
    "i": sp.I,
    "E": sp.E,
    "e": sp.E,
    "pi": sp.pi,
    "exp": sp.exp,
    "log": sp.log,
    "ln": sp.log,
    "sin": sp.sin,
    "cos": sp.cos,
    "tan": sp.tan,
    "cot": sp.cot,
    "atan": sp.atan,
    "sqrt": sp.sqrt,
    "Abs": sp.Abs,
    "abs": sp.Abs,
    "gamma": sp.gamma,
    "Rational": sp.Rational,
}


def count_ast_nodes(source: str) -> int:
    """Count total AST nodes in a Python program source string."""
    tree = ast.parse(source)
    return sum(1 for _ in ast.walk(tree))


def classify_complexity_tier(source: str) -> tuple[str, int]:
    """Classify synthesized kernel complexity into one of 3 MAP-Elites tiers."""
    node_count = count_ast_nodes(source)
    if node_count <= 320:
        return "tier_1_compact", node_count
    if node_count <= 400:
        return "tier_2_moderate", node_count
    return "tier_3_rich", node_count


def validate_kernel_ast(source: str) -> tuple[bool, str | None]:
    """Validate that `source` uses only safe pure-math AST nodes and defines `evaluate_kernel`."""
    if not source or not source.strip():
        return False, "Empty synthesized_program_source."

    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return False, f"SyntaxError in synthesized kernel: {exc}"

    has_evaluate_kernel = False
    for node in ast.walk(tree):
        if not isinstance(node, _ALLOWED_AST_NODES):
            return False, f"Disallowed AST node type: {type(node).__name__}"

        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod not in ALLOWED_KERNEL_MODULES:
                    return False, f"Forbidden import module: {alias.name}"

        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod not in ALLOWED_KERNEL_MODULES:
                return False, f"Forbidden from-import module: {node.module}"

        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_KERNEL_NAMES or node.id.startswith("__"):
                return False, f"Forbidden identifier in kernel AST: {node.id}"

        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("_"):
                return False, f"Forbidden private/dunder attribute access: {node.attr}"

        elif isinstance(node, ast.FunctionDef):
            if node.name.startswith("__"):
                return False, f"Forbidden function name: {node.name}"
            if node.name == "evaluate_kernel":
                if len(node.args.args) < 1:
                    return False, "evaluate_kernel must accept at least one argument (x_sym)."
                has_evaluate_kernel = True

    if not has_evaluate_kernel:
        return False, "Kernel source must define `evaluate_kernel(x_sym, consts=None)`."

    return True, None


@dataclass(frozen=True)
class KernelExecutionResult:
    """Normalized execution output from a synthesized proof-kernel program."""

    residual_expr_sympy: str
    branch_pinning_condition: str | None
    branch_pin_satisfied_at_pi: bool
    log_analytic_upper_bound: float
    log_integrality_lower_bound: float
    margin: float
    vanished_identically: bool
    non_vanishing_certificate: str | None
    auxiliary_expression: str
    inequalities: tuple[InequalityCheckSpec, ...]
    lean_statement_hint: str | None
    pi_identity_family: str
    identity_name: str
    analytic_expression: str
    role_in_proof: str
    uses_pi_identity: bool
    required_for_validity: bool
    proof_sketch_steps: tuple[str, ...]
    parameters: dict[str, Any]
    decoy_test_hook: dict[str, Any]
    residual_at_pi_abs: float


def _parse_sympy_residual_safe(expr_str: str) -> sp.Expr:
    from sympy.parsing.sympy_parser import parse_expr

    return parse_expr(expr_str, local_dict=_SAFE_SYMPY_LOCALS, evaluate=True)


def execute_kernel_program(
    source: str,
    *,
    consts: dict[str, Any] | None = None,
    precision_dps: int = 120,
) -> KernelExecutionResult:
    """Safely compile and execute `evaluate_kernel` in symbolic and numeric modes."""
    ok, err = validate_kernel_ast(source)
    if not ok:
        raise ValueError(f"Unsafe or invalid kernel source: {err}")

    ns: dict[str, Any] = {
        "__builtins__": _SAFE_BUILTINS,
        "math": math,
        "mpmath": mp,
        "mp": mp,
        "sympy": sp,
        "sp": sp,
    }
    code = compile(source, "<synthesized_kernel>", "exec")
    exec(code, ns, ns)  # noqa: S102
    fn = ns["evaluate_kernel"]

    x_sym = sp.Symbol("x")
    sym_out = fn(x_sym, dict(consts or {}))
    if not isinstance(sym_out, dict):
        raise TypeError("evaluate_kernel must return a dict")

    raw_res = sym_out.get("residual_expr", "")
    if isinstance(raw_res, sp.Basic):
        res_expr = raw_res
        res_str = str(raw_res)
    else:
        res_str = str(raw_res).strip()
        res_expr = _parse_sympy_residual_safe(res_str) if res_str else sp.Integer(1)

    uses_pi_id = bool(sym_out.get("uses_pi_identity", True))
    if uses_pi_id:
        if res_expr.has(sp.pi):
            raise ValueError(
                f"Symbolic residual '{res_str}' hardcodes literal `pi`; must depend on free `x`."
            )
        if x_sym not in res_expr.free_symbols:
            raise ValueError(
                f"Symbolic residual '{res_str}' must depend on free symbol `x`."
            )

    with mp.workdps(max(120, precision_dps)):
        num_out = fn(mp.pi, mp)
        if not isinstance(num_out, dict):
            raise TypeError("evaluate_kernel numeric mode must return a dict")
        res_val = num_out.get("residual_value", mp.mpf(1))
        res_abs = float(abs(res_val))
        pin_ok = bool(num_out.get("branch_pin_satisfied", True))

    ineq_specs: list[InequalityCheckSpec] = []
    for item in sym_out.get("inequalities", []):
        if isinstance(item, InequalityCheckSpec):
            ineq_specs.append(item)
        elif isinstance(item, dict):
            ineq_specs.append(InequalityCheckSpec.model_validate(item))

    log_up = float(sym_out.get("log_analytic_upper_bound", 0.0))
    log_lo = float(sym_out.get("log_integrality_lower_bound", 0.0))
    margin = float(sym_out.get("margin", log_up - log_lo))
    branch_pin = sym_out.get("branch_pin")
    if branch_pin is not None:
        branch_pin = str(branch_pin).strip() or None

    return KernelExecutionResult(
        residual_expr_sympy=res_str,
        branch_pinning_condition=branch_pin,
        branch_pin_satisfied_at_pi=pin_ok,
        log_analytic_upper_bound=log_up,
        log_integrality_lower_bound=log_lo,
        margin=margin,
        vanished_identically=bool(sym_out.get("vanished_identically", False)),
        non_vanishing_certificate=sym_out.get("non_vanishing_certificate"),
        auxiliary_expression=str(sym_out.get("auxiliary_expression", "")),
        inequalities=tuple(ineq_specs),
        lean_statement_hint=sym_out.get("lean_statement_hint"),
        pi_identity_family=str(sym_out.get("pi_identity_family", "euler_period_pinned")),
        identity_name=str(sym_out.get("identity_name", "euler_identity")),
        analytic_expression=str(sym_out.get("analytic_expression", "exp(i*pi) + 1 = 0")),
        role_in_proof=str(sym_out.get("role_in_proof", "")),
        uses_pi_identity=uses_pi_id,
        required_for_validity=bool(sym_out.get("required_for_validity", uses_pi_id)),
        proof_sketch_steps=tuple(str(s) for s in sym_out.get("proof_sketch_steps", [])),
        parameters=dict(sym_out.get("parameters", {})),
        decoy_test_hook=dict(sym_out.get("decoy_test_hook", {})),
        residual_at_pi_abs=res_abs,
    )


@dataclass
class ProgramEntry:
    """Single synthesized program entry stored in the MAP-Elites archive."""

    program_id: str
    track: TrackType
    target: TargetType
    pi_identity_family: str
    complexity_tier: str
    ast_node_count: int
    source: str
    generation: int
    parent_id: str | None
    mutation_op: str
    candidate: CandidateRecord
    margin: float

    @property
    def niche_key(self) -> tuple[str, str, str]:
        """Return MAP-Elites grid key `(track, pi_identity_family, complexity_tier)`."""
        return (self.track, self.pi_identity_family, self.complexity_tier)

    def to_summary_dict(self) -> dict[str, Any]:
        return {
            "program_id": self.program_id,
            "track": self.track,
            "target": self.target,
            "pi_identity_family": self.pi_identity_family,
            "complexity_tier": self.complexity_tier,
            "ast_node_count": self.ast_node_count,
            "generation": self.generation,
            "parent_id": self.parent_id,
            "mutation_op": self.mutation_op,
            "candidate_id": self.candidate.candidate_id,
            "margin": None if math.isinf(self.margin) else self.margin,
            "branch_pinning_condition": self.candidate.branch_pinning_condition,
        }


class MapElitesProgramPool:
    """MAP-Elites quality-diversity archive indexed by `(track, pi_identity_family, complexity_tier)`."""

    def __init__(self) -> None:
        self.archive: dict[tuple[str, str, str], ProgramEntry] = {}
        self.history: list[ProgramEntry] = []

    def __len__(self) -> int:
        return len(self.archive)

    def add(self, entry: ProgramEntry) -> bool:
        """Insert `entry` if its niche is empty or if it improves the niche elite."""
        self.history.append(entry)
        key = entry.niche_key
        current = self.archive.get(key)
        if current is None:
            self.archive[key] = entry
            return True

        # Lower effective margin wins; break exact ties by more compact AST
        if entry.margin < current.margin - 1e-12:
            self.archive[key] = entry
            return True
        if abs(entry.margin - current.margin) <= 1e-12 and (
            entry.ast_node_count < current.ast_node_count
        ):
            self.archive[key] = entry
            return True
        return False

    def get(self, niche_key: tuple[str, str, str]) -> ProgramEntry | None:
        return self.archive.get(niche_key)

    def elites(self, track: str | None = None) -> list[ProgramEntry]:
        """Return archived elites sorted by `(margin, ast_node_count, program_id)`."""
        items = [
            e for e in self.archive.values() if track is None or e.track == track
        ]
        items.sort(key=lambda e: (e.margin, e.ast_node_count, e.program_id))
        return items

    def sample_parent(
        self,
        rng: random.Random,
        *,
        track_filter: str | None = None,
        prefer_negative: bool = True,
    ) -> ProgramEntry | None:
        """Sample a parent elite from the archive for AST mutation."""
        pool = self.elites(track=track_filter)
        if not pool:
            return None
        if prefer_negative:
            neg = [e for e in pool if math.isfinite(e.margin) and e.margin < 0.0]
            if neg and rng.random() < 0.65:
                return rng.choice(neg)
        return rng.choice(pool)

    def niche_coverage(self) -> dict[str, Any]:
        """Return niche coverage statistics across tracks, identity families, and tiers."""
        by_track: dict[str, int] = {}
        by_family: dict[str, int] = {}
        by_tier: dict[str, int] = {}
        best_margin_by_track: dict[str, float | None] = {}

        for entry in self.archive.values():
            by_track[entry.track] = by_track.get(entry.track, 0) + 1
            by_family[entry.pi_identity_family] = by_family.get(entry.pi_identity_family, 0) + 1
            by_tier[entry.complexity_tier] = by_tier.get(entry.complexity_tier, 0) + 1
            cur_best = best_margin_by_track.get(entry.track)
            m = entry.margin if math.isfinite(entry.margin) else None
            if m is not None and (cur_best is None or m < cur_best):
                best_margin_by_track[entry.track] = m
            elif entry.track not in best_margin_by_track:
                best_margin_by_track[entry.track] = None

        return {
            "total_niches": len(self.archive),
            "total_evaluated": len(self.history),
            "by_track": by_track,
            "by_pi_identity_family": by_family,
            "by_complexity_tier": by_tier,
            "best_margin_by_track": best_margin_by_track,
        }

    def summary_rows(self) -> list[dict[str, Any]]:
        return [e.to_summary_dict() for e in self.elites()]
