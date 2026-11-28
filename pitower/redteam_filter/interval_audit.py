"""High-precision (500 to 2000+ dps) mpmath.iv rigorous interval arithmetic fuzzer and zero-estimate auditor.

Evaluates every InequalityCheckSpec across its parameter_sweep using rigorous interval
enclosures at 500–2000 decimal digits (no float truncation of decimal literals). Also enforces
non-vanishing / zero-estimate checks on FitnessMetrics and rigorous branch-pin verification.
"""

from __future__ import annotations

import ast
import io
import itertools
import math
import re
import tokenize
from typing import Any

import mpmath as mp
from mpmath import iv

from contracts.schemas import CandidateRecord, InequalityCheckSpec, IntervalAuditOutcome
from redteam_filter.prove_tet3_nonint import iv_workdps

MAX_SWEEP_POINTS_PER_CHECK = 512
DEFAULT_PRECISION_DPS = 500
HIGH_PRECISION_DPS = 2000
MAX_PRECISION_DPS = 2000

_NUMERIC_STR_RE = re.compile(r"^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?$")
_LONG_DIGIT_LITERAL_RE = re.compile(r"\d{80,}")

IV_REAL_TYPE = type(iv.mpf(1))
IV_COMPLEX_TYPE = type(iv.mpc(0, 1))


def _to_iv_number(val: int | float | str | mp.mpf | iv.mpf | iv.mpc) -> iv.mpf | iv.mpc:
    """Convert a scalar value into a rigorous mpmath.iv interval at current iv.dps."""
    if isinstance(val, (IV_REAL_TYPE, IV_COMPLEX_TYPE)):
        return val
    if isinstance(val, bool):
        return iv.mpf(int(val))
    if isinstance(val, int):
        return iv.mpf(val)
    if isinstance(val, str):
        return iv.mpf(val)
    if isinstance(val, float):
        if math.isnan(val) or math.isinf(val):
            raise ValueError(f"Non-finite numeric value: {val}")
        # Use repr(val) so e.g. 0.1 becomes exact decimal interval enclosure for 0.1
        return iv.mpf(repr(val))
    if isinstance(val, mp.mpf):
        return iv.mpf(val)
    raise TypeError(f"Unsupported numeric type for interval evaluation: {type(val).__name__}")


def _rewrite_numeric_literals(expr: str) -> str:
    """Wrap decimal/scientific numeric literals in `_num("...")` so Python AST never truncates to float."""
    normalized = expr.replace("^", "**")
    tokens = list(tokenize.generate_tokens(io.StringIO(normalized).readline))
    out_parts: list[str] = []
    prev_end = (1, 0)
    lines = normalized.splitlines(keepends=True)

    def _slice_between(start: tuple[int, int], end: tuple[int, int]) -> str:
        s_line, s_col = start
        e_line, e_col = end
        if s_line == e_line:
            return lines[s_line - 1][s_col:e_col] if s_line <= len(lines) else ""
        chunks = [lines[s_line - 1][s_col:]]
        for ln in range(s_line, e_line - 1):
            chunks.append(lines[ln])
        if e_line <= len(lines):
            chunks.append(lines[e_line - 1][:e_col])
        return "".join(chunks)

    for tok in tokens:
        if tok.type in (tokenize.ENDMARKER, tokenize.NEWLINE, tokenize.NL):
            continue
        out_parts.append(_slice_between(prev_end, tok.start))
        if tok.type == tokenize.NUMBER:
            raw = tok.string
            if raw.lower().endswith("j"):
                imag_part = raw[:-1]
                out_parts.append(f"_imag({imag_part!r})")
            else:
                out_parts.append(f"_num({raw!r})")
        else:
            out_parts.append(tok.string)
        prev_end = tok.end

    return "".join(out_parts)


def _iv_is_finite(val: iv.mpf | iv.mpc) -> bool:
    """Return True iff interval endpoints are all finite (no NaN or Inf)."""
    if isinstance(val, IV_COMPLEX_TYPE):
        return _iv_is_finite(val.real) and _iv_is_finite(val.imag)
    lo = mp.make_mpf(val._mpi_[0])
    hi = mp.make_mpf(val._mpi_[1])
    return bool(mp.isfinite(lo) and mp.isfinite(hi))


def _iv_real_endpoints(val: iv.mpf | iv.mpc) -> tuple[mp.mpf, mp.mpf]:
    """Extract (lower, upper) mp.mpf endpoints for a real interval."""
    if isinstance(val, IV_COMPLEX_TYPE):
        if not (val.imag == 0):
            raise ValueError(f"Expected real interval, got complex interval {val}")
        val = val.real
    return mp.make_mpf(val._mpi_[0]), mp.make_mpf(val._mpi_[1])


def _iv_floor(x: iv.mpf) -> iv.mpf:
    lo, hi = _iv_real_endpoints(x)
    with mp.workdps(iv.dps + 20):
        return iv.mpf([mp.floor(lo), mp.floor(hi)])


def _iv_ceil(x: iv.mpf) -> iv.mpf:
    lo, hi = _iv_real_endpoints(x)
    with mp.workdps(iv.dps + 20):
        return iv.mpf([mp.ceil(lo), mp.ceil(hi)])


def _iv_frac(x: iv.mpf) -> iv.mpf:
    return x - _iv_floor(x)


def _iv_dist_int(x: iv.mpf) -> iv.mpf:
    """Rigorous enclosure of distance from x to nearest integer: min(x - floor(x), ceil(x) - x)."""
    f = _iv_frac(x)
    return _iv_min(f, iv.mpf(1) - f)


def _iv_min(*args: iv.mpf) -> iv.mpf:
    if not args:
        raise ValueError("min() requires at least one argument")
    los = [_iv_real_endpoints(a)[0] for a in args]
    his = [_iv_real_endpoints(a)[1] for a in args]
    return iv.mpf([min(los), min(his)])


def _iv_max(*args: iv.mpf) -> iv.mpf:
    if not args:
        raise ValueError("max() requires at least one argument")
    los = [_iv_real_endpoints(a)[0] for a in args]
    his = [_iv_real_endpoints(a)[1] for a in args]
    return iv.mpf([max(los), max(his)])


def _iv_atan(x: iv.mpf) -> iv.mpf:
    """Monotone interval enclosure for atan(x) with outward safety pad."""
    lo, hi = _iv_real_endpoints(x)
    dps = iv.dps
    with mp.workdps(dps + 30):
        eps = mp.mpf(10) ** (-(dps + 15))
        a_lo = mp.atan(lo) - eps
        a_hi = mp.atan(hi) + eps
    return iv.mpf([a_lo, a_hi])


def _iv_asin(x: iv.mpf) -> iv.mpf:
    """Monotone interval enclosure for asin(x) on [-1, 1] with outward safety pad."""
    lo, hi = _iv_real_endpoints(x)
    if lo < -1 or hi > 1:
        raise ValueError("asin requires interval inside [-1, 1]")
    dps = iv.dps
    with mp.workdps(dps + 30):
        eps = mp.mpf(10) ** (-(dps + 15))
        a_lo = mp.asin(lo) - eps
        a_hi = mp.asin(hi) + eps
    return iv.mpf([a_lo, a_hi])


def _iv_acos(x: iv.mpf) -> iv.mpf:
    """Antitone interval enclosure for acos(x) on [-1, 1] with outward safety pad."""
    lo, hi = _iv_real_endpoints(x)
    if lo < -1 or hi > 1:
        raise ValueError("acos requires interval inside [-1, 1]")
    dps = iv.dps
    with mp.workdps(dps + 30):
        eps = mp.mpf(10) ** (-(dps + 15))
        a_lo = mp.acos(hi) - eps
        a_hi = mp.acos(lo) + eps
    return iv.mpf([a_lo, a_hi])


def _iv_factorial(x: iv.mpf) -> iv.mpf:
    lo, hi = _iv_real_endpoints(x)
    if lo == hi and lo == mp.floor(lo) and lo >= 0:
        n = int(lo)
        return iv.mpf(math.factorial(n))
    return iv.gamma(x + 1)


def _iv_lgamma(x: iv.mpf) -> iv.mpf:
    """Monotone-safe enclosure of log(gamma(x)) for x > 0."""
    lo, hi = _iv_real_endpoints(x)
    if lo <= 0:
        raise ValueError("lgamma requires strictly positive interval argument")
    return iv.log(iv.gamma(x))


def _iv_tetration(base: iv.mpf, height: iv.mpf) -> iv.mpf:
    lo, hi = _iv_real_endpoints(height)
    if lo != hi or lo != mp.floor(lo) or lo < 0 or lo > 4:
        raise ValueError("tetration(base, height) requires integer height in {0, 1, 2, 3, 4}")
    h = int(lo)
    if h == 0:
        return iv.mpf(1)
    if h == 1:
        return base
    if h == 2:
        return base ** base
    if h == 3:
        return base ** (base ** base)
    # h == 4: exp(tet3 * log(base))
    return iv.exp((base ** (base ** base)) * iv.log(base))


def _build_iv_env(
    extra_params: dict[str, Any] | None = None,
) -> tuple[dict[str, iv.mpf | iv.mpc], dict[str, Any]]:
    """Build variable and function environments at current iv.dps."""
    pi_val = iv.mpf(iv.pi)
    e_val = iv.mpf(iv.e)
    params = extra_params or {}

    x_val = _to_iv_number(params["x"]) if "x" in params else pi_val
    is_real_pos = isinstance(x_val, IV_REAL_TYPE) and (x_val > 0) is True
    safe_tet_base = is_real_pos and ((x_val <= iv.mpf("4.5")) is True)

    ln10 = iv.log(iv.mpf(10))
    ln2 = iv.log(iv.mpf(2))

    variables: dict[str, iv.mpf | iv.mpc] = {
        "x": x_val,
        "pi": pi_val,
        "e": e_val,
        "E": e_val,
        "I": iv.mpc(0, 1),
        "i": iv.mpc(0, 1),
        "tet1": x_val,
        "ln_pi": iv.log(pi_val),
        "log_pi": iv.log(pi_val),
    }

    if safe_tet_base:
        tet2 = x_val ** x_val
        tet3 = x_val ** tet2
        log_x = iv.log(x_val)
        log_tet4 = tet3 * log_x
        variables["tet2"] = tet2
        variables["tet3"] = tet3
        variables["log_tet4"] = log_tet4
        variables["ln_tet4"] = log_tet4
        variables["log10_tet4"] = log_tet4 / ln10
        variables["log2_tet4"] = log_tet4 / ln2
        if (log_tet4 < iv.mpf(10000)) is True:
            variables["tet4"] = iv.exp(log_tet4)

    for key, raw_val in params.items():
        if key == "x":
            continue
        if isinstance(raw_val, (int, float, mp.mpf, IV_REAL_TYPE, IV_COMPLEX_TYPE)) and not isinstance(raw_val, bool):
            variables[key] = _to_iv_number(raw_val)
        elif isinstance(raw_val, str) and _NUMERIC_STR_RE.match(raw_val.strip()):
            variables[key] = iv.mpf(raw_val.strip())

    functions: dict[str, Any] = {
        "_num": lambda s: iv.mpf(s),
        "_imag": lambda s: iv.mpc(0, iv.mpf(s)),
        "log": iv.log,
        "ln": iv.log,
        "log10": lambda z: iv.log(z) / ln10,
        "log2": lambda z: iv.log(z) / ln2,
        "exp": iv.exp,
        "sin": iv.sin,
        "cos": iv.cos,
        "tan": iv.tan,
        "sinh": lambda z: (iv.exp(z) - iv.exp(-z)) / 2,
        "cosh": lambda z: (iv.exp(z) + iv.exp(-z)) / 2,
        "tanh": lambda z: (iv.exp(z) - iv.exp(-z)) / (iv.exp(z) + iv.exp(-z)),
        "asin": _iv_asin,
        "acos": _iv_acos,
        "atan": _iv_atan,
        "abs": abs,
        "fabs": abs,
        "Abs": abs,
        "sqrt": iv.sqrt,
        "cbrt": lambda z: z ** (iv.mpf(1) / iv.mpf(3)),
        "pow": lambda a, b: a ** b,
        "min": _iv_min,
        "max": _iv_max,
        "floor": _iv_floor,
        "ceil": _iv_ceil,
        "frac": _iv_frac,
        "dist_int": _iv_dist_int,
        "factorial": _iv_factorial,
        "gamma": iv.gamma,
        "Gamma": iv.gamma,
        "lgamma": _iv_lgamma,
        "agm": iv.agm,
        "tetration": _iv_tetration,
    }
    return variables, functions


def _eval_ast_node(
    node: ast.AST,
    variables: dict[str, iv.mpf | iv.mpc],
    functions: dict[str, Any],
) -> iv.mpf | iv.mpc:
    """Safely evaluate a restricted arithmetic AST node over mpmath.iv."""
    if isinstance(node, ast.Expression):
        return _eval_ast_node(node.body, variables, functions)

    if isinstance(node, ast.Constant):
        if isinstance(node.value, (int, float)):
            return _to_iv_number(node.value)
        if isinstance(node.value, str):
            return node.value  # type: ignore[return-value]  # passed to _num/_imag
        raise ValueError(f"Unsupported constant in expression: {node.value!r}")

    if isinstance(node, ast.Name):
        if node.id in variables:
            return variables[node.id]
        raise KeyError(f"Unknown variable '{node.id}' in interval expression.")

    if isinstance(node, ast.UnaryOp):
        operand = _eval_ast_node(node.operand, variables, functions)
        if isinstance(node.op, ast.UAdd):
            return +operand
        if isinstance(node.op, ast.USub):
            return -operand
        raise ValueError(f"Unsupported unary operator: {type(node.op).__name__}")

    if isinstance(node, ast.BinOp):
        left = _eval_ast_node(node.left, variables, functions)
        right = _eval_ast_node(node.right, variables, functions)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Div):
            return left / right
        if isinstance(node.op, ast.Pow):
            return left ** right
        if isinstance(node.op, ast.FloorDiv):
            return _iv_floor(left / right)
        raise ValueError(f"Unsupported binary operator: {type(node.op).__name__}")

    if isinstance(node, ast.Call):
        if not isinstance(node.func, ast.Name):
            raise ValueError("Only direct function calls are allowed in interval expressions.")
        fname = node.func.id
        if fname not in functions:
            raise KeyError(f"Unsupported function '{fname}' in interval expression.")
        if node.keywords:
            raise ValueError(f"Keyword arguments not supported in call to '{fname}'.")
        args = [_eval_ast_node(arg, variables, functions) for arg in node.args]
        return functions[fname](*args)

    raise ValueError(f"Unsupported AST node '{type(node).__name__}' in interval expression.")


def evaluate_iv_expression(
    expr: str,
    params: dict[str, Any] | None = None,
    precision_dps: int = 500,
) -> iv.mpf | iv.mpc:
    """Evaluate a mathematical expression rigorously in mpmath.iv at `precision_dps`."""
    rewritten = _rewrite_numeric_literals(expr.strip())
    tree = ast.parse(rewritten, mode="eval")
    with iv_workdps(precision_dps):
        variables, functions = _build_iv_env(params)
        return _eval_ast_node(tree, variables, functions)


def _check_iv_relation(
    lhs: iv.mpf | iv.mpc,
    rhs: iv.mpf | iv.mpc,
    relation: str,
) -> tuple[bool, str]:
    """Rigorously verify an interval relation between lhs and rhs."""
    if not _iv_is_finite(lhs) or not _iv_is_finite(rhs):
        return False, "Non-finite interval enclosure (NaN or Inf)."

    if relation == "!=":
        diff = lhs - rhs
        if isinstance(diff, IV_COMPLEX_TYPE):
            mag = abs(diff)
            certified = (mag > 0) is True
            return certified, (
                "Certified |lhs - rhs| > 0" if certified else "Complex interval contains 0."
            )
        certified = ((lhs < rhs) is True) or ((lhs > rhs) is True)
        return certified, (
            "Certified disjoint intervals (lhs != rhs)"
            if certified
            else "Intervals overlap; cannot certify lhs != rhs."
        )

    if isinstance(lhs, IV_COMPLEX_TYPE) or isinstance(rhs, IV_COMPLEX_TYPE):
        return False, f"Ordering relation '{relation}' is invalid on complex intervals."

    if relation == "<":
        ok = (lhs < rhs) is True
    elif relation == "<=":
        ok = (lhs <= rhs) is True
    elif relation == ">":
        ok = (lhs > rhs) is True
    elif relation == ">=":
        ok = (lhs >= rhs) is True
    else:
        return False, f"Unsupported relation '{relation}'."

    if ok:
        return True, f"Certified lhs {relation} rhs"
    return False, f"Failed to certify lhs {relation} rhs (intervals violated or overlapping)."


def _iter_sweep_points(sweep: dict[str, list[int | float]]) -> list[dict[str, int | float]]:
    """Expand parameter_sweep grid deterministically."""
    if not sweep:
        return [{}]
    keys = sorted(sweep.keys())
    value_lists = [sweep[k] for k in keys]
    if any(len(vs) == 0 for vs in value_lists):
        return [{}]
    points: list[dict[str, int | float]] = []
    for combo in itertools.product(*value_lists):
        points.append(dict(zip(keys, combo)))
        if len(points) >= MAX_SWEEP_POINTS_PER_CHECK:
            break
    return points


def _format_iv_short(val: iv.mpf | iv.mpc) -> str:
    with mp.workdps(30):
        if isinstance(val, IV_COMPLEX_TYPE):
            r_lo, r_hi = mp.make_mpf(val.real._mpi_[0]), mp.make_mpf(val.real._mpi_[1])
            i_lo, i_hi = mp.make_mpf(val.imag._mpi_[0]), mp.make_mpf(val.imag._mpi_[1])
            return f"({mp.nstr(r_lo, 14)}..{mp.nstr(r_hi, 14)}) + ({mp.nstr(i_lo, 14)}..{mp.nstr(i_hi, 14)})i"
        lo, hi = mp.make_mpf(val._mpi_[0]), mp.make_mpf(val._mpi_[1])
        return f"[{mp.nstr(lo, 18)}, {mp.nstr(hi, 18)}]"


def has_zero_estimate_violation(candidate: CandidateRecord) -> bool:
    """Return True if candidate vanished identically without a valid non-vanishing certificate."""
    fit = candidate.fitness
    if not fit.vanished_identically:
        return False
    cert = (fit.non_vanishing_certificate or "").strip()
    return len(cert) == 0


def resolve_precision_dps(
    candidate: CandidateRecord,
    requested_dps: int | None = None,
) -> int:
    """Resolve interval audit precision (500 to 2000 dps) from request or candidate metadata."""
    if requested_dps is not None:
        return max(50, min(int(requested_dps), MAX_PRECISION_DPS))

    params = candidate.parameters or {}
    cert_dps = params.get("cert_dps", DEFAULT_PRECISION_DPS)
    if isinstance(cert_dps, (int, float)) and not isinstance(cert_dps, bool) and cert_dps > DEFAULT_PRECISION_DPS:
        return HIGH_PRECISION_DPS

    pslq_dps = params.get("pslq_dps", 0)
    if isinstance(pslq_dps, (int, float)) and not isinstance(pslq_dps, bool) and pslq_dps > DEFAULT_PRECISION_DPS:
        return HIGH_PRECISION_DPS

    for depth_key in ("cf_depth", "num_quotients", "cf_quotients"):
        depth_val = params.get(depth_key, 0)
        if isinstance(depth_val, (int, float)) and not isinstance(depth_val, bool) and depth_val >= 50:
            return HIGH_PRECISION_DPS

    for spec in candidate.inequalities:
        for text in (spec.lhs_expr, spec.rhs_expr):
            if _LONG_DIGIT_LITERAL_RE.search(text):
                return HIGH_PRECISION_DPS

    return DEFAULT_PRECISION_DPS


def _negate_compare_op(op: ast.cmpop) -> str | None:
    if isinstance(op, ast.Lt):
        return ">="
    if isinstance(op, ast.LtE):
        return ">"
    if isinstance(op, ast.Gt):
        return "<="
    if isinstance(op, ast.GtE):
        return "<"
    if isinstance(op, ast.Eq):
        return "!="
    if isinstance(op, ast.NotEq):
        return "=="
    return None


def _compare_op_str(op: ast.cmpop) -> str | None:
    if isinstance(op, ast.Lt):
        return "<"
    if isinstance(op, ast.LtE):
        return "<="
    if isinstance(op, ast.Gt):
        return ">"
    if isinstance(op, ast.GtE):
        return ">="
    if isinstance(op, ast.NotEq):
        return "!="
    if isinstance(op, ast.Eq):
        return "=="
    return None


def _check_iv_eq(lhs: iv.mpf | iv.mpc, rhs: iv.mpf | iv.mpc) -> bool:
    """Return True iff lhs and rhs are both degenerate identical intervals."""
    if not _iv_is_finite(lhs) or not _iv_is_finite(rhs):
        return False
    return bool((lhs == rhs) is True)


def _eval_pin_ast_node(
    node: ast.AST,
    variables: dict[str, iv.mpf | iv.mpc],
    functions: dict[str, Any],
) -> tuple[bool, bool]:
    """Evaluate a boolean/comparison AST node returning (definitely_true, definitely_false)."""
    if isinstance(node, ast.Expression):
        return _eval_pin_ast_node(node.body, variables, functions)

    if isinstance(node, ast.BoolOp):
        parts = [_eval_pin_ast_node(v, variables, functions) for v in node.values]
        if isinstance(node.op, ast.And):
            return all(t for t, _ in parts), any(f for _, f in parts)
        if isinstance(node.op, ast.Or):
            return any(t for t, _ in parts), all(f for _, f in parts)
        raise ValueError(f"Unsupported boolean operator in branch_pinning_condition: {type(node.op).__name__}")

    if isinstance(node, ast.Compare):
        cur = _eval_ast_node(node.left, variables, functions)
        all_true = True
        any_false = False
        for op, comp in zip(node.ops, node.comparators):
            nxt = _eval_ast_node(comp, variables, functions)
            op_str = _compare_op_str(op)
            neg_str = _negate_compare_op(op)
            if op_str is None or neg_str is None:
                raise ValueError(f"Unsupported comparison operator: {type(op).__name__}")
            if op_str == "==":
                ok_true = _check_iv_eq(cur, nxt)
                ok_false, _ = _check_iv_relation(cur, nxt, "!=")
            elif op_str == "!=":
                ok_true, _ = _check_iv_relation(cur, nxt, "!=")
                ok_false = _check_iv_eq(cur, nxt)
            else:
                ok_true, _ = _check_iv_relation(cur, nxt, op_str)
                ok_false, _ = _check_iv_relation(cur, nxt, neg_str)
            all_true = all_true and ok_true
            any_false = any_false or ok_false
            cur = nxt
        return all_true, any_false

    raise ValueError(
        f"branch_pinning_condition must be a comparison or conjunction, got {type(node).__name__}"
    )


def evaluate_branch_pin_iv(
    cond_str: str,
    x_val: mp.mpf | None = None,
    precision_dps: int = 530,
) -> tuple[bool, bool, str | None]:
    """Evaluate a branch_pinning_condition in mpmath.iv at `x_val` (defaults to `iv.pi`).

    Returns:
        (definitely_true, definitely_false, error_message)
    """
    cleaned = (cond_str or "").strip()
    if not cleaned:
        return False, False, "Empty branch_pinning_condition."
    if "__" in cleaned or "import" in cleaned or "lambda" in cleaned:
        return False, False, "Forbidden construct in branch_pinning_condition."

    normalized = cleaned.replace("∧", " and ").replace("&&", " and ").replace(";", " and ")
    try:
        rewritten = _rewrite_numeric_literals(normalized)
        tree = ast.parse(rewritten, mode="eval")
    except Exception as exc:
        return False, False, f"Failed to parse branch_pinning_condition '{cleaned}': {exc}"

    names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
    if "pi" in names:
        return False, False, (
            f"branch_pinning_condition '{cleaned}' circularly references literal `pi`."
        )
    if "x" not in names:
        return False, False, (
            f"branch_pinning_condition '{cleaned}' does not depend on variable `x`."
        )

    try:
        with iv_workdps(precision_dps):
            params = {"x": x_val} if x_val is not None else {}
            variables, functions = _build_iv_env(params)
            def_true, def_false = _eval_pin_ast_node(tree, variables, functions)
            return def_true, def_false, None
    except Exception as exc:
        return False, False, f"Error evaluating branch_pinning_condition '{cleaned}': {exc}"


def audit_intervals(
    candidate: CandidateRecord,
    precision_dps: int | None = None,
) -> IntervalAuditOutcome:
    """Audit all InequalityCheckSpec entries and zero-estimate claims at `precision_dps`."""
    resolved_dps = resolve_precision_dps(candidate, requested_dps=precision_dps)
    failures: list[dict[str, Any]] = []
    checks_run = 0

    # 1. Zero-estimate / non-vanishing audit
    if has_zero_estimate_violation(candidate):
        checks_run += 1
        failures.append(
            {
                "check_name": "zero_estimate_non_vanishing",
                "failure_type": "ZERO_ESTIMATE",
                "reason": (
                    "fitness.vanished_identically=True without a valid "
                    "non_vanishing_certificate (zero estimate required)."
                ),
            }
        )

    # Base numeric parameters from candidate.parameters (including large numeric strings)
    base_params: dict[str, Any] = {}
    for k, v in (candidate.parameters or {}).items():
        if isinstance(v, (int, float)) and not isinstance(v, bool):
            base_params[k] = v
        elif isinstance(v, str) and _NUMERIC_STR_RE.match(v.strip()):
            base_params[k] = v.strip()

    # 2. Interval-fuzz every InequalityCheckSpec across parameter_sweep
    with iv_workdps(resolved_dps):
        for spec in candidate.inequalities:
            sweep_points = _iter_sweep_points(spec.parameter_sweep)
            try:
                lhs_tree = ast.parse(_rewrite_numeric_literals(spec.lhs_expr.strip()), mode="eval")
                rhs_tree = ast.parse(_rewrite_numeric_literals(spec.rhs_expr.strip()), mode="eval")
            except Exception as exc:
                checks_run += 1
                failures.append(
                    {
                        "check_name": spec.name,
                        "failure_type": "INTERVAL_PARSE_ERROR",
                        "lhs_expr": spec.lhs_expr,
                        "rhs_expr": spec.rhs_expr,
                        "relation": spec.relation,
                        "reason": f"Failed to parse inequality expression: {exc}",
                    }
                )
                continue

            for point in sweep_points:
                checks_run += 1
                merged_params = dict(base_params)
                merged_params.update(point)
                try:
                    variables, functions = _build_iv_env(merged_params)
                    lhs_val = _eval_ast_node(lhs_tree, variables, functions)
                    rhs_val = _eval_ast_node(rhs_tree, variables, functions)
                    ok, detail = _check_iv_relation(lhs_val, rhs_val, spec.relation)
                    if not ok:
                        failures.append(
                            {
                                "check_name": spec.name,
                                "failure_type": "INTERVAL_VIOLATION",
                                "lhs_expr": spec.lhs_expr,
                                "rhs_expr": spec.rhs_expr,
                                "relation": spec.relation,
                                "parameters": point,
                                "lhs_interval": _format_iv_short(lhs_val),
                                "rhs_interval": _format_iv_short(rhs_val),
                                "reason": detail,
                            }
                        )
                        # Stop after first failing grid point for this check to keep verdicts concise
                        break
                except Exception as exc:
                    failures.append(
                        {
                            "check_name": spec.name,
                            "failure_type": "INTERVAL_EVAL_ERROR",
                            "lhs_expr": spec.lhs_expr,
                            "rhs_expr": spec.rhs_expr,
                            "relation": spec.relation,
                            "parameters": point,
                            "reason": f"Interval evaluation error: {exc}",
                        }
                    )
                    break

    all_passed = len(failures) == 0
    if all_passed:
        summary = (
            f"All {checks_run} interval & zero-estimate check(s) certified at {resolved_dps} dps."
        )
    else:
        summary = (
            f"{len(failures)} failure(s) out of {checks_run} check(s) at {resolved_dps} dps: "
            + "; ".join(f"{f['check_name']} ({f['failure_type']})" for f in failures[:5])
        )

    return IntervalAuditOutcome(
        precision_dps=resolved_dps,
        all_passed=all_passed,
        checks_run=checks_run,
        failures=failures,
        summary=summary,
    )
