"""Safe isolated subprocess sandbox gate for Round 2 synthesized proof-kernel programs.

Performs:
  1. Static AST whitelist & security verification (blocks forbidden modules like
     os/sys/subprocess/socket/pathlib/open/eval/exec and all dunder attribute escapes).
  2. Isolated Python (`-I`) subprocess execution with a strict wall-clock timeout
     (<= 5.0s) and restricted `__builtins__`.
  3. Evaluates `evaluate_kernel(x_val, mp_ctx)` (or `evaluate_kernel(x_sym, consts)`)
     on `pi` and on the fake-pi decoy suite, returning REJECTED_SANDBOX_TIMEOUT,
     REJECTED_MALFORMED, REJECTED_AMBIGUOUS_PERIOD_BRANCH, or REJECTED_MISSING_PI_IDENTITY
     if unsafe, slow, broken, or decoy-surviving.
"""

from __future__ import annotations

import ast
import json
import subprocess
import sys
from dataclasses import dataclass
from typing import Any

import mpmath as mp

from contracts.schemas import CandidateRecord, VerdictStatus
from redteam_filter.decoy_bases import (
    DECOY_NONZERO_THRESHOLD,
    INTERNAL_DPS,
    PI_ZERO_THRESHOLD,
    DecoyConstant,
    get_decoy_suite,
    is_round3_candidate,
)
from redteam_filter.interval_audit import evaluate_branch_pin_iv

DEFAULT_SANDBOX_TIMEOUT_SECONDS = 5.0

_ALLOWED_IMPORTS = frozenset({"mpmath", "sympy", "math"})

_FORBIDDEN_NAMES = frozenset(
    {
        "os",
        "sys",
        "subprocess",
        "socket",
        "pathlib",
        "shutil",
        "ctypes",
        "importlib",
        "builtins",
        "open",
        "eval",
        "exec",
        "compile",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "dir",
        "input",
        "breakpoint",
        "exit",
        "quit",
        "multiprocessing",
        "threading",
        "pickle",
        "marshal",
        "pty",
        "fcntl",
        "signal",
        "tempfile",
        "urllib",
        "http",
        "requests",
        "inspect",
        "io",
    }
)

_ALLOWED_AST_NODES = (
    ast.Module,
    ast.FunctionDef,
    ast.Return,
    ast.Assign,
    ast.AugAssign,
    ast.AnnAssign,
    ast.Expr,
    ast.If,
    ast.For,
    ast.While,
    ast.Break,
    ast.Continue,
    ast.Pass,
    ast.Import,
    ast.ImportFrom,
    ast.alias,
    ast.arguments,
    ast.arg,
    ast.BinOp,
    ast.UnaryOp,
    ast.BoolOp,
    ast.Compare,
    ast.IfExp,
    ast.Call,
    ast.Attribute,
    ast.Subscript,
    ast.Slice,
    ast.Name,
    ast.Constant,
    ast.List,
    ast.Tuple,
    ast.Dict,
    ast.Set,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
    ast.comprehension,
    ast.keyword,
    ast.JoinedStr,
    ast.FormattedValue,
    ast.Load,
    ast.Store,
    ast.Del,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.Div,
    ast.FloorDiv,
    ast.Mod,
    ast.Pow,
    ast.LShift,
    ast.RShift,
    ast.BitOr,
    ast.BitXor,
    ast.BitAnd,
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
    ast.And,
    ast.Or,
    ast.Not,
    ast.UAdd,
    ast.USub,
    ast.Invert,
)


@dataclass(frozen=True)
class SandboxAuditResult:
    """Outcome of static AST + isolated subprocess sandbox evaluation."""

    passed: bool
    status: VerdictStatus
    failure_mode: str | None = None
    counterexample_trace: str | None = None
    kernel_outputs: dict[str, Any] | None = None


def audit_program_ast(source: str) -> tuple[bool, str | None]:
    """Verify `source` satisfies the restricted math AST whitelist and defines `evaluate_kernel`."""
    if not source or not source.strip():
        return False, "Empty synthesized_program_source."

    try:
        tree = ast.parse(source, mode="exec")
    except SyntaxError as exc:
        return False, f"SyntaxError in synthesized_program_source: {exc}"

    has_evaluate_kernel = False
    for node in ast.walk(tree):
        if not isinstance(node, _ALLOWED_AST_NODES):
            return False, f"Forbidden AST construct '{type(node).__name__}' in synthesized_program_source."

        if isinstance(node, ast.FunctionDef) and node.name == "evaluate_kernel":
            has_evaluate_kernel = True

        if isinstance(node, ast.Name):
            if node.id.startswith("__") or node.id in _FORBIDDEN_NAMES:
                return False, f"Forbidden identifier '{node.id}' in synthesized_program_source."

        if isinstance(node, ast.Attribute):
            if node.attr.startswith("__") or node.attr in _FORBIDDEN_NAMES:
                return False, f"Forbidden attribute '{node.attr}' in synthesized_program_source."
            if node.attr == "pi" and isinstance(node.value, ast.Name) and node.value.id in ("sp", "sympy", "mp", "mpmath", "math"):
                return False, "synthesized_program_source circularly references literal `.pi`."

        if isinstance(node, ast.Import):
            for alias in node.names:
                top_mod = alias.name.split(".")[0]
                if top_mod not in _ALLOWED_IMPORTS:
                    return False, f"Forbidden import '{alias.name}' in synthesized_program_source."

        if isinstance(node, ast.ImportFrom):
            mod_name = node.module or ""
            top_mod = mod_name.split(".")[0]
            if top_mod not in _ALLOWED_IMPORTS:
                return False, f"Forbidden import-from '{mod_name}' in synthesized_program_source."
            for alias in node.names:
                if alias.name == "*":
                    return False, "Wildcard import '*' forbidden in synthesized_program_source."
                if alias.name == "pi":
                    return False, "Circular import of literal 'pi' forbidden in synthesized_program_source."

    if not has_evaluate_kernel:
        return False, "synthesized_program_source must define `evaluate_kernel(x_val, mp_ctx)`."

    return True, None


_SUBPROCESS_HARNESS = r"""
import inspect
import json
import math
import sys

import mpmath as mp
import sympy as sp

_ALLOWED_IMPORTS = {"mpmath", "sympy", "math"}

def _safe_import(name, globals=None, locals=None, fromlist=(), level=0):
    top = name.split(".")[0]
    if top not in _ALLOWED_IMPORTS:
        raise ImportError(f"Import of '{name}' is blocked in sandbox.")
    return __import__(name, globals, locals, fromlist, level)

_SAFE_BUILTINS = {
    "abs": abs,
    "all": all,
    "any": any,
    "bool": bool,
    "complex": complex,
    "dict": dict,
    "enumerate": enumerate,
    "filter": filter,
    "float": float,
    "int": int,
    "isinstance": isinstance,
    "len": len,
    "list": list,
    "map": map,
    "max": max,
    "min": min,
    "pow": pow,
    "range": range,
    "reversed": reversed,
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
    "__import__": _safe_import,
}

class _HybridCtx:
    def __init__(self, x_val):
        self._x = x_val
        self.I = mp.mpc(0, 1)
        self.i = mp.mpc(0, 1)

    def __getattr__(self, name):
        return getattr(mp, name)

    def _consts_dict(self):
        x = self._x
        if isinstance(x, sp.Basic):
            return {"x": x}
        out = {"x": x, "tet1": x}
        if x > 0 and x <= mp.mpf("4.5"):
            tet2 = x ** x
            tet3 = x ** tet2
            ln_x = mp.log(x)
            out["tet2"] = tet2
            out["tet3"] = tet3
            out["ln_x"] = ln_x
            out["log_tet4"] = tet3 * ln_x
        elif x > 0:
            out["ln_x"] = mp.log(x)
        return out

    def __getitem__(self, key):
        return self._consts_dict()[key]

    def get(self, key, default=None):
        return self._consts_dict().get(key, default)

def _extract_residual_and_meta(raw, x_val, x_sym):
    residual_val = None
    branch_pin_str = None
    branch_pin_ok = None
    has_residual = False
    circular_pi = False
    vanished = False

    if isinstance(raw, dict):
        for rkey in ("residual", "residual_value", "pi_residual", "residual_expr", "R"):
            if rkey in raw and raw[rkey] is not None:
                residual_val = raw[rkey]
                has_residual = True
                break
        if "branch_pin" in raw and isinstance(raw["branch_pin"], str):
            branch_pin_str = raw["branch_pin"]
        if "branch_pinning_condition" in raw and isinstance(raw["branch_pinning_condition"], str):
            branch_pin_str = raw["branch_pinning_condition"]
        if "branch_pin_ok" in raw and isinstance(raw["branch_pin_ok"], bool):
            branch_pin_ok = raw["branch_pin_ok"]
        elif "branch_pin_satisfied" in raw and isinstance(raw["branch_pin_satisfied"], bool):
            branch_pin_ok = raw["branch_pin_satisfied"]
        vanished = bool(raw.get("vanished_identically", False))
    elif isinstance(raw, (tuple, list)) and len(raw) > 0:
        residual_val = raw[0]
        has_residual = True
    else:
        residual_val = raw
        has_residual = True

    res_abs_str = None
    res_finite = True
    if has_residual and residual_val is not None:
        if isinstance(residual_val, sp.Basic):
            if x_sym in residual_val.free_symbols:
                fn = sp.lambdify(x_sym, residual_val, modules="mpmath")
                num_val = mp.mpc(fn(x_val))
            else:
                num_val = mp.mpc(residual_val.evalf(mp.mp.dps + 20))
        else:
            num_val = mp.mpc(residual_val)
        r_abs = abs(num_val)
        res_finite = bool(mp.isfinite(r_abs))
        res_abs_str = mp.nstr(r_abs, 24) if res_finite else "nonfinite"

    return {
        "has_residual": has_residual,
        "residual_abs": res_abs_str,
        "residual_finite": res_finite,
        "circular_pi": circular_pi,
        "branch_pin_str": branch_pin_str,
        "branch_pin_ok": branch_pin_ok,
        "vanished_identically": vanished,
        "is_dict_output": isinstance(raw, dict),
    }

def main():
    payload = json.loads(sys.stdin.read())
    source = payload["source"]
    dps = int(payload["dps"])
    points = payload["points"]

    ns = {
        "__builtins__": _SAFE_BUILTINS,
        "mp": mp,
        "mpmath": mp,
        "sp": sp,
        "sympy": sp,
        "math": math,
    }
    exec(compile(source, "<synthesized_kernel>", "exec"), ns, ns)
    fn = ns.get("evaluate_kernel")
    if not callable(fn):
        raise ValueError("evaluate_kernel is not callable.")

    sig = inspect.signature(fn)
    nparams = len(sig.parameters)
    x_sym = sp.Symbol("x")

    results = {}
    with mp.workdps(dps):
        for pt in points:
            label = pt["label"]
            x_val = mp.pi if pt["is_pi"] else mp.mpf(pt["value_str"])
            ctx = _HybridCtx(x_val)
            try:
                if nparams == 0:
                    raw = fn()
                elif nparams == 1:
                    raw = fn(x_val)
                else:
                    raw = fn(x_val, ctx)
                info = _extract_residual_and_meta(raw, x_val, x_sym)
            except Exception:
                # Fallback for symbolic evaluate_kernel(x_sym, consts)
                if nparams <= 1:
                    raw = fn(x_sym)
                else:
                    raw = fn(x_sym, ctx)
                info = _extract_residual_and_meta(raw, x_val, x_sym)
            results[label] = info

    print(json.dumps({"ok": True, "results": results}))

if __name__ == "__main__":
    main()
"""


def run_sandbox_gate(
    candidate: CandidateRecord,
    *,
    decoys: tuple[DecoyConstant, ...] | None = None,
    precision_dps: int = 530,
    timeout_seconds: float = DEFAULT_SANDBOX_TIMEOUT_SECONDS,
) -> SandboxAuditResult:
    """Safely evaluate `candidate.synthesized_program_source` in an isolated subprocess."""
    source = candidate.synthesized_program_source or ""
    ast_ok, ast_err = audit_program_ast(source)
    if not ast_ok:
        return SandboxAuditResult(
            passed=False,
            status="REJECTED_MALFORMED",
            failure_mode=f"MALFORMED_KERNEL: {ast_err}",
            counterexample_trace=(
                f"REJECTED_MALFORMED for candidate '{candidate.candidate_id}': {ast_err}"
            ),
        )

    suite = decoys or get_decoy_suite()
    eval_dps = max(INTERNAL_DPS, min(int(precision_dps), 2050))
    points = [{"label": "__pi__", "is_pi": True, "value_str": ""}]
    for decoy in suite:
        points.append(
            {
                "label": decoy.name,
                "is_pi": False,
                "value_str": decoy.value_str_high if (eval_dps > 520 and decoy.value_str_high) else decoy.value_str_520,
            }
        )

    payload = json.dumps({"source": source, "dps": eval_dps, "points": points})
    bounded_timeout = min(max(float(timeout_seconds), 0.1), 5.0)

    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-c", _SUBPROCESS_HARNESS],
            input=payload,
            text=True,
            capture_output=True,
            timeout=bounded_timeout,
        )
    except subprocess.TimeoutExpired:
        return SandboxAuditResult(
            passed=False,
            status="REJECTED_SANDBOX_TIMEOUT",
            failure_mode=f"SANDBOX_TIMEOUT: kernel exceeded {bounded_timeout:.2f}s execution limit.",
            counterexample_trace=(
                f"REJECTED_SANDBOX_TIMEOUT for candidate '{candidate.candidate_id}' "
                f"after {bounded_timeout:.2f}s."
            ),
        )

    if proc.returncode != 0:
        err_msg = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
        return SandboxAuditResult(
            passed=False,
            status="REJECTED_MALFORMED",
            failure_mode=f"SANDBOX_EXEC_ERROR: {err_msg[-500:]}",
            counterexample_trace=(
                f"REJECTED_MALFORMED during sandbox execution of '{candidate.candidate_id}':\n{err_msg[-1000:]}"
            ),
        )

    try:
        parsed = json.loads(proc.stdout)
        results = parsed["results"]
    except Exception as exc:
        return SandboxAuditResult(
            passed=False,
            status="REJECTED_MALFORMED",
            failure_mode=f"SANDBOX_OUTPUT_ERROR: {exc}",
            counterexample_trace=f"Invalid sandbox JSON output: {proc.stdout[-500:]}",
        )

    # Validate kernel behavior on pi and decoys
    pi_info = results.get("__pi__", {})
    if pi_info.get("circular_pi"):
        return SandboxAuditResult(
            passed=False,
            status="REJECTED_MALFORMED",
            failure_mode="MALFORMED_KERNEL: evaluate_kernel circularly references literal `pi`.",
            counterexample_trace="evaluate_kernel returned a SymPy expression containing literal sp.pi.",
            kernel_outputs=results,
        )
    if not pi_info.get("residual_finite", True):
        return SandboxAuditResult(
            passed=False,
            status="REJECTED_MALFORMED",
            failure_mode="MALFORMED_KERNEL: evaluate_kernel produced non-finite output at pi.",
            counterexample_trace="evaluate_kernel returned NaN or Inf at x=pi.",
            kernel_outputs=results,
        )

    # Check residual behavior if kernel returns a residual (dict with residual or scalar vanishing at pi)
    with mp.workdps(eval_dps):
        pi_res_str = pi_info.get("residual_abs")
        pi_is_zero = False
        if pi_res_str is not None and pi_res_str != "nonfinite":
            pi_res = mp.mpf(pi_res_str)
            pi_is_zero = pi_res < PI_ZERO_THRESHOLD
            if pi_info.get("is_dict_output") and pi_info.get("has_residual") and not pi_is_zero:
                return SandboxAuditResult(
                    passed=False,
                    status="REJECTED_MISSING_PI_IDENTITY",
                    failure_mode=(
                        f"KERNEL_PI_RESIDUAL_NONZERO: evaluate_kernel residual at x=pi is "
                        f"{pi_res_str} >= 1e-400."
                    ),
                    counterexample_trace="Kernel residual failed to vanish at x=pi.",
                    kernel_outputs=results,
                )

        if pi_is_zero:
            # Verify it actually breaks on decoys (not constant 0 / x - x)
            branch_pin_str = (
                candidate.branch_pinning_condition
                or pi_info.get("branch_pin_str")
                or str((candidate.decoy_test_hook or {}).get("branch_pinning_condition", ""))
            ).strip()

            non_odd_survived: list[str] = []
            odd_survived: list[str] = []

            for decoy in suite:
                d_info = results.get(decoy.name, {})
                if not d_info.get("residual_finite", True):
                    non_odd_survived.append(f"{decoy.name} (non-finite output)")
                    continue
                d_res_str = d_info.get("residual_abs")
                if d_res_str is None:
                    continue
                d_res = mp.mpf(d_res_str)
                res_broke = d_res > DECOY_NONZERO_THRESHOLD

                if decoy.family == "odd_multiple_pi":
                    if res_broke:
                        continue
                    if is_round3_candidate(candidate):
                        # Round 3 O3 discipline: tet4((2k+1)*pi) not in Z is conjecturally true,
                        # so odd-multiple pi decoys do not trigger branch-pinning rejection.
                        continue
                    if candidate.rung <= 4 and not branch_pin_str:
                        continue
                    pin_ok_flag = d_info.get("branch_pin_ok")
                    if pin_ok_flag is False:
                        continue
                    if branch_pin_str:
                        _, pin_false, pin_err = evaluate_branch_pin_iv(
                            branch_pin_str,
                            x_val=decoy.value_mpf(eval_dps),
                            precision_dps=eval_dps,
                        )
                        if pin_err is None and pin_false:
                            continue
                    odd_survived.append(decoy.name)
                elif not res_broke:
                    non_odd_survived.append(f"{decoy.name} (|R|={d_res_str})")

            if non_odd_survived:
                return SandboxAuditResult(
                    passed=False,
                    status="REJECTED_MISSING_PI_IDENTITY",
                    failure_mode=(
                        f"KERNEL_DECOY_SURVIVAL: evaluate_kernel residual failed to break on "
                        f"{len(non_odd_survived)} decoy(s): {', '.join(non_odd_survived[:4])}."
                    ),
                    counterexample_trace=(
                        f"Kernel survived on decoys: {', '.join(non_odd_survived)}"
                    ),
                    kernel_outputs=results,
                )
            if odd_survived:
                return SandboxAuditResult(
                    passed=False,
                    status="REJECTED_AMBIGUOUS_PERIOD_BRANCH",
                    failure_mode=(
                        f"AMBIGUOUS_PERIOD_BRANCH: evaluate_kernel residual survived on odd-multiple "
                        f"pi decoys ({', '.join(odd_survived)}) without valid branch pinning."
                    ),
                    counterexample_trace=(
                        f"Kernel survived odd-multiple pi decoys without falsifying branch pin: "
                        f"{', '.join(odd_survived)}"
                    ),
                    kernel_outputs=results,
                )

    return SandboxAuditResult(
        passed=True,
        status="REDTEAM_PASSED",
        kernel_outputs=results,
    )
