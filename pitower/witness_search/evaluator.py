"""Continuous fitness evaluator, Siegel's lemma integer-grid solver, and Padé approximant engine.

Core scalar objective:
    margin = log_analytic_upper_bound(A_m) - log_integrality_lower_bound(A_m)

Identical vanishing (`A_m == 0`) is penalized with `+inf` (`is_infinite_penalty=True`,
`vanished_identically=True`) unless accompanied by a verified symbolic or numerical
non-vanishing certificate (zero estimate).
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from functools import lru_cache
from typing import Any, Callable

import mpmath as mp
import sympy as sp

from contracts.schemas import FitnessMetrics, InequalityCheckSpec


@dataclass(frozen=True)
class PiTowerConstants:
    """High-precision mpmath values of the pi tetration tower at a fixed precision."""

    dps: int
    pi: mp.mpf
    ln_pi: mp.mpf
    tet2: mp.mpf
    tet3: mp.mpf
    log_tet4: mp.mpf
    tet2_floor: int
    tet3_floor: int


@lru_cache(maxsize=8)
def compute_pi_tower_constants(dps: int = 120) -> PiTowerConstants:
    """Compute pi, ln(pi), tet2, tet3, and log(tet4) = tet3 * ln(pi) at `dps` decimal digits."""
    with mp.workdps(dps + 30):
        pi_val = mp.pi
        ln_pi_val = mp.log(pi_val)
        tet2_val = pi_val**pi_val
        tet3_val = pi_val**tet2_val
        log_tet4_val = tet3_val * ln_pi_val
        return PiTowerConstants(
            dps=dps,
            pi=pi_val,
            ln_pi=ln_pi_val,
            tet2=tet2_val,
            tet3=tet3_val,
            log_tet4=log_tet4_val,
            tet2_floor=int(mp.floor(tet2_val)),
            tet3_floor=int(mp.floor(tet3_val)),
        )


@dataclass(frozen=True)
class FitnessEvaluation:
    """Detailed evaluation output wrapping Pydantic `FitnessMetrics`."""

    metrics: FitnessMetrics
    raw_value_approx: str | None = None
    notes: str = ""

    @property
    def effective_margin(self) -> float:
        return self.metrics.effective_margin()


def compute_margin(
    log_analytic_upper_bound: float,
    log_integrality_lower_bound: float,
    *,
    vanished_identically: bool = False,
    non_vanishing_certificate: str | None = None,
) -> FitnessMetrics:
    """Compute scalar margin = log_analytic_upper_bound - log_integrality_lower_bound.

    Penalizes identical vanishing (`vanished_identically=True`) with `+inf`
    (`is_infinite_penalty=True`, `margin=None`) unless a non-empty verified
    `non_vanishing_certificate` is provided.
    """
    has_cert = bool(non_vanishing_certificate and non_vanishing_certificate.strip())
    if vanished_identically and not has_cert:
        return FitnessMetrics(
            margin=None,
            log_analytic_upper_bound=(
                float(log_analytic_upper_bound)
                if math.isfinite(log_analytic_upper_bound)
                else None
            ),
            log_integrality_lower_bound=(
                float(log_integrality_lower_bound)
                if math.isfinite(log_integrality_lower_bound)
                else None
            ),
            vanished_identically=True,
            is_infinite_penalty=True,
            non_vanishing_certificate=None,
        )

    if not (
        math.isfinite(log_analytic_upper_bound)
        and math.isfinite(log_integrality_lower_bound)
    ):
        return FitnessMetrics(
            margin=None,
            log_analytic_upper_bound=None,
            log_integrality_lower_bound=None,
            vanished_identically=vanished_identically,
            is_infinite_penalty=True,
            non_vanishing_certificate=non_vanishing_certificate if has_cert else None,
        )

    margin = float(log_analytic_upper_bound - log_integrality_lower_bound)
    return FitnessMetrics(
        margin=margin,
        log_analytic_upper_bound=float(log_analytic_upper_bound),
        log_integrality_lower_bound=float(log_integrality_lower_bound),
        vanished_identically=vanished_identically,
        is_infinite_penalty=False,
        non_vanishing_certificate=non_vanishing_certificate if has_cert else None,
    )


def verify_non_vanishing_iv(
    eval_iv_fn: Callable[[Any], Any],
    *,
    precision_dps: int = 120,
    label: str = "A_m",
) -> tuple[bool, str | None, float | None]:
    """Rigorously verify non-vanishing of a real quantity via `mpmath.iv`.

    `eval_iv_fn` receives `mp.iv` (already configured at `precision_dps`) and
    returns an `mp.iv.mpf` interval.

    Returns `(is_nonzero, certificate_str, log_abs_upper_bound)`.
    """
    old_dps = mp.iv.dps
    try:
        mp.iv.dps = precision_dps
        val = eval_iv_fn(mp.iv)
        if not isinstance(val, mp.iv.mpf):
            val = mp.iv.mpf(val)
        lo = val.a
        hi = val.b
        if lo > 0:
            abs_lo = lo
            abs_hi = hi
            is_nonzero = True
        elif hi < 0:
            abs_lo = -hi
            abs_hi = -lo
            is_nonzero = True
        else:
            return False, None, None

        with mp.workdps(max(50, min(precision_dps, 100))):
            log_hi = float(mp.log(mp.mpf(abs_hi)))
            lo_str = mp.nstr(mp.mpf(abs_lo), 16)
            hi_str = mp.nstr(mp.mpf(abs_hi), 16)
        cert = (
            f"mpmath.iv({precision_dps}dps): |{label}| in [{lo_str}, {hi_str}] "
            f"(strictly bounded away from 0)"
        )
        return is_nonzero, cert, log_hi
    finally:
        mp.iv.dps = old_dps


def evaluate_auxiliary_squeeze(
    value_mpf: mp.mpf,
    *,
    log_analytic_upper_bound: float,
    log_integrality_lower_bound: float = 0.0,
    zero_threshold: float = 1e-400,
    non_vanishing_certificate: str | None = None,
    notes: str = "",
) -> FitnessEvaluation:
    """Evaluate an auxiliary quantity A_m against analytic and integrality bounds.

    Detects exact or numerical vanishing below `zero_threshold` and applies the
    `+inf` penalty unless a verified `non_vanishing_certificate` is supplied.
    """
    abs_val = abs(value_mpf)
    vanished = bool(abs_val == 0 or abs_val < mp.mpf(zero_threshold))
    metrics = compute_margin(
        log_analytic_upper_bound=log_analytic_upper_bound,
        log_integrality_lower_bound=log_integrality_lower_bound,
        vanished_identically=vanished,
        non_vanishing_certificate=non_vanishing_certificate,
    )
    approx_str = mp.nstr(value_mpf, 20) if abs_val > 0 else "0"
    return FitnessEvaluation(
        metrics=metrics,
        raw_value_approx=approx_str,
        notes=notes,
    )


@dataclass(frozen=True)
class SiegelSolution:
    """Bounded non-zero integer vector discovered by Siegel's lemma or PSLQ."""

    coefficients: tuple[int, ...]
    max_norm: int
    l2_norm: float
    siegel_theoretical_bound: float | None
    residual_exact_zero: bool
    residual_approx: float
    basis_dim: int
    method: str


def _clear_matrix_denominators(
    matrix: list[list[int | sp.Rational | float]],
) -> sp.Matrix:
    """Convert a rational/integer matrix to an exact integer SymPy Matrix."""
    rows = []
    for row in matrix:
        rat_row = [sp.Rational(x) for x in row]
        denom_lcm = sp.Integer(1)
        for val in rat_row:
            denom_lcm = sp.ilcm(denom_lcm, val.q)
        rows.append([int(val * denom_lcm) for val in rat_row])
    return sp.Matrix(rows)


def _primitive_int_vector(vec: sp.Matrix) -> list[int]:
    """Scale a rational column vector to a primitive integer vector."""
    rats = [sp.Rational(x) for x in vec]
    denom_lcm = sp.Integer(1)
    for r in rats:
        denom_lcm = sp.ilcm(denom_lcm, r.q)
    ints = [int(r * denom_lcm) for r in rats]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    # Canonical sign: first non-zero entry positive
    for v in ints:
        if v != 0:
            if v < 0:
                ints = [-x for x in ints]
            break
    return ints


def siegel_lemma_solve(
    constraint_matrix: list[list[int | sp.Rational]],
    *,
    height_bound: int | None = None,
) -> SiegelSolution:
    """Solve `A * c = 0` for a small non-zero integer vector `c in Z^n \\ {0}`.

    Uses exact SymPy integer nullspace followed by LLL lattice reduction to find
    a short non-zero integer vector satisfying Siegel's lemma height bound:
        ||c||_inf <= (n * M)^(m / (n - m))
    where `A` is `m x n` with `n > m` and `M = max_{i,j} |A_{i,j}|`.
    """
    if not constraint_matrix or not constraint_matrix[0]:
        raise ValueError("constraint_matrix must be non-empty")

    A = _clear_matrix_denominators(constraint_matrix)
    m, n = A.rows, A.cols
    if n <= m:
        raise ValueError(
            f"Siegel's lemma requires strictly more unknowns than equations (got {m}x{n})"
        )

    nullspace = A.nullspace()
    if not nullspace:
        raise ValueError("Constraint matrix has trivial nullspace")

    basis_rows = [_primitive_int_vector(v) for v in nullspace]
    basis_mat = sp.Matrix(basis_rows)
    if basis_mat.rows > 1:
        # LLL reduces the rows of basis_mat to short nearly-orthogonal lattice vectors.
        reduced = basis_mat.lll()
    else:
        reduced = basis_mat

    candidates: list[list[int]] = []
    for r in range(reduced.rows):
        vec = [int(reduced[r, c]) for c in range(reduced.cols)]
        if any(v != 0 for v in vec):
            candidates.append(_primitive_int_vector(sp.Matrix(vec)))

    # Also check small pairwise sums/differences of reduced basis rows when dim <= 8
    if 2 <= len(candidates) <= 8:
        extra: list[list[int]] = []
        for i in range(len(candidates)):
            for j in range(i + 1, len(candidates)):
                for sgn in (1, -1):
                    comb = [
                        candidates[i][k] + sgn * candidates[j][k]
                        for k in range(n)
                    ]
                    if any(v != 0 for v in comb):
                        extra.append(_primitive_int_vector(sp.Matrix(comb)))
        candidates.extend(extra)

    best = min(
        candidates,
        key=lambda v: (max(abs(x) for x in v), sum(x * x for x in v)),
    )
    best_col = sp.Matrix(best)
    residual_vec = A * best_col
    exact_zero = all(int(x) == 0 for x in residual_vec)
    if not exact_zero:
        raise RuntimeError("Internal error: Siegel nullspace vector failed A*c == 0")

    max_entry = max(abs(int(x)) for x in A)
    if max_entry == 0:
        siegel_bound = 1.0
    else:
        siegel_bound = float((n * max_entry) ** (m / (n - m)))

    max_norm = max(abs(x) for x in best)
    l2_norm = math.sqrt(sum(x * x for x in best))
    if height_bound is not None and max_norm > height_bound:
        # Still return exact solution, noting bound exceeded in method tag
        method = "sympy_nullspace_lll_over_height"
    else:
        method = "sympy_nullspace_lll"

    return SiegelSolution(
        coefficients=tuple(best),
        max_norm=max_norm,
        l2_norm=l2_norm,
        siegel_theoretical_bound=siegel_bound,
        residual_exact_zero=True,
        residual_approx=0.0,
        basis_dim=len(nullspace),
        method=method,
    )


def pslq_integer_relation(
    values: list[mp.mpf],
    *,
    maxcoeff: int = 10_000,
    maxsteps: int = 2_000,
    dps: int = 100,
) -> SiegelSolution:
    """Find a small non-zero integer linear combination `sum c_i * values[i]` via PSLQ.

    When values are Q-linearly independent (as expected for transcendental powers),
    PSLQ produces a sharp Diophantine approximation vector within `maxcoeff` / `maxsteps`,
    or falls back to LLL on a scaled integer lattice if `mp.pslq` returns `None`.
    """
    n = len(values)
    if n < 2:
        raise ValueError("pslq_integer_relation requires at least 2 values")

    with mp.workdps(dps):
        mp_vals = [mp.mpf(v) for v in values]
        tol = mp.mpf(10) ** (-(dps // 3))
        rel = mp.pslq(mp_vals, tol=tol, maxcoeff=maxcoeff, maxsteps=maxsteps)
        method = "mpmath_pslq"

        if rel is None or all(c == 0 for c in rel):
            # LLL lattice construction: scale values by K = 10^scale to find a small linear form
            scale_exp = max(6, min(dps // 4, int(math.log10(max(10, maxcoeff))) * n))
            scale = sp.Integer(10) ** scale_exp
            rows = []
            for i in range(n):
                row = [0] * (n + 1)
                row[i] = 1
                row[n] = int(mp.nint(mp_vals[i] * mp.mpf(int(scale))))
                rows.append(row)
            reduced = sp.Matrix(rows).lll()
            # Choose the reduced row minimizing |sum c_i * v_i| subject to bounded max_norm
            best_rel: list[int] | None = None
            best_res = mp.inf
            for r in range(reduced.rows):
                cand = [int(reduced[r, c]) for c in range(n)]
                if not any(cand):
                    continue
                if max(abs(c) for c in cand) > maxcoeff * 10:
                    continue
                res = abs(sum(mp.mpf(cand[i]) * mp_vals[i] for i in range(n)))
                if res < best_res:
                    best_res = res
                    best_rel = cand
            if best_rel is None:
                best_rel = [int(reduced[0, c]) for c in range(n)]
                if not any(best_rel):
                    best_rel = [1] + [0] * (n - 1)
            rel = best_rel
            method = "lll_diophantine_grid"

        rel = _primitive_int_vector(sp.Matrix(rel))
        residual = abs(sum(mp.mpf(rel[i]) * mp_vals[i] for i in range(n)))
        return SiegelSolution(
            coefficients=tuple(rel),
            max_norm=max(abs(c) for c in rel),
            l2_norm=math.sqrt(sum(c * c for c in rel)),
            siegel_theoretical_bound=float(maxcoeff),
            residual_exact_zero=bool(residual == 0),
            residual_approx=float(residual) if residual < mp.mpf("1e300") else float("inf"),
            basis_dim=1,
            method=method,
        )


@dataclass(frozen=True)
class PadeApproximantResult:
    """Exact Hermite-Padé `[L/M]` rational approximant `(P_L, Q_M)` and bounds."""

    degree_L: int
    degree_M: int
    p_coeffs_rational: tuple[sp.Rational, ...]
    q_coeffs_rational: tuple[sp.Rational, ...]
    p_coeffs_int: tuple[int, ...]
    q_coeffs_int: tuple[int, ...]
    common_denom: int
    p_expr_str: str
    q_expr_str: str
    eval_point: str | None = None
    p_val: str | None = None
    q_val: str | None = None
    remainder_abs: float | None = None
    hermite_error_bound: float | None = None
    approx_ratio_str: str | None = None


def _format_poly(coeffs: tuple[sp.Rational | int, ...], var: str = "u") -> str:
    z = sp.Symbol(var)
    poly = sum(c * z**i for i, c in enumerate(coeffs))
    return str(sp.expand(poly))


def pade_approximant_exp(
    L: int,
    M: int,
    *,
    eval_point: mp.mpf | None = None,
    dps: int = 120,
) -> PadeApproximantResult:
    """Compute the exact Hermite-Padé `[L/M]` approximant to `exp(u)`.

    Uses Hermite's closed-form polynomials:
        P_L(u) = sum_{j=0}^L ((L+M-j)! * L!) / ((L+M)! * j! * (L-j)!) * u^j
        Q_M(u) = sum_{j=0}^M ((L+M-j)! * M!) / ((L+M)! * j! * (M-j)!) * (-u)^j
    with the rigorous Hermite integral remainder bound:
        |Q_M(u) * exp(u) - P_L(u)| <= (L! * M!) / ((L+M)! * (L+M+1)!) * |u|^(L+M+1) * exp(|u|).
    """
    if L < 0 or M < 0:
        raise ValueError("Padé degrees L, M must be non-negative")

    p_rats: list[sp.Rational] = []
    q_rats: list[sp.Rational] = []
    denom_lcm = sp.Integer(1)

    fact_LM = sp.factorial(L + M)
    fact_L = sp.factorial(L)
    fact_M = sp.factorial(M)

    for j in range(L + 1):
        c = sp.Rational(
            sp.factorial(L + M - j) * fact_L,
            fact_LM * sp.factorial(j) * sp.factorial(L - j),
        )
        p_rats.append(c)
        denom_lcm = sp.ilcm(denom_lcm, c.q)

    for j in range(M + 1):
        c = ((-1) ** j) * sp.Rational(
            sp.factorial(L + M - j) * fact_M,
            fact_LM * sp.factorial(j) * sp.factorial(M - j),
        )
        q_rats.append(c)
        denom_lcm = sp.ilcm(denom_lcm, c.q)

    p_ints = tuple(int(c * denom_lcm) for c in p_rats)
    q_ints = tuple(int(c * denom_lcm) for c in q_rats)

    eval_str = p_val_str = q_val_str = ratio_str = None
    rem_abs = err_bound = None

    if eval_point is not None:
        with mp.workdps(dps):
            u = mp.mpf(eval_point)
            p_eval = sum(
                (mp.mpf(c.p) / mp.mpf(c.q)) * (u**j) for j, c in enumerate(p_rats)
            )
            q_eval = sum(
                (mp.mpf(c.p) / mp.mpf(c.q)) * (u**j) for j, c in enumerate(q_rats)
            )
            rem = abs(q_eval * mp.exp(u) - p_eval)
            coeff_bound = (
                mp.factorial(L)
                * mp.factorial(M)
                / (mp.factorial(L + M) * mp.factorial(L + M + 1))
            )
            hermite_bound = coeff_bound * (abs(u) ** (L + M + 1)) * mp.exp(abs(u))
            eval_str = mp.nstr(u, 25)
            p_val_str = mp.nstr(p_eval, 25)
            q_val_str = mp.nstr(q_eval, 25)
            ratio_str = mp.nstr(p_eval / q_eval, 25) if q_eval != 0 else "inf"
            rem_abs = float(rem)
            err_bound = float(hermite_bound)

    return PadeApproximantResult(
        degree_L=L,
        degree_M=M,
        p_coeffs_rational=tuple(p_rats),
        q_coeffs_rational=tuple(q_rats),
        p_coeffs_int=p_ints,
        q_coeffs_int=q_ints,
        common_denom=int(denom_lcm),
        p_expr_str=_format_poly(tuple(p_rats), "u"),
        q_expr_str=_format_poly(tuple(q_rats), "u"),
        eval_point=eval_str,
        p_val=p_val_str,
        q_val=q_val_str,
        remainder_abs=rem_abs,
        hermite_error_bound=err_bound,
        approx_ratio_str=ratio_str,
    )


def pade_approximant_series(
    taylor_coeffs: list[sp.Rational | int],
    L: int,
    M: int,
) -> PadeApproximantResult:
    """Compute an exact `[L/M]` Padé approximant from Taylor series coefficients `a_0, ..., a_{L+M}`.

    Solves the Toeplitz linear system for `Q_M(u)` with `Q_M(0) = 1`, then recovers `P_L(u)`.
    """
    if len(taylor_coeffs) < L + M + 1:
        raise ValueError(
            f"Need at least L + M + 1 = {L + M + 1} Taylor coefficients (got {len(taylor_coeffs)})"
        )
    a = [sp.Rational(c) for c in taylor_coeffs]

    if M == 0:
        q_rats = [sp.Rational(1)]
    else:
        rows = []
        rhs = []
        for k in range(L + 1, L + M + 1):
            row = [a[k - j] if 0 <= k - j < len(a) else sp.Rational(0) for j in range(1, M + 1)]
            rows.append(row)
            rhs.append(-a[k])
        mat = sp.Matrix(rows)
        vec = sp.Matrix(rhs)
        sol = mat.LUsolve(vec)
        q_rats = [sp.Rational(1)] + [sp.Rational(sol[j]) for j in range(M)]

    p_rats: list[sp.Rational] = []
    for k in range(L + 1):
        val = sp.Rational(0)
        for j in range(min(k, M) + 1):
            val += q_rats[j] * a[k - j]
        p_rats.append(val)

    denom_lcm = sp.Integer(1)
    for c in p_rats + q_rats:
        denom_lcm = sp.ilcm(denom_lcm, c.q)

    return PadeApproximantResult(
        degree_L=L,
        degree_M=M,
        p_coeffs_rational=tuple(p_rats),
        q_coeffs_rational=tuple(q_rats),
        p_coeffs_int=tuple(int(c * denom_lcm) for c in p_rats),
        q_coeffs_int=tuple(int(c * denom_lcm) for c in q_rats),
        common_denom=int(denom_lcm),
        p_expr_str=_format_poly(tuple(p_rats), "u"),
        q_expr_str=_format_poly(tuple(q_rats), "u"),
    )


def _eval_iv_expr(expr_str: str, env: dict[str, Any]) -> Any:
    """Safely evaluate a real mathematical expression in `mpmath.iv` without float truncation."""
    import io
    import tokenize

    normalized = expr_str.strip().replace("^", "**")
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
            out_parts.append(f"_num({tok.string!r})")
        else:
            out_parts.append(tok.string)
        prev_end = tok.end

    rewritten = "".join(out_parts)
    safe_ns: dict[str, Any] = {
        "__builtins__": {},
        "_num": lambda s: mp.iv.mpf(s),
        "exp": mp.iv.exp,
        "log": mp.iv.log,
        "ln": mp.iv.log,
        "sin": mp.iv.sin,
        "cos": mp.iv.cos,
        "tan": mp.iv.tan,
        "gamma": mp.iv.gamma,
        "sqrt": mp.iv.sqrt,
        "abs": abs,
        "Abs": abs,
    }
    safe_ns.update(env)
    return eval(rewritten, safe_ns, {})  # noqa: S307


def verify_inequalities_iv(
    inequalities: list[InequalityCheckSpec],
    *,
    precision_dps: int = 500,
) -> tuple[bool, list[dict[str, Any]]]:
    """Self-audit `InequalityCheckSpec` list at `precision_dps` using `mpmath.iv`.

    Used before emitting candidates to ensure all emitted inequalities are
    500-digit interval-verified.
    """
    old_dps = mp.iv.dps
    failures: list[dict[str, Any]] = []
    try:
        mp.iv.dps = precision_dps
        pi_iv = mp.iv.pi
        tet2_iv = pi_iv**pi_iv
        tet3_iv = pi_iv**tet2_iv
        log_tet4_iv = tet3_iv * mp.iv.log(pi_iv)
        base_env = {
            "x": pi_iv,
            "pi": pi_iv,
            "e": mp.iv.e,
            "tet2": tet2_iv,
            "tet3": tet3_iv,
            "log_tet4": log_tet4_iv,
        }

        for spec in inequalities:
            sweep_keys = list(spec.parameter_sweep.keys())
            sweep_vals = [spec.parameter_sweep[k] for k in sweep_keys]
            grid = list(itertools.product(*sweep_vals)) if sweep_keys else [()]
            for combo in grid:
                env = dict(base_env)
                for k, v in zip(sweep_keys, combo):
                    env[k] = mp.iv.mpf(str(v))
                lhs = mp.iv.mpf(_eval_iv_expr(spec.lhs_expr, env))
                rhs = mp.iv.mpf(_eval_iv_expr(spec.rhs_expr, env))
                rel = spec.relation
                ok = False
                if rel == "<":
                    ok = bool(lhs.b < rhs.a)
                elif rel == "<=":
                    ok = bool(lhs.b <= rhs.a)
                elif rel == ">":
                    ok = bool(lhs.a > rhs.b)
                elif rel == ">=":
                    ok = bool(lhs.a >= rhs.b)
                elif rel == "!=":
                    ok = bool(lhs.b < rhs.a or lhs.a > rhs.b)
                if not ok:
                    failures.append(
                        {
                            "name": spec.name,
                            "params": dict(zip(sweep_keys, combo)),
                            "relation": rel,
                            "lhs_interval": f"[{mp.nstr(lhs.a, 12)}, {mp.nstr(lhs.b, 12)}]",
                            "rhs_interval": f"[{mp.nstr(rhs.a, 12)}, {mp.nstr(rhs.b, 12)}]",
                        }
                    )
    finally:
        mp.iv.dps = old_dps

    return len(failures) == 0, failures
