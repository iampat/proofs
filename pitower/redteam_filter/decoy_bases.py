"""Fake-pi decoy substitution gate enforcing the mandatory pi-ness & branch-pinning guardrails.

Computes high-precision (500 to 2000+ dps) fake-pi decoy constants alpha across 8 families:
  1. T_power_T_eq_2: T solving T^T = 2 (transcendental by Gelfond-Schneider; tet2(T) = 2 in Z)
  2. third_super_root: s_M solving s_M^(s_M^s_M) = M for M in {2, 3, 10, 100}
  3. fourth_super_root: t_N solving tet4(t_N) = N for N in {2, 3, 10, 100, 10^6, 10^12}
  4. near_pi_fourth_super_root: t_{2^K} with |t_{2^K} - pi| ~ 3.93e-21
  5. odd_multiple_pi: 3*pi, 5*pi, -pi, 7*pi where exp(i*(2k+1)*pi) + 1 == 0 identically
  6. ultra_near_pi_fourth_super_root: t_ultra with 0 < |t_ultra - pi| < 1e-100
  7. algebraic_base: sqrt(2) and golden ratio (1 + sqrt(5))/2
  8. liouville_base: sum_{k=1}^6 10^(-k!) + 3

Any candidate claiming non-integrality or conditional reduction for pi tetration must
explicitly invoke a defining analytic identity of pi (vanishing at x=pi to < 1e-400 at
500+ dps) that genuinely breaks on every fake-pi decoy, AND for Round 2 (rung >= 5) must
break odd-multiple (2k+1)*pi decoys via branch_pinning_condition (e.g. "3 < x < 4") or a
unique non-periodic identity (e.g. Gamma(1/2)^2 - x).
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Literal

import mpmath as mp
import sympy as sp
from sympy.parsing.sympy_parser import parse_expr

from contracts.schemas import CandidateRecord, DecoyTestOutcome
from redteam_filter.interval_audit import evaluate_branch_pin_iv

INTERNAL_DPS = 530
HIGH_DPS_COMPUTE = 2050
PI_ZERO_THRESHOLD = mp.mpf("1e-400")
DECOY_NONZERO_THRESHOLD = mp.mpf("1e-350")

THIRD_SUPER_ROOT_TARGETS: tuple[int, ...] = (2, 3, 10, 100)
FOURTH_SUPER_ROOT_TARGETS: tuple[int, ...] = (2, 3, 10, 100, 10**6, 10**12)
ODD_MULTIPLE_PI_FACTORS: tuple[int, ...] = (3, 5, -1, 7)

DecoyFamily = Literal[
    "T_power_T_eq_2",
    "third_super_root",
    "fourth_super_root",
    "near_pi_fourth_super_root",
    "ultra_near_pi_fourth_super_root",
    "odd_multiple_pi",
    "algebraic_base",
    "liouville_base",
]

# Safe SymPy locals for parsing candidate analytic identities in variable `x`.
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
    "sec": sp.sec,
    "csc": sp.csc,
    "sinh": sp.sinh,
    "cosh": sp.cosh,
    "tanh": sp.tanh,
    "asin": sp.asin,
    "acos": sp.acos,
    "atan": sp.atan,
    "sqrt": sp.sqrt,
    "Abs": sp.Abs,
    "abs": sp.Abs,
    "re": sp.re,
    "im": sp.im,
    "gamma": sp.gamma,
    "Gamma": sp.gamma,
    "zeta": sp.zeta,
    "Rational": sp.Rational,
}


@dataclass(frozen=True)
class DecoyConstant:
    """High-precision fake-pi decoy constant with exact integer tetration or period property."""

    name: str
    family: DecoyFamily
    height: int
    target_integer_N: int | None
    target_description: str
    value_str_520: str
    value_approx: str
    euler_residual_abs_str: str
    equation_residual_str: str
    value_str_high: str = ""

    def value_mpf(self, dps: int = INTERNAL_DPS) -> mp.mpf:
        with mp.workdps(dps):
            if dps > 520 and self.value_str_high:
                return mp.mpf(self.value_str_high)
            return mp.mpf(self.value_str_520)


def _solve_T_power_T_eq_2() -> mp.mpf:
    """Solve T^T = 2 (T > 1) at INTERNAL_DPS via Lambert W + Newton refinement."""
    with mp.workdps(INTERNAL_DPS):
        ln2 = mp.log(2)
        x = mp.exp(mp.lambertw(ln2))
        for _ in range(12):
            lx = mp.log(x)
            f = x * lx - ln2
            df = lx + 1
            step = f / df
            x -= step
            if abs(step) < mp.mpf("1e-515"):
                break
        return x


def _solve_third_super_root(M: int) -> mp.mpf:
    """Solve s^(s^s) = M (s > 1) at INTERNAL_DPS via log-space Newton iteration.

    Equivalently: s^s * ln(s) = ln(M).
    """
    with mp.workdps(INTERNAL_DPS):
        target = mp.log(mp.mpf(M))
        # Bisection bracket on (1, 4) for guaranteed convergence
        lo = mp.mpf("1.000001")
        hi = mp.mpf("4.0")
        while (hi ** hi) * mp.log(hi) < target:
            hi *= 2
        for _ in range(60):
            mid = (lo + hi) / 2
            if (mid ** mid) * mp.log(mid) < target:
                lo = mid
            else:
                hi = mid
        x = (lo + hi) / 2
        for _ in range(20):
            lx = mp.log(x)
            t2 = x ** x
            f = t2 * lx - target
            # d/dx(x^x * ln x) = x^x * (ln(x)*(ln(x) + 1) + 1/x)
            df = t2 * (lx * (lx + 1) + 1 / x)
            step = f / df
            x -= step
            if abs(step) < mp.mpf("1e-515"):
                break
        return x


def _solve_fourth_super_root_from_log_target(log_target: mp.mpf, initial_guess: mp.mpf | None = None) -> mp.mpf:
    """Solve x^(x^(x^x)) = exp(log_target), i.e. x^(x^x) * ln(x) = log_target, for x > 1."""
    with mp.workdps(INTERNAL_DPS):
        if initial_guess is not None:
            x = initial_guess
        else:
            # Solve in double-log space: h(x) = x^x * ln(x) + ln(ln(x)) - ln(log_target) = 0
            # Wait: log_target = ln(N) > 0, so ln(log_target) is well-defined for N >= 2.
            ll_target = mp.log(log_target)
            lo = mp.mpf("1.000001")
            hi = mp.mpf("3.5")
            while (hi ** hi) * mp.log(hi) + mp.log(mp.log(hi)) < ll_target:
                hi += mp.mpf("0.5")
            for _ in range(70):
                mid = (lo + hi) / 2
                val = (mid ** mid) * mp.log(mid) + mp.log(mp.log(mid))
                if val < ll_target:
                    lo = mid
                else:
                    hi = mid
            x = (lo + hi) / 2

        # Newton refinement on f(x) = x^(x^x) * ln(x) - log_target
        for _ in range(25):
            lx = mp.log(x)
            t2 = x ** x
            t3 = mp.exp(t2 * lx)
            f = t3 * lx - log_target
            # d/dx(t3 * lx) = t3 * (t2 * (lx*(lx + 1) + 1/x) * lx + 1/x)
            df = t3 * (t2 * (lx * (lx + 1) + 1 / x) * lx + 1 / x)
            step = f / df
            x -= step
            if abs(step) < mp.mpf("1e-515"):
                break
        return x


@lru_cache(maxsize=1)
def get_decoy_suite() -> tuple[DecoyConstant, ...]:
    """Compute and cache the full 500+ dps fake-pi decoy suite."""
    decoys: list[DecoyConstant] = []

    with mp.workdps(INTERNAL_DPS):
        # 1. T solving T^T = 2
        T = _solve_T_power_T_eq_2()
        T_err = abs((T ** T) - 2)
        T_euler = abs(mp.exp(1j * T) + 1)
        decoys.append(
            DecoyConstant(
                name="T_power_T_eq_2",
                family="T_power_T_eq_2",
                height=2,
                target_integer_N=2,
                target_description="T^T = 2 (transcendental by Gelfond-Schneider)",
                value_str_520=mp.nstr(T, 520),
                value_approx=mp.nstr(T, 22),
                euler_residual_abs_str=mp.nstr(T_euler, 18),
                equation_residual_str=mp.nstr(T_err, 10),
            )
        )

        # 2. Third super-roots s_M for M in {2, 3, 10, 100}
        for M in THIRD_SUPER_ROOT_TARGETS:
            s_M = _solve_third_super_root(M)
            err = abs((s_M ** (s_M ** s_M)) - M)
            euler_res = abs(mp.exp(1j * s_M) + 1)
            decoys.append(
                DecoyConstant(
                    name=f"third_super_root_M{M}",
                    family="third_super_root",
                    height=3,
                    target_integer_N=M,
                    target_description=f"s_{M}^(s_{M}^s_{M}) = {M}",
                    value_str_520=mp.nstr(s_M, 520),
                    value_approx=mp.nstr(s_M, 22),
                    euler_residual_abs_str=mp.nstr(euler_res, 18),
                    equation_residual_str=mp.nstr(err, 10),
                )
            )

        # 3. Fourth super-roots t_N for N in {2, 3, 10, 100, 10^6, 10^12}
        for N in FOURTH_SUPER_ROOT_TARGETS:
            log_N = mp.log(mp.mpf(N))
            t_N = _solve_fourth_super_root_from_log_target(log_N)
            t3 = mp.exp((t_N ** t_N) * mp.log(t_N))
            err = abs(t3 * mp.log(t_N) - log_N)
            euler_res = abs(mp.exp(1j * t_N) + 1)
            label = f"1e{int(round(mp.log10(N)))}" if N >= 10**6 else str(N)
            decoys.append(
                DecoyConstant(
                    name=f"fourth_super_root_N{label}",
                    family="fourth_super_root",
                    height=4,
                    target_integer_N=N,
                    target_description=f"tet4(t_{label}) = {N}",
                    value_str_520=mp.nstr(t_N, 520),
                    value_approx=mp.nstr(t_N, 22),
                    euler_residual_abs_str=mp.nstr(euler_res, 18),
                    equation_residual_str=mp.nstr(err, 10),
                )
            )

        # 4. High-N near-pi fourth super-root: N = 2^K where K = floor(tet3(pi)*ln(pi)/ln(2))
        pi_val = mp.pi
        log_tet4_pi = (pi_val ** (pi_val ** pi_val)) * mp.log(pi_val)
        K = int(mp.floor(log_tet4_pi / mp.log(2)))
        log_2powK = mp.mpf(K) * mp.log(2)
        t_near = _solve_fourth_super_root_from_log_target(log_2powK, initial_guess=pi_val)
        t3_near = mp.exp((t_near ** t_near) * mp.log(t_near))
        err_near = abs(t3_near * mp.log(t_near) - log_2powK)
        euler_near = abs(mp.exp(1j * t_near) + 1)
        dist_pi = abs(t_near - pi_val)
        decoys.append(
            DecoyConstant(
                name=f"near_pi_fourth_super_root_2pow{K}",
                family="near_pi_fourth_super_root",
                height=4,
                target_integer_N=None,
                target_description=(
                    f"tet4(t) = 2^{K} in Z (|t - pi| = {mp.nstr(dist_pi, 8)}, "
                    f"Euler residual = {mp.nstr(euler_near, 8)})"
                ),
                value_str_520=mp.nstr(t_near, 520),
                value_approx=mp.nstr(t_near, 28),
                euler_residual_abs_str=mp.nstr(euler_near, 18),
                equation_residual_str=mp.nstr(err_near, 10),
            )
        )

    # Compute high-precision (2050 dps) Round 2 decoy families
    with mp.workdps(HIGH_DPS_COMPUTE):
        pi_hi = mp.pi

        # 5. Odd-multiple period decoys: (2k+1)*pi where exp(i*(2k+1)*pi) + 1 == 0 identically
        for mult in ODD_MULTIPLE_PI_FACTORS:
            alpha = mp.mpf(mult) * pi_hi
            euler_res = abs(mp.exp(1j * alpha) + 1)
            label = f"neg_pi" if mult == -1 else f"{mult}pi"
            decoys.append(
                DecoyConstant(
                    name=f"odd_multiple_pi_{label}",
                    family="odd_multiple_pi",
                    height=4,
                    target_integer_N=None,
                    target_description=f"{mult}*pi (exp(i*{mult}*pi) + 1 == 0 identically)",
                    value_str_520=mp.nstr(alpha, 520),
                    value_str_high=mp.nstr(alpha, 2040),
                    value_approx=mp.nstr(alpha, 22),
                    euler_residual_abs_str=mp.nstr(euler_res, 18),
                    equation_residual_str="0.0",
                )
            )

        # 6. Ultra-near-pi fourth super-root decoys: 0 < |t_ultra - pi| < 1e-100
        for label, offset_str in (
            ("pos_1e120", "1e-120"),
            ("neg_1e150", "-1e-150"),
        ):
            offset = mp.mpf(offset_str)
            t_ultra = pi_hi + offset
            euler_ultra = abs(mp.exp(1j * t_ultra) + 1)
            dist_ultra = abs(t_ultra - pi_hi)
            decoys.append(
                DecoyConstant(
                    name=f"ultra_near_pi_fourth_super_root_{label}",
                    family="ultra_near_pi_fourth_super_root",
                    height=4,
                    target_integer_N=None,
                    target_description=(
                        f"ultra-near-pi fourth super-root proxy (|t - pi| = {mp.nstr(dist_ultra, 6)} < 1e-100, "
                        f"Euler residual = {mp.nstr(euler_ultra, 6)})"
                    ),
                    value_str_520=mp.nstr(t_ultra, 520),
                    value_str_high=mp.nstr(t_ultra, 2040),
                    value_approx=mp.nstr(t_ultra, 28),
                    euler_residual_abs_str=mp.nstr(euler_ultra, 18),
                    equation_residual_str="0.0",
                )
            )

        # 7. Algebraic base decoys: sqrt(2) and golden ratio (1 + sqrt(5))/2
        sqrt2 = mp.sqrt(2)
        decoys.append(
            DecoyConstant(
                name="algebraic_sqrt2",
                family="algebraic_base",
                height=2,
                target_integer_N=None,
                target_description="sqrt(2) (algebraic of degree 2; sqrt(2)^2 = 2 in Z)",
                value_str_520=mp.nstr(sqrt2, 520),
                value_str_high=mp.nstr(sqrt2, 2040),
                value_approx=mp.nstr(sqrt2, 22),
                euler_residual_abs_str=mp.nstr(abs(mp.exp(1j * sqrt2) + 1), 18),
                equation_residual_str=mp.nstr(abs(sqrt2**2 - 2), 10),
            )
        )
        phi = (mp.mpf(1) + mp.sqrt(5)) / 2
        decoys.append(
            DecoyConstant(
                name="algebraic_golden_ratio",
                family="algebraic_base",
                height=2,
                target_integer_N=None,
                target_description="phi = (1 + sqrt(5))/2 (algebraic of degree 2; phi^2 - phi - 1 = 0)",
                value_str_520=mp.nstr(phi, 520),
                value_str_high=mp.nstr(phi, 2040),
                value_approx=mp.nstr(phi, 22),
                euler_residual_abs_str=mp.nstr(abs(mp.exp(1j * phi) + 1), 18),
                equation_residual_str=mp.nstr(abs(phi**2 - phi - 1), 10),
            )
        )

        # 8. Liouville base decoy: 3 + sum_{k=1}^6 10^(-k!) inside (3, 4)
        liouville_3 = mp.mpf(3) + sum(mp.mpf(10) ** (-mp.factorial(k)) for k in range(1, 7))
        decoys.append(
            DecoyConstant(
                name="liouville_shifted_3",
                family="liouville_base",
                height=4,
                target_integer_N=None,
                target_description="3 + sum_{k=1}^6 10^(-k!) (Liouville decoy inside (3, 4))",
                value_str_520=mp.nstr(liouville_3, 520),
                value_str_high=mp.nstr(liouville_3, 2040),
                value_approx=mp.nstr(liouville_3, 28),
                euler_residual_abs_str=mp.nstr(abs(mp.exp(1j * liouville_3) + 1), 18),
                equation_residual_str="0.0",
            )
        )

    return tuple(decoys)


def _parse_residual_expr(expr_str: str) -> tuple[sp.Expr | None, str | None]:
    """Safely parse a SymPy residual expression in `x`."""
    cleaned = expr_str.strip()
    if not cleaned:
        return None, "Empty residual_expr_sympy."
    if "__" in cleaned or "import" in cleaned or "lambda" in cleaned:
        return None, "Forbidden construct in residual_expr_sympy."
    try:
        raw_expr = parse_expr(cleaned, local_dict=_SAFE_SYMPY_LOCALS, evaluate=False)
    except Exception as exc:
        return None, f"Failed to parse residual_expr_sympy '{cleaned}': {exc}"

    if raw_expr.has(sp.pi):
        return None, (
            f"residual_expr_sympy '{cleaned}' circularly references literal `pi` instead of "
            "a defining analytic identity of pi (e.g. 'exp(I*x) + 1' or 'exp(2*I*x) - 1')."
        )

    try:
        expr = parse_expr(cleaned, local_dict=_SAFE_SYMPY_LOCALS, evaluate=True)
    except Exception as exc:
        return None, f"Failed to parse residual_expr_sympy '{cleaned}': {exc}"

    x_sym = sp.Symbol("x")
    if x_sym not in expr.free_symbols:
        return None, (
            f"residual_expr_sympy '{cleaned}' does not depend on variable `x` "
            f"(free_symbols={sorted(str(s) for s in expr.free_symbols)})."
        )
    extra_syms = expr.free_symbols - {x_sym}
    if extra_syms:
        return None, (
            f"residual_expr_sympy '{cleaned}' contains unbound symbols: "
            f"{sorted(str(s) for s in extra_syms)}."
        )
    return expr, None


def _eval_sympy_at_mpf(expr: sp.Expr, val: mp.mpf, dps: int = INTERNAL_DPS) -> mp.mpc:
    """Evaluate a univariate SymPy expression in `x` at high-precision mpmath value `val`."""
    x_sym = sp.Symbol("x")
    fn = sp.lambdify(x_sym, expr, modules="mpmath")
    with mp.workdps(dps):
        out = fn(val)
        return mp.mpc(out)


def evaluate_decoy_gate(
    candidate: CandidateRecord,
) -> tuple[bool, list[DecoyTestOutcome], str | None, str | None]:
    """Run the fake-pi decoy gate on a candidate record.

    Returns:
        (passed, decoy_outcomes, failure_mode, counterexample_trace)
    """
    decoys = get_decoy_suite()
    pi_id = candidate.pi_identity
    hook = candidate.decoy_test_hook or {}

    claim_type = str(hook.get("claim_type", "")).strip()
    is_pure_consecutive_exclusion = (
        candidate.target == "consecutive_exclusion" and claim_type == "consecutive_exclusion"
    )

    residual_str = (
        pi_id.residual_expr_sympy.strip()
        or str(hook.get("explicit_pi_residual_expr", "")).strip()
    )
    symbolic_vanishing_str = str(hook.get("symbolic_vanishing_expr", "")).strip()

    # Collect structural / guardrail violations before decoy substitution
    structural_violations: list[str] = []

    if bool(hook.get("uses_only_transcendence", False)) and not is_pure_consecutive_exclusion:
        structural_violations.append(
            "decoy_test_hook.uses_only_transcendence=True: treats pi as an arbitrary transcendental "
            "without invoking Euler's defining identity exp(i*pi) + 1 = 0."
        )

    if "step_depends_on_euler_period" in hook and not bool(hook["step_depends_on_euler_period"]):
        if not is_pure_consecutive_exclusion:
            structural_violations.append(
                "decoy_test_hook.step_depends_on_euler_period=False: proof steps do not break "
                "when Euler's period relation exp(i*alpha) = -1 fails."
            )

    if not pi_id.uses_pi_identity and not is_pure_consecutive_exclusion:
        structural_violations.append(
            "pi_identity.uses_pi_identity=False: omits any defining analytic identity of pi."
        )

    if not pi_id.required_for_validity and not is_pure_consecutive_exclusion:
        structural_violations.append(
            "pi_identity.required_for_validity=False: proof does not genuinely depend on "
            "the pi identity vanishing."
        )

    if (
        not is_pure_consecutive_exclusion
        and (not pi_id.identity_name.strip() or pi_id.identity_name.strip().lower() == "none")
    ):
        structural_violations.append(
            f"pi_identity.identity_name='{pi_id.identity_name}' does not specify a defining identity of pi."
        )

    if not is_pure_consecutive_exclusion and not pi_id.role_in_proof.strip():
        structural_violations.append("pi_identity.role_in_proof is empty.")

    # Parse residual expression (required unless pure consecutive_exclusion with no residual)
    parsed_expr: sp.Expr | None = None
    if residual_str or not is_pure_consecutive_exclusion:
        parsed_expr, parse_err = _parse_residual_expr(residual_str)
        if parse_err is not None:
            structural_violations.append(parse_err)

    # Parse optional symbolic_vanishing_expr if supplied
    parsed_vanishing_expr: sp.Expr | None = None
    if symbolic_vanishing_str:
        parsed_vanishing_expr, van_err = _parse_residual_expr(symbolic_vanishing_str)
        if van_err is not None:
            structural_violations.append(f"symbolic_vanishing_expr invalid: {van_err}")

    # Verify residual(pi) == 0 to < 1e-400 at 500+ dps
    pi_residual_check_error: str | None = None
    if parsed_expr is not None and not structural_violations:
        try:
            with mp.workdps(INTERNAL_DPS):
                pi_val = mp.pi
                res_at_pi = abs(_eval_sympy_at_mpf(parsed_expr, pi_val, INTERNAL_DPS))
                if not mp.isfinite(res_at_pi) or res_at_pi >= PI_ZERO_THRESHOLD:
                    pi_residual_check_error = (
                        f"residual_expr_sympy '{residual_str}' fails to vanish at x=pi to 1e-400 "
                        f"(|residual(pi)| = {mp.nstr(res_at_pi, 12)})."
                    )
        except Exception as exc:
            pi_residual_check_error = f"Error evaluating residual_expr_sympy at x=pi: {exc}"

    if parsed_vanishing_expr is not None and not structural_violations and pi_residual_check_error is None:
        try:
            with mp.workdps(INTERNAL_DPS):
                res_van_pi = abs(_eval_sympy_at_mpf(parsed_vanishing_expr, mp.pi, INTERNAL_DPS))
                if not mp.isfinite(res_van_pi) or res_van_pi >= PI_ZERO_THRESHOLD:
                    pi_residual_check_error = (
                        f"symbolic_vanishing_expr '{symbolic_vanishing_str}' fails to vanish at x=pi "
                        f"(|val(pi)| = {mp.nstr(res_van_pi, 12)})."
                    )
        except Exception as exc:
            pi_residual_check_error = f"Error evaluating symbolic_vanishing_expr at x=pi: {exc}"

    if pi_residual_check_error is not None:
        structural_violations.append(pi_residual_check_error)

    # Check optional branch_pinning_condition at x=pi (mandatory for Round 2 periodic identities)
    branch_pin_str = (
        (candidate.branch_pinning_condition or "").strip()
        or str(hook.get("branch_pinning_condition", "")).strip()
    )
    branch_pin_valid_at_pi = False
    branch_pin_pi_error: str | None = None
    if branch_pin_str:
        pin_true_pi, _, pin_err = evaluate_branch_pin_iv(branch_pin_str, x_val=None, precision_dps=INTERNAL_DPS)
        if pin_err is not None:
            branch_pin_pi_error = pin_err
        elif not pin_true_pi:
            branch_pin_pi_error = (
                f"branch_pinning_condition '{branch_pin_str}' is not certified true at x=pi."
            )
        else:
            branch_pin_valid_at_pi = True

    # Evaluate every fake-pi decoy constant
    outcomes: list[DecoyTestOutcome] = []
    surviving_decoys: list[DecoyTestOutcome] = []

    with mp.workdps(INTERNAL_DPS):
        for decoy in decoys:
            if structural_violations:
                # Candidate fails pi-ness guardrail -> proof does not break on fake-pi decoy
                outcome = DecoyTestOutcome(
                    decoy_name=decoy.name,
                    decoy_family=decoy.family,
                    decoy_value_approx=decoy.value_approx,
                    target_integer_N=decoy.target_integer_N,
                    euler_residual_abs=decoy.euler_residual_abs_str,
                    proof_broke_on_decoy=False,
                    reason=(
                        f"Proof survived on decoy {decoy.name} ({decoy.target_description}) "
                        f"because guardrail failed: {structural_violations[0]}"
                    ),
                )
                outcomes.append(outcome)
                surviving_decoys.append(outcome)
                continue

            if is_pure_consecutive_exclusion and parsed_expr is None:
                outcome = DecoyTestOutcome(
                    decoy_name=decoy.name,
                    decoy_family=decoy.family,
                    decoy_value_approx=decoy.value_approx,
                    target_integer_N=decoy.target_integer_N,
                    euler_residual_abs=decoy.euler_residual_abs_str,
                    proof_broke_on_decoy=True,
                    reason=(
                        "Consecutive-exclusion claim does not assert individual tetration "
                        "non-integrality; decoy does not contradict consecutive exclusion."
                    ),
                )
                outcomes.append(outcome)
                continue

            assert parsed_expr is not None
            alpha = decoy.value_mpf(INTERNAL_DPS)
            try:
                res_abs = abs(_eval_sympy_at_mpf(parsed_expr, alpha, INTERNAL_DPS))
                res_nonzero = mp.isfinite(res_abs) and (res_abs > DECOY_NONZERO_THRESHOLD)
                res_str = mp.nstr(res_abs, 12)
            except Exception as exc:
                # Singularity / domain break on decoy also breaks the identity step unless NaN cheat
                res_nonzero = False
                res_str = f"eval_error({exc})"

            van_nonzero = True
            van_detail = ""
            if parsed_vanishing_expr is not None:
                try:
                    van_abs = abs(_eval_sympy_at_mpf(parsed_vanishing_expr, alpha, INTERNAL_DPS))
                    van_nonzero = mp.isfinite(van_abs) and (van_abs > DECOY_NONZERO_THRESHOLD)
                    van_detail = f"; |symbolic_vanishing(alpha)| = {mp.nstr(van_abs, 12)}"
                except Exception as exc:
                    van_nonzero = False
                    van_detail = f"; symbolic_vanishing eval error: {exc}"

            if decoy.family == "odd_multiple_pi":
                if res_nonzero and (van_nonzero or parsed_vanishing_expr is None):
                    broke = True
                    reason = (
                        f"Unique non-periodic pi-identity '{residual_str}' broke on {decoy.name} "
                        f"({decoy.target_description}): |residual(alpha)| = {res_str} > 0."
                    )
                elif res_nonzero:
                    # Main residual is non-periodic even if auxiliary symbolic_vanishing_expr was periodic
                    broke = True
                    reason = (
                        f"Unique non-periodic pi-identity '{residual_str}' broke on {decoy.name} "
                        f"({decoy.target_description}): |residual(alpha)| = {res_str} > 0."
                    )
                elif candidate.rung <= 4 and not branch_pin_str:
                    # Round 1 (rung <= 4) backward compatibility
                    broke = True
                    reason = (
                        f"Round 1 compatibility (rung={candidate.rung} <= 4): Euler period "
                        f"implicitly pinned to minimal positive half-period on {decoy.name}."
                    )
                elif is_pure_consecutive_exclusion:
                    broke = True
                    reason = (
                        f"Consecutive-exclusion claim holds across transcendental odd multiple "
                        f"{decoy.name} ({decoy.target_description})."
                    )
                elif not branch_pin_str:
                    broke = False
                    reason = (
                        f"Proof SURVIVED on odd-multiple period decoy {decoy.name} "
                        f"({decoy.target_description}): '{residual_str}' vanishes identically "
                        f"on (2k+1)*pi and no branch_pinning_condition (e.g. '3 < x < 4') was provided."
                    )
                elif not branch_pin_valid_at_pi:
                    broke = False
                    reason = (
                        f"Proof SURVIVED on {decoy.name}: branch_pinning_condition "
                        f"'{branch_pin_str}' invalid at x=pi ({branch_pin_pi_error})."
                    )
                else:
                    _, pin_false, pin_err = evaluate_branch_pin_iv(
                        branch_pin_str,
                        x_val=alpha,
                        precision_dps=INTERNAL_DPS,
                    )
                    if pin_err is None and pin_false:
                        broke = True
                        reason = (
                            f"Branch pinning '{branch_pin_str}' rigorously excluded {decoy.name} "
                            f"({decoy.target_description})."
                        )
                    else:
                        broke = False
                        reason = (
                            f"Proof SURVIVED on odd-multiple period decoy {decoy.name} "
                            f"({decoy.target_description}): branch_pinning_condition "
                            f"'{branch_pin_str}' failed to falsify {decoy.name}"
                            + (f" ({pin_err})." if pin_err else ".")
                        )
            else:
                broke = bool(res_nonzero and van_nonzero)
                if broke:
                    reason = (
                        f"Defining pi-identity '{residual_str}' broke on {decoy.name} "
                        f"({decoy.target_description}): |residual(alpha)| = {res_str} > 0, "
                        f"|exp(i*alpha) + 1| = {decoy.euler_residual_abs_str}{van_detail}."
                    )
                else:
                    reason = (
                        f"Proof SURVIVED on decoy {decoy.name} ({decoy.target_description}): "
                        f"|residual(alpha)| = {res_str} failed to certify non-zero "
                        f"(|exp(i*alpha) + 1| = {decoy.euler_residual_abs_str}){van_detail}."
                    )

            outcome = DecoyTestOutcome(
                decoy_name=decoy.name,
                decoy_family=decoy.family,
                decoy_value_approx=decoy.value_approx,
                target_integer_N=decoy.target_integer_N,
                euler_residual_abs=decoy.euler_residual_abs_str,
                proof_broke_on_decoy=broke,
                reason=reason,
            )
            outcomes.append(outcome)
            if not broke:
                surviving_decoys.append(outcome)

    if not surviving_decoys:
        return True, outcomes, None, None

    only_odd_multiples_survived = (
        not structural_violations
        and all(item.decoy_family == "odd_multiple_pi" for item in surviving_decoys)
    )

    if only_odd_multiples_survived:
        failure_mode = (
            f"AMBIGUOUS_PERIOD_BRANCH: periodic identity '{residual_str}' vanishes identically "
            f"on {len(surviving_decoys)} odd-multiple pi decoy(s) without valid branch pinning "
            f"(e.g. '3 < x < 4')."
        )
        header_status = "REJECTED_AMBIGUOUS_PERIOD_BRANCH"
    elif structural_violations:
        failure_mode = "MISSING_PI_IDENTITY: " + "; ".join(structural_violations)
        header_status = "REJECTED_MISSING_PI_IDENTITY"
    else:
        failure_mode = (
            f"DECOY_SURVIVAL: residual '{residual_str}' failed to break on "
            f"{len(surviving_decoys)}/{len(outcomes)} fake-pi decoys."
        )
        header_status = "REJECTED_MISSING_PI_IDENTITY"

    trace_lines = [
        f"{header_status} for candidate '{candidate.candidate_id}' "
        f"(target={candidate.target}, track={candidate.track}).",
        f"Failure mode: {failure_mode}",
        f"Surviving fake-pi decoys ({len(surviving_decoys)}/{len(outcomes)}):",
    ]
    for item in surviving_decoys:
        if item.target_integer_N is not None:
            n_desc = f"N={item.target_integer_N}"
        elif item.decoy_family == "odd_multiple_pi":
            n_desc = "odd-multiple (2k+1)*pi"
        elif item.decoy_family == "ultra_near_pi_fourth_super_root":
            n_desc = "ultra-near-pi super-root"
        elif item.decoy_family in ("algebraic_base", "liouville_base"):
            n_desc = item.decoy_family
        else:
            n_desc = "N=2^K (near-pi)"
        trace_lines.append(
            f"  - {item.decoy_name} [{item.decoy_family}] alpha={item.decoy_value_approx} "
            f"({n_desc}), |exp(i*alpha)+1|={item.euler_residual_abs}: {item.reason}"
        )
    counterexample_trace = "\n".join(trace_lines)

    return False, outcomes, failure_mode, counterexample_trace
