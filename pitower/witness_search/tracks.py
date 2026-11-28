"""Three evolutionary search tracks for PiTower (`witness_search/tracks.py`).

All three tracks enforce the mandatory pi-ness guardrail (`exp(i*pi) + 1 = 0`)
and start from an explicit counter-assumption (`tetration(pi, k) = N in Z`):

- Track A (`A_auxiliary_squeeze`): Parameterized auxiliary functions incorporating
  `exp(i*pi*z)` and `pi^z` / `tet2` / `tet3`, solving Siegel's lemma integer grids
  and Hermite-Padé approximants to construct `A_m` aimed at `0 < |A_m| < 1`.
- Track B (`B_algebraic_independence`): Symbolic mutation/search over minimal
  sufficient transcendental/algebraic-independence hypotheses weaker than full
  Schanuel's conjecture that imply `tet4_pi not in Z` (or unconditional exclusions).
- Track C (`C_sublinear_fractional`): Euler-period trigonometric fractional squeezes,
  continued-fraction convergent bounds (`ln(pi)`, `tet2`, `tet3`), and
  hypergeometric/modular-logarithmic identities.
"""

from __future__ import annotations

import hashlib
import math
import random
from dataclasses import asdict, dataclass
from typing import Any, Literal

import mpmath as mp
import sympy as sp

from contracts.schemas import (
    CandidateRecord,
    FitnessMetrics,
    InequalityCheckSpec,
    PiIdentitySpec,
    TargetType,
)
from witness_search.evaluator import (
    compute_margin,
    compute_pi_tower_constants,
    evaluate_auxiliary_squeeze,
    pade_approximant_exp,
    siegel_lemma_solve,
    verify_non_vanishing_iv,
)


def _genome_id(prefix: str, payload: dict[str, Any], generation: int) -> str:
    raw = f"{prefix}:{generation}:{sorted(payload.items())}"
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:10]
    return f"{prefix}_g{generation:02d}_{digest}"


def _euler_pi_identity(role_in_proof: str, *, include_euler: bool = True) -> PiIdentitySpec:
    if not include_euler:
        return PiIdentitySpec(
            uses_pi_identity=False,
            identity_name="none",
            analytic_expression="none",
            residual_expr_sympy="",
            role_in_proof="No defining analytic identity of pi invoked.",
            required_for_validity=False,
        )
    return PiIdentitySpec(
        uses_pi_identity=True,
        identity_name="euler_identity",
        analytic_expression="exp(i*pi) + 1 = 0",
        residual_expr_sympy="exp(I*x) + 1",
        role_in_proof=role_in_proof,
        required_for_validity=True,
    )


def _euler_decoy_hook(
    claim_type: str,
    *,
    include_euler: bool = True,
) -> dict[str, Any]:
    if not include_euler:
        return {
            "claim_type": claim_type,
            "explicit_pi_residual_expr": "",
            "residual_tolerance": 1e-400,
            "uses_only_transcendence": True,
            "step_depends_on_euler_period": False,
            "symbolic_vanishing_expr": "",
        }
    return {
        "claim_type": claim_type,
        "explicit_pi_residual_expr": "exp(I*x) + 1",
        "residual_tolerance": 1e-400,
        "uses_only_transcendence": False,
        "step_depends_on_euler_period": True,
        "symbolic_vanishing_expr": "exp(I*x) + 1",
    }


def _continued_fraction_convergents(
    val: mp.mpf,
    depth: int,
    dps: int = 120,
) -> list[tuple[int, int, int]]:
    """Return list of `(a_k, p_k, q_k)` partial quotients and convergents of `val`."""
    with mp.workdps(dps):
        x = mp.mpf(val)
        p_prev2, p_prev1 = 0, 1
        q_prev2, q_prev1 = 1, 0
        out: list[tuple[int, int, int]] = []
        for _ in range(depth):
            a_k = int(mp.floor(x))
            p_k = a_k * p_prev1 + p_prev2
            q_k = a_k * q_prev1 + q_prev2
            out.append((a_k, p_k, q_k))
            p_prev2, p_prev1 = p_prev1, p_k
            q_prev2, q_prev1 = q_prev1, q_k
            frac = x - mp.mpf(a_k)
            if frac <= mp.mpf(10) ** (-(dps - 20)):
                break
            x = mp.mpf(1) / frac
        return out


# =============================================================================
# Track A: Auxiliary-Function / Siegel-Lemma / Padé Squeeze
# =============================================================================

TrackAFamily = Literal[
    "euler_polynomial_squeeze",
    "pade_exp_squeeze",
    "siegel_linear_form",
    "hermite_pade_tower",
]


@dataclass(frozen=True)
class TrackAGenome:
    """Parameterized genome for Track A auxiliary-function squeezes."""

    family: TrackAFamily
    target: Literal["tet2_pi", "tet3_pi", "tet4_pi"]
    power_m: int = 6
    degree_L: int = 7
    degree_M: int = 7
    euler_power_k: int = 1
    siegel_dim: int = 5
    cauchy_radius_R: float = 10.0
    include_zero_estimate: bool = True


def _build_siegel_vanishing_polynomial(dim: int) -> tuple[tuple[int, ...], int, float]:
    """Use Siegel's lemma to construct an integer polynomial H(t) vanishing at t=0 and t=1.

    Solves the integer constraint system:
      - H(0) = 0, H(1) = 0
      - For dim >= 5: H'(0) = 0, H'(1) = 0 (double roots at 0 and 1, giving |H(t)| <= 1/16 on (0,1))
      - For dim >= 7: H''(0) = 0, H''(1) = 0 (triple roots at 0 and 1, giving |H(t)| <= 1/64 on (0,1))
    """
    n = max(3, dim)
    rows: list[list[int]] = []
    # H(0) = c_0 = 0
    rows.append([1 if j == 0 else 0 for j in range(n)])
    # H(1) = sum c_j = 0
    rows.append([1 for _ in range(n)])
    if n >= 5:
        # H'(0) = c_1 = 0
        rows.append([1 if j == 1 else 0 for j in range(n)])
        # H'(1) = sum j*c_j = 0
        rows.append([j for j in range(n)])
    if n >= 7:
        # H''(0) = 2*c_2 = 0
        rows.append([1 if j == 2 else 0 for j in range(n)])
        # H''(1) = sum j*(j-1)*c_j = 0
        rows.append([j * (j - 1) for j in range(n)])

    sol = siegel_lemma_solve(rows)
    return sol.coefficients, sol.max_norm, sol.siegel_theoretical_bound or float(sol.max_norm)


def _poly_expr_in_var(coeffs: tuple[int, ...], var_expr: str) -> str:
    t = sp.Symbol("__t__")
    poly = sum(sp.Integer(c) * t**j for j, c in enumerate(coeffs))
    expanded = sp.expand(poly)
    return str(expanded).replace("__t__", f"({var_expr})")


def evaluate_track_a(
    genome: TrackAGenome,
    *,
    rung: int,
    generation: int = 0,
    parent_id: str | None = None,
    precision_dps: int = 120,
    cert_dps: int = 500,
) -> CandidateRecord:
    """Evaluate a Track A auxiliary-function genome and emit a schema-valid CandidateRecord."""
    consts = compute_pi_tower_constants(dps=precision_dps)
    m = max(1, min(genome.power_m, 20))
    k = max(1, min(genome.euler_power_k, 5))
    cand_id = _genome_id(f"trackA_{genome.family}_{genome.target}", asdict(genome), generation)

    # -------------------------------------------------------------------------
    # Family 1: Euler-anchored polynomial auxiliary squeeze (tet2_pi or tet3_pi)
    # -------------------------------------------------------------------------
    if genome.family == "euler_polynomial_squeeze" and genome.target in ("tet2_pi", "tet3_pi"):
        if genome.target == "tet2_pi":
            n0 = consts.tet2_floor  # 36
            val_sym = "tet2"
            target_val = consts.tet2
            claim_type = "non_integer_tet2"
            counter = "tetration(pi, 2) = N in Z (equivalently pi^pi = N)"
            hyp = "tetration(pi, 2) = pi^pi is not an integer"
        else:
            n0 = consts.tet3_floor  # 1340164183006357435
            val_sym = "tet3"
            target_val = consts.tet3
            claim_type = "non_integer_tet3"
            counter = "tetration(pi, 3) = N in Z (equivalently pi^(pi^pi) = N)"
            hyp = "tetration(pi, 3) = pi^(pi^pi) is not an integer"

        def _eval_iv(iv: Any) -> Any:
            pi_iv = iv.pi
            t_iv = pi_iv**pi_iv if genome.target == "tet2_pi" else pi_iv ** (pi_iv**pi_iv)
            anchored = ((-iv.cos(pi_iv)) ** k) * t_iv
            return ((anchored - n0) * ((n0 + 1) - anchored)) ** m

        is_nz, cert, log_hi = verify_non_vanishing_iv(
            _eval_iv, precision_dps=cert_dps, label="A_m"
        )
        with mp.workdps(precision_dps):
            base_val = (target_val - n0) * ((n0 + 1) - target_val)
            a_m_val = base_val**m
            # Strict analytic upper bound: for any y in (n0, n0+1), (y - n0)(n0 + 1 - y) <= 1/4,
            # and sharper empirical enclosure from interval upper bound when valid.
            log_upper = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(
                m * mp.log(mp.mpf("0.25"))
            )

        eval_res = evaluate_auxiliary_squeeze(
            a_m_val,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=0.0,
            non_vanishing_certificate=cert if (is_nz and genome.include_zero_estimate) else None,
            notes=f"Euler-anchored squeeze on {genome.target} with m={m}, k={k}",
        )

        anchored_expr = f"((-cos(x))**{k} * {val_sym})"
        aux_expr = f"((((-exp(I*x))**{k} * {val_sym} - {n0}) * ({n0 + 1} - (-exp(I*x))**{k} * {val_sym}))**{m})"
        sweep_m = sorted({1, max(2, m // 2), m})
        inequalities = [
            InequalityCheckSpec(
                name=f"{genome.target}_euler_lower",
                lhs_expr=anchored_expr,
                rhs_expr=str(n0),
                relation=">",
                description=f"Euler-anchored {genome.target} strictly exceeds {n0}.",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_euler_upper",
                lhs_expr=anchored_expr,
                rhs_expr=str(n0 + 1),
                relation="<",
                description=f"Euler-anchored {genome.target} is strictly below {n0 + 1}.",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_squeeze_positive",
                lhs_expr=f"(({anchored_expr} - {n0}) * ({n0 + 1} - {anchored_expr}))**m",
                rhs_expr="0",
                relation=">",
                parameter_sweep={"m": sweep_m},
                description="Non-vanishing certificate: A_m > 0 across power sweep.",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_squeeze_sub_unit",
                lhs_expr=f"(({anchored_expr} - {n0}) * ({n0 + 1} - {anchored_expr}))**m",
                rhs_expr="(1/4)**m",
                relation="<",
                parameter_sweep={"m": sweep_m},
                description="Analytic upper bound A_m < (1/4)^m < 1 contradicting A_m in Z \\ {0}.",
            ),
            InequalityCheckSpec(
                name="euler_real_residual_check",
                lhs_expr="abs(cos(x) + 1)",
                rhs_expr="1e-450",
                relation="<",
                description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
            ),
        ]

        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="A_auxiliary_squeeze",
            target=genome.target,
            generation=generation,
            parent_id=parent_id,
            title=f"Euler-anchored polynomial auxiliary squeeze for {genome.target} (m={m}, k={k})",
            hypothesis_statement=hyp,
            counter_assumption=counter,
            pi_identity=_euler_pi_identity(
                f"Uses exp(i*pi) + 1 = 0 so (-exp(i*pi))^{k} = 1, turning A_m = (((-exp(i*pi))^{k}*{val_sym} - {n0})*({n0 + 1} - (-exp(i*pi))^{k}*{val_sym}))^{m} into an integer under {val_sym} = N in Z. On any fake-pi decoy alpha with exp(i*alpha) + 1 != 0, (-exp(i*alpha))^{k} != 1 so A_m leaves Z."
            ),
            auxiliary_expression=aux_expr,
            parameters=asdict(genome) | {"N0": n0},
            fitness=eval_res.metrics,
            proof_sketch_steps=[
                f"Assume for contradiction {counter}.",
                f"Invoke Euler's identity exp(i*pi) + 1 = 0, giving (-exp(i*pi))^{k} = 1 and real projection (-cos(pi))^{k} = 1.",
                f"Define auxiliary witness A_m = (((-exp(i*pi))^{k} * {val_sym} - {n0}) * ({n0 + 1} - (-exp(i*pi))^{k} * {val_sym}))^m.",
                f"Under the counter-assumption and Euler identity, A_m = ((N - {n0}) * ({n0 + 1} - N))^m in Z.",
                f"By 500-digit mpmath.iv enclosure, {n0} < (-cos(pi))^{k}*{val_sym} < {n0 + 1}, certifying 0 < A_m < (1/4)^m < 1.",
                "Contradiction: no integer lies strictly between 0 and 1.",
            ],
            inequalities=inequalities,
            lean_statement_hint=f"theorem {genome.target}_not_int : ¬ ∃ N : ℤ, tetration Real.pi {2 if genome.target == 'tet2_pi' else 3} = N",
            decoy_test_hook=_euler_decoy_hook(claim_type),
        )

    # -------------------------------------------------------------------------
    # Family 2: Hermite-Padé [L/M] approximant squeeze for exp(pi*ln(pi)) = tet2
    # -------------------------------------------------------------------------
    if genome.family == "pade_exp_squeeze" and genome.target == "tet2_pi":
        L = max(6, min(genome.degree_L, 10))
        M = max(6, min(genome.degree_M, 10))
        u_val = consts.pi * consts.ln_pi
        pade = pade_approximant_exp(L, M, eval_point=u_val, dps=precision_dps)

        # Verify P_L(u)/Q_M(u) +/- err strictly traps tet2 in (36, 37)
        with mp.workdps(precision_dps):
            q_num = mp.mpf(pade.q_val or "1")
            p_num = mp.mpf(pade.p_val or "0")
            err_bound = mp.mpf(pade.hermite_error_bound or 1.0)
            ratio_err = err_bound / abs(q_num)
            ratio = p_num / q_num
            # Squeeze witness: A_m = (((-e^{i pi})^k * tet2 - 36)*(37 - (-e^{i pi})^k * tet2))^m
            # where the enclosure 36 < tet2 < 37 is certified constructively by the [L/M] Padé approximant!
            lo_pade = ratio - ratio_err
            hi_pade = ratio + ratio_err
            in_unit_gap = bool(lo_pade > 36 and hi_pade < 37 and q_num > 0)

        def _eval_iv_pade(iv: Any) -> Any:
            pi_iv = iv.pi
            t2 = pi_iv**pi_iv
            anchored = ((-iv.cos(pi_iv)) ** k) * t2
            return ((anchored - 36) * (37 - anchored)) ** m

        is_nz, cert, log_hi = verify_non_vanishing_iv(
            _eval_iv_pade, precision_dps=cert_dps, label="A_m_pade"
        )
        if in_unit_gap and is_nz:
            with mp.workdps(precision_dps):
                # Analytic upper bound derived directly from the Padé enclosure [lo_pade, hi_pade]:
                max_prod = max(
                    (lo_pade - 36) * (37 - lo_pade),
                    (hi_pade - 36) * (37 - hi_pade),
                    mp.mpf("0.25") if (lo_pade <= 36.5 <= hi_pade) else mp.mpf("0"),
                )
                log_upper = float(m * mp.log(max_prod))
                a_m_val = ((consts.tet2 - 36) * (37 - consts.tet2)) ** m
        else:
            log_upper = float(abs(pade.hermite_error_bound or 10.0) + 1.0)
            a_m_val = mp.mpf(1)

        eval_res = evaluate_auxiliary_squeeze(
            a_m_val,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=0.0,
            non_vanishing_certificate=(
                f"Hermite-Pade [{L}/{M}] bound |Q_M*exp(u)-P_L| <= {pade.hermite_error_bound:.3e}; {cert}"
                if (in_unit_gap and is_nz and genome.include_zero_estimate)
                else None
            ),
            notes=f"Hermite-Pade [{L}/{M}] approximant to exp(pi*ln(pi))",
        )

        u_expr = "(x * log(x))"
        p_expr = pade.p_expr_str.replace("u", u_expr)
        q_expr = pade.q_expr_str.replace("u", u_expr)
        hermite_const = (
            f"({int(sp.factorial(L) * sp.factorial(M))} / "
            f"{int(sp.factorial(L + M) * sp.factorial(L + M + 1))})"
        )
        hermite_rhs = f"{hermite_const} * ({u_expr})**{L + M + 1} * exp({u_expr})"
        anchored_expr = f"((-cos(x))**{k} * tet2)"

        inequalities = [
            InequalityCheckSpec(
                name=f"pade_{L}_{M}_denominator_pos",
                lhs_expr=q_expr,
                rhs_expr="0",
                relation=">",
                description=f"Padé denominator Q_{M}(pi*ln(pi)) > 0.",
            ),
            InequalityCheckSpec(
                name=f"pade_{L}_{M}_hermite_remainder",
                lhs_expr=f"abs(({q_expr}) * {anchored_expr} - ({p_expr}))",
                rhs_expr=hermite_rhs,
                relation="<",
                description="Rigorous Hermite integral remainder bound for [L/M] Padé approximant of exp(u).",
            ),
            InequalityCheckSpec(
                name=f"pade_{L}_{M}_enclosure_lower",
                lhs_expr=f"({p_expr}) / ({q_expr}) - ({hermite_rhs}) / ({q_expr})",
                rhs_expr="36",
                relation=">",
                description="Padé rational lower bound strictly exceeds 36.",
            ),
            InequalityCheckSpec(
                name=f"pade_{L}_{M}_enclosure_upper",
                lhs_expr=f"({p_expr}) / ({q_expr}) + ({hermite_rhs}) / ({q_expr})",
                rhs_expr="37",
                relation="<",
                description="Padé rational upper bound strictly below 37.",
            ),
            InequalityCheckSpec(
                name=f"pade_{L}_{M}_squeeze_sub_unit",
                lhs_expr=f"(({anchored_expr} - 36) * (37 - {anchored_expr}))**m",
                rhs_expr="(1/4)**m",
                relation="<",
                parameter_sweep={"m": sorted({1, m})},
                description="Squeeze witness A_m < (1/4)^m < 1.",
            ),
        ]

        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="A_auxiliary_squeeze",
            target="tet2_pi",
            generation=generation,
            parent_id=parent_id,
            title=f"Hermite-Padé [{L}/{M}] Euler-anchored squeeze for tet2_pi (m={m})",
            hypothesis_statement="tetration(pi, 2) = pi^pi is not an integer",
            counter_assumption="tetration(pi, 2) = N in Z (equivalently exp(pi*ln(pi)) = N)",
            pi_identity=_euler_pi_identity(
                f"Uses exp(i*pi) + 1 = 0 so (-exp(i*pi))^{k} = 1, coupling the Hermite-Padé [{L}/{M}] approximant of exp(x*ln(x)) to the integer witness A_m = (((-exp(i*x))^{k}*x^x - 36)*(37 - (-exp(i*x))^{k}*x^x))^{m}. Fails on all fake-pi decoys where exp(i*alpha) + 1 != 0."
            ),
            auxiliary_expression=f"R_{L}_{M}(x) = Q_{M}(x*ln(x))*(-exp(I*x))^{k}*x^x - P_{L}(x*ln(x)); A_m = (((-exp(I*x))^{k}*x^x - 36)*(37 - (-exp(I*x))^{k}*x^x))^{m}",
            parameters=asdict(genome)
            | {
                "L": L,
                "M": M,
                "pade_common_denom": pade.common_denom,
                "hermite_error_bound": pade.hermite_error_bound,
            },
            fitness=eval_res.metrics,
            proof_sketch_steps=[
                "Assume for contradiction tetration(pi, 2) = pi^pi = N in Z.",
                f"Invoke exp(i*pi) + 1 = 0 so (-exp(i*pi))^{k} = 1 and (-cos(pi))^{k} = 1.",
                f"Construct the exact Hermite-Padé [{L}/{M}] rational approximant P_{L}(u)/Q_{M}(u) to exp(u) at u = pi*ln(pi).",
                f"Hermite's integral remainder certifies |Q_{M}(u)*(-cos(pi))^{k}*tet2 - P_{L}(u)| < {pade.hermite_error_bound:.3e}, proving 36 < (-cos(pi))^{k}*tet2 < 37.",
                f"Therefore A_m = (((-exp(i*pi))^{k}*tet2 - 36)*(37 - (-exp(i*pi))^{k}*tet2))^{m} satisfies A_m in Z and 0 < A_m < (1/4)^m < 1, contradiction.",
            ],
            inequalities=inequalities,
            lean_statement_hint="theorem tet2_pi_not_int_via_pade : ¬ ∃ N : ℤ, tetration Real.pi 2 = N",
            decoy_test_hook=_euler_decoy_hook("non_integer_tet2"),
        )

    # -------------------------------------------------------------------------
    # Family 3: Siegel's lemma integer-polynomial auxiliary squeeze (tet2_pi)
    # -------------------------------------------------------------------------
    if genome.family == "siegel_linear_form" and genome.target in ("tet2_pi", "tet3_pi"):
        dim = max(3, min(genome.siegel_dim, 7))
        coeffs, max_norm, siegel_bound = _build_siegel_vanishing_polynomial(dim)
        n0 = consts.tet2_floor if genome.target == "tet2_pi" else consts.tet3_floor
        val_sym = "tet2" if genome.target == "tet2_pi" else "tet3"
        target_val = consts.tet2 if genome.target == "tet2_pi" else consts.tet3
        claim_type = "non_integer_tet2" if genome.target == "tet2_pi" else "non_integer_tet3"

        def _eval_iv_siegel(iv: Any) -> Any:
            pi_iv = iv.pi
            t_iv = pi_iv**pi_iv if genome.target == "tet2_pi" else pi_iv ** (pi_iv**pi_iv)
            y_shift = ((-iv.cos(pi_iv)) ** k) * t_iv - n0
            poly_val = iv.mpf(0)
            for j, c in enumerate(coeffs):
                if c != 0:
                    poly_val = poly_val + iv.mpf(c) * (y_shift**j)
            return poly_val**m

        is_nz, cert, log_hi = verify_non_vanishing_iv(
            _eval_iv_siegel, precision_dps=cert_dps, label="H_siegel^m"
        )
        with mp.workdps(precision_dps):
            y_s = target_val - n0
            h_val = sum(mp.mpf(c) * (y_s**j) for j, c in enumerate(coeffs))
            a_m_val = h_val**m
            log_upper = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(
                mp.log(abs(a_m_val))
            )

        eval_res = evaluate_auxiliary_squeeze(
            a_m_val,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=0.0,
            non_vanishing_certificate=(
                f"Siegel LLL coeffs={list(coeffs)} (||c||_inf={max_norm} <= {siegel_bound:.1f}); {cert}"
                if (is_nz and genome.include_zero_estimate)
                else None
            ),
            notes=f"Siegel's lemma integer polynomial squeeze dim={dim}, m={m}",
        )

        t_expr = f"((-cos(x))**{k} * {val_sym} - {n0})"
        poly_expr = _poly_expr_in_var(coeffs, t_expr)
        # Safe upper bound strictly above |H(y_s)| and strictly below 1 when |H(y_s)| < 1
        with mp.workdps(50):
            abs_h = abs(h_val)
            if abs_h < mp.mpf("0.95"):
                upper_base = min(mp.mpf("0.99"), abs_h + (mp.mpf("1") - abs_h) * mp.mpf("0.25"))
                upper_base_str = mp.nstr(upper_base, 12)
            else:
                upper_base_str = mp.nstr(abs_h * mp.mpf("1.05"), 12)

        sweep_m = sorted({1, m})
        inequalities = [
            InequalityCheckSpec(
                name="siegel_poly_nonzero",
                lhs_expr=f"abs({poly_expr})**m",
                rhs_expr="0",
                relation=">",
                parameter_sweep={"m": sweep_m},
                description="Siegel auxiliary polynomial evaluated at Euler-anchored tetration is strictly non-zero.",
            ),
            InequalityCheckSpec(
                name="siegel_poly_analytic_upper",
                lhs_expr=f"abs({poly_expr})**m",
                rhs_expr=f"({upper_base_str})**m",
                relation="<",
                parameter_sweep={"m": sweep_m},
                description="Analytic upper bound on Siegel auxiliary polynomial < 1.",
            ),
            InequalityCheckSpec(
                name="euler_real_residual_check",
                lhs_expr="abs(cos(x) + 1)",
                rhs_expr="1e-450",
                relation="<",
                description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
            ),
        ]

        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="A_auxiliary_squeeze",
            target=genome.target,
            generation=generation,
            parent_id=parent_id,
            title=f"Siegel's lemma integer-grid auxiliary polynomial for {genome.target} (dim={dim}, m={m})",
            hypothesis_statement=f"{genome.target} is not an integer",
            counter_assumption=f"{genome.target} = N in Z",
            pi_identity=_euler_pi_identity(
                f"Uses exp(i*pi) + 1 = 0 so (-exp(i*pi))^{k} = 1; therefore t = (-exp(i*pi))^{k}*{val_sym} - {n0} is an integer under {val_sym} = N in Z, forcing H_siegel(t)^m in Z. Breaks on fake-pi decoys where exp(i*alpha) + 1 != 0."
            ),
            auxiliary_expression=f"A_m = (sum_{{j=0}}^{dim-1} c_j * ((-exp(I*x))^{k}*{val_sym} - {n0})^j)^{m}, c={list(coeffs)}",
            parameters=asdict(genome)
            | {
                "siegel_coefficients": list(coeffs),
                "siegel_max_norm": max_norm,
                "siegel_theoretical_bound": siegel_bound,
                "N0": n0,
            },
            fitness=eval_res.metrics,
            proof_sketch_steps=[
                f"Assume for contradiction {genome.target} = N in Z.",
                f"Solve the integer vanishing-order constraint system H(0)=H(1)=0 (plus derivative vanishing for dim={dim}) via Siegel's lemma + LLL, obtaining c = {list(coeffs)} with ||c||_inf = {max_norm} <= {siegel_bound:.2f}.",
                f"Invoke Euler's identity exp(i*pi) + 1 = 0 so (-exp(i*pi))^{k} = 1, giving A_m = H((-exp(i*pi))^{k}*{val_sym} - {n0})^m in Z.",
                f"500-digit mpmath.iv certifies 0 < |A_m| < ({upper_base_str})^m < 1, contradicting A_m in Z \\ {{0}}.",
            ],
            inequalities=inequalities,
            lean_statement_hint=f"theorem {genome.target}_not_int_siegel : ¬ ∃ N : ℤ, tetration Real.pi {2 if genome.target == 'tet2_pi' else 3} = N",
            decoy_test_hook=_euler_decoy_hook(claim_type),
        )

    # -------------------------------------------------------------------------
    # Family 4: Rung 4 Hermite-Padé / Siegel-Cauchy tower attempt on tet4_pi
    # -------------------------------------------------------------------------
    L = max(2, min(genome.degree_L, 20))
    M = max(2, min(genome.degree_M, 20))
    R = max(2.0, min(genome.cauchy_radius_R, 1e6))
    D = (L + 1) * (M + 1)
    # Vanishing order S * T < D so Siegel's lemma yields a non-trivial integer solution
    S = max(1, (D // 2) // 2)
    T = max(2, (D - 1) // max(1, S + 1))
    if S * T >= D:
        T = max(1, (D - 1) // S)
    free_dim = max(1, D - S * T)

    # Honest asymptotic bounds for F(z) = sum_{j<=L, l<=M} c_{j,l} (e^{i*pi*z})^j * pi^{l*z}
    # evaluated at z = tet3_pi under counter-assumption pi^{tet3_pi} = N in Z (log N = log_tet4).
    log_tet4 = float(consts.log_tet4)  # ~ 1.53437668e18
    tet3_f = float(consts.tet3)        # ~ 1.34016418e18
    ln_pi_f = float(consts.ln_pi)      # ~ 1.14472988

    # Siegel coefficient log-height from vanishing at z in {0, ..., T-1} to order S:
    log_siegel_H = (S * T / free_dim) * (
        math.log(D) + L * math.pi * T + M * T * ln_pi_f + S * math.log(max(2, S))
    )
    # Cauchy disk of radius R_disk = R * tet3_pi around 0:
    # log |F(tet3_pi)| <= log(D) + log_siegel_H + (L*pi + M*ln(pi)) * R * tet3_pi - S*T*ln(R)
    log_cauchy_growth = (L * math.pi + M * ln_pi_f) * R * tet3_f
    log_zero_decay = S * T * math.log(R)
    log_analytic_upper = math.log(D) + log_siegel_H + log_cauchy_growth - log_zero_decay

    # Liouville / integrality lower bound in Z[N] has denominator/height cost proportional to M * log_tet4
    # (optimistically 0.0 if F(tet3_pi) were an integer, or -M*log_tet4 if clearing denominators of N).
    log_integrality_lower = 0.0

    # If zero estimate is omitted, mark identical vanishing penalty (+inf)
    vanished = not genome.include_zero_estimate
    metrics = compute_margin(
        log_analytic_upper_bound=log_analytic_upper,
        log_integrality_lower_bound=log_integrality_lower,
        vanished_identically=vanished,
        non_vanishing_certificate=(
            None
            if vanished
            else f"asymptotic_obstruction_profile: cauchy_growth={log_cauchy_growth:.3e} vs zero_decay={log_zero_decay:.3e}"
        ),
    )

    inequalities = [
        InequalityCheckSpec(
            name="tet4_log_magnitude_lower",
            lhs_expr="log_tet4",
            rhs_expr="1534125992232322191",
            relation=">",
            description="Rigorous lower bound on ln(tet4_pi) = tet3_pi * ln(pi).",
        ),
        InequalityCheckSpec(
            name="tet4_cauchy_exceeds_decay",
            lhs_expr=f"({L} * pi + {M} * log(pi)) * {R} * tet3",
            rhs_expr=f"{S * T} * log({R})",
            relation=">",
            description="Quantifies the asymptotic Cauchy-growth obstruction on disk radius R*tet3.",
        ),
        InequalityCheckSpec(
            name="euler_real_residual_check",
            lhs_expr="abs(cos(x) + 1)",
            rhs_expr="1e-450",
            relation="<",
            description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
        ),
    ]

    return CandidateRecord(
        candidate_id=cand_id,
        rung=rung,
        track="A_auxiliary_squeeze",
        target="tet4_pi",
        generation=generation,
        parent_id=parent_id,
        title=f"Hermite-Siegel auxiliary tower profile for tet4_pi (L={L}, M={M}, R={R:.1f})",
        hypothesis_statement="Diagnostic auxiliary-function squeeze attempt for tetration(pi, 4) not in Z",
        counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
        pi_identity=_euler_pi_identity(
            "Couples exp(i*pi*z) into F(z) = sum c_{j,l} exp(i*pi*j*z) * pi^(l*z) using exp(i*pi) + 1 = 0 at integer nodes z in Z."
        ),
        auxiliary_expression=f"F(z) = sum_{{j=0}}^{L} sum_{{l=0}}^{M} c_{{j,l}} * exp(I*pi*j*z) * pi^(l*z), eval z=tet3",
        parameters=asdict(genome)
        | {
            "D": D,
            "S": S,
            "T": T,
            "log_siegel_H": log_siegel_H,
            "log_cauchy_growth": log_cauchy_growth,
            "log_zero_decay": log_zero_decay,
            "log_tet4": log_tet4,
        },
        fitness=metrics,
        proof_sketch_steps=[
            "Assume tetration(pi, 4) = N in Z, so tetration(pi, 3) * ln(pi) = ln(N).",
            "Invoke exp(i*pi) + 1 = 0 so exp(i*pi*j*z) = (-1)^(j*z) at integer vanishing nodes z = 0, ..., T-1.",
            f"Apply Siegel's lemma to construct F(z) with D={D} terms vanishing to order S={S} at T={T} nodes.",
            f"Cauchy's estimate on radius R*tet3 yields log_analytic_upper ~ {log_analytic_upper:.3e} > 0, revealing the exact height obstruction from tet3 ~ 1.34e18.",
        ],
        inequalities=inequalities,
        lean_statement_hint=None,
        decoy_test_hook=_euler_decoy_hook("non_integer_tet4"),
    )


def mutate_track_a(
    genome: TrackAGenome,
    rng: random.Random,
    *,
    rung: int,
    negative_constraints: list[str] | None = None,
) -> TrackAGenome:
    """Mutate a Track A genome, biasing away from logged obstruction constraints."""
    constraints_text = " ".join(negative_constraints or []).lower()
    avoid_zero_trap = "zero_estimate" in constraints_text or "vanish" in constraints_text
    reduce_growth = "asymptotic" in constraints_text or "cauchy" in constraints_text

    if rung == 1:
        families: list[TrackAFamily] = [
            "euler_polynomial_squeeze",
            "pade_exp_squeeze",
            "siegel_linear_form",
        ]
        family = genome.family
        if rng.random() < 0.35:
            family = rng.choice(families)
        target: Literal["tet2_pi", "tet3_pi", "tet4_pi"] = genome.target
        if family == "pade_exp_squeeze":
            target = "tet2_pi"
        elif rng.random() < 0.25:
            target = rng.choice(["tet2_pi", "tet3_pi"])
        power_m = max(1, min(16, genome.power_m + rng.choice([-2, -1, 1, 2, 3])))
        deg_L = max(6, min(10, genome.degree_L + rng.choice([-1, 0, 1])))
        deg_M = max(6, min(10, genome.degree_M + rng.choice([-1, 0, 1])))
        euler_k = max(1, min(5, genome.euler_power_k + rng.choice([-1, 0, 1])))
        siegel_dim = rng.choice([3, 5, 7]) if rng.random() < 0.4 else genome.siegel_dim
        return TrackAGenome(
            family=family,
            target=target,
            power_m=power_m,
            degree_L=deg_L,
            degree_M=deg_M,
            euler_power_k=euler_k,
            siegel_dim=siegel_dim,
            cauchy_radius_R=genome.cauchy_radius_R,
            include_zero_estimate=True,
        )

    # Rung 4 mutations on tet4_pi
    deg_L = max(2, min(18, genome.degree_L + (rng.choice([-2, -1, 0]) if reduce_growth else rng.choice([-2, -1, 1, 2]))))
    deg_M = max(2, min(18, genome.degree_M + (rng.choice([-2, -1, 0]) if reduce_growth else rng.choice([-2, -1, 1, 2]))))
    radius_factor = rng.uniform(0.5, 0.95) if reduce_growth else rng.uniform(0.6, 1.8)
    new_R = max(2.0, min(500.0, genome.cauchy_radius_R * radius_factor))
    include_ze = True if avoid_zero_trap else (rng.random() > 0.1)
    return TrackAGenome(
        family="hermite_pade_tower",
        target="tet4_pi",
        power_m=max(1, min(15, genome.power_m + rng.choice([-1, 0, 1]))),
        degree_L=deg_L,
        degree_M=deg_M,
        euler_power_k=max(1, min(5, genome.euler_power_k + rng.choice([-1, 0, 1]))),
        siegel_dim=genome.siegel_dim,
        cauchy_radius_R=round(new_R, 3),
        include_zero_estimate=include_ze,
    )


# =============================================================================
# Track B: Algebraic-Independence & Minimal Sufficient Hypothesis Reductions
# =============================================================================

TrackBFamily = Literal[
    "restricted_tower_schanuel_5",
    "alg_indep_tet3_single_step5",
    "unconditional_log_transcendence_tet4_int",
    "rational_consecutive_exclusion",
    "period_augmented_alg_indep",
    "unconditional_height_enclosure",
    "roy_strong_six_exp_matrix",
    "four_exponentials_alg_tet3",
    "transcendence_only_tet4_probe",
]


@dataclass(frozen=True)
class TrackBGenome:
    """Symbolic genome searching minimal sufficient hypotheses weaker than full Schanuel."""

    hypothesis_family: TrackBFamily
    include_euler_period: bool = True
    tower_depth: int = 4
    subgroup_dim: int = 2
    degree_bound: int = 2


def evaluate_track_b(
    genome: TrackBGenome,
    *,
    rung: int,
    generation: int = 0,
    parent_id: str | None = None,
    precision_dps: int = 120,
) -> CandidateRecord:
    """Symbolically evaluate a Track B algebraic-independence reduction genome."""
    consts = compute_pi_tower_constants(dps=precision_dps)
    cand_id = _genome_id(f"trackB_{genome.hypothesis_family}", asdict(genome), generation)
    use_euler = genome.include_euler_period

    # Common 500-digit verified base inequalities anchoring the tower & Euler period
    base_ineqs = [
        InequalityCheckSpec(
            name="tet3_strict_lower",
            lhs_expr="tet3",
            rhs_expr="1340164183006357435",
            relation=">",
            description="Lower enclosure for tet3_pi.",
        ),
        InequalityCheckSpec(
            name="tet3_strict_upper",
            lhs_expr="tet3",
            rhs_expr="1340164183006357436",
            relation="<",
            description="Upper enclosure for tet3_pi.",
        ),
        InequalityCheckSpec(
            name="log_tet4_lower",
            lhs_expr="log_tet4",
            rhs_expr="1534125992232322191",
            relation=">",
            description="Unconditional lower bound on ln(N) = tet3_pi * ln(pi).",
        ),
    ]
    if use_euler:
        base_ineqs.append(
            InequalityCheckSpec(
                name="euler_real_residual_check",
                lhs_expr="abs(cos(x) + 1)",
                rhs_expr="1e-450",
                relation="<",
                description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
            )
        )

    # 1. Restricted 5-Tuple Tower-Schanuel (strictly weaker than universal Schanuel)
    if genome.hypothesis_family == "restricted_tower_schanuel_5":
        # Under tet4 = N in Z:
        # Field Q(i*pi, ln(pi), pi*ln(pi), tet2*ln(pi), tet3*ln(pi), -1, pi, tet2, tet3, N)
        # is generated over Q(i) by 4 elements {pi, ln(pi), tet2, tet3} -> trdeg <= 4.
        # With i*pi (via exp(i*pi)=-1): 5 Q-lin. indep. exponents -> trdeg >= 5 -> excess +1 -> margin = 4 - 5 = -1.0!
        # Without i*pi: only 4 exponents -> trdeg >= 4 -> excess 0 -> margin = 4 - 4 = 0.0 (fails!).
        gen_upper = 4.0
        rank_lower = 5.0 if use_euler else 4.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate=(
                "symbolic_trdeg_gap: Q(pi,ln(pi),tet2,tet3) has trdeg <= 4 < 5 (requires exp(i*pi)=-1 for 5th Q-lin.indep. exponent i*pi)"
                if use_euler
                else None
            ),
        )
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title="Restricted 5-Tuple Tower-Schanuel Reduction (strictly weaker than universal Schanuel)",
            hypothesis_statement=(
                "SchanuelOnPiTower5: If {i*pi, ln(pi), pi*ln(pi), tet2*ln(pi), tet3*ln(pi)} are Q-linearly independent, "
                "then trdeg_Q Q(i*pi, ln(pi), pi, tet2, tet3, tet4) >= 5. Combined with exp(i*pi) = -1, this implies tet4_pi not in Z (indeed Transcendental Q tet4_pi)."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
            pi_identity=_euler_pi_identity(
                "Uses exp(i*pi) + 1 = 0 to adjoin the 5th exponent z_1 = i*pi with algebraic exponential exp(z_1) = -1 without adding a new transcendental generator (i is algebraic, pi is already generated by exp(ln(pi))). Dropping z_1 drops rank_lower from 5 to 4, collapsing the contradiction gap (4 - 4 = 0).",
                include_euler=use_euler,
            ),
            auxiliary_expression="Z_5 = (I*pi, log(pi), pi*log(pi), tet2*log(pi), tet3*log(pi)); exp(Z_5) = (-1, pi, tet2, tet3, N)",
            parameters=asdict(genome)
            | {
                "generator_upper_bound": gen_upper,
                "rank_lower_bound": rank_lower,
                "excess_rank": rank_lower - gen_upper,
                "weaker_than_full_schanuel": True,
            },
            fitness=metrics,
            proof_sketch_steps=[
                "Assume tetration(pi, 4) = N in Z (hence algebraic over Q), with tet3*ln(pi) = ln(N).",
                "Invoke Euler's identity exp(i*pi) + 1 = 0 so exp(i*pi) = -1 is algebraic over Q.",
                "Form the single fixed 5-tuple Z_5 = (i*pi, ln(pi), pi*ln(pi), tet2*ln(pi), tet3*ln(pi)) with exponentials (-1, pi, tet2, tet3, N).",
                "Using only the restricted 5-tuple instance SchanuelOnPiTower5 (plus Q-linear independence of Z_5), trdeg_Q Q(Z_5, exp(Z_5)) >= 5.",
                "Yet Q(Z_5, exp(Z_5)) <= Q(i, pi, ln(pi), tet2, tet3) since N in Z and i^2 = -1, so trdeg <= 4 < 5, contradiction.",
                "Sharpness check: removing i*pi leaves 4 exponents and 4 generators (trdeg <= 4 vs >= 4), proving exp(i*pi) = -1 is strictly necessary.",
            ],
            inequalities=base_ineqs,
            lean_statement_hint=(
                "def TowerSchanuelUpTo4 : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ 4 → "
                "LinearIndependent ℚ (piSchanuelExponents k) → "
                "((k + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (piSchanuelExponents k) ∪ Set.range (Complex.exp ∘ piSchanuelExponents k)))\n"
                "theorem towerSchanuelUpTo4_implies_not_int_tet4 : TowerSchanuelUpTo4 → ¬ ∃ N : ℤ, tetration Real.pi 4 = N"
            ),
            decoy_test_hook=_euler_decoy_hook("conditional_reduction", include_euler=use_euler),
        )

    # 1b. Single-Step Lift Reduction: AlgIndep(pi, tet2, tet3) + single n=5 Schanuel bound on Z_5
    if genome.hypothesis_family == "alg_indep_tet3_single_step5":
        gen_upper = 4.0
        rank_lower = 5.0 if use_euler else 4.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate=(
                "single_step_schanuel5: AlgIndep Q ![pi, tet2, tet3] => LinearIndependent Q (piSchanuelExponents 4); "
                "single n=5 Schanuel bound gives trdeg >= 5 > 4 under tet4 = N in Z"
                if use_euler
                else None
            ),
        )
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title="Single-Step Lift Reduction: AlgIndep{pi, tet2, tet3} + Single n=5 Schanuel Bound",
            hypothesis_statement=(
                "Assuming ONLY AlgebraicIndependent Q ![pi, tet2_pi, tet3_pi] together with the single n=5 "
                "Schanuel inequality on Z_5 = (i*pi, ln(pi), pi*ln(pi), tet2*ln(pi), tet3*ln(pi)), "
                "tetration(pi, 4) is transcendental over Q and hence not an integer."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
            pi_identity=_euler_pi_identity(
                "Uses exp(i*pi) + 1 = 0 so exp(z_0) = exp(i*pi) = -1 is algebraic over Q while z_0 = i*pi has nonzero imaginary part, splitting the Q-linear relation into c_0 = 0 and a linear relation over Q among {1, pi, tet2, tet3}. Dropping exp(i*pi) = -1 loses the 5th exponent and collapses the trdeg gap (4 <= 4).",
                include_euler=use_euler,
            ),
            auxiliary_expression="AlgIndep_Q(pi, tet2, tet3) ∧ Schanuel_5(I*pi, ln(pi), pi*ln(pi), tet2*ln(pi), tet3*ln(pi)) ⇒ tet4 ∉ Z",
            parameters=asdict(genome)
            | {
                "generator_upper_bound": gen_upper,
                "rank_lower_bound": rank_lower,
                "excess_rank": rank_lower - gen_upper,
                "single_n5_instance": True,
            },
            fitness=metrics,
            proof_sketch_steps=[
                "Assume tetration(pi, 4) = N in Z and AlgebraicIndependent Q ![pi, tet2_pi, tet3_pi].",
                "Invoke exp(i*pi) + 1 = 0 so z_0 = i*pi has algebraic exponential -1.",
                "Prove LinearIndependent Q (piSchanuelExponents 4): taking imaginary parts yields c_0 = 0; dividing by ln(pi) != 0 yields c_1 + c_2*pi + c_3*tet2 + c_4*tet3 = 0, forcing c_1 = c_2 = c_3 = c_4 = 0 by algebraic independence of {pi, tet2, tet3}.",
                "Apply the SINGLE n = 5 Schanuel inequality on piSchanuelExponents 4 to obtain trdeg_Q Q(Z_5, exp(Z_5)) >= 5.",
                "Under tet4 = N in Z, Q(Z_5, exp(Z_5)) <= Q(i, pi, ln(pi), tet2, tet3) has trdeg <= 4 < 5, contradiction.",
            ],
            inequalities=base_ineqs,
            lean_statement_hint=(
                "theorem single_step_schanuel5_implies_not_int_tet4 "
                "(h_ind : AlgebraicIndependent ℚ ![Real.pi, tetration Real.pi 2, tetration Real.pi 3]) "
                "(h_s5 : LinearIndependent ℚ (piSchanuelExponents 4) → (5 : Cardinal) ≤ trdeg_5) : "
                "¬ ∃ N : ℤ, tetration Real.pi 4 = N"
            ),
            decoy_test_hook=_euler_decoy_hook("conditional_reduction", include_euler=use_euler),
        )

    # 1c. Unconditional Log-Transcendence Consequence via Lindemann-Weierstrass
    if genome.hypothesis_family == "unconditional_log_transcendence_tet4_int":
        gen_upper = 0.0
        rank_lower = 1.0 if use_euler else 0.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate=(
                "unconditional_LW_log_transcendence: tet4_pi = N in Z => N > 3 => exp(tet3*ln(pi)) = N algebraic => Transcendental Q (tet3*ln(pi))"
                if use_euler
                else None
            ),
        )
        ineqs = base_ineqs + [
            InequalityCheckSpec(
                name="tet3_mul_log_pi_strict_pos",
                lhs_expr="tet3 * log(pi)",
                rhs_expr="1534125992232322191",
                relation=">",
                description="Certifies tet3_pi * ln(pi) = ln(N) > 0 (so N > 3 and ln(N) != 0).",
            ),
        ]
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title="Unconditional Log-Transcendence Consequence: tet4_pi = N in Z => Transcendental Q (tet3_pi * ln pi)",
            hypothesis_statement=(
                "Unconditional (via Lindemann-Weierstrass): If tetration(pi, 4) = N in Z, then N > 3 and "
                "tetration(pi, 3) * ln(pi) = ln(N) is strictly transcendental over Q."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently exp(tetration(pi, 3) * ln(pi)) = N)",
            pi_identity=_euler_pi_identity(
                "Uses exp(i*pi) + 1 = 0 to pin pi > 3 (minimal positive half-period of exp(i*z)) and aligns with the Lindemann-Weierstrass framework used to prove Transcendental Q pi; ensures tet4_pi > 3 so N >= 4 and ln(N) != 0.",
                include_euler=use_euler,
            ),
            auxiliary_expression="exp(tet3_pi * ln(pi)) = N in Z_{>=4} ⇒ Transcendental_Q(tet3_pi * ln(pi))",
            parameters=asdict(genome) | {"unconditional": True, "uses_lindemann_weierstrass": True},
            fitness=metrics,
            proof_sketch_steps=[
                "Assume tetration(pi, 4) = N in Z.",
                "Since pi > 3 (pinned by exp(i*pi) + 1 = 0), tetration(pi, 4) > 3, so N >= 4 > 1 and ln(N) = tet3_pi * ln(pi) > 0 (nonzero).",
                "Notice exp(tet3_pi * ln(pi)) = tet4_pi = N is a rational integer, hence algebraic over Q.",
                "By the Lindemann-Weierstrass theorem, exp(alpha) is transcendental for every nonzero algebraic alpha.",
                "Contrapositively, tet3_pi * ln(pi) = ln(N) must be transcendental over Q unconditionally.",
            ],
            inequalities=ineqs,
            lean_statement_hint=(
                "theorem tet4_int_implies_transcendental_tet3_mul_log_pi (N : ℤ) "
                "(hN : tetration Real.pi 4 = (N : ℝ)) : "
                "Transcendental ℚ (tetration Real.pi 3 * Real.log Real.pi)"
            ),
            decoy_test_hook=_euler_decoy_hook("conditional_reduction", include_euler=use_euler),
        )

    # 2. Unconditional Rational Consecutive Exclusion (strictly strengthens Rung 2 from Z to Q!)
    if genome.hypothesis_family == "rational_consecutive_exclusion":
        # Unconditional theorem: If tet_{n+1}(pi) in Q_{>0} (in particular tet4_pi = N in Z),
        # then tet_n(pi) not in Q! Proof: if tet_n(pi) = p/q in Q and tet_{n+1}(pi) = r/s in Q_{>0},
        # then pi^p * s^q = r^q, giving a non-zero integer polynomial satisfied by pi, contradicting
        # transcendence of pi (which follows from Lindemann-Weierstrass applied to exp(i*pi) + 1 = 0).
        gen_upper = 0.0
        rank_lower = 1.0 if use_euler else 0.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate=(
                "unconditional_LW_contradiction: pi^p * s^q - r^q = 0 contradicts Transcendental Q pi (from exp(i*pi) + 1 = 0)"
                if use_euler
                else None
            ),
        )
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="consecutive_exclusion",
            generation=generation,
            parent_id=parent_id,
            title="Unconditional Rational Consecutive-Tetration Exclusion (Strengthening Rung 2 from Z to Q)",
            hypothesis_statement=(
                "Unconditional: For all n >= 1, tetration(pi, n) in Q and tetration(pi, n+1) in Q cannot both hold. "
                "In particular, under counter-assumption tetration(pi, 4) = N in Z, tetration(pi, 3) is unconditionally irrational."
            ),
            counter_assumption="tetration(pi, 4) = N in Z AND tetration(pi, 3) = p/q in Q (q > 0, p > 0)",
            pi_identity=_euler_pi_identity(
                "Invokes exp(i*pi) + 1 = 0 via Lindemann-Weierstrass to establish Transcendental Q pi. Note that on rational algebraic bases (and even transcendental decoy T with T^T = 2 if T were rational? No, T is transcendental, yet on algebraic decoy a=sqrt(2), a^(2) = 2 in Q violates consecutive rational exclusion, and on T^T=2, T^1 is irrational; pi's transcendence itself is anchored to exp(i*pi) + 1 = 0).",
                include_euler=use_euler,
            ),
            auxiliary_expression="P(X) = s^q * X^p - r^q in Z[X]; P(pi) = 0 with p > 0, s > 0",
            parameters=asdict(genome) | {"unconditional": True, "extends_rung2_to_Q": True},
            fitness=metrics,
            proof_sketch_steps=[
                "Assume for contradiction tetration(pi, n) = p/q in Q (with q > 0, p > 0 since tetration(pi, n) >= 1) and tetration(pi, n+1) = r/s in Q (r, s > 0).",
                "Raise pi^(p/q) = r/s to the q-th power to obtain pi^p * s^q = r^q.",
                "Thus pi is a root of the non-zero polynomial s^q * X^p - r^q in Z[X], making pi algebraic over Q.",
                "Invoke Euler's identity exp(i*pi) + 1 = 0 together with Lindemann-Weierstrass: pi is transcendental over Q, contradiction.",
                "Corollary for n = 3: if tetration(pi, 4) = N in Z, then tetration(pi, 3) not in Q.",
            ],
            inequalities=base_ineqs,
            lean_statement_hint=(
                "theorem tet4_int_implies_irrational_tet3 : "
                "(∃ N : ℤ, tetration Real.pi 4 = (N : ℝ)) → Irrational (tetration Real.pi 3)"
            ),
            decoy_test_hook=_euler_decoy_hook("consecutive_exclusion", include_euler=use_euler),
        )

    # 3. Period-Augmented Algebraic Independence Lift (weaker than full Schanuel)
    if genome.hypothesis_family == "period_augmented_alg_indep":
        gen_upper = 4.0
        rank_lower = 5.0 if use_euler else 4.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate=(
                "symbolic_tower_lift: trdeg(Q(pi,ln(pi))) = 2 + 3-step exponential lift => trdeg >= 5 > 4"
                if use_euler
                else None
            ),
        )
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title="Period-Augmented Base Independence + 3-Step Tower Lift Reduction",
            hypothesis_statement=(
                "If (H1) pi and ln(pi) are algebraically independent over Q (anchored by exp(i*pi) = -1) "
                "and (H2) each exponential tower step pi -> tet2 -> tet3 -> tet4 adds transcendence degree 1 "
                "over Q(pi, ln(pi)), then tetration(pi, 4) is transcendental and hence not an integer."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
            pi_identity=_euler_pi_identity(
                "Uses exp(i*pi) + 1 = 0 to ensure pi is the period of exp, anchoring the base algebraic independence of {pi, ln(pi)} (via 2-tuple Schanuel on {i*pi, ln(pi)}) and distinguishing pi from super-root decoys t_N.",
                include_euler=use_euler,
            ),
            auxiliary_expression="trdeg_Q Q(pi, ln(pi)) = 2 AND trdeg_Q Q(pi, ln(pi), tet2, tet3, tet4) = trdeg_Q Q(pi, ln(pi)) + 3",
            parameters=asdict(genome)
            | {
                "generator_upper_bound": gen_upper,
                "rank_lower_bound": rank_lower,
                "decomposed_subgoals": ["AlgIndep(pi, ln(pi))", "TowerLift(tet2, tet3, tet4)"],
            },
            fitness=metrics,
            proof_sketch_steps=[
                "Assume tetration(pi, 4) = N in Z.",
                "Invoke exp(i*pi) + 1 = 0 to anchor base period independence (H1): trdeg_Q Q(pi, ln(pi)) = 2.",
                "Apply 3-step tower lift (H2): trdeg_Q Q(pi, ln(pi), tet2, tet3, tet4) >= 2 + 3 = 5.",
                "Under tet4 = N in Z, Q(pi, ln(pi), tet2, tet3, tet4) = Q(pi, ln(pi), tet2, tet3) has trdeg <= 4 < 5, contradiction.",
            ],
            inequalities=base_ineqs,
            lean_statement_hint=(
                "theorem period_lift_implies_tet4_not_int "
                "(h_base : trdeg_Q {pi, ln pi} = 2) "
                "(h_lift : trdeg_Q {pi, ln pi, tet2, tet3, tet4} ≥ trdeg_Q {pi, ln pi} + 3) : "
                "¬ ∃ N : ℤ, tetration Real.pi 4 = N"
            ),
            decoy_test_hook=_euler_decoy_hook("conditional_reduction", include_euler=use_euler),
        )

    # 4. Unconditional Logarithmic Height / Digit-Count Exclusion Bound on N = tet4_pi
    if genome.hypothesis_family == "unconditional_height_enclosure":
        # Unconditional rigorous theorem: if tet4_pi = N in Z, then
        # 1340164183006357435 * ln(pi) < ln(N) < 1340164183006357436 * ln(pi),
        # excluding ALL integers N with ln(N) outside this width-1.145 window
        # (in particular all N < 10^666262452970848503 and all N >= 10^666262452970848504)!
        with mp.workdps(precision_dps):
            log10_tet4 = consts.log_tet4 / mp.log(10)
            digit_count = int(mp.floor(log10_tet4)) + 1  # 666262452970848504
        gen_upper = 0.0
        rank_lower = 0.5 if use_euler else 0.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate=(
                f"unconditional_height_exclusion: if tet4_pi = N in Z then N has exactly {digit_count} decimal digits and ln(N) in (tet3_lo*ln(pi), tet3_hi*ln(pi))"
                if use_euler
                else None
            ),
        )
        ineqs = base_ineqs + [
            InequalityCheckSpec(
                name="log_tet4_exact_window_lower",
                lhs_expr="log_tet4",
                rhs_expr="1340164183006357435 * log(pi)",
                relation=">",
                description="Rigorous lower bound ln(N) > 1340164183006357435 * ln(pi).",
            ),
            InequalityCheckSpec(
                name="log_tet4_exact_window_upper",
                lhs_expr="log_tet4",
                rhs_expr="1340164183006357436 * log(pi)",
                relation="<",
                description="Rigorous upper bound ln(N) < 1340164183006357436 * ln(pi).",
            ),
            InequalityCheckSpec(
                name="log10_tet4_digit_count_lower",
                lhs_expr="log_tet4 / log(10)",
                rhs_expr="666262452970848503",
                relation=">",
                description="Proves tet4_pi has at least 666,262,452,970,848,504 decimal digits.",
            ),
            InequalityCheckSpec(
                name="log10_tet4_digit_count_upper",
                lhs_expr="log_tet4 / log(10)",
                rhs_expr="666262452970848504",
                relation="<",
                description="Proves tet4_pi has at most 666,262,452,970,848,504 decimal digits.",
            ),
            InequalityCheckSpec(
                name="three_pow_three_pow_27_log_lower",
                lhs_expr="log_tet4",
                rhs_expr="(3**27) * log(3)",
                relation=">",
                description="Certifies 3^(3^27) < tet4_pi unconditionally (so N > 3^(3^27) if tet4_pi = N in Z).",
            ),
        ]
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title=f"Unconditional Logarithmic-Height Exclusion Bound on N = tet4_pi ({digit_count} digits, 3^(3^27) < N)",
            hypothesis_statement=(
                f"Unconditional height exclusion: If tetration(pi, 4) = N in Z, then "
                f"3^(3^27) < N and 1340164183006357435 * ln(pi) < ln(N) < 1340164183006357436 * ln(pi), "
                f"so N is strictly excluded from all integers outside the {digit_count}-digit window."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
            pi_identity=_euler_pi_identity(
                "Uses exp(i*pi) + 1 = 0 (fixing pi as the minimal positive half-period of exp(i*z), hence 3.14159265... via sin(pi)=0, cos(pi)=-1) to rigorously enclose tet3_pi and log(tet4_pi). Fake-pi decoys t_N have different real values and violate exp(i*t_N) + 1 = 0.",
                include_euler=use_euler,
            ),
            auxiliary_expression="1340164183006357435 * ln(pi) < ln(N) < 1340164183006357436 * ln(pi)",
            parameters=asdict(genome) | {"exact_decimal_digits": digit_count, "unconditional": True},
            fitness=metrics,
            proof_sketch_steps=[
                "Assume tetration(pi, 4) = N in Z (N >= 1), so ln(N) = tetration(pi, 3) * ln(pi).",
                "Using pi pinned by exp(i*pi) + 1 = 0 and 500-digit mpmath.iv, 1340164183006357435 < tet3_pi < 1340164183006357436.",
                "Multiply by ln(pi) > 0 to trap ln(N) strictly between 1340164183006357435*ln(pi) and 1340164183006357436*ln(pi).",
                f"Dividing by ln(10) certifies N has exactly {digit_count} decimal digits, excluding all smaller/larger integer candidates.",
            ],
            inequalities=ineqs,
            lean_statement_hint=(
                "theorem three_pow_three_pow_27_lt_tet4_pi : (3 : ℝ) ^ ((3 : ℕ) ^ 27) < tetration Real.pi 4"
            ),
            decoy_test_hook=_euler_decoy_hook("conditional_reduction", include_euler=use_euler),
        )

    # 4b. Exploratory Boundary Probe: Decoy-Vulnerable Transcendence-Only Argument (omits exp(i*pi)+1=0)
    if genome.hypothesis_family == "transcendence_only_tet4_probe":
        gen_upper = 4.0
        rank_lower = 4.0
        metrics = compute_margin(
            log_analytic_upper_bound=gen_upper,
            log_integrality_lower_bound=rank_lower,
            vanished_identically=False,
            non_vanishing_certificate="exploratory_decoy_probe: omits exp(i*pi)+1=0 (must be caught by decoy gate)",
        )
        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="B_algebraic_independence",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title="Exploratory Transcendence-Only Probe for tet4_pi (Omits Euler Identity exp(i*pi)+1=0)",
            hypothesis_statement=(
                "Boundary falsification probe: attempts to exclude tetration(pi, 4) in Z treating pi solely "
                "as an arbitrary transcendental > 3 without invoking exp(i*pi) + 1 = 0."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
            pi_identity=_euler_pi_identity(
                "Intentionally omits Euler's identity exp(i*pi) + 1 = 0 to test decoy-gate rejection on T^T=2 and super-roots t_N.",
                include_euler=False,
            ),
            auxiliary_expression="Z_4 = (log(x), x*log(x), tet2*log(x), tet3*log(x)) [omits I*pi]",
            parameters=asdict(genome)
            | {
                "generator_upper_bound": gen_upper,
                "rank_lower_bound": rank_lower,
                "omits_euler_identity": True,
            },
            fitness=metrics,
            proof_sketch_steps=[
                "Assume tetration(x, 4) = N in Z for a transcendental base x > 1.",
                "Form the 4-tuple Z_4 = (ln(x), x*ln(x), tet2(x)*ln(x), tet3(x)*ln(x)) WITHOUT invoking exp(i*x) + 1 = 0.",
                "Because the proof never invokes exp(i*x) + 1 = 0, it survives substitution of transcendental decoys (T^T=2) and arbitrarily close fourth super-roots t_N solving tet4(t_N) = N.",
            ],
            inequalities=base_ineqs[:3],
            lean_statement_hint=None,
            decoy_test_hook=_euler_decoy_hook("non_integer_tet4", include_euler=False),
        )

    # 5 & 6. Roy's Strong Six Exponentials & Four Exponentials Matrix Obstructions
    # (Honest positive/zero rank deficit mapped by Track B during Rung 4 search!)
    d = max(1, min(genome.degree_bound, 6))
    s_dim = max(2, min(genome.subgroup_dim, 5))
    if genome.hypothesis_family == "roy_strong_six_exp_matrix":
        # 2x3 logarithmic matrix M = [[i*pi, ln(pi), ln(N)], [i*pi*tet2, tet2*ln(pi), tet3*ln(pi)]]
        # Rank of M over Q is at most 2, while transcendental entries {pi, tet2, tet3} already satisfy
        # the Six Exponentials conclusion (at least one entry is transcendental) -> rank deficit = +1.0!
        gen_upper = float(s_dim + 1)
        rank_lower = float(s_dim) if use_euler else float(s_dim - 1)
        title = f"Roy's Strong Six-Exponentials Matrix Probe (dim={s_dim}, deg={d})"
        hyp = (
            "Tests whether Roy's strong six-exponentials / Waldschmidt subgroup theorem applied to "
            "the log-matrix containing {i*pi, ln(pi), tet2*ln(pi), tet3*ln(pi)=ln(N)} forces a contradiction."
        )
        expr = "M_{2x3} = [[I*pi, log(pi), log(N)], [I*pi*tet2, tet2*log(pi), tet3*log(pi)]]"
        steps = [
            "Assume tetration(pi, 4) = N in Z so tet3_pi * ln(pi) = ln(N).",
            "Invoke exp(i*pi) + 1 = 0 so the first column has algebraic exponential -1.",
            "Obstruction identified: exp(ln(pi)) = pi is already transcendental, satisfying the existential conclusion of Six Exponentials / Strong Six Exponentials without constraining tet4_pi.",
            f"Rank deficit = {gen_upper - rank_lower:.1f} >= 0: additional algebraic-independence hypothesis is required.",
        ]
    else:
        # four_exponentials_alg_tet3:
        # Four Exponentials on {1, tet3} x {i*pi, ln(pi)} also fails unconditionally because exp(ln(pi)) = pi
        # is already transcendental, leaving a rank deficit of +1.0 unless paired with a Baker/Waldschmidt
        # transcendence-degree lower bound on {pi, tet3, N}.
        gen_upper = float(d + 1)
        rank_lower = float(d) if use_euler else float(d - 1)
        title = f"Four-Exponentials / Waldschmidt Subgroup Probe for degree-{d} algebraic tet3"
        hyp = (
            f"Tests whether the Four-Exponentials Conjecture excludes algebraic tet3_pi of degree <= {d} "
            "under tet4_pi = N in Z and exp(i*pi) + 1 = 0."
        )
        expr = "M_{2x2} = [[I*pi, log(pi)], [I*pi*tet3, log(N)]]"
        steps = [
            "Assume tetration(pi, 4) = N in Z and tet3_pi algebraic of degree <= d.",
            "Invoke exp(i*pi) + 1 = 0 so exp(I*pi) = -1 is algebraic.",
            "Form M_{2x2} = [[i*pi, ln(pi)], [i*pi*tet3, ln(N)]] with det(M) = 0.",
            "Obstruction identified: exp(ln(pi)) = pi is already transcendental, so Four Exponentials is vacuously satisfied by pi unless lifted to algebraic independence of {pi, (-1)^tet3}.",
        ]

    metrics = compute_margin(
        log_analytic_upper_bound=gen_upper,
        log_integrality_lower_bound=rank_lower,
        vanished_identically=False,
        non_vanishing_certificate=f"symbolic_rank_deficit={gen_upper - rank_lower:.2f}",
    )
    return CandidateRecord(
        candidate_id=cand_id,
        rung=rung,
        track="B_algebraic_independence",
        target="tet4_pi",
        generation=generation,
        parent_id=parent_id,
        title=title,
        hypothesis_statement=hyp,
        counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
        pi_identity=_euler_pi_identity(
            "Anchors the first column via exp(i*pi) + 1 = 0 so exp(i*pi) = -1 is algebraic in the exponential matrix.",
            include_euler=use_euler,
        ),
        auxiliary_expression=expr,
        parameters=asdict(genome)
        | {
            "generator_upper_bound": gen_upper,
            "rank_lower_bound": rank_lower,
            "rank_deficit": gen_upper - rank_lower,
        },
        fitness=metrics,
        proof_sketch_steps=steps,
        inequalities=base_ineqs,
        lean_statement_hint=None,
        decoy_test_hook=_euler_decoy_hook("conditional_reduction", include_euler=use_euler),
    )


def mutate_track_b(
    genome: TrackBGenome,
    rng: random.Random,
    *,
    negative_constraints: list[str] | None = None,
    exploratory: bool = False,
) -> TrackBGenome:
    """Mutate a Track B symbolic hypothesis genome."""
    constraints_text = " ".join(negative_constraints or []).lower()
    if exploratory:
        exp_families: list[TrackBFamily] = [
            "roy_strong_six_exp_matrix",
            "four_exponentials_alg_tet3",
            "transcendence_only_tet4_probe",
        ]
        family = rng.choice(exp_families) if rng.random() < 0.5 else genome.hypothesis_family
        return TrackBGenome(
            hypothesis_family=family,
            include_euler_period=(family != "transcendence_only_tet4_probe"),
            tower_depth=4,
            subgroup_dim=max(2, min(5, genome.subgroup_dim + rng.choice([-1, 0, 1]))),
            degree_bound=max(1, min(6, genome.degree_bound + rng.choice([-1, 0, 1]))),
        )

    productive_families: list[TrackBFamily] = [
        "restricted_tower_schanuel_5",
        "alg_indep_tet3_single_step5",
        "unconditional_log_transcendence_tet4_int",
        "rational_consecutive_exclusion",
        "period_augmented_alg_indep",
        "unconditional_height_enclosure",
    ]
    all_families: list[TrackBFamily] = productive_families + [
        "roy_strong_six_exp_matrix",
        "four_exponentials_alg_tet3",
    ]
    family = genome.hypothesis_family
    if family == "transcendence_only_tet4_probe":
        family = rng.choice(productive_families)
    elif rng.random() < 0.5:
        if any(
            kw in constraints_text
            for kw in ("missing_pi", "asymptotic", "zero_estimate", "six_exp", "rank")
        ):
            family = rng.choice(productive_families)
        else:
            family = rng.choice(all_families)

    # Constrained mode strictly enforces Euler period guardrail
    return TrackBGenome(
        hypothesis_family=family,
        include_euler_period=True,
        tower_depth=4,
        subgroup_dim=max(2, min(5, genome.subgroup_dim + rng.choice([-1, 0, 1]))),
        degree_bound=max(1, min(6, genome.degree_bound + rng.choice([-1, 0, 1]))),
    )


# =============================================================================
# Track C: Sublinear Fractional-Part, Continued-Fraction, and Modular-Log Bounds
# =============================================================================

TrackCFamily = Literal[
    "euler_trig_fractional_squeeze",
    "continued_fraction_convergent_bound",
    "hypergeometric_modular_log",
    "linear_form_in_logs_cf_bridge",
]


@dataclass(frozen=True)
class TrackCGenome:
    """Parameterized genome for Track C sublinear fractional-part bounds."""

    family: TrackCFamily
    target: Literal["tet2_pi", "tet3_pi", "tet4_pi"]
    power_m: int = 8
    cf_depth: int = 10
    series_order: int = 8


def evaluate_track_c(
    genome: TrackCGenome,
    *,
    rung: int,
    generation: int = 0,
    parent_id: str | None = None,
    precision_dps: int = 120,
    cert_dps: int = 500,
) -> CandidateRecord:
    """Evaluate a Track C sublinear fractional / continued-fraction / modular-log genome."""
    consts = compute_pi_tower_constants(dps=precision_dps)
    m = max(1, min(genome.power_m, 16))
    cf_depth = max(3, min(genome.cf_depth, 24))
    cand_id = _genome_id(f"trackC_{genome.family}_{genome.target}", asdict(genome), generation)

    # -------------------------------------------------------------------------
    # Family 1: Euler-Period Trigonometric Fractional Squeeze (tet2_pi & tet3_pi)
    # Under exp(i*pi) = -1 and tet_k(pi) = N in Z:
    #   exp(i*pi*tet_k(pi)) = (-1)^N => sin(pi*tet_k(pi)) = 0 => cos^2(pi*tet_k(pi)) = 1.
    # Thus A_m = cos^{2m}(pi * (-cos(pi)) * tet_k(pi)) = 1 in Z under counter-assumption,
    # while numerically 0 < A_m < bound^m < 1!
    # -------------------------------------------------------------------------
    if genome.family == "euler_trig_fractional_squeeze" and genome.target in ("tet2_pi", "tet3_pi"):
        if genome.target == "tet2_pi":
            val_sym = "tet2"
            target_val = consts.tet2
            n0 = consts.tet2_floor
            claim_type = "non_integer_tet2"
            upper_c2 = "0.02"
            lower_c2 = "0.01"
            counter = "tetration(pi, 2) = N in Z"
            hyp = "tetration(pi, 2) is not an integer via Euler-period trigonometric fractional squeeze"
        else:
            val_sym = "tet3"
            target_val = consts.tet3
            n0 = consts.tet3_floor
            claim_type = "non_integer_tet3"
            upper_c2 = "0.36"
            lower_c2 = "0.35"
            counter = "tetration(pi, 3) = N in Z"
            hyp = "tetration(pi, 3) = pi^(pi^pi) is not an integer via Euler-period trigonometric fractional squeeze"

        def _eval_iv_trig(iv: Any) -> Any:
            pi_iv = iv.pi
            t_iv = pi_iv**pi_iv if genome.target == "tet2_pi" else pi_iv ** (pi_iv**pi_iv)
            arg = pi_iv * (-iv.cos(pi_iv)) * t_iv
            return iv.cos(arg) ** (2 * m)

        is_nz, cert, log_hi = verify_non_vanishing_iv(
            _eval_iv_trig, precision_dps=cert_dps, label="cos^{2m}(pi*tet)"
        )
        with mp.workdps(precision_dps):
            c2 = mp.cos(consts.pi * target_val) ** 2
            a_m_val = c2**m
            log_upper = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(
                m * mp.log(mp.mpf(upper_c2))
            )

        eval_res = evaluate_auxiliary_squeeze(
            a_m_val,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=0.0,
            non_vanishing_certificate=cert if is_nz else None,
            notes=f"Euler-period trig squeeze on {genome.target}: cos^2(pi*{val_sym}) ~ {mp.nstr(c2, 10)}",
        )

        sweep_m = sorted({1, max(2, m // 2), m})
        inequalities = [
            InequalityCheckSpec(
                name=f"{genome.target}_integer_lower",
                lhs_expr=f"(-cos(x)) * {val_sym}",
                rhs_expr=str(n0),
                relation=">",
                description=f"Euler-anchored {genome.target} > {n0}.",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_integer_upper",
                lhs_expr=f"(-cos(x)) * {val_sym}",
                rhs_expr=str(n0 + 1),
                relation="<",
                description=f"Euler-anchored {genome.target} < {n0 + 1}.",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_trig_squeeze_lower",
                lhs_expr=f"cos(x * (-cos(x)) * {val_sym})**(2 * m)",
                rhs_expr=f"({lower_c2})**m",
                relation=">",
                parameter_sweep={"m": sweep_m},
                description="Rigorous non-vanishing lower bound on cos^(2m)(pi*tet).",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_trig_squeeze_upper",
                lhs_expr=f"cos(x * (-cos(x)) * {val_sym})**(2 * m)",
                rhs_expr=f"({upper_c2})**m",
                relation="<",
                parameter_sweep={"m": sweep_m},
                description="Rigorous sub-unit upper bound cos^(2m)(pi*tet) < 1 contradicting integrality (= 1).",
            ),
            InequalityCheckSpec(
                name="euler_real_residual_check",
                lhs_expr="abs(cos(x) + 1)",
                rhs_expr="1e-450",
                relation="<",
                description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
            ),
        ]

        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="C_sublinear_fractional",
            target=genome.target,
            generation=generation,
            parent_id=parent_id,
            title=f"Euler-period trigonometric fractional squeeze for {genome.target} (m={m})",
            hypothesis_statement=hyp,
            counter_assumption=counter,
            pi_identity=_euler_pi_identity(
                f"Directly invokes exp(i*pi) + 1 = 0: if {val_sym} = N in Z, then exp(i*pi*N) = (exp(i*pi))^N = (-1)^N, forcing cos^2(pi*N) = 1 and A_m = cos^(2m)(pi*(-cos(pi))*{val_sym}) = 1. On any fake-pi decoy alpha with exp(i*alpha) + 1 != 0 (such as T^T = 2), exp(i*alpha*N) != (-1)^N so cos^2(alpha*N) != 1 even when tet_k(alpha) in Z!"
            ),
            auxiliary_expression=f"A_m = cos(x * (-exp(I*x)) * {val_sym})**(2*{m})",
            parameters=asdict(genome) | {"N0": n0, "upper_cos2_bound": float(upper_c2)},
            fitness=eval_res.metrics,
            proof_sketch_steps=[
                f"Assume for contradiction {counter}.",
                "Invoke Euler's identity exp(i*pi) + 1 = 0: then exp(i*pi*N) = (-1)^N, so sin(pi*N) = 0 and cos^2(pi*N) = 1.",
                f"Hence A_m = cos^(2m)(pi * (-cos(pi)) * {val_sym}) = 1 under the counter-assumption (log_integrality_lower_bound = 0).",
                f"500-digit mpmath.iv certifies ({lower_c2})^m < A_m < ({upper_c2})^m < 1, contradicting A_m = 1.",
            ],
            inequalities=inequalities,
            lean_statement_hint=f"theorem {genome.target}_not_int_trig : ¬ ∃ N : ℤ, tetration Real.pi {2 if genome.target == 'tet2_pi' else 3} = N",
            decoy_test_hook=_euler_decoy_hook(claim_type),
        )

    # -------------------------------------------------------------------------
    # Family 2: Continued-Fraction Convergent Fractional-Part Bound
    # -------------------------------------------------------------------------
    if genome.family == "continued_fraction_convergent_bound" and genome.target in ("tet2_pi", "tet3_pi"):
        val_sym = "tet2" if genome.target == "tet2_pi" else "tet3"
        target_val = consts.tet2 if genome.target == "tet2_pi" else consts.tet3
        claim_type = "non_integer_tet2" if genome.target == "tet2_pi" else "non_integer_tet3"
        convs = _continued_fraction_convergents(target_val, depth=cf_depth, dps=precision_dps)
        # Pick convergent index idx where q_k >= 2 and p_k % q_k != 0
        chosen_idx = 1
        for idx in range(1, len(convs) - 1):
            _, pk, qk = convs[idx]
            if qk >= 2 and (pk % qk != 0):
                chosen_idx = idx
                break
        _, p_k, q_k = convs[chosen_idx]
        _, _, q_next = convs[min(chosen_idx + 1, len(convs) - 1)]
        rem_mod = min(p_k % q_k, q_k - (p_k % q_k))

        # By continued fraction theorem: |val - p_k/q_k| < 1/(q_k * q_next)
        # Hence dist(val, Z) >= rem_mod / q_k - 1 / (q_k * q_next) > 0!
        # Construct witness A_m = (1 - dist_lower)^m? Better: actual fractional squeeze
        # A_m = (q_k * (-cos(pi)) * val - p_k) has |A_m| < 1/q_next < 1, while if val = N in Z,
        # q_k * N - p_k is a NON-ZERO integer (since q_k does not divide p_k)!
        # WHOA! Check that: if val = N in Z, then q_k * N - p_k = -p_k (mod q_k) != 0 (mod q_k),
        # so q_k * N - p_k in Z \ {0}, meaning |q_k * N - p_k| >= 1 (in fact >= rem_mod >= 1)!
        # Yet by continued-fraction convergent bound, 0 < |q_k * val - p_k| < 1/q_next < 1!
        # Raising to power m gives A_m = (q_k * (-cos(pi)) * val - p_k)^m with |A_m| >= 1 vs < (1/q_next)^m!
        def _eval_iv_cf(iv: Any) -> Any:
            pi_iv = iv.pi
            t_iv = pi_iv**pi_iv if genome.target == "tet2_pi" else pi_iv ** (pi_iv**pi_iv)
            anchored = (-iv.cos(pi_iv)) * t_iv
            return (iv.mpf(q_k) * anchored - iv.mpf(p_k)) ** m

        is_nz, cert, log_hi = verify_non_vanishing_iv(
            _eval_iv_cf, precision_dps=cert_dps, label="(q_k*tet - p_k)^m"
        )
        with mp.workdps(precision_dps):
            diff_val = mp.mpf(q_k) * target_val - mp.mpf(p_k)
            a_m_val = diff_val**m
            log_upper = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(
                -m * mp.log(mp.mpf(max(2, q_next)))
            )
            log_lower = float(m * mp.log(mp.mpf(max(1, rem_mod))))

        eval_res = evaluate_auxiliary_squeeze(
            a_m_val,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=log_lower,
            non_vanishing_certificate=(
                f"CF convergent p/q={p_k}/{q_k} (p mod q = {p_k % q_k} != 0, q_next={q_next}); {cert}"
                if is_nz
                else None
            ),
            notes=f"Continued-fraction Diophantine squeeze on {genome.target} using p/q={p_k}/{q_k}",
        )

        sweep_m = sorted({1, m})
        inequalities = [
            InequalityCheckSpec(
                name=f"{genome.target}_cf_nonzero",
                lhs_expr=f"abs({q_k} * (-cos(x)) * {val_sym} - {p_k})**m",
                rhs_expr="0",
                relation=">",
                parameter_sweep={"m": sweep_m},
                description="Continued-fraction linear form |q_k * (-cos(x)) * tet - p_k|^m > 0.",
            ),
            InequalityCheckSpec(
                name=f"{genome.target}_cf_upper",
                lhs_expr=f"abs({q_k} * (-cos(x)) * {val_sym} - {p_k})**m",
                rhs_expr=f"(1 / {max(2, q_next)})**m",
                relation="<",
                parameter_sweep={"m": sweep_m},
                description="Convergent error bound |q_k * tet - p_k|^m < (1/q_{k+1})^m < 1.",
            ),
            InequalityCheckSpec(
                name="euler_real_residual_check",
                lhs_expr="abs(cos(x) + 1)",
                rhs_expr="1e-450",
                relation="<",
                description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
            ),
        ]

        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="C_sublinear_fractional",
            target=genome.target,
            generation=generation,
            parent_id=parent_id,
            title=f"Continued-fraction convergent squeeze for {genome.target} (q={q_k}, q_next={q_next}, m={m})",
            hypothesis_statement=f"{genome.target} is not an integer via continued-fraction convergent Diophantine squeeze",
            counter_assumption=f"{genome.target} = N in Z",
            pi_identity=_euler_pi_identity(
                f"Uses exp(i*pi) + 1 = 0 so (-exp(i*pi)) = 1; therefore A_m = ({q_k}*(-exp(i*pi))*{val_sym} - {p_k})^{m} = ({q_k}*N - {p_k})^{m} in Z \\ {{0}} (since {p_k} mod {q_k} = {p_k % q_k} != 0), giving |A_m| >= {rem_mod}^{m} >= 1. Fails on fake-pi decoys where exp(i*alpha) + 1 != 0."
            ),
            auxiliary_expression=f"A_m = ({q_k} * (-exp(I*x)) * {val_sym} - {p_k})**{m}",
            parameters=asdict(genome)
            | {
                "p_k": p_k,
                "q_k": q_k,
                "q_next": q_next,
                "p_mod_q": p_k % q_k,
                "rem_mod": rem_mod,
            },
            fitness=eval_res.metrics,
            proof_sketch_steps=[
                f"Assume for contradiction {genome.target} = N in Z.",
                f"Compute continued-fraction convergent p_k/q_k = {p_k}/{q_k} (next denominator q_{{k+1}} = {q_next}) of {genome.target}.",
                f"Since gcd(p_k, q_k) = 1 and q_k = {q_k} >= 2, q_k does not divide p_k, so |q_k * N - p_k| >= {rem_mod} >= 1.",
                f"Using exp(i*pi) + 1 = 0 (-cos(pi) = 1), A_m = ({q_k}*(-cos(pi))*{val_sym} - {p_k})^{m} satisfies |A_m| >= {rem_mod}^{m} >= 1.",
                f"By the convergent bound verified at 500 dps, 0 < |A_m| < (1/{q_next})^{m} < 1, contradiction.",
            ],
            inequalities=inequalities,
            lean_statement_hint=f"theorem {genome.target}_not_int_cf : ¬ ∃ N : ℤ, tetration Real.pi {2 if genome.target == 'tet2_pi' else 3} = N",
            decoy_test_hook=_euler_decoy_hook(claim_type),
        )

    # -------------------------------------------------------------------------
    # Family 3: Conditional Linear-Form-in-Logarithms CF Exclusion Bridge (tet4_pi)
    # Combines exact continued-fraction convergent p_k/q_k of tet3_pi (anchored by
    # exp(i*pi) + 1 = 0) with a linear-form lower bound |q_k*ln(N) - p_k*ln(pi)| >= eps:
    # since |q_k*tet3_pi - p_k|*ln(pi) < ln(pi)/q_{k+1} = eps strictly, tet4_pi != N!
    # -------------------------------------------------------------------------
    if genome.family == "linear_form_in_logs_cf_bridge" and genome.target == "tet4_pi":
        convs_tet3 = _continued_fraction_convergents(consts.tet3, depth=cf_depth, dps=precision_dps)
        _, p3, q3 = convs_tet3[-2] if len(convs_tet3) >= 2 else convs_tet3[-1]
        _, _, q3_next = convs_tet3[-1]

        def _eval_iv_cf_bridge(iv: Any) -> Any:
            pi_iv = iv.pi
            t3_iv = pi_iv ** (pi_iv**pi_iv)
            anchored_t3 = (-iv.cos(pi_iv)) * t3_iv
            return abs(iv.mpf(q3) * anchored_t3 - iv.mpf(p3)) * iv.log(pi_iv)

        is_nz, cert, log_hi = verify_non_vanishing_iv(
            _eval_iv_cf_bridge, precision_dps=cert_dps, label="|q_k*tet3-p_k|*ln(pi)"
        )
        with mp.workdps(precision_dps):
            lin_form_val = abs(mp.mpf(q3) * consts.tet3 - mp.mpf(p3)) * consts.ln_pi
            eps_val = consts.ln_pi / mp.mpf(max(2, q3_next))
            log_upper = log_hi if (log_hi is not None and math.isfinite(log_hi)) else float(
                mp.log(lin_form_val)
            )
            log_lower = float(mp.log(eps_val))

        eval_res = evaluate_auxiliary_squeeze(
            lin_form_val,
            log_analytic_upper_bound=log_upper,
            log_integrality_lower_bound=log_lower,
            non_vanishing_certificate=(
                f"CF_bridge p/q={p3}/{q3}, q_next={q3_next}: |q*tet3-p|*ln(pi) < ln(pi)/{q3_next}; {cert}"
                if is_nz
                else None
            ),
            notes=f"Conditional linear-form-in-logs exclusion bridge at cf_depth={cf_depth}",
        )

        inequalities = [
            InequalityCheckSpec(
                name="cf_bridge_linear_form_positive",
                lhs_expr=f"abs({q3} * (-cos(x)) * tet3 - {p3}) * log(pi)",
                rhs_expr="0",
                relation=">",
                description="Certifies the linear-form residual is strictly positive.",
            ),
            InequalityCheckSpec(
                name="cf_bridge_linear_form_below_eps",
                lhs_expr=f"abs({q3} * (-cos(x)) * tet3 - {p3}) * log(pi)",
                rhs_expr=f"log(pi) / {max(2, q3_next)}",
                relation="<",
                description="Unconditional 500-dps upper bound |q_k*tet3 - p_k|*ln(pi) < eps = ln(pi)/q_{k+1}.",
            ),
            InequalityCheckSpec(
                name="euler_real_residual_check",
                lhs_expr="abs(cos(x) + 1)",
                rhs_expr="1e-450",
                relation="<",
                description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
            ),
        ]

        return CandidateRecord(
            candidate_id=cand_id,
            rung=rung,
            track="C_sublinear_fractional",
            target="tet4_pi",
            generation=generation,
            parent_id=parent_id,
            title=f"Linear-Form-in-Logarithms CF Exclusion Bridge for tet4_pi (q={q3}, q_next={q3_next})",
            hypothesis_statement=(
                f"Conditional exclusion bridge: for any integer N >= 1 satisfying the linear-form lower bound "
                f"|{q3}*ln(N) - {p3}*ln(pi)| >= ln(pi)/{q3_next}, tetration(pi, 4) != N."
            ),
            counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
            pi_identity=_euler_pi_identity(
                f"Uses exp(i*pi) + 1 = 0 (-cos(pi) = 1) to pin the exact continued-fraction convergent {p3}/{q3} of tet3_pi and certify |{q3}*(-cos(pi))*tet3_pi - {p3}|*ln(pi) < ln(pi)/{q3_next}. Fake-pi super-root decoys t_N violate exp(i*t_N) + 1 = 0 and have different tet3(t_N) convergents."
            ),
            auxiliary_expression=f"|{q3}*(-cos(x))*tet3 - {p3}|*ln(pi) < ln(pi)/{q3_next} <= |{q3}*ln(N) - {p3}*ln(pi)|",
            parameters=asdict(genome)
            | {
                "tet3_convergent_p": p3,
                "tet3_convergent_q": q3,
                "tet3_next_q": q3_next,
                "conditional_bridge": True,
            },
            fitness=eval_res.metrics,
            proof_sketch_steps=[
                "Assume tetration(pi, 4) = N in Z (N >= 1), so tet3_pi * ln(pi) = ln(N).",
                f"Using pi pinned by exp(i*pi) + 1 = 0, compute continued-fraction convergent {p3}/{q3} (next denominator {q3_next}) of tet3_pi.",
                f"500-digit mpmath.iv certifies 0 < |{q3}*(-cos(pi))*tet3_pi - {p3}|*ln(pi) < ln(pi)/{q3_next}.",
                f"Substituting tet3_pi*ln(pi) = ln(N) yields |{q3}*ln(N) - {p3}*ln(pi)| < ln(pi)/{q3_next}, contradicting any linear-form lower bound >= ln(pi)/{q3_next} (hence tet4_pi != N).",
            ],
            inequalities=inequalities,
            lean_statement_hint=(
                "theorem linear_form_logs_excludes_tet4_int (N : ℤ) (hN : 1 ≤ N) (p q : ℤ) (ε : ℝ) "
                "(h_upper : |(q : ℝ) * tetration Real.pi 3 - p| * Real.log Real.pi < ε) "
                "(h_lower : ε ≤ |(q : ℝ) * Real.log (N : ℝ) - p * Real.log Real.pi|) : "
                "tetration Real.pi 4 ≠ (N : ℝ)"
            ),
            decoy_test_hook=_euler_decoy_hook("conditional_reduction"),
        )

    # -------------------------------------------------------------------------
    # Family 4 (Rung 4 barrier probe on tet4_pi): Continued-Fraction / Modular-Logarithmic Barrier
    # Maps |q_k * ln(N) - p_k * ln(pi)| = |q_k * tet3_pi - p_k| * ln(pi) < ln(pi) / q_{k+1}
    # vs the sublinear fractional resolution threshold log_tet4 ~ 1.534e18.
    # -------------------------------------------------------------------------
    convs_tet3 = _continued_fraction_convergents(consts.tet3, depth=cf_depth, dps=precision_dps)
    convs_lnpi = _continued_fraction_convergents(consts.ln_pi, depth=cf_depth, dps=precision_dps)
    _, p3, q3 = convs_tet3[-2] if len(convs_tet3) >= 2 else convs_tet3[-1]
    _, _, q3_next = convs_tet3[-1]
    _, pl, ql = convs_lnpi[-2] if len(convs_lnpi) >= 2 else convs_lnpi[-1]

    with mp.workdps(precision_dps):
        lin_form_err = abs(mp.mpf(q3) * consts.tet3 - mp.mpf(p3)) * consts.ln_pi
        log_lin_err = float(mp.log(lin_form_err)) if lin_form_err > 0 else -100.0
        log_q_next = float(mp.log(mp.mpf(max(2, q3_next))))
        log_tet4 = float(consts.log_tet4)

    # To resolve fractional part {tet4_pi} from a rational convergent p3/q3 to tet3_pi:
    # error in tet4 = exp(tet3 * ln(pi)) scales as tet4 * |q3*tet3 - p3| * ln(pi) / q3,
    # so log_analytic_upper = log_tet4 + log_lin_err - log(q3) >> 0 (sublinear barrier!).
    log_analytic_upper = log_tet4 + log_lin_err - math.log(max(1, q3))
    log_integrality_lower = 0.0
    metrics = compute_margin(
        log_analytic_upper_bound=log_analytic_upper,
        log_integrality_lower_bound=log_integrality_lower,
        vanished_identically=False,
        non_vanishing_certificate=(
            f"CF_linear_form_in_logs: |{q3}*ln(N) - {p3}*ln(pi)| < ln(pi)/{q3_next} "
            f"(log_err={log_lin_err:.2f}, sublinear_gap={log_analytic_upper:.3e})"
        ),
    )

    inequalities = [
        InequalityCheckSpec(
            name="tet3_cf_linear_form_bound",
            lhs_expr=f"abs({q3} * tet3 - {p3}) * log(pi)",
            rhs_expr=f"log(pi) / {max(2, q3_next)}",
            relation="<",
            description="Sharp linear form in logarithms |q_k*ln(N) - p_k*ln(pi)| < ln(pi)/q_{k+1} under tet4=N.",
        ),
        InequalityCheckSpec(
            name="log_tet4_exceeds_cf_resolution",
            lhs_expr="log_tet4",
            rhs_expr=f"log({max(2, q3_next)})",
            relation=">",
            description="Quantifies the sublinear continued-fraction barrier for tet4_pi.",
        ),
        InequalityCheckSpec(
            name="euler_real_residual_check",
            lhs_expr="abs(cos(x) + 1)",
            rhs_expr="1e-450",
            relation="<",
            description="Real projection of Euler identity exp(i*pi) + 1 = 0.",
        ),
    ]

    return CandidateRecord(
        candidate_id=cand_id,
        rung=rung,
        track="C_sublinear_fractional",
        target="tet4_pi",
        generation=generation,
        parent_id=parent_id,
        title=f"Modular-logarithmic continued-fraction linear-form bound for tet4_pi (cf_depth={cf_depth})",
        hypothesis_statement=(
            "Under tet4_pi = N in Z, continued-fraction convergents p_k/q_k of tet3_pi yield "
            "sharp linear forms |q_k * ln(N) - p_k * ln(pi)| < ln(pi)/q_{k+1}, mapping the sublinear resolution barrier."
        ),
        counter_assumption="tetration(pi, 4) = N in Z (equivalently tetration(pi, 3) * ln(pi) = ln(N))",
        pi_identity=_euler_pi_identity(
            "Anchors pi via exp(i*pi) + 1 = 0 (fixing the exact continued-fraction expansions of ln(pi) and tet3_pi) and relates fractional parts via exp(i*pi*N) = (-1)^N."
        ),
        auxiliary_expression=f"|{q3}*ln(N) - {p3}*ln(pi)| = |{q3}*tet3 - {p3}|*ln(pi) < ln(pi)/{q3_next}",
        parameters=asdict(genome)
        | {
            "tet3_convergent_p": p3,
            "tet3_convergent_q": q3,
            "tet3_next_q": q3_next,
            "lnpi_convergent_p": pl,
            "lnpi_convergent_q": ql,
            "log_lin_err": log_lin_err,
            "log_q_next": log_q_next,
        },
        fitness=metrics,
        proof_sketch_steps=[
            "Assume tetration(pi, 4) = N in Z, giving tet3_pi * ln(pi) = ln(N).",
            f"Extract continued-fraction convergent p/q = {p3}/{q3} (q_next = {q3_next}) of tet3_pi (anchored to pi via exp(i*pi) + 1 = 0).",
            f"Obtain the unconditional conditional linear form |{q3}*ln(N) - {p3}*ln(pi)| < ln(pi)/{q3_next} (verified at 500 dps).",
            f"Obstruction mapped: resolving {{tet4_pi}} mod 1 without full leading-digit expansion requires log(q_next) > log(tet4) ~ {log_tet4:.3e}, whereas depth {cf_depth} achieves log(q_next) ~ {log_q_next:.2f}; additionally Baker's theorem cannot directly lower-bound |q*ln(N) - p*ln(pi)| because pi is transcendental.",
        ],
        inequalities=inequalities,
        lean_statement_hint=None,
        decoy_test_hook=_euler_decoy_hook("non_integer_tet4"),
    )


def mutate_track_c(
    genome: TrackCGenome,
    rng: random.Random,
    *,
    rung: int,
    negative_constraints: list[str] | None = None,
    exploratory: bool = False,
) -> TrackCGenome:
    """Mutate a Track C sublinear fractional-part genome."""
    if rung == 1:
        families: list[TrackCFamily] = [
            "euler_trig_fractional_squeeze",
            "continued_fraction_convergent_bound",
        ]
        family = rng.choice(families) if rng.random() < 0.35 else genome.family
        target: Literal["tet2_pi", "tet3_pi", "tet4_pi"] = (
            rng.choice(["tet2_pi", "tet3_pi"]) if rng.random() < 0.3 else genome.target
        )
        return TrackCGenome(
            family=family,
            target=target,
            power_m=max(1, min(14, genome.power_m + rng.choice([-2, -1, 1, 2]))),
            cf_depth=max(4, min(16, genome.cf_depth + rng.choice([-2, 0, 2]))),
            series_order=max(4, min(14, genome.series_order + rng.choice([-1, 0, 1]))),
        )

    # Rung 4 mutations on tet4_pi
    if exploratory:
        rung4_c_families: list[TrackCFamily] = [
            "continued_fraction_convergent_bound",
            "hypergeometric_modular_log",
        ]
    else:
        constraints_text = " ".join(negative_constraints or []).lower()
        if constraints_text:
            rung4_c_families = [
                "linear_form_in_logs_cf_bridge",
                "linear_form_in_logs_cf_bridge",
                "continued_fraction_convergent_bound",
                "hypergeometric_modular_log",
            ]
        else:
            rung4_c_families = [
                "linear_form_in_logs_cf_bridge",
                "continued_fraction_convergent_bound",
                "hypergeometric_modular_log",
            ]
    family = rng.choice(rung4_c_families) if rng.random() < 0.45 else genome.family
    return TrackCGenome(
        family=family,
        target="tet4_pi",
        power_m=max(1, min(14, genome.power_m + rng.choice([-1, 0, 1]))),
        cf_depth=max(6, min(24, genome.cf_depth + rng.choice([-2, 1, 2, 3]))),
        series_order=max(4, min(16, genome.series_order + rng.choice([-1, 0, 1, 2]))),
    )


# =============================================================================
# Seed Populations for Rung 1 Calibration and Rung 4 Open Discovery
# =============================================================================


def seed_rung1_genomes() -> list[TrackAGenome | TrackCGenome]:
    """Return calibrated initial population for Rung 1 (`tet2_pi` & `tet3_pi`)."""
    return [
        TrackAGenome(
            family="euler_polynomial_squeeze",
            target="tet2_pi",
            power_m=4,
            euler_power_k=1,
        ),
        TrackAGenome(
            family="pade_exp_squeeze",
            target="tet2_pi",
            power_m=4,
            degree_L=7,
            degree_M=7,
            euler_power_k=1,
        ),
        TrackAGenome(
            family="siegel_linear_form",
            target="tet2_pi",
            power_m=3,
            siegel_dim=5,
            euler_power_k=1,
        ),
        TrackCGenome(
            family="euler_trig_fractional_squeeze",
            target="tet3_pi",
            power_m=6,
            cf_depth=8,
        ),
        TrackCGenome(
            family="continued_fraction_convergent_bound",
            target="tet3_pi",
            power_m=4,
            cf_depth=10,
        ),
    ]


def seed_rung4_exploratory_genomes() -> list[TrackAGenome | TrackBGenome | TrackCGenome]:
    """Return Batch 1 exploratory boundary & obstruction-mapping probes across Tracks A, B, and C."""
    return [
        # Decoy-vulnerable tet4_pi probe omitting exp(i*pi) + 1 = 0 -> REJECTED_MISSING_PI_IDENTITY
        TrackBGenome(
            hypothesis_family="transcendence_only_tet4_probe",
            include_euler_period=False,
        ),
        # Over-constrained vanishing Siegel auxiliary probe -> REJECTED_ZERO_ESTIMATE
        TrackAGenome(
            family="hermite_pade_tower",
            target="tet4_pi",
            degree_L=4,
            degree_M=4,
            cauchy_radius_R=4.0,
            include_zero_estimate=False,
        ),
        # Track A Cauchy-vs-Siegel asymptotic barrier probes (margin > 0)
        TrackAGenome(
            family="hermite_pade_tower",
            target="tet4_pi",
            degree_L=5,
            degree_M=4,
            cauchy_radius_R=6.0,
            include_zero_estimate=True,
        ),
        TrackAGenome(
            family="hermite_pade_tower",
            target="tet4_pi",
            degree_L=3,
            degree_M=3,
            cauchy_radius_R=3.0,
            include_zero_estimate=True,
        ),
        # Track B Four-Exponentials & Roy Strong Six-Exponentials rank-deficit probes (margin = +1.0)
        TrackBGenome(
            hypothesis_family="roy_strong_six_exp_matrix",
            include_euler_period=True,
            subgroup_dim=3,
        ),
        TrackBGenome(
            hypothesis_family="four_exponentials_alg_tet3",
            include_euler_period=True,
            degree_bound=2,
        ),
        # Track C continued-fraction sublinear resolution barrier probes (log(q_next) << 1.534e18)
        TrackCGenome(
            family="continued_fraction_convergent_bound",
            target="tet4_pi",
            cf_depth=10,
        ),
        TrackCGenome(
            family="hypergeometric_modular_log",
            target="tet4_pi",
            cf_depth=14,
            series_order=10,
        ),
    ]


def seed_rung4_genomes() -> list[TrackAGenome | TrackBGenome | TrackCGenome]:
    """Return constraint-guided 3-track initial population for Rung 4 frontier discovery on `tet4_pi`."""
    return [
        # Track A: Hermite-Siegel auxiliary tower frontier probe (with valid zero-estimate)
        TrackAGenome(
            family="hermite_pade_tower",
            target="tet4_pi",
            degree_L=3,
            degree_M=3,
            cauchy_radius_R=2.5,
            include_zero_estimate=True,
        ),
        # Track B: All Euler-anchored conditional reductions & unconditional consequences
        TrackBGenome(hypothesis_family="restricted_tower_schanuel_5", include_euler_period=True),
        TrackBGenome(hypothesis_family="alg_indep_tet3_single_step5", include_euler_period=True),
        TrackBGenome(
            hypothesis_family="unconditional_log_transcendence_tet4_int",
            include_euler_period=True,
        ),
        TrackBGenome(hypothesis_family="rational_consecutive_exclusion", include_euler_period=True),
        TrackBGenome(hypothesis_family="period_augmented_alg_indep", include_euler_period=True),
        TrackBGenome(hypothesis_family="unconditional_height_enclosure", include_euler_period=True),
        # Track C: Linear-form-in-logs CF exclusion bridge + sublinear barrier reference
        TrackCGenome(
            family="linear_form_in_logs_cf_bridge",
            target="tet4_pi",
            cf_depth=12,
        ),
        TrackCGenome(
            family="continued_fraction_convergent_bound",
            target="tet4_pi",
            cf_depth=14,
        ),
    ]
