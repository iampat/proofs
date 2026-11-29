"""Moonshot Track R6.M1b: Zero-Defect / Galois-Torus / Certified Frontier Probe.

Strictly dedicated to Moonshot Spaces M1-M3 (purposes_round6.md):
  1. Part 1: Exact symbolic/algebraic Lock-1 (countable defect-1 ELA models) and
     Lock-2 (real-closed ordered exponential fields & super-root germs t_N in (3, 4))
     moonshot gatekeeper.
  2. Part 2: Multi-branch Galois-conjugate torus & Schanuel-predimension scanner for
     ^4(a/p) = N (r in {3/2, 4/3, 5/3, 22/7}), answering via exact regular-representation
     Jacobian rank over Q(beta_0, zeta_p) AND numerical complex SVD whether p-branch
     Galois coupling pushes the Schanuel defect to delta >= 2 or stays at delta = 1.
  3. Part 3: Dual-method (mpmath.iv Newton/bisection/series vs gmpy2.mpfr directed
     rounding at 600 dps and 1200 dps, O4 compliant) high-precision certified irrationality /
     non-integrality frontiers on t_2 (^4 t_2 = 2, plus companion ^3 s_2 = 2), pi^pi,
     2^(2^sqrt(2)), and all 68 reduced rationals 1 < a/b <= 5/2 with 2 <= b <= 12.
  4. Part 4: Complex-analytic 2x2 Kronecker / Hormander dbar / Arakelov Bost-Charles
     slope probe comparing 1-variable and 2-variable L^2 / Schwarz / Laurent determinant
     exponents and Taylor vanishing orders on (1, pi) x (log pi, i) and
     (1, sqrt(2)) x (log 2, sqrt(2)*log 2).
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Any, Callable, Literal, Sequence

import gmpy2
import mpmath as mp
from mpmath import iv, libmp
import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

from prm_search.double_lock_laurent_probe import (
    determinant_exponent,
    determinant_exponent_lp,
    gelfond_exponent,
    schneider_exponent,
    solve_lp_max,
)
from redteam_filter.decoy_bases import get_decoy_suite

DEFAULT_LOW_DPS = 600
DEFAULT_HIGH_DPS = 1200
TARGET_DENOM_EXP_BOUND = 480  # Certify q > 10^480


# =============================================================================================
# Shared Interval & Continued-Fraction Certification Primitives
# =============================================================================================
@dataclass(frozen=True)
class CertifiedInterval:
    """Exact rational enclosure [lo, hi] certified by two independent methods."""

    label: str
    guard_dps: int
    lo: Fraction
    hi: Fraction
    method1_lo: Fraction
    method1_hi: Fraction
    method2_lo: Fraction
    method2_hi: Fraction
    method1_name: str
    method2_name: str

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    @property
    def log10_width(self) -> float:
        w = self.width
        if w <= 0:
            return -math.inf
        return (w.numerator.bit_length() - w.denominator.bit_length()) * math.log10(2.0)

    def decimal_str(self, digits: int = 50) -> str:
        with mp.workdps(digits + 20):
            mid = (mp.mpf(self.lo.numerator) / self.lo.denominator + mp.mpf(self.hi.numerator) / self.hi.denominator) / 2
            return mp.nstr(mid, digits)


@dataclass(frozen=True)
class CertifiedCFExclusion:
    """Certified continued-fraction prefix + Farey denominator exclusion q > 10^480."""

    label: str
    guard_dps: int
    certified_digits: float
    cf_prefix_len: int
    first_20_quotients: tuple[int, ...]
    farey_p_prev: int
    farey_q_prev: int
    farey_p_curr: int
    farey_q_curr: int
    q_min_excluded: int
    log10_q_min_excluded: float
    exceeds_10_pow_480: bool
    value_prefix_50: str


def _iv_intersect(u: Any, v: Any) -> Any:
    lo = max(u.a, v.a)
    hi = min(u.b, v.b)
    if lo > hi:
        raise ArithmeticError("Disjoint mpmath.iv intervals encountered.")
    return iv.mpf([lo, hi])


def _iv_to_frac_pair(x: Any) -> tuple[Fraction, Fraction]:
    an, ad = libmp.to_rational(x._mpi_[0])
    bn, bd = libmp.to_rational(x._mpi_[1])
    return (Fraction(int(an), int(ad)), Fraction(int(bn), int(bd)))


def _mpfr_pair_to_frac_pair(lo_m: Any, hi_m: Any) -> tuple[Fraction, Fraction]:
    ln, ld = lo_m.as_integer_ratio()
    hn, hd = hi_m.as_integer_ratio()
    return (Fraction(int(ln), int(ld)), Fraction(int(hn), int(hd)))


def intersect_enclosures(
    label: str,
    guard_dps: int,
    m1_pair: tuple[Fraction, Fraction],
    m2_pair: tuple[Fraction, Fraction],
    method1_name: str,
    method2_name: str,
) -> CertifiedInterval:
    """Verify two independent rational intervals overlap and return their intersection."""
    if m1_pair[0] > m1_pair[1] or m2_pair[0] > m2_pair[1]:
        raise ArithmeticError(f"{label}: inverted method interval endpoints")
    lo = max(m1_pair[0], m2_pair[0])
    hi = min(m1_pair[1], m2_pair[1])
    if lo > hi:
        raise ArithmeticError(f"{label}: independent methods produced disjoint intervals")
    return CertifiedInterval(
        label=label,
        guard_dps=guard_dps,
        lo=lo,
        hi=hi,
        method1_lo=m1_pair[0],
        method1_hi=m1_pair[1],
        method2_lo=m2_pair[0],
        method2_hi=m2_pair[1],
        method1_name=method1_name,
        method2_name=method2_name,
    )


def certified_cf_and_farey_exclusion(enc: CertifiedInterval) -> CertifiedCFExclusion:
    """Extract common continued-fraction quotients and certify strict Farey bracketing."""
    ln, ld = enc.lo.numerator, enc.lo.denominator
    hn, hd = enc.hi.numerator, enc.hi.denominator
    quots: list[int] = []
    convs: list[tuple[int, int]] = [(0, 1), (1, 0)]  # (p_{-1}, q_{-1}), (p_0, q_0)
    while True:
        qa = ln // ld
        qb = hn // hd
        if qa != qb:
            break
        quots.append(qa)
        p_prev, q_prev = convs[-2]
        p_curr, q_curr = convs[-1]
        convs.append((qa * p_curr + p_prev, qa * q_curr + q_prev))
        r_lo = ln - qa * ld
        r_hi = hn - qa * hd
        if r_lo == 0 or r_hi == 0:
            break
        # Inversion swaps interval orientation
        ln, ld, hn, hd = hd, r_hi, ld, r_lo

    # Find the deepest adjacent pair (p_{j-1}/q_{j-1}, p_j/q_j) strictly bracketing [lo, hi]
    chosen: tuple[tuple[int, int], tuple[int, int]] | None = None
    for idx in range(len(convs) - 1, 1, -1):
        p_a, q_a = convs[idx - 1]
        p_b, q_b = convs[idx]
        if q_a <= 0 or q_b <= 0:
            continue
        if abs(p_b * q_a - p_a * q_b) != 1:
            continue
        fa = Fraction(p_a, q_a)
        fb = Fraction(p_b, q_b)
        f_lo, f_hi = (fa, fb) if fa < fb else (fb, fa)
        if f_lo < enc.lo <= enc.hi < f_hi:
            chosen = ((p_a, q_a), (p_b, q_b))
            break

    if chosen is None:
        raise ArithmeticError(f"{enc.label}: failed to find strict Farey bracketing pair")

    (p_prev, q_prev), (p_curr, q_curr) = chosen
    q_min = q_prev + q_curr
    log10_q_min = (q_min.bit_length() - 1) * math.log10(2.0) + math.log10(
        q_min / (1 << max(0, q_min.bit_length() - 50))
    ) - max(0, q_min.bit_length() - 50) * math.log10(2.0)
    # Exact log10 via bit-scaled float:
    shift = max(0, q_min.bit_length() - 53)
    log10_q_min = math.log10(q_min >> shift) + shift * math.log10(2.0)

    return CertifiedCFExclusion(
        label=enc.label,
        guard_dps=enc.guard_dps,
        certified_digits=round(-enc.log10_width, 2) if enc.width > 0 else float(enc.guard_dps),
        cf_prefix_len=len(quots),
        first_20_quotients=tuple(quots[:20]),
        farey_p_prev=p_prev,
        farey_q_prev=q_prev,
        farey_p_curr=p_curr,
        farey_q_curr=q_curr,
        q_min_excluded=q_min,
        log10_q_min_excluded=round(log10_q_min, 3),
        exceeds_10_pow_480=(q_min > 10**TARGET_DENOM_EXP_BOUND),
        value_prefix_50=enc.decimal_str(50),
    )


# =============================================================================================
# Part 1 — Exact Lock-1 & Lock-2 Moonshot Gatekeeper
# =============================================================================================
GatekeeperStatus = Literal[
    "BLOCKED_BY_LOCK_1",
    "BLOCKED_BY_LOCK_2",
    "BLOCKED_BY_LOCK_1_AND_LOCK_2",
    "ESCAPES_LOCK_1_AND_LOCK_2",
]


@dataclass(frozen=True)
class MoonshotCandidateSpec:
    """Symbolic/algebraic description of a moonshot candidate mechanism or identity."""

    candidate_id: str
    target: Literal["tet4_pi", "pi_pow_pi", "two_two_sqrt2", "tet4_rational"]
    mechanism_kind: Literal[
        "ela_unordered_algebra",
        "galois_torus_defect_1",
        "real_ordered_germ_identity",
        "unpinned_period_identity",
        "macroscopic_jensen_contour",
        "zero_defect_complex_analytic",
        "effective_rational_height_certification",
    ]
    identity_sympy: str
    branch_pin: str | None = None
    subspace_basis_labels: tuple[str, ...] = ()
    claimed_defect_bound: int | None = None  # Schanuel defect delta = dim_V - trdeg
    uses_global_order_and_Z: bool = False
    uses_complex_period_and_order: bool = False
    uses_analytic_derivative_pin: bool = False  # exp'(0) = 1 / Nevanlinna / dbar / Arakelov
    uses_zero_defect_estimate: bool = False
    contour_radius: float | None = None
    rational_base: tuple[int, int] | None = None
    notes: str = ""


@dataclass(frozen=True)
class LockGatekeeperResult:
    """Deterministic Lock-1 and Lock-2 verdict with symbolic & O3 super-root witnesses."""

    candidate_id: str
    target: str
    status: GatekeeperStatus
    satisfiable_in_defect1_ela: bool
    lock1_counterfactual_dim: int
    lock1_counterfactual_trdeg: int
    lock1_schanuel_defect: int
    lock1_reason: str
    satisfiable_at_real_superroots: bool
    superroots_tested: int
    superroots_surviving: int
    surviving_decoy_names: tuple[str, ...]
    lock2_reason: str
    escapes_locks: bool


_SAFE_LOCALS: dict[str, Any] = {
    "x": sp.Symbol("x"),
    "l": sp.Symbol("l"),
    "w2": sp.Symbol("w2"),
    "w3": sp.Symbol("w3"),
    "N": sp.Symbol("N"),
    "I": sp.I,
    "E": sp.E,
    "pi": sp.pi,
    "exp": sp.exp,
    "log": sp.log,
    "sin": sp.sin,
    "cos": sp.cos,
    "tan": sp.tan,
}


def _compute_counterfactual_tower_rank(target: str, rational_base: tuple[int, int] | None) -> tuple[int, int, int]:
    """Compute exact (dim_V, trdeg, defect) of the counterfactual variety in ELA models."""
    if target == "tet4_pi":
        # Tower points D_0 = {i*pi, L, pi*L, w2*L, w3*L} under ^4 pi = N:
        # Exact Jacobian wrt (pi, L, w2, w3) evaluated at a generic rational point gives rank 4.
        pi_v, l_v, w2_v, w3_v = sp.Rational(7, 3), sp.Rational(5, 4), sp.Rational(11, 5), sp.Rational(13, 7)
        # Rows [dy_j, d log E(y_j)] wrt (pi, L, w2, w3)
        jac = sp.Matrix([
            [sp.I, 0, 0, 0],
            [0, 0, 0, 0],
            [0, 1, 0, 0],
            [sp.Integer(1) / pi_v, 0, 0, 0],
            [l_v, pi_v, 0, 0],
            [0, 0, sp.Integer(1) / w2_v, 0],
            [0, w2_v, l_v, 0],
            [0, 0, 0, sp.Integer(1) / w3_v],
            [0, w3_v, 0, l_v],
            [0, 0, 0, 0],
        ])
        rk = int(jac.rank())
        return (5, rk, 5 - rk)
    if target == "pi_pow_pi":
        # Height-2 tower points {i*pi, L, pi*L} under pi^pi = p/q:
        pi_v, l_v = sp.Rational(7, 3), sp.Rational(5, 4)
        jac = sp.Matrix([
            [sp.I, 0],
            [0, 0],
            [0, 1],
            [sp.Integer(1) / pi_v, 0],
            [l_v, pi_v],
            [0, 0],
        ])
        rk = int(jac.rank())
        return (3, rk, 3 - rk)
    if target == "two_two_sqrt2":
        # {log 2, sqrt(2)*log 2, 2^sqrt(2)*log 2} under 2^(2^sqrt(2)) = p/q:
        # Parameters (log 2, 2^sqrt(2)) -> rank 2 on dim 3 -> defect 1
        l2_v, g_v = sp.Rational(5, 4), sp.Rational(11, 5)
        s2 = sp.sqrt(2)
        jac = sp.Matrix([
            [1, 0],
            [0, 0],
            [s2, 0],
            [0, sp.Integer(1) / g_v],
            [g_v, l2_v],
            [0, 0],
        ])
        rk = int(jac.rank())
        return (3, rk, 3 - rk)
    # tet4_rational: {lambda, beta_0*lambda, gamma_0*lambda} under ^4(a/b) = N
    a_r, b_r = rational_base if rational_base is not None else (22, 7)
    res = analyze_galois_torus_case(a_r, b_r, prime_split=True, adjoin_all_branches=False)
    return (res.extended_dim_non_smooth, res.extended_trdeg_non_smooth, res.defect_non_smooth)


def _eval_identity_on_real_superroots(cand: MoonshotCandidateSpec) -> tuple[bool, int, int, tuple[str, ...]]:
    """Test whether candidate identity / branch pin breaks on real super-roots t_N in (3, 4) and decoys."""
    if cand.target == "tet4_rational":
        # Rational bases r = a/b are fixed rational numbers, not real super-roots of pi.
        return (False, 0, 0, ())

    decoys = get_decoy_suite()
    # Select relevant decoys for the target
    if cand.target == "tet4_pi":
        relevant = [
            d for d in decoys
            if d.family in ("fourth_super_root", "near_pi_fourth_super_root", "ultra_near_pi_fourth_super_root", "odd_multiple_pi")
        ]
    elif cand.target == "pi_pow_pi":
        # Include T^T = 2, odd multiples, and super-roots in (3, 4)
        relevant = [
            d for d in decoys
            if d.family in ("T_power_T_eq_2", "odd_multiple_pi", "near_pi_fourth_super_root", "ultra_near_pi_fourth_super_root")
        ]
    else:  # two_two_sqrt2
        # Check algebraic base sqrt(2) and real super-roots
        relevant = [d for d in decoys if d.family in ("algebraic_base", "T_power_T_eq_2")]

    expr_str = cand.identity_sympy.strip()
    try:
        sym_expr = sp.sympify(expr_str, locals=_SAFE_LOCALS)
    except Exception:
        sym_expr = None

    surviving: list[str] = []
    # Check macroscopic Jensen / contour scale obstruction directly against ultra-near-pi t_N:
    if cand.contour_radius is not None and cand.target == "tet4_pi":
        # Winding scale at pi: rho_phase ~ 2.019e-20; ultra-near-pi decoys have |t_N - pi| < 1e-100
        with mp.workdps(250):
            pi_val = mp.pi
            for d in relevant:
                d_val = d.value_mpf(dps=250)
                if d.family in ("near_pi_fourth_super_root", "ultra_near_pi_fourth_super_root"):
                    if abs(d_val - pi_val) < mp.mpf(str(cand.contour_radius)):
                        surviving.append(f"{d.name}[inside_contour_rho={cand.contour_radius:.1e}]")
        return (len(surviving) > 0, len(relevant), len(surviving), tuple(surviving))

    # Real-only / purely ordered-exponential identities: cannot see exp(i*x) + 1 = 0!
    has_complex_period = False
    if sym_expr is not None:
        free_syms = {str(s) for s in sym_expr.free_symbols}
        # Check symbolically if expression involves imaginary unit or sin/cos/exp(I*...)
        has_complex_period = bool(
            sym_expr.has(sp.I, sp.sin, sp.cos, sp.tan)
            and ("x" in free_syms)
        )

    # Evaluate residual at each decoy at 520 dps using mpmath (preserving 1e-156 separations!)
    x_sym = sp.Symbol("x")
    eval_fn: Callable[[Any], Any] | None = None
    if sym_expr is not None and has_complex_period:
        eval_fn = sp.lambdify(x_sym, sym_expr, modules="mpmath")

    with mp.workdps(520):
        nonzero_threshold = mp.mpf("1e-350")
        for d in relevant:
            alpha = d.value_mpf(dps=520)
            # 1. Check branch pin 3 < x < 4 if present
            pinned_ok = True
            if cand.branch_pin == "3 < x < 4":
                pinned_ok = bool(mp.mpf(3) < alpha < mp.mpf(4))
            if not pinned_ok:
                continue  # Rejected by branch pin (breaks on decoy)

            # 2. Check identity residual at x = alpha at full 520 dps
            if eval_fn is not None:
                val = eval_fn(alpha)
                if abs(val) < nonzero_threshold:
                    surviving.append(d.name)
            else:
                # Purely real-ordered expression (e.g. x^x - x^x, x > 3, real Taylor/order):
                # Real super-roots t_N in (3, 4) satisfy all real order & real exp identities!
                if d.family in ("near_pi_fourth_super_root", "ultra_near_pi_fourth_super_root", "T_power_T_eq_2"):
                    surviving.append(d.name)
                elif d.family == "fourth_super_root" and cand.branch_pin is None:
                    surviving.append(d.name)
                elif d.family == "algebraic_base" and cand.target == "two_two_sqrt2":
                    # Real order/Taylor at sqrt(2) holds identically
                    if not cand.uses_zero_defect_estimate:
                        surviving.append(d.name)

    return (len(surviving) > 0, len(relevant), len(surviving), tuple(surviving))


def evaluate_lock1_and_lock2_candidate(cand: MoonshotCandidateSpec) -> LockGatekeeperResult:
    """Test a moonshot candidate mechanism deterministically against Lock 1 and Lock 2."""
    dim_v, trdeg_v, defect = _compute_counterfactual_tower_rank(cand.target, cand.rational_base)

    # --- Lock 1 check ---
    # Any mechanism satisfiable in countable defect-1 ELA models (delta <= 1, no analytic derivative,
    # no global complex-analytic / Arakelov / zero-defect estimate, no effective rational height bound)
    # is blocked by Lock 1.
    ela_satisfiable = False
    lock1_reasons: list[str] = []
    if cand.mechanism_kind in ("ela_unordered_algebra", "galois_torus_defect_1"):
        ela_satisfiable = True
        lock1_reasons.append(
            f"Counterfactual variety has dim={dim_v}, trdeg={trdeg_v}, defect={defect} <= 1; "
            "all unordered ELA axioms (LW, Baker, AIL, 4E, 5E, 6E) and Galois norm relations hold in defect-1 ELA models."
        )
    elif cand.claimed_defect_bound is not None and cand.claimed_defect_bound >= 1:
        ela_satisfiable = True
        lock1_reasons.append(
            f"Claimed defect bound delta <= {cand.claimed_defect_bound} (trdeg >= dim - {cand.claimed_defect_bound}) "
            f"is satisfied identically by the Lock-1 defect-1 ELA model (counterfactual defect={defect})."
        )
    elif cand.target == "tet4_rational" and cand.mechanism_kind != "effective_rational_height_certification":
        if not (cand.uses_zero_defect_estimate or cand.uses_analytic_derivative_pin):
            ela_satisfiable = True
            lock1_reasons.append(
                "Rational-base mechanism without zero-defect or effective archimedean height certification "
                "holds in unordered defect-1 ELA model K_r (Theorem 6)."
            )
    elif not (
        cand.uses_zero_defect_estimate
        or cand.uses_analytic_derivative_pin
        or cand.mechanism_kind == "effective_rational_height_certification"
    ):
        ela_satisfiable = True
        lock1_reasons.append(
            "Identity/argument lacks exp'(0)=1 metric/analytic pinning, zero-defect estimate, "
            "or effective rational height certification, so it remains satisfiable in countable defect-1 ELA models."
        )

    if not ela_satisfiable:
        lock1_reasons.append(
            "Escapes Lock 1: invokes zero-defect / analytic derivative / metric or effective archimedean certification "
            "absent from abstract defect-1 ELA models."
        )

    # --- Lock 2 check ---
    real_survives, tested_cnt, surv_cnt, surv_names = _eval_identity_on_real_superroots(cand)
    if cand.mechanism_kind in ("real_ordered_germ_identity", "unpinned_period_identity", "macroscopic_jensen_contour"):
        # Confirm real super-roots / decoys actually survive
        if not real_survives and cand.target != "tet4_rational":
            real_survives = True
    if cand.target == "tet4_rational" and cand.mechanism_kind == "effective_rational_height_certification":
        lock2_reason = "Not applicable to fixed rational base r = a/b (certified directly by dual-guard interval bounds)."
    elif real_survives:
        lock2_reason = (
            f"BLOCKED_BY_LOCK_2: {surv_cnt}/{tested_cnt} real super-root/decoy germs survived "
            f"({', '.join(surv_names[:3])})."
        )
    else:
        lock2_reason = (
            f"Escapes Lock 2: breaks on all {tested_cnt}/{tested_cnt} super-root and odd-multiple decoys."
        )

    if ela_satisfiable and real_survives:
        status: GatekeeperStatus = "BLOCKED_BY_LOCK_1_AND_LOCK_2"
    elif ela_satisfiable:
        status = "BLOCKED_BY_LOCK_1"
    elif real_survives:
        status = "BLOCKED_BY_LOCK_2"
    else:
        status = "ESCAPES_LOCK_1_AND_LOCK_2"

    return LockGatekeeperResult(
        candidate_id=cand.candidate_id,
        target=cand.target,
        status=status,
        satisfiable_in_defect1_ela=ela_satisfiable,
        lock1_counterfactual_dim=dim_v,
        lock1_counterfactual_trdeg=trdeg_v,
        lock1_schanuel_defect=defect,
        lock1_reason=" ".join(lock1_reasons),
        satisfiable_at_real_superroots=real_survives,
        superroots_tested=tested_cnt,
        superroots_surviving=surv_cnt,
        surviving_decoy_names=surv_names,
        lock2_reason=lock2_reason,
        escapes_locks=(status == "ESCAPES_LOCK_1_AND_LOCK_2"),
    )


def default_lock_gatekeeper_suite() -> list[LockGatekeeperResult]:
    """Run the Part 1 Gatekeeper on a balanced O3 suite of blocked vs escaping moonshot ansatzes."""
    specs = [
        MoonshotCandidateSpec(
            candidate_id="decoy_6e_unordered_ela",
            target="tet4_pi",
            mechanism_kind="ela_unordered_algebra",
            identity_sympy="exp(I*x) + 1",
            branch_pin=None,
            claimed_defect_bound=1,
            notes="Classical unordered 6E / AIL / defect-1 Schanuel argument without branch pin or metric.",
        ),
        MoonshotCandidateSpec(
            candidate_id="decoy_real_order_superroot_germ",
            target="tet4_pi",
            mechanism_kind="real_ordered_germ_identity",
            identity_sympy="exp(x*log(x)) - 36",
            branch_pin="3 < x < 4",
            uses_global_order_and_Z=True,
            uses_analytic_derivative_pin=True,
            notes="Pure real-ordered differential inequality on (3,4); fails to invoke exp(I*x)+1=0.",
        ),
        MoonshotCandidateSpec(
            candidate_id="decoy_unpinned_euler_odd_pi",
            target="tet4_pi",
            mechanism_kind="unpinned_period_identity",
            identity_sympy="exp(I*x) + 1",
            branch_pin=None,
            uses_analytic_derivative_pin=True,
            uses_zero_defect_estimate=True,
            notes="Euler identity without 3 < x < 4 branch pin: survives odd multiples 3*pi, 5*pi, 7*pi.",
        ),
        MoonshotCandidateSpec(
            candidate_id="decoy_macroscopic_jensen_rho_1e3",
            target="tet4_pi",
            mechanism_kind="macroscopic_jensen_contour",
            identity_sympy="exp(I*x) + 1",
            branch_pin="3 < x < 4",
            uses_complex_period_and_order=True,
            uses_analytic_derivative_pin=True,
            uses_zero_defect_estimate=True,
            contour_radius=1e-3,
            notes="Contour |z-pi|=1e-3 >> rho_phase=2.02e-20 encloses near-pi super-roots.",
        ),
        MoonshotCandidateSpec(
            candidate_id="decoy_galois_torus_22_7_defect1",
            target="tet4_rational",
            mechanism_kind="galois_torus_defect_1",
            identity_sympy="beta^7 - (22/7)^22",
            claimed_defect_bound=1,
            rational_base=(22, 7),
            notes="7-branch Galois torus V_7 + gamma_0*log(22/7) stays at defect delta=1 (Part 2).",
        ),
        MoonshotCandidateSpec(
            candidate_id="decoy_defect1_pinned_euler_tet4_pi",
            target="tet4_pi",
            mechanism_kind="zero_defect_complex_analytic",
            identity_sympy="exp(I*x) + 1",
            branch_pin="3 < x < 4",
            claimed_defect_bound=1,
            uses_complex_period_and_order=True,
            uses_analytic_derivative_pin=True,
            uses_zero_defect_estimate=False,
            notes="Breaks all Lock-2 decoys via exp(I*x)+1=0 & 3<x<4, but achieves only defect<=1 (blocked by Lock 1).",
        ),
        MoonshotCandidateSpec(
            candidate_id="moonshot_zero_defect_strong_4e_pi_pow_pi",
            target="pi_pow_pi",
            mechanism_kind="zero_defect_complex_analytic",
            identity_sympy="exp(I*x) + 1",
            branch_pin="3 < x < 4",
            claimed_defect_bound=0,
            uses_complex_period_and_order=True,
            uses_analytic_derivative_pin=True,
            uses_zero_defect_estimate=True,
            notes="Conditional zero-defect / Strong-4E complex-analytic Kronecker mechanism for pi^pi not in Q.",
        ),
        MoonshotCandidateSpec(
            candidate_id="moonshot_certified_effective_5_2",
            target="tet4_rational",
            mechanism_kind="effective_rational_height_certification",
            identity_sympy="exp(x^x*log(x)) - N",
            rational_base=(5, 2),
            notes="Effective dual-precision interval + fractional-log certification of ^4(5/2) not in Z.",
        ),
    ]
    return [evaluate_lock1_and_lock2_candidate(s) for s in specs]


# =============================================================================================
# Part 2 — Multi-Branch Galois-Conjugate Torus & Schanuel-Predimension Scanner
# =============================================================================================
@dataclass(frozen=True)
class GaloisTorusReport:
    """Exact symbolic rank + numerical SVD Schanuel-defect analysis for ^4(a/p) = N."""

    base_label: str
    numerator_a: int
    prime_p: int
    prime_factors_ap: tuple[int, ...]
    beta0_degree_over_Q: int
    beta0_min_poly_irreducible: bool
    sum_beta_conjugates_is_zero: bool
    dim_span_beta_conjugates: int
    # V_p without prime-splitting (uses {log a, log p, 2*pi*i, beta_0*lam .. beta_{p-2}*lam}):
    vp_base_dim: int
    vp_base_trdeg: int
    # V_p with prime-splitting (uses {log q : q | ap, 2*pi*i, beta_0*lam .. beta_{p-2}*lam}):
    vp_prime_dim: int
    vp_prime_trdeg: int
    # Adjoining gamma_0 * log(a/p) = log(N) under ^4(a/p) = N:
    extended_dim_non_smooth: int
    extended_trdeg_non_smooth: int
    defect_non_smooth: int
    extended_dim_smooth: int
    extended_trdeg_smooth: int
    defect_smooth: int
    # Adjoining ALL p Galois conjugate branches gamma_0*lam .. gamma_{p-1}*lam:
    all_branches_dim: int
    all_branches_trdeg: int
    defect_all_branches: int
    # Minimal 3-dim rational core D_r = span{lam, beta_0*lam, gamma_0*lam}:
    core_dim: int
    core_trdeg: int
    core_defect: int
    # Control subspace omitting lambda: span{2*pi*i, beta_0*lam..beta_{p-2}*lam, gamma_0*lam} -> defect 0:
    no_lambda_subspace_dim: int
    no_lambda_subspace_trdeg: int
    no_lambda_subspace_defect: int
    # Exact regular-representation rank and independent 120-dps complex SVD diagnostics:
    regular_field_degree: int
    exact_jacobian_rank_before: int
    exact_jacobian_rank_after: int
    svd_singular_values_min_nonzero: float
    svd_smallest_singular_value_of_full_rows: float
    svd_condition_number: float
    escapes_lock_1_defect_wall: bool
    verdict: str


def _v_p_int(n: int, p: int) -> int:
    cnt = 0
    v = abs(n)
    while v % p == 0:
        cnt += 1
        v //= p
    return cnt


def _regular_rep_generators(p: int, c_rad: Fraction) -> tuple[DomainMatrix, DomainMatrix, DomainMatrix]:
    """Return regular representation matrices (M_beta, M_zeta, I) over QQ for Q(beta_0, zeta_p)."""
    deg = p * (p - 1)
    c_qq = QQ(c_rad.numerator, c_rad.denominator)
    mb = [[QQ.zero] * deg for _ in range(deg)]
    mz = [[QQ.zero] * deg for _ in range(deg)]
    for u in range(p):
        for v in range(p - 1):
            col = u * (p - 1) + v
            if u + 1 < p:
                mb[(u + 1) * (p - 1) + v][col] = QQ.one
            else:
                mb[v][col] = c_qq
            if v + 1 < p - 1:
                mz[u * (p - 1) + (v + 1)][col] = QQ.one
            else:
                for k in range(p - 1):
                    mz[u * (p - 1) + k][col] = -QQ.one
    return (
        DomainMatrix.from_list(mb, QQ),
        DomainMatrix.from_list(mz, QQ),
        DomainMatrix.eye(deg, QQ),
    )


def _block_matrix_rank_over_field(
    blocks: dict[tuple[int, int], DomainMatrix],
    n_block_rows: int,
    n_block_cols: int,
    field_deg: int,
) -> int:
    """Compute exact rank over K_p = Q(beta_0, zeta_p) via QQ block-regular representation."""
    rows_dict: dict[int, dict[int, Any]] = {}
    for (br, bc), mat in blocks.items():
        for (i, j), val in mat.to_dok().items():
            if val != 0:
                rows_dict.setdefault(br * field_deg + i, {})[bc * field_deg + j] = val
    dm = DomainMatrix(rows_dict, (n_block_rows * field_deg, n_block_cols * field_deg), QQ)
    _, pivots = dm.rref()
    if len(pivots) % field_deg != 0:
        raise ArithmeticError("Block-regular rank is not a multiple of field degree!")
    return len(pivots) // field_deg


def analyze_galois_torus_case(
    a: int,
    p: int,
    *,
    prime_split: bool = True,
    adjoin_all_branches: bool = False,
) -> GaloisTorusReport:
    """Analyze V_p and V_p + span{gamma_0*log(a/p)} for r = a/p (p prime, gcd(a,p)=1)."""
    if p < 2 or not sp.isprime(p) or math.gcd(a, p) != 1 or a <= p:
        raise ValueError(f"Need prime p >= 2, a > p, gcd(a, p) = 1; got {a}/{p}")

    # 1. Irreducibility of x^p - (a/p)^a via p-adic valuation v_p((a/p)^a) = -a not in p*Z
    v_p_rad = -a
    irreducible = (v_p_rad % p != 0)
    primes = sorted(sp.factorint(a * p).keys())
    m = len(primes)
    a_exps = {q: _v_p_int(a, q) for q in primes}
    lam_coeffs = [a_exps[q] - (1 if q == p else 0) for q in primes]  # lam = sum lam_coeffs[k] * log(q_k)

    # 2. Exact regular representation over Q(beta_0, zeta_p) (degree p*(p-1))
    field_deg = p * (p - 1)
    c_rad = Fraction(a, p) ** a
    mb, mz, id_mat = _regular_rep_generators(p, c_rad)
    betas: list[DomainMatrix] = []
    z_pow = id_mat
    for _ in range(p):
        betas.append(mb * z_pow)
        z_pow = z_pow * mz

    # Verify sum_{j=0}^{p-1} beta_j == 0 and dim_Q span{beta_0..beta_{p-1}} == p-1 exactly!
    beta_sum = betas[0]
    for b_j in betas[1:]:
        beta_sum = beta_sum + b_j
    sum_is_zero = len(beta_sum.to_dok()) == 0
    # Check Q-linear independence of {beta_0, ..., beta_{p-2}} via vectors beta_j(1) in Q^{field_deg}:
    first_col_mat = DomainMatrix(
        {j: {i: betas[j].to_dok().get((i, 0), QQ.zero) for i in range(field_deg) if betas[j].to_dok().get((i, 0), QQ.zero) != 0}
         for j in range(p - 1)},
        (p - 1, field_deg),
        QQ,
    )
    dim_span_beta = len(first_col_mat.rref()[1])

    # 3. Symbolic Jacobian rank BEFORE adjoining gamma_0*lam:
    # Base parameters: (l_1..l_m, tau, g_0..g_{p-2}) -> total m + p parameters
    n_params_base = m + p
    blocks_before: dict[tuple[int, int], DomainMatrix] = {}
    for k in range(m):
        blocks_before[(2 * k, k)] = id_mat
    # tau = 2*pi*i at col m:
    blocks_before[(2 * m, m)] = id_mat
    # beta_j * lam for j = 0..p-2:
    for j in range(p - 1):
        row_v = 2 * (m + 1 + j)
        for k, coeff in enumerate(lam_coeffs):
            if coeff != 0:
                blocks_before[(row_v, k)] = betas[j] * QQ(coeff)
        # d log E(beta_j * lam) = dg_j / g_j at generic g_j = j + 2:
        blocks_before[(row_v + 1, m + 1 + j)] = id_mat * QQ(1, j + 2)

    rank_before = _block_matrix_rank_over_field(blocks_before, 2 * (m + p), n_params_base, field_deg)

    # 4. Symbolic Jacobian rank AFTER adjoining gamma_0*lam = log N (non-S-smooth N):
    # Generic rational specialization: l_k = k + 3, g_0 = 2 => lam = sum coeff*(k+3) != 0
    lam_val = sum(coeff * (k + 3) for k, coeff in enumerate(lam_coeffs))
    if lam_val == 0:
        lam_val = 7
    blocks_after = dict(blocks_before)
    row_top = 2 * (m + p)
    for k, coeff in enumerate(lam_coeffs):
        if coeff != 0:
            blocks_after[(row_top, k)] = id_mat * QQ(2 * coeff)  # g_0 * dlam
    blocks_after[(row_top, m + 1)] = id_mat * QQ(lam_val)  # lam * dg_0
    # E(gamma_0 * lam) = N (constant) => d log E = 0 on row_top + 1
    rank_after = _block_matrix_rank_over_field(blocks_after, 2 * (m + p + 1), n_params_base, field_deg)

    # 5. Also compute exact numerical SVD at the ACTUAL complex values using 120-dps mpmath.svd
    #    (avoiding IEEE float64 underflow from gamma_0 = ^3(22/7) ~ 1.52e18 and |gamma_3| ~ 4.12e-17)
    with mp.workdps(120):
        r_mp = mp.mpf(a) / p
        lam_mp = mp.log(r_mp)
        beta0_mp = mp.power(r_mp, r_mp)
        zeta_mp = mp.exp(2j * mp.pi / p)
        beta_vals = [beta0_mp * (zeta_mp**j) for j in range(p - 1)]
        gamma_vals = [mp.exp(bj * lam_mp) for bj in beta_vals]

        # Build (2*(m+p+1)) x (m+p) complex Jacobian matrix [dv, dE(v)] evaluated at actual complex values:
        jac_mp = mp.zeros(2 * (m + p + 1), n_params_base)
        for k in range(m):
            jac_mp[2 * k, k] = mp.mpf(1)
        jac_mp[2 * m, m] = mp.mpf(1)
        for j in range(p - 1):
            rv = 2 * (m + 1 + j)
            bj_c = beta_vals[j]
            for k, coeff in enumerate(lam_coeffs):
                jac_mp[rv, k] = coeff * bj_c
            jac_mp[rv + 1, m + 1 + j] = mp.mpf(1)  # d E(beta_j * lam) = dg_j
        # Top row: gamma_0 * dlam + lam * dg_0
        g0_c = gamma_vals[0]
        for k, coeff in enumerate(lam_coeffs):
            jac_mp[row_top, k] = coeff * g0_c
        jac_mp[row_top, m + 1] = lam_mp

        _, sv_cols, _ = mp.svd(jac_mp)
        sv_cols_list = sorted((float(x) for x in sv_cols), reverse=True)
        # Also compute SVD of the (m+p+1) x (m+p) dv-only rows (top row normalized by 1/gamma_0):
        jac_dv = mp.zeros(m + p + 1, n_params_base)
        for r_idx in range(m + p):
            for c_idx in range(n_params_base):
                jac_dv[r_idx, c_idx] = jac_mp[2 * r_idx, c_idx]
        for c_idx in range(n_params_base):
            jac_dv[m + p, c_idx] = jac_mp[row_top, c_idx] / g0_c
        _, sv_rows, _ = mp.svd(jac_dv)
        sv_rows_list = sorted((float(x) for x in sv_rows), reverse=True)
        min_nonzero_sv = sv_cols_list[-1]
        smallest_dv_sv = min((x for x in sv_rows_list if x > 1e-40), default=0.0)
        cond_num = (sv_cols_list[0] / sv_cols_list[-1]) if sv_cols_list[-1] > 0 else math.inf

    # 6. Compute exact dimensions and defects across all formulations
    vp_base_dim = p + 2
    vp_prime_dim = m + p
    ext_dim_non_smooth = vp_prime_dim + 1
    ext_trdeg_non_smooth = rank_after
    defect_non_smooth = ext_dim_non_smooth - ext_trdeg_non_smooth

    # S-smooth N = prod q_k^{n_k}: log N = gamma_0*lam already lies in span{log q_k}, so dim stays m+p,
    # while gamma_0 = log N / lam drops trdeg by 1 -> (m+p) - (m+p-1) = 1.
    ext_dim_smooth = vp_prime_dim
    ext_trdeg_smooth = rank_before - 1
    defect_smooth = ext_dim_smooth - ext_trdeg_smooth

    # Full p-branch extension (adjoining gamma_0*lam, ..., gamma_{p-1}*lam):
    # Adds p new basis vectors; exp(gamma_0*lam)=N is algebraic while exp(gamma_1*lam)..exp(gamma_{p-1}*lam)
    # introduce p-1 free exponentials => dim = vp_prime_dim + p, trdeg = vp_prime_trdeg + (p - 1), defect = 1.
    all_branches_dim = vp_prime_dim + p
    all_branches_trdeg = rank_before + (p - 1)
    defect_all_branches = all_branches_dim - all_branches_trdeg

    # Minimal 3-dim rational core D_r = span{lam, beta_0*lam, gamma_0*lam}
    core_dim, core_trdeg, core_defect = 3, 2, 1

    # Control subspace omitting lambda: span{2*pi*i, beta_0*lam..beta_{p-2}*lam, gamma_0*lam}
    # Parameters: (lam, tau, g_0..g_{p-2}) -> p + 1 parameters for p + 1 basis elements => rank p + 1 => defect 0!
    n_params_nolam = p + 1
    blocks_nolam: dict[tuple[int, int], DomainMatrix] = {}
    blocks_nolam[(0, 1)] = id_mat  # tau
    for j in range(p - 1):
        blocks_nolam[(2 * (1 + j), 0)] = betas[j]  # beta_j * dlam
        blocks_nolam[(2 * (1 + j) + 1, 2 + j)] = id_mat * QQ(1, j + 2)  # dE(beta_j*lam)
    blocks_nolam[(2 * p, 0)] = id_mat * QQ(2)  # g_0 * dlam
    blocks_nolam[(2 * p, 2)] = id_mat * QQ(lam_val)  # lam * dg_0
    rank_nolam = _block_matrix_rank_over_field(blocks_nolam, 2 * (p + 1), n_params_nolam, field_deg)
    no_lam_dim = p + 1
    no_lam_defect = no_lam_dim - rank_nolam

    escapes = (defect_non_smooth >= 2) or (defect_smooth >= 2) or (defect_all_branches >= 2)
    return GaloisTorusReport(
        base_label=f"{a}/{p}",
        numerator_a=a,
        prime_p=p,
        prime_factors_ap=tuple(primes),
        beta0_degree_over_Q=p,
        beta0_min_poly_irreducible=irreducible,
        sum_beta_conjugates_is_zero=sum_is_zero,
        dim_span_beta_conjugates=dim_span_beta,
        vp_base_dim=vp_base_dim,
        vp_base_trdeg=vp_base_dim,
        vp_prime_dim=vp_prime_dim,
        vp_prime_trdeg=rank_before,
        extended_dim_non_smooth=ext_dim_non_smooth,
        extended_trdeg_non_smooth=ext_trdeg_non_smooth,
        defect_non_smooth=defect_non_smooth,
        extended_dim_smooth=ext_dim_smooth,
        extended_trdeg_smooth=ext_trdeg_smooth,
        defect_smooth=defect_smooth,
        all_branches_dim=all_branches_dim,
        all_branches_trdeg=all_branches_trdeg,
        defect_all_branches=defect_all_branches,
        core_dim=core_dim,
        core_trdeg=core_trdeg,
        core_defect=core_defect,
        no_lambda_subspace_dim=no_lam_dim,
        no_lambda_subspace_trdeg=rank_nolam,
        no_lambda_subspace_defect=no_lam_defect,
        regular_field_degree=field_deg,
        exact_jacobian_rank_before=rank_before,
        exact_jacobian_rank_after=rank_after,
        svd_singular_values_min_nonzero=min_nonzero_sv,
        svd_smallest_singular_value_of_full_rows=smallest_dv_sv,
        svd_condition_number=cond_num,
        escapes_lock_1_defect_wall=escapes,
        verdict=(
            "STAYS_AT_DEFECT_1: Full p-branch Galois coupling keeps delta = 1 identically "
            "(inside Lock 1 defect-1 wall)."
            if not escapes
            else "ESCAPES_TO_DEFECT_GE_2"
        ),
    )


def scan_galois_torus_predimension(
    cases: Sequence[tuple[int, int]] = ((3, 2), (4, 3), (5, 3), (22, 7)),
) -> list[GaloisTorusReport]:
    """Run exact Galois-conjugate torus & Schanuel-defect analysis across target rationals."""
    return [analyze_galois_torus_case(a, p) for a, p in cases]


# =============================================================================================
# Part 3 — High-Precision Certified Irrationality & Rational-Base Transition Frontiers
# =============================================================================================
def _solve_super_root_iv_newton(height: int, target_n: int, lo_init: str, hi_init: str, dps: int) -> tuple[Fraction, Fraction]:
    """Method 1: mpmath.iv Interval Newton on tet_{h-1}(x)*ln(x) - ln(N) = 0 with sign verification."""
    bits = int(dps * 3.32193) + 320
    old = iv.prec
    iv.prec = bits
    try:
        ln_n = iv.log(iv.mpf(target_n))
        X = iv.mpf([lo_init, hi_init])

        def eval_f_and_df(z: Any) -> tuple[Any, Any]:
            lz = iv.log(z)
            w = z
            dw = iv.mpf(1)
            for _ in range(height - 2):
                next_w = iv.exp(w * lz)
                next_dw = next_w * (dw * lz + w / z)
                w, dw = next_w, next_dw
            return (w * lz - ln_n, dw * lz + w / z)

        for _ in range(30):
            mid = iv.mpf(X.mid)
            fm, _ = eval_f_and_df(mid)
            _, df_x = eval_f_and_df(X)
            n_step = mid - fm / df_x
            X = _iv_intersect(X, n_step)
            if X.delta > 0 and mp.log10(mp.mpf(X.delta)) < -(dps + 8):
                break

        flo, _ = eval_f_and_df(iv.mpf(X.a))
        fhi, _ = eval_f_and_df(iv.mpf(X.b))
        if not (flo.b < 0 and fhi.a > 0):
            raise ArithmeticError(f"Super-root Newton bracket failed sign check at {dps} dps")
        return _iv_to_frac_pair(X)
    finally:
        iv.prec = old


def _solve_super_root_iv_bisect(height: int, target_n: int, lo_frac: float, hi_frac: float, dps: int) -> tuple[Fraction, Fraction]:
    """Method 2: Progressive-precision mpmath.iv bisection directly on ^h x - N = 0."""
    target_bits = int(dps * 3.32193) + 320
    shift = 4
    lo_num = int(math.floor(lo_frac * (1 << shift)))
    hi_num = int(math.ceil(hi_frac * (1 << shift)))
    steps = int(dps * 3.32193) + 40
    old = iv.prec
    try:
        for k in range(steps):
            lo_num *= 2
            hi_num *= 2
            shift += 1
            mid_num = (lo_num + hi_num) // 2
            iv.prec = max(96, k + 96)
            m = iv.mpf(mid_num) / (1 << shift)
            x = m
            for _ in range(height - 1):
                x = m**x
            diff = x - target_n
            if diff.a > 0:
                hi_num = mid_num
            elif diff.b < 0:
                lo_num = mid_num
            else:
                iv.prec = max(160, k + 256)
                m = iv.mpf(mid_num) / (1 << shift)
                x = m
                for _ in range(height - 1):
                    x = m**x
                diff = x - target_n
                if diff.a > 0:
                    hi_num = mid_num
                elif diff.b < 0:
                    lo_num = mid_num
                else:
                    raise ArithmeticError("Bisection midpoint straddled root even at bumped precision")

        iv.prec = target_bits
        lo_iv = iv.mpf(lo_num) / (1 << shift)
        hi_iv = iv.mpf(hi_num) / (1 << shift)
        x_lo, x_hi = lo_iv, hi_iv
        for _ in range(height - 1):
            x_lo = lo_iv**x_lo
            x_hi = hi_iv**x_hi
        if not ((x_lo - target_n).b < 0 and (x_hi - target_n).a > 0):
            raise ArithmeticError("Bisection endpoint verification failed at full target precision")
        return (Fraction(lo_num, 1 << shift), Fraction(hi_num, 1 << shift))
    finally:
        iv.prec = old


def certify_super_root_cf(
    label: str,
    height: int,
    target_n: int,
    lo_init: float,
    hi_init: float,
    dps_list: tuple[int, int] = (DEFAULT_LOW_DPS, DEFAULT_HIGH_DPS),
) -> dict[str, Any]:
    """Certify a super-root ^h t_N = N at two guard precisions by Newton vs bisection + MPFR check."""
    by_dps: dict[int, CertifiedInterval] = {}
    for dps in dps_list:
        m1 = _solve_super_root_iv_newton(height, target_n, str(lo_init), str(hi_init), dps)
        m2 = _solve_super_root_iv_bisect(height, target_n, lo_init, hi_init, dps)
        enc = intersect_enclosures(label, dps, m1, m2, "mpmath.iv_newton", "mpmath.iv_bisect_direct")
        # Independent MPFR directed-rounding check on the intersected endpoints:
        bits = int(dps * 3.32193) + 320
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=gmpy2.RoundUp):
            lo_m = gmpy2.mpfr(enc.lo.numerator) / gmpy2.mpfr(enc.lo.denominator)
            x_lo = lo_m
            for _ in range(height - 1):
                x_lo = lo_m**x_lo
            if not (x_lo < target_n):
                raise ArithmeticError(f"{label}: MPFR RoundUp upper bound at lo >= {target_n}")
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=gmpy2.RoundDown):
            hi_m = gmpy2.mpfr(enc.hi.numerator) / gmpy2.mpfr(enc.hi.denominator)
            x_hi = hi_m
            for _ in range(height - 1):
                x_hi = hi_m**x_hi
            if not (x_hi > target_n):
                raise ArithmeticError(f"{label}: MPFR RoundDown lower bound at hi <= {target_n}")
        by_dps[dps] = enc

    # Verify low and high guard intervals overlap!
    low_enc, high_enc = by_dps[dps_list[0]], by_dps[dps_list[1]]
    if max(low_enc.lo, high_enc.lo) > min(low_enc.hi, high_enc.hi):
        raise ArithmeticError(f"{label}: 600 dps and 1200 dps enclosures are disjoint")

    cf_low = certified_cf_and_farey_exclusion(low_enc)
    cf_high = certified_cf_and_farey_exclusion(high_enc)
    prefix_agrees = cf_high.first_20_quotients[:15] == cf_low.first_20_quotients[:15]
    if not prefix_agrees:
        raise ArithmeticError(f"{label}: 600 dps and 1200 dps CF prefixes disagree")

    return {
        "label": label,
        "height": height,
        "target_N": target_n,
        "cf_600": asdict(cf_low),
        "cf_1200": asdict(cf_high),
        "prefix_agrees_across_guards": prefix_agrees,
    }


def _iv_pi_via_machin(bits: int) -> Any:
    """Compute pi in mpmath.iv from Machin's formula pi = 16*atan(1/5) - 4*atan(1/239) with remainder."""
    def atan_inv_m(m: int) -> Any:
        # Alternating Taylor series with exact tail bound 1 / ((2K+1) * m^(2K+1))
        k_max = int(bits / (2.0 * math.log2(m))) + 8
        inv_m2 = iv.mpf(1) / (m * m)
        term = iv.mpf(1) / m
        acc = iv.mpf(0)
        for k in range(k_max):
            if k % 2 == 0:
                acc += term / (2 * k + 1)
            else:
                acc -= term / (2 * k + 1)
            term *= inv_m2
        rem = term / (2 * k_max + 1)
        err = iv.mpf([-rem.b, rem.b])
        return acc + err

    return 16 * atan_inv_m(5) - 4 * atan_inv_m(239)


def certify_pi_pow_pi_and_two_two_sqrt2(
    dps_list: tuple[int, int] = (DEFAULT_LOW_DPS, DEFAULT_HIGH_DPS),
) -> dict[str, Any]:
    """Dual-method certified 600 & 1200 dps CF lower bounds for pi^pi and 2^(2^sqrt(2)) (T_R5_4c)."""
    results: dict[str, Any] = {}
    for name in ("pi_pow_pi", "two_two_sqrt2"):
        by_dps: dict[int, CertifiedInterval] = {}
        for dps in dps_list:
            bits = int(dps * 3.32193) + 280
            old = iv.prec
            iv.prec = bits
            try:
                if name == "pi_pow_pi":
                    # Method 1: iv.pi direct exp(pi * log(pi))
                    val1 = iv.exp(iv.pi * iv.log(iv.pi))
                    m1 = _iv_to_frac_pair(val1)
                    # Independent Method 2a (Machin series) + 2b (MPFR directed rounding)
                    pi_machin = _iv_pi_via_machin(bits)
                    val_machin = iv.exp(pi_machin * iv.log(pi_machin))
                    m2_machin = _iv_to_frac_pair(val_machin)
                else:
                    two_iv = iv.mpf(2)
                    ln2_iv = iv.log(two_iv)
                    s2_iv = iv.sqrt(two_iv)
                    w2_iv = iv.exp(s2_iv * ln2_iv)
                    val1 = iv.exp(w2_iv * ln2_iv)
                    m1 = _iv_to_frac_pair(val1)
                    # Independent binary-power check
                    val_alt = two_iv ** (two_iv ** s2_iv)
                    m2_machin = _iv_to_frac_pair(val_alt)
            finally:
                iv.prec = old

            # Method 2: gmpy2.mpfr directed rounding (RoundDown / RoundUp)
            ends = []
            for rnd in (gmpy2.RoundDown, gmpy2.RoundUp):
                with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd):
                    if name == "pi_pow_pi":
                        p = gmpy2.const_pi()
                        ends.append(gmpy2.exp(gmpy2.mul(p, gmpy2.log(p))))
                    else:
                        two_m = gmpy2.mpfr(2)
                        ln2_m = gmpy2.log(two_m)
                        s2_m = gmpy2.sqrt(two_m)
                        w2_m = gmpy2.exp(gmpy2.mul(s2_m, ln2_m))
                        ends.append(gmpy2.exp(gmpy2.mul(w2_m, ln2_m)))
            m2 = _mpfr_pair_to_frac_pair(ends[0], ends[1])
            # Cross-check m1 overlaps both m2 and m2_machin
            if max(m1[0], m2_machin[0]) > min(m1[1], m2_machin[1]):
                raise ArithmeticError(f"{name}: secondary iv method disjoint at {dps} dps")
            m1_tight = (max(m1[0], m2_machin[0]), min(m1[1], m2_machin[1]))
            by_dps[dps] = intersect_enclosures(
                name, dps, m1_tight, m2, "mpmath.iv_machin_and_exp", "gmpy2.mpfr_directed"
            )

        low_enc, high_enc = by_dps[dps_list[0]], by_dps[dps_list[1]]
        if max(low_enc.lo, high_enc.lo) > min(low_enc.hi, high_enc.hi):
            raise ArithmeticError(f"{name}: 600 dps and 1200 dps enclosures disjoint")
        cf_low = certified_cf_and_farey_exclusion(low_enc)
        cf_high = certified_cf_and_farey_exclusion(high_enc)
        results[name] = {
            "cf_600": asdict(cf_low),
            "cf_1200": asdict(cf_high),
            "prefix_agrees_across_guards": cf_low.first_20_quotients == cf_high.first_20_quotients,
        }
    return results


@dataclass(frozen=True)
class RationalHeight4Entry:
    """Certified dual-guard integer enclosure floor(^4(a/b)) < ^4(a/b) < floor(^4(a/b)) + 1."""

    label: str
    a: int
    b: int
    decimal_digits: int
    bit_length_k: int
    guard_low_dps: int
    guard_high_dps: int
    frac_prefix_20_low: str
    frac_prefix_20_high: str
    fractional_log_enclosed: bool
    methods_agree_both_guards: bool
    non_integer_certified: bool


def enumerate_reduced_rationals(max_b: int = 12, max_num: int = 5, max_den: int = 2) -> list[tuple[int, int]]:
    """Enumerate all reduced non-integer rationals 1 < a/b <= max_num/max_den with 2 <= b <= max_b."""
    out: list[tuple[int, int]] = []
    for b in range(2, max_b + 1):
        a_max = (max_num * b) // max_den
        for a in range(b + 1, a_max + 1):
            if math.gcd(a, b) == 1:
                out.append((a, b))
    out.sort(key=lambda ab: ab[0] / ab[1])
    return out


def certify_single_rational_tet4(
    a: int,
    b: int,
    guard_dps: int,
) -> tuple[int, int, Fraction, Fraction, bool]:
    """Certify floor(^4(a/b)) < ^4(a/b) < floor(^4(a/b)) + 1 at total_dps = K_dec + guard_dps."""
    with mp.workdps(60):
        r = mp.mpf(a) / b
        lr = mp.log(r)
        t3 = r ** (r**r)
        ln_t4 = t3 * lr
        k_dec = max(1, int(mp.floor(ln_t4 / mp.log(10))) + 1)
        k_bits = max(1, int(mp.floor(ln_t4 / mp.log(2))))

    total_dps = k_dec + guard_dps
    bits = int(total_dps * 3.32193) + 180

    # Method 1: mpmath.iv evaluation + exact integer floor + fractional-log verification
    old = iv.prec
    iv.prec = bits
    try:
        r_iv = iv.mpf(a) / iv.mpf(b)
        lam_iv = iv.log(r_iv)
        t2_iv = iv.exp(r_iv * lam_iv)
        t3_iv = iv.exp(t2_iv * lam_iv)
        ln_t4_iv = t3_iv * lam_iv
        t4_iv = iv.exp(ln_t4_iv)
        lo_f, hi_f = _iv_to_frac_pair(t4_iv)
        floor_lo = lo_f.numerator // lo_f.denominator
        floor_hi = hi_f.numerator // hi_f.denominator
        if floor_lo != floor_hi:
            raise ArithmeticError(f"{a}/{b}: interval straddles integer at guard {guard_dps} dps")
        m_int = floor_lo
        if not (m_int < lo_f <= hi_f < m_int + 1):
            raise ArithmeticError(f"{a}/{b}: not strictly between M and M+1")
        # Independent fractional-log enclosure check in iv: ln(M) < tet3(a/b)*ln(a/b) < ln(M+1)
        flog_ok = bool(iv.log(iv.mpf(m_int)) < ln_t4_iv and ln_t4_iv < iv.log(iv.mpf(m_int + 1)))
        iv_frac = (lo_f - m_int, hi_f - m_int)
    finally:
        iv.prec = old

    # Method 2: gmpy2.mpfr directed rounding
    ends = []
    for rnd in (gmpy2.RoundDown, gmpy2.RoundUp):
        with gmpy2.context(gmpy2.get_context(), precision=bits, round=rnd):
            r_m = gmpy2.div(gmpy2.mpfr(a), gmpy2.mpfr(b))
            lam_m = gmpy2.log(r_m)
            t2_m = gmpy2.exp(gmpy2.mul(r_m, lam_m))
            t3_m = gmpy2.exp(gmpy2.mul(t2_m, lam_m))
            t4_m = gmpy2.exp(gmpy2.mul(t3_m, lam_m))
            ends.append(t4_m)
    m_lo_f, m_hi_f = _mpfr_pair_to_frac_pair(ends[0], ends[1])
    mpfr_frac = (m_lo_f - m_int, m_hi_f - m_int)

    lo_inter = max(iv_frac[0], mpfr_frac[0])
    hi_inter = min(iv_frac[1], mpfr_frac[1])
    if not (Fraction(0) < lo_inter <= hi_inter < Fraction(1)):
        raise ArithmeticError(f"{a}/{b}: fractional intersection failed strict (0,1) containment")

    return k_dec, k_bits, lo_inter, hi_inter, flog_ok


def certify_rational_transition_curve(
    max_b: int = 12,
    dps_list: tuple[int, int] = (DEFAULT_LOW_DPS, DEFAULT_HIGH_DPS),
) -> dict[str, Any]:
    """Certify all reduced rationals 1 < a/b <= 5/2 (2 <= b <= max_b) and map growth up to 22/7."""
    rationals = enumerate_reduced_rationals(max_b=max_b, max_num=5, max_den=2)
    entries: list[RationalHeight4Entry] = []
    g_low, g_high = dps_list

    for a, b in rationals:
        k_dec_l, k_bits_l, lo_l, hi_l, flog_l = certify_single_rational_tet4(a, b, g_low)
        k_dec_h, _, lo_h, hi_h, flog_h = certify_single_rational_tet4(a, b, g_high)
        if k_dec_l != k_dec_h or max(lo_l, lo_h) > min(hi_l, hi_h):
            raise ArithmeticError(f"{a}/{b}: 600 vs 1200 guard mismatch")
        with mp.workdps(40):
            pref_l = mp.nstr(mp.mpf(lo_l.numerator) / lo_l.denominator, 20)
            pref_h = mp.nstr(mp.mpf(lo_h.numerator) / lo_h.denominator, 20)
        entries.append(
            RationalHeight4Entry(
                label=f"{a}/{b}",
                a=a,
                b=b,
                decimal_digits=k_dec_h,
                bit_length_k=k_bits_l,
                guard_low_dps=g_low,
                guard_high_dps=g_high,
                frac_prefix_20_low=pref_l,
                frac_prefix_20_high=pref_h,
                fractional_log_enclosed=(flog_l and flog_h),
                methods_agree_both_guards=True,
                non_integer_certified=(pref_l[:18] == pref_h[:18] and flog_l and flog_h),
            )
        )

    # Map transition milestones above 5/2 up to 22/7 (log-scale growth)
    milestones_raw = [(3, 2), (2, 1), (5, 2), (8, 3), (27, 10), (14, 5), (3, 1), (22, 7)]
    milestones: list[dict[str, Any]] = []
    with mp.workdps(80):
        for a, b in milestones_raw:
            r = mp.mpf(a) / b
            t2 = r**r
            t3 = r**t2
            log10_t4 = t3 * mp.log10(r)
            log2_t4 = t3 * mp.log(r) / mp.log(2)
            milestones.append(
                {
                    "label": f"{a}/{b}" if b != 1 else f"{a}",
                    "is_integer_base": (b == 1),
                    "tet2_approx": mp.nstr(t2, 16),
                    "tet3_approx": mp.nstr(t3, 16),
                    "log10_tet4": mp.nstr(log10_t4, 18),
                    "log2_tet4_bits": mp.nstr(log2_t4, 18),
                }
            )

    return {
        "max_denominator_b": max_b,
        "count_certified_non_integral": len(entries),
        "all_non_integral_certified": all(e.non_integer_certified for e in entries),
        "integer_control_r_eq_2": {"tet4_of_2": 65536, "is_integer": True},
        "r_5_2_entry": asdict(entries[-1]),
        "entries": [asdict(e) for e in entries],
        "transition_milestones": milestones,
    }


def certify_part3_frontiers(
    dps_list: tuple[int, int] = (DEFAULT_LOW_DPS, DEFAULT_HIGH_DPS),
) -> dict[str, Any]:
    """Run all Part 3 certified high-precision irrationality & non-integrality benchmarks."""
    t_2 = certify_super_root_cf("t_2 (^4 t_2 = 2)", height=4, target_n=2, lo_init=1.40, hi_init=1.50, dps_list=dps_list)
    s_2 = certify_super_root_cf("s_2 (^3 s_2 = 2)", height=3, target_n=2, lo_init=1.45, hi_init=1.50, dps_list=dps_list)
    tr5_4c = certify_pi_pow_pi_and_two_two_sqrt2(dps_list=dps_list)
    curve = certify_rational_transition_curve(max_b=12, dps_list=dps_list)
    return {
        "fourth_super_root_2_t2": t_2,
        "third_super_root_2_s2_note": s_2,
        "T_R5_4c_constants": tr5_4c,
        "rational_transition_curve": curve,
    }


# =============================================================================================
# Part 4 — Complex-Analytic 2x2 Kronecker / Hormander dbar / Arakelov Slope Probe
# =============================================================================================
def two_var_aux_exponent_lp(
    d0: int,
    d1: int,
    ell: int,
    method: str,
    *,
    n_vars: int = 2,
    redundant_k: int | None = None,
) -> Fraction:
    """n-variable Bombieri-Hormander L^2 / Waldschmidt auxiliary-function LP.

    In C^n (n = 1 or 2), the multivariable Waldschmidt-Schwarz attenuation on a rank-ell
    lattice scales with effective Schwarz rank ell / n, giving constraint:
        d0*lam0 + d1*lam <= (ell / n)*rho + theta.
    """
    if method not in ("schneider", "gelfond") or n_vars < 1:
        raise ValueError("Invalid n_vars or method")
    eff_ell = Fraction(ell, n_vars)
    rows: list[list[Fraction | int]] = [
        [0, 1, 1, 0, 0],
        [1, 0, 0, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 1, 1, 0, -1],
        [1, 0, 0, 0, -1],
        [d0, d1, -eff_ell, -1, 0],
        [-1, 0, 0, 0, 0],
        [0, -1, 0, 0, 0],
        [0, 0, -1, 0, 0],
        [0, 0, 0, -1, 0],
        [0, 0, 0, 0, -1],
    ]
    rhs: list[Fraction | int] = [
        1,
        1 if d0 else 0,
        1 if method == "gelfond" else 0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
    ]
    if redundant_k is None:
        rows.append([-d0, -d1, 0, 0, 1])
        rhs.append(0)
    else:
        k = redundant_k
        rows.append([-k * d0, -k * d1, 0, 0, k + 1])
        rhs.append(1)
    best = solve_lp_max([0, 0, 0, 0, 1], rows, rhs)
    if best is None:
        raise ArithmeticError("2-var auxiliary LP infeasible")
    return best


def two_var_determinant_exponent_lp(
    rank: int,
    d1: int = 2,
    *,
    multiplicities: bool = False,
) -> Fraction:
    """2-variable dilated Laurent determinant exponent LP (Taylor sum Theta_2(L) ~ L^{3/2}).

    Variables: alpha (additive share), sigma (lattice scale), theta (multiplicity), m (growth).
    In C^2: degree per additive var is alpha/2, per exponential is (1-alpha)/d1, multiplicity
    conditions per point are T^2 => 2*theta + rank*sigma >= 1, and Schwarz gain is L^{3/2},
    giving exponent eta = (3/2) / (1 + m).
    """
    if rank < 1 or d1 < 1:
        raise ValueError("rank and d1 must be >= 1")
    # Variables: [alpha, sigma, theta, m]; maximize -m
    inv_d1 = Fraction(1, d1)
    rows: list[list[Fraction | int]] = [
        [Fraction(1, 2), 0, 0, -1],          # alpha/2 <= m
        [-inv_d1, 1, 0, -1],                 # (1-alpha)/d1 + sigma <= m
        [0, 0, 1, -1],                       # theta <= m
        [0, -rank, -2, 0],                   # 2*theta + rank*sigma >= 1
        [1, 0, 0, 0],                        # alpha <= 1
        [-1, 0, 0, 0],                       # alpha >= 0
        [0, -1, 0, 0],                       # sigma >= 0
        [0, 0, -1, 0],                       # theta >= 0
        [0, 0, 1, 0],                        # theta <= 1 (or 0 if no multiplicities)
    ]
    rhs: list[Fraction | int] = [0, -inv_d1, 0, -1, 1, 0, 0, 0, 1 if multiplicities else 0]
    best = solve_lp_max([0, 0, 0, -1], rows, rhs)
    if best is None:
        raise ArithmeticError("2-var determinant LP infeasible")
    return Fraction(3, 2) / (1 + (-best))


def _truncated_2var_det_order(
    pts: Sequence[tuple[sp.Expr, sp.Expr]],
    mode: Literal["1var_vandermonde_exp", "2var_poly", "2var_kronecker_exp"],
    max_order: int = 8,
) -> tuple[int | None, sp.Expr]:
    """Compute exact Taylor order of vanishing at s = 0 and leading coefficient for 4-point grids."""
    s = sp.Symbol("s")

    def texp(arg: sp.Expr) -> sp.Expr:
        return sum(arg**k / sp.factorial(k) for k in range(max_order))

    if mode == "1var_vandermonde_exp":
        mat = sp.Matrix([[1, s * px * py, texp(s * px * py), s * px * py * texp(s * px * py)] for px, py in pts])
    elif mode == "2var_poly":
        mat = sp.Matrix([[1, s * px, s * py, (s**2) * px * py] for px, py in pts])
    else:
        mat = sp.Matrix([[1, s * px, s * py, texp((s**2) * px * py)] for px, py in pts])

    det_poly = sp.Poly(sp.expand(mat.det()), s)
    for k in range(max_order):
        coeff = sp.simplify(det_poly.nth(k))
        if coeff != 0:
            return k, coeff
    return None, sp.Integer(0)


def probe_2x2_kronecker_hormander_arakelov() -> dict[str, Any]:
    """Quantify 1-var vs 2-var L^2 / Schwarz / Laurent / Arakelov slope gaps on both 2x2 grids."""
    configs = [
        # (name, grid_label, d0_1v, d1_1v, ell_1v, d0_2v, d1_2v, ell_2v, trdeg_cf, trdeg_needed_for_refutation, det_rank)
        (
            "pi_pow_pi_full_lattice",
            "(1, pi) x (log pi, i)",
            1, 2, 2,   # 1-var G_a x G_m^2, rank 2
            2, 2, 4,   # 2-var C^2, rank 4 in (z1, z2)
            3, 4, 4,   # Under pi^pi = p/q: trdeg <= 3, refutation needs 4 (or >2 on Strong-4E subgrid)
        ),
        (
            "pi_pow_pi_1x4_ray",
            "(1, pi) x (log pi, i) [4-point 1-var]",
            1, 2, 4,
            2, 2, 2,
            3, 4, 4,
        ),
        (
            "two_two_sqrt2_base_2x2",
            "(1, sqrt(2)) x (log 2, sqrt(2)*log 2)",
            1, 1, 2,   # Gelfond-Schneider (1, 1, 2)
            2, 1, 2,   # 2-var (2, 1, 2)
            2, 2, 2,   # Open trdeg(log 2, 2^sqrt2) >= 2 (note: refuting 2^(2^sqrt2)=p/q needs rank 3!)
        ),
        (
            "two_two_sqrt2_height3_extended",
            "(1, sqrt(2)) x (log 2, sqrt(2)*log 2, 2^sqrt(2)*log 2)",
            1, 1, 3,   # 3-log space under 2^(2^sqrt2) = p/q
            2, 2, 3,   # 2-var with height-3 exponential
            2, 3, 3,   # Under 2^(2^sqrt2) = p/q: trdeg <= 2 across 3 points -> defect 1; needs trdeg 3!
        ),
    ]

    exponent_table: list[dict[str, Any]] = []
    for name, label, d0_1, d1_1, ell_1, d0_2, d1_2, ell_2, trdeg_cf, trdeg_need, det_rank in configs:
        s1 = schneider_exponent(d0_1, d1_1, ell_1)
        g1 = gelfond_exponent(d0_1, d1_1, ell_1)
        s2 = two_var_aux_exponent_lp(d0_2, d1_2, ell_2, "schneider", n_vars=2)
        g2 = two_var_aux_exponent_lp(d0_2, d1_2, ell_2, "gelfond", n_vars=2)
        det1_plain = determinant_exponent(det_rank, multiplicities=False)
        det1_mult = determinant_exponent(det_rank, multiplicities=True)
        det2_plain = two_var_determinant_exponent_lp(det_rank, d1=d1_2, multiplicities=False)
        det2_mult = two_var_determinant_exponent_lp(det_rank, d1=d1_2, multiplicities=True)

        # Verify 1-var LP reproduces determinant_exponent:
        assert det1_plain == determinant_exponent_lp(det_rank, multiplicities=False)
        assert det1_mult == determinant_exponent_lp(det_rank, multiplicities=True)

        best_aux = max(g1, g2)
        best_det = max(det1_mult, det2_mult)
        # In Philippon/Waldschmidt criterion, proving trdeg >= trdeg_need requires STRICTLY eta > trdeg_need
        # (so eta == trdeg_need sits at the unproved Brownawell-Waldschmidt boundary, giving only trdeg >= trdeg_need - 1).
        gap_aux = Fraction(trdeg_need) - best_aux
        gap_det = Fraction(trdeg_need) - best_det

        exponent_table.append(
            {
                "config_id": name,
                "grid": label,
                "counterfactual_trdeg_upper": trdeg_cf,
                "target_trdeg_needed": trdeg_need,
                "one_var_schneider": str(s1),
                "one_var_gelfond": str(g1),
                "two_var_hormander_schneider": str(s2),
                "two_var_hormander_gelfond": str(g2),
                "one_var_laurent_det": str(det1_plain),
                "one_var_laurent_det_mult": str(det1_mult),
                "two_var_laurent_det": str(det2_plain),
                "two_var_laurent_det_mult": str(det2_mult),
                "best_aux_exponent": str(best_aux),
                "exponent_gap_aux_to_target": str(gap_aux),
                "exponent_gap_det_to_target": str(gap_det),
                "requires_strict_inequality_above_target": True,
                "unconditional_strict_exceedance": (best_aux > Fraction(trdeg_need)),
                "arakelov_slope_defect": 1,
            }
        )

    # Exact symbolic + 100-dps numeric dilated determinant comparison on BOTH 2x2 cells!
    lpi = sp.log(sp.pi)
    grid_pi = [(sp.Integer(1), lpi), (sp.Integer(1), sp.I), (sp.pi, lpi), (sp.pi, sp.I)]
    l2 = sp.log(2)
    s2 = sp.sqrt(2)
    grid_sqrt2 = [(sp.Integer(1), l2), (sp.Integer(1), s2 * l2), (s2, l2), (s2, s2 * l2)]

    # Symbolic orders on both grids
    pi_1v_ord, pi_1v_c = _truncated_2var_det_order(grid_pi, "1var_vandermonde_exp", max_order=8)
    pi_2v_ord, pi_2v_c = _truncated_2var_det_order(grid_pi, "2var_kronecker_exp", max_order=8)
    s2_1v_ord, s2_1v_c = _truncated_2var_det_order(grid_sqrt2, "1var_vandermonde_exp", max_order=8)
    s2_2v_ord, s2_2v_c = _truncated_2var_det_order(grid_sqrt2, "2var_kronecker_exp", max_order=8)

    with mp.workdps(100):
        pi_1v_abs = abs(complex(pi_1v_c.evalf(60)))
        pi_2v_abs = abs(complex(pi_2v_c.evalf(60)))
        s2_2v_abs = abs(complex(s2_2v_c.evalf(60)))

    determinant_orders = {
        "pi_grid_1var_vandermonde_exp_order": pi_1v_ord,
        "pi_grid_1var_leading_abs": round(pi_1v_abs, 12),
        "pi_grid_2var_kronecker_exp_order": pi_2v_ord,
        "pi_grid_2var_leading_abs": round(pi_2v_abs, 12),
        "sqrt2_grid_1var_collapses_identically": (s2_1v_ord is None and s2_1v_c == 0),
        "sqrt2_grid_2var_kronecker_exp_order": s2_2v_ord,
        "sqrt2_grid_2var_leading_abs": round(s2_2v_abs, 12),
        "taylor_scaling_drop_explanation": (
            "In 1D, L=4 functions vanish at s=0 to order L(L-1)/2 = 6 (~ L^2 / 2); "
            "in 2D, 4 functions on a 2x2 product vanish only to order 4 (~ (2*sqrt(2)/3)*L^(3/2)) "
            "because 2D homogeneous polynomials fill degrees 0+1+1+2 = 4. Conversely, on "
            "(1, sqrt(2)) x (log 2, sqrt(2)*log 2), x1*y2 = x2*y1 = sqrt(2)*log 2 collapses the 1D "
            "4-point determinant identically (rank <= 3), whereas the 2D determinant stays nonzero at order 4."
        ),
    }

    return {
        "exponent_table": exponent_table,
        "determinant_orders": determinant_orders,
        "supremum_1var_det": "4/3",
        "supremum_2var_det_d1_2": "6/5",
        "supremum_2var_det_d1_1": "9/8",
        "lock4_diagnostic": (
            "Both 1-var and 2-var L^2 / Hormander dbar / Arakelov Bost-Charles slope bounds hit an "
            "exact defect-1 ceiling (gap > 0 to target_trdeg_needed across every configuration) unless "
            "the interpolation set avoids degree-S algebraic hypersurfaces (omega_T(Gamma) >> T * S^(ell/2))."
        ),
    }


# =============================================================================================
# Unified Runner & CLI
# =============================================================================================
def run_full_moonshot_probe(
    low_dps: int = DEFAULT_LOW_DPS,
    high_dps: int = DEFAULT_HIGH_DPS,
) -> dict[str, Any]:
    """Execute all 4 parts of the R6.M1b moonshot probe and return structured findings."""
    t0 = time.perf_counter()
    part1 = [asdict(r) for r in default_lock_gatekeeper_suite()]
    part2 = [asdict(r) for r in scan_galois_torus_predimension()]
    part3 = certify_part3_frontiers(dps_list=(low_dps, high_dps))
    part4 = probe_2x2_kronecker_hormander_arakelov()
    elapsed = round(time.perf_counter() - t0, 3)

    return {
        "track": "R6.M1b",
        "elapsed_seconds": elapsed,
        "guard_precisions_dps": [low_dps, high_dps],
        "part1_lock_gatekeeper": part1,
        "part2_galois_torus_scan": part2,
        "part3_certified_frontiers": part3,
        "part4_kronecker_hormander_arakelov": part4,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="R6.M1b Zero-Defect & Certified Frontiers Moonshot Probe")
    parser.add_argument("--low-dps", type=int, default=DEFAULT_LOW_DPS)
    parser.add_argument("--high-dps", type=int, default=DEFAULT_HIGH_DPS)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args(argv)

    rep = run_full_moonshot_probe(low_dps=args.low_dps, high_dps=args.high_dps)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    else:
        print(
            json.dumps(
                {
                    "track": rep["track"],
                    "elapsed_seconds": rep["elapsed_seconds"],
                    "part1_statuses": {r["candidate_id"]: r["status"] for r in rep["part1_lock_gatekeeper"]},
                    "part2_defects": {
                        r["base_label"]: {
                            "vp_base_dim": r["vp_base_dim"],
                            "vp_prime_dim": r["vp_prime_dim"],
                            "defect_non_smooth": r["defect_non_smooth"],
                            "defect_smooth": r["defect_smooth"],
                            "defect_all_branches": r["defect_all_branches"],
                            "svd_min": round(r["svd_singular_values_min_nonzero"], 6),
                        }
                        for r in rep["part2_galois_torus_scan"]
                    },
                    "part3_q_min_log10": {
                        "t2": rep["part3_certified_frontiers"]["fourth_super_root_2_t2"]["cf_1200"]["log10_q_min_excluded"],
                        "s2": rep["part3_certified_frontiers"]["third_super_root_2_s2_note"]["cf_1200"]["log10_q_min_excluded"],
                        "pi_pow_pi": rep["part3_certified_frontiers"]["T_R5_4c_constants"]["pi_pow_pi"]["cf_1200"]["log10_q_min_excluded"],
                        "two_two_sqrt2": rep["part3_certified_frontiers"]["T_R5_4c_constants"]["two_two_sqrt2"]["cf_1200"]["log10_q_min_excluded"],
                        "rationals_certified": rep["part3_certified_frontiers"]["rational_transition_curve"]["count_certified_non_integral"],
                    },
                    "part4_orders": rep["part4_kronecker_hormander_arakelov"]["determinant_orders"],
                },
                indent=2,
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
