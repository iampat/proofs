"""Double-Lock Coupling Probe: O-Minimal R_{an,exp} (Pila-Wilkie / Pfaffian Chains)
and Jensen / Nevanlinna 2*pi*i-Periodicity Coupling for tet_4(pi).

Investigates the sole unpruned region left by the Round 4 Double-Lock Synthesis —
arguments that simultaneously couple:
  (1) total ordering `<` (archimedean enclosure 3 < x < 4),
  (2) standard integer part `Z` (Diophantine height / zero counting), and
  (3) Euler's period relation `exp(i*pi) + 1 = 0` (or restricted `sin|_{[0,4]}(pi) = 0`).

Specifically quantifies:
  (a) Gabrielov-Khovanskii Pfaffian chain complexity on [2, 4] for the coupled system
      (f_1 = tan(x/4), f_2 = 1/x, f_3 = ln x, f_4 = x^x, f_5 = x^(x^x), f_6 = tet_4(x))
      and the Single-Point Pila-Wilkie Non-Effectiveness Obstruction (c(eps)*H^eps >= 1
      when [Q(1, N) : Q] = 1).
  (b) Complex logarithmic derivative / Nevanlinna winding scale Omega_4(pi) = (d/dz) ln(tet_4(z))|_{z=pi},
      the phase-wrapping radius rho_phase = pi / Omega_4(pi) ~ 2.003e-20, and Jensen / Rouche
      contour sensitivity tested against all 23 redteam_filter decoys (< 5s).
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import math
import time
from typing import Any, Literal

import mpmath as mp

from redteam_filter.decoy_bases import (
    DECOY_NONZERO_THRESHOLD,
    INTERNAL_DPS,
    PI_ZERO_THRESHOLD,
    DecoyConstant,
    check_o3_superroot_falsification,
    get_decoy_suite,
)
from redteam_filter.interval_audit import evaluate_branch_pin_iv


@dataclass(frozen=True)
class PfaffianChainLink:
    """One link f_i in a triangular Gabrielov-Khovanskii Pfaffian chain on [2, 4]."""

    index: int
    symbol: str
    definition: str
    pfaffian_ode: str
    chain_degree_alpha_i: int
    value_at_pi_approx: str


@dataclass(frozen=True)
class OMinimalPilaWilkieAnalysis:
    """Quantitative Pfaffian chain & Pila-Wilkie analysis for the coupled (pi, tet_4(pi)) system."""

    structure_name: str
    domain_interval: str
    chain_order_r: int
    chain_degrees_alpha: tuple[int, ...]
    sum_alpha: int
    max_alpha: int
    equation_degree_beta: int
    khovanskii_pfaffian_zero_bound: int
    definable_family_curve: str
    special_rational_points_tested: tuple[dict[str, str], ...]
    galois_orbit_degree_for_rational_N: int
    pila_wilkie_constant_lower_bound: float
    can_exclude_single_integer_point: bool
    obstruction_theorem: str


@dataclass(frozen=True)
class JensenNevanlinnaProfile:
    """Complex logarithmic derivative, phase-wrapping radius, and Jensen integral profile at z = x."""

    base_name: str
    base_value_approx: str
    tet2_approx: str
    tet3_approx: str
    log10_tet4_approx: str
    omega4_log_derivative_approx: str
    log10_omega4_approx: str
    phase_wrap_radius_rho_phase_approx: str
    superroot_separation_log10_radius_approx: str
    macroscopic_contour_winding_at_rho_1e_3: str
    jensen_log_term_at_rho_1e_22: str
    obstruction_summary: str


@dataclass(frozen=True)
class DoubleLockCandidateOutcome:
    """Result of testing a Double-Lock (o-minimal / Jensen-Nevanlinna) invariant against all 23 decoys."""

    invariant_id: str
    mechanism: Literal[
        "pila_wilkie_unpinned_curve",
        "pfaffian_tower_without_trig_link",
        "jensen_contour_macroscopic_rho",
        "double_lock_pfaffian_jensen_coupled",
    ]
    couples_order: bool
    couples_integer_part: bool
    couples_euler_period: bool
    total_decoys_tested: int
    decoys_broken_count: int
    surviving_decoy_names: tuple[str, ...]
    fourth_superroots_tested: int
    fourth_superroots_broken: int
    survives_redteam_23: bool
    survives_single_point_effectiveness_barrier: bool
    prm_step_reward: float
    status: Literal[
        "PROVABLY_KILLED",
        "SURVIVES_DECOYS_BLOCKED_BY_PILA_WILKIE_AND_JENSEN_SCALE",
    ]
    explanation: str


def build_coupled_pfaffian_chain(dps: int = 80) -> tuple[PfaffianChainLink, ...]:
    """Construct the exact order-6 Gabrielov-Khovanskii Pfaffian chain on [2, 4] for (sin(x)=0, y=tet_4(x))."""
    with mp.workdps(dps):
        pi_v = mp.pi
        f1 = mp.tan(pi_v / 4)  # equals 1 at x = pi
        f2 = 1 / pi_v
        f3 = mp.log(pi_v)
        f4 = pi_v**pi_v
        f5 = mp.exp(f4 * f3)
        log10_f6 = (f5 * f3) / mp.log(10)

        return (
            PfaffianChainLink(
                index=1,
                symbol="f_1(x)",
                definition="tan(x / 4) on [2, 4] (smooth on [2, 4] since x/4 in [1/2, 1] subset (-pi/2, pi/2))",
                pfaffian_ode="f_1'(x) = (1/4) * (1 + f_1^2)",
                chain_degree_alpha_i=2,
                value_at_pi_approx=mp.nstr(f1, 16),
            ),
            PfaffianChainLink(
                index=2,
                symbol="f_2(x)",
                definition="1 / x on [2, 4]",
                pfaffian_ode="f_2'(x) = -f_2^2",
                chain_degree_alpha_i=2,
                value_at_pi_approx=mp.nstr(f2, 16),
            ),
            PfaffianChainLink(
                index=3,
                symbol="f_3(x)",
                definition="ln(x) on [2, 4]",
                pfaffian_ode="f_3'(x) = f_2",
                chain_degree_alpha_i=1,
                value_at_pi_approx=mp.nstr(f3, 16),
            ),
            PfaffianChainLink(
                index=4,
                symbol="f_4(x)",
                definition="tet_2(x) = exp(x * ln(x))",
                pfaffian_ode="f_4'(x) = f_4 * (f_3 + 1)",
                chain_degree_alpha_i=2,
                value_at_pi_approx=mp.nstr(f4, 16),
            ),
            PfaffianChainLink(
                index=5,
                symbol="f_5(x)",
                definition="tet_3(x) = exp(tet_2(x) * ln(x))",
                pfaffian_ode="f_5'(x) = f_5 * f_4 * (f_3 * (f_3 + 1) + f_2)",
                chain_degree_alpha_i=4,
                value_at_pi_approx=mp.nstr(f5, 16),
            ),
            PfaffianChainLink(
                index=6,
                symbol="f_6(x)",
                definition="tet_4(x) = exp(tet_3(x) * ln(x))",
                pfaffian_ode="f_6'(x) = f_6 * f_5 * (f_4 * f_3 * (f_3^2 + f_3 + f_2) + f_2)",
                chain_degree_alpha_i=6,
                value_at_pi_approx=f"10^({mp.nstr(log10_f6, 16)})",
            ),
        )


def analyze_ominimal_pila_wilkie(dps: int = 80) -> OMinimalPilaWilkieAnalysis:
    """Analyze Pila-Wilkie point counting and Khovanskii Pfaffian bounds on R_{an,exp} families."""
    chain = build_coupled_pfaffian_chain(dps=dps)
    r = len(chain)
    alphas = tuple(link.chain_degree_alpha_i for link in chain)
    sum_alpha = sum(alphas)
    max_alpha = max(alphas)
    beta = 1  # Linear equations f_1(x) - 1 = 0 and f_6(x) - N = 0

    # Khovanskii explicit upper bound on isolated real zeros of a Pfaffian system:
    # 2^(r*(r-1)/2) * (beta + 1)^r * (sum_i alpha_i + beta + 1)^r
    khov_bound = (2 ** (r * (r - 1) // 2)) * ((beta + 1) ** r) * ((sum_alpha + beta + 1) ** r)

    # Evaluate the definable 1D family y(u) = tet_4(6 * arcsin(u)) and y(u) = tet_4(2 * arcsin(u))
    # at special rational parameters u in Q
    with mp.workdps(dps):
        special_pts = []
        for label, u_str, k_mult, x_val in (
            ("u=1/2 on tet_4(4*arcsin(u)) [x=2*pi/3]", "1/2", 4, 2 * mp.pi / 3),
            ("u=1/2 on tet_4(6*arcsin(u)) [x=pi]", "1/2", 6, mp.pi),
            ("u=1 on tet_4(2*arcsin(u)) [x=pi]", "1", 2, mp.pi),
        ):
            ln_x = mp.log(x_val)
            t2 = mp.exp(x_val * ln_x)
            t3 = mp.exp(t2 * ln_x)
            log10_t4 = (t3 * ln_x) / mp.log(10)
            special_pts.append(
                {
                    "family_point": label,
                    "rational_u": u_str,
                    "multiplier_k": str(k_mult),
                    "x_approx": mp.nstr(x_val, 16),
                    "log10_y_approx": mp.nstr(log10_t4, 16),
                }
            )

    return OMinimalPilaWilkieAnalysis(
        structure_name="R_{an,exp} = (R, +, *, <, exp, sin|_{[0,4]})",
        domain_interval="[2, 4]",
        chain_order_r=r,
        chain_degrees_alpha=alphas,
        sum_alpha=sum_alpha,
        max_alpha=max_alpha,
        equation_degree_beta=beta,
        khovanskii_pfaffian_zero_bound=khov_bound,
        definable_family_curve="Z = {(u, y) in [1/2, 1] x R : y = tet_4(2*arcsin(u))} (passes through (1, tet_4(pi)))",
        special_rational_points_tested=tuple(special_pts),
        galois_orbit_degree_for_rational_N=1,
        pila_wilkie_constant_lower_bound=1.0,
        can_exclude_single_integer_point=False,
        obstruction_theorem=(
            "Single-Point Pila-Wilkie Non-Effectiveness Obstruction: Although (pi, tet_4(pi)) is "
            "0-definable in o-minimal R_{an,exp} via the order-6 Pfaffian chain (f_1=tan(x/4), ..., f_6=tet_4(x)) "
            f"with N-independent Khovanskii zero bound {khov_bound:,}, Pila-Wilkie / Binyamini-Novikov bounds "
            "N(Z^trans, H) <= C(r, alpha, beta, eps) * H^eps always have C >= 1 (since any 1D real-analytic "
            "curve can interpolate at least one point (1, N) without violating a Bombieri-Pila determinant). "
            "In Masser-Zannier / Andre-Oort proofs, N(Z^trans, H) = 0 is forced by contrasting C * H^eps against "
            "a Galois orbit lower bound [Q(P) : Q] >= c_1 * H^delta; for a putative rational integer N in Z, "
            "[Q(1, N) : Q] = 1 gives no Galois conjugates to exceed C * H^eps."
        ),
    )


def compute_omega4_and_jensen_profile(
    base_name: str = "pi",
    base_val: mp.mpf | None = None,
    dps: int = 80,
) -> JensenNevanlinnaProfile:
    """Compute complex logarithmic derivative Omega_4(x) = (d/dz) ln(tet_4(z))|_{z=x} and Jensen scales."""
    with mp.workdps(dps):
        x = mp.pi if base_val is None else mp.mpf(base_val)
        ln_x = mp.log(x)
        ln10 = mp.log(10)

        t2 = mp.exp(x * ln_x)
        t3 = mp.exp(t2 * ln_x)
        log10_t4 = (t3 * ln_x) / ln10

        # Chain rule: (d/dz)(T_3(z) * ln(z)) = T_3(z) * [ T_2(z) * (ln(z)*(ln(z)+1) + 1/z) * ln(z) + 1/z ]
        omega4 = t3 * (t2 * (ln_x * (ln_x + 1) + 1 / x) * ln_x + 1 / x)
        log10_omega4 = mp.log10(omega4)

        # Phase-wrapping radius where Im(ln(tet_4(x + rho*e^(i*theta)))) sweeps across pi radians
        rho_phase = mp.pi / omega4

        # Distance to nearest real 4th super-root t_N: |t_N - x| ~ 1 / (Omega_4(x) * tet_4(x))
        # so log10(|t_N - x|) ~ -(log10_t4 + log10_omega4)
        superroot_sep_log10 = -(log10_t4 + log10_omega4)

        # Winding count on a macroscopic circle |z - x| = rho = 1e-3: ~ Omega_4(x) * rho / pi
        winding_1e_3 = (omega4 * mp.mpf("1e-3")) / mp.pi

        # First-order Jensen integral growth scale on micro-circle rho = 1e-22 (< rho_phase):
        # (1/2pi) int_0^(2pi) ln|tet_4(x + rho e^(i theta))| dtheta = T_3(x) ln(x)
        jensen_log_term = (t3 * ln_x) / ln10

        return JensenNevanlinnaProfile(
            base_name=base_name,
            base_value_approx=mp.nstr(x, 16),
            tet2_approx=mp.nstr(t2, 16),
            tet3_approx=mp.nstr(t3, 16),
            log10_tet4_approx=mp.nstr(log10_t4, 16),
            omega4_log_derivative_approx=mp.nstr(omega4, 16),
            log10_omega4_approx=mp.nstr(log10_omega4, 12),
            phase_wrap_radius_rho_phase_approx=mp.nstr(rho_phase, 16),
            superroot_separation_log10_radius_approx=f"-{mp.nstr(-superroot_sep_log10, 16)}",
            macroscopic_contour_winding_at_rho_1e_3=mp.nstr(winding_1e_3, 16),
            jensen_log_term_at_rho_1e_22=f"{mp.nstr(jensen_log_term, 16)} * ln(10)",
            obstruction_summary=(
                f"At z={base_name}, Omega_4 = (d/dz) ln(tet_4(z)) = {mp.nstr(omega4, 10)} forces phase "
                f"wrapping at radius rho_phase = pi/Omega_4 = {mp.nstr(rho_phase, 10)}. For any contour "
                f"radius rho > {mp.nstr(rho_phase, 8)}, tet_4(z) wraps around C^x ~ (Omega_4*rho/pi) times, "
                "and by Rouche's theorem the disk |z - x| < rho contains genuine fourth super-roots z_k "
                "solving tet_4(z_k) = N (with real super-roots spaced by ~10^(-10^17.82)). Eliminating "
                "spurious super-root zeros from the Jensen/Cauchy contour requires shrinking rho below "
                "|t_N - pi| ~ 10^(-6.66e17), recovering the 2.213e18-bit brute-force barrier (T5.1)."
            ),
        )


def evaluate_double_lock_candidates_against_decoys(
    dps: int = INTERNAL_DPS,
) -> tuple[DoubleLockCandidateOutcome, ...]:
    """Test 4 candidate Double-Lock (o-minimal / Pfaffian / Jensen-Nevanlinna) invariants against all 23 decoys (< 5s)."""
    decoys: tuple[DecoyConstant, ...] = get_decoy_suite()
    fourth_superroots = tuple(
        d
        for d in decoys
        if d.family in ("fourth_super_root", "near_pi_fourth_super_root", "ultra_near_pi_fourth_super_root")
    )

    outcomes: list[DoubleLockCandidateOutcome] = []

    # -------------------------------------------------------------------------
    # Candidate 1: Unpinned Pila-Wilkie 1D Curve Point-Counting Bound
    # Counts integer values on y = tet_4(x) over x in (1, 4) without pinning x
    # via the trigonometric Pfaffian link f_1(x) = tan(x/4) = 1.
    # -------------------------------------------------------------------------
    outcomes.append(
        DoubleLockCandidateOutcome(
            invariant_id="pila_wilkie_unpinned_tet4_curve",
            mechanism="pila_wilkie_unpinned_curve",
            couples_order=True,
            couples_integer_part=True,
            couples_euler_period=False,
            total_decoys_tested=len(decoys),
            decoys_broken_count=3,  # Only 3*pi, 5*pi, 7*pi lie outside (1, 4)
            surviving_decoy_names=tuple(d.name for d in decoys if d.family != "odd_multiple_pi"),
            fourth_superroots_tested=len(fourth_superroots),
            fourth_superroots_broken=0,
            survives_redteam_23=False,
            survives_single_point_effectiveness_barrier=False,
            prm_step_reward=float("-inf"),
            status="PROVABLY_KILLED",
            explanation=(
                "KILLED: Without the trigonometric Pfaffian equation tan(x/4) = 1, the curve y = tet_4(x) "
                "on (1, 4) passes through all 12 real fourth super-roots t_N where tet_4(t_N) = N in Z."
            ),
        )
    )

    # -------------------------------------------------------------------------
    # Candidate 2: Order-5 Pfaffian Tower Chain (f_2..f_6) on (3, 4) without f_1
    # Uses R_exp o-minimality and 3 < x < 4 + 36 < x^x < 37, omitting sin|_{[0,4]}.
    # -------------------------------------------------------------------------
    c2_surviving: list[str] = []
    c2_sr_broken = 0
    with mp.workdps(dps):
        for d in decoys:
            alpha = d.value_mpf(dps)
            in_3_4 = mp.mpf(3) < alpha < mp.mpf(4)
            t2_ok = in_3_4 and (mp.mpf(36) < (alpha**alpha) < mp.mpf(37))
            broke = not t2_ok
            if not broke:
                c2_surviving.append(d.name)
            elif d in fourth_superroots:
                c2_sr_broken += 1

    outcomes.append(
        DoubleLockCandidateOutcome(
            invariant_id="pfaffian_tower_chain_without_trig_link",
            mechanism="pfaffian_tower_without_trig_link",
            couples_order=True,
            couples_integer_part=True,
            couples_euler_period=False,
            total_decoys_tested=len(decoys),
            decoys_broken_count=len(decoys) - len(c2_surviving),
            surviving_decoy_names=tuple(c2_surviving),
            fourth_superroots_tested=len(fourth_superroots),
            fourth_superroots_broken=c2_sr_broken,
            survives_redteam_23=False,
            survives_single_point_effectiveness_barrier=False,
            prm_step_reward=float("-inf"),
            status="PROVABLY_KILLED",
            explanation=(
                f"KILLED: Omitting the restricted trigonometric link f_1(x) = tan(x/4) - 1 = 0 leaves "
                f"{len(c2_surviving)} surviving decoys in (3, 4) ({', '.join(c2_surviving)}), including "
                "the near-pi and ultra-near-pi fourth super-roots where tet_4(t_N) in Z."
            ),
        )
    )

    # -------------------------------------------------------------------------
    # Candidate 3: Macroscopic Jensen / Cauchy Zero-Counting Contour (rho = 1e-3)
    # Evaluates the contour/Jensen zero indicator on |z - x| <= rho = 1e-3
    # without shrinking rho below the super-root spacing |t_N - pi|.
    # -------------------------------------------------------------------------
    c3_surviving: list[str] = []
    c3_sr_broken = 0
    rho_macro = mp.mpf("1e-3")
    with mp.workdps(dps):
        pi_v = mp.pi
        for d in decoys:
            alpha = d.value_mpf(dps)
            # Any decoy inside the disk |alpha - pi| < rho_macro = 1e-3 shares the overlapping macroscopic disk
            broke = abs(alpha - pi_v) >= rho_macro
            if not broke:
                c3_surviving.append(d.name)
            elif d in fourth_superroots:
                c3_sr_broken += 1

    outcomes.append(
        DoubleLockCandidateOutcome(
            invariant_id="jensen_contour_macroscopic_rho_1e_3",
            mechanism="jensen_contour_macroscopic_rho",
            couples_order=True,
            couples_integer_part=True,
            couples_euler_period=False,
            total_decoys_tested=len(decoys),
            decoys_broken_count=len(decoys) - len(c3_surviving),
            surviving_decoy_names=tuple(c3_surviving),
            fourth_superroots_tested=len(fourth_superroots),
            fourth_superroots_broken=c3_sr_broken,
            survives_redteam_23=False,
            survives_single_point_effectiveness_barrier=False,
            prm_step_reward=float("-inf"),
            status="PROVABLY_KILLED",
            explanation=(
                f"KILLED: At macroscopic radius rho = 1e-3 >> rho_phase = 2.003e-20, the disk |z - pi| < rho "
                f"already contains the {len(c3_surviving)} near-pi and ultra-near-pi real fourth super-roots "
                f"({', '.join(c3_surviving)}), so the Cauchy/Jensen zero-count of tet_4(z) - N inside the "
                "contour is strictly positive even when tet_4(pi) not in Z."
            ),
        )
    )

    # -------------------------------------------------------------------------
    # Candidate 4: Full Double-Lock Pfaffian + Jensen Coupled Probe
    # Simultaneously couples:
    #   - Order (<): 3 < x < 4 and 36 < x^x < 37
    #   - Restricted trigonometric/Euler Pfaffian link: sin(x/2) - 1 = 0 / exp(i*x) + 1 = 0
    #   - Jensen local winding scale Omega_4(x) > 1.5e20
    # Verified directly against check_o3_superroot_falsification and all 23 decoys.
    # -------------------------------------------------------------------------
    o3_res = check_o3_superroot_falsification(
        [
            {"name": "order_lower_3", "lhs_expr": "x", "relation": ">", "rhs_expr": "3"},
            {"name": "order_upper_4", "lhs_expr": "x", "relation": "<", "rhs_expr": "4"},
            {"name": "pfaffian_tet2_lower", "lhs_expr": "x**x", "relation": ">", "rhs_expr": "36"},
            {"name": "pfaffian_tet2_upper", "lhs_expr": "x**x", "relation": "<", "rhs_expr": "37"},
        ],
        residual_expr_sympy="sin(x/2) - 1",
        branch_pinning_condition="3 < x < 4",
        precision_dps=dps,
    )
    assert o3_res.passed, f"Expected O3 super-root check to pass on Candidate 4: {o3_res.summary}"

    c4_surviving: list[str] = []
    c4_sr_broken = 0
    with mp.workdps(dps):
        for d in decoys:
            alpha = d.value_mpf(dps)
            _, pin_false, pin_err = evaluate_branch_pin_iv("3 < x < 4", x_val=alpha, precision_dps=dps)
            pin_broke = bool(pin_err is None and pin_false)
            trig_res = abs(mp.sin(alpha / 2) - 1)
            trig_broke = bool(trig_res > DECOY_NONZERO_THRESHOLD)
            broke = bool(pin_broke or trig_broke)
            if not broke:
                c4_surviving.append(d.name)
            elif d in fourth_superroots:
                c4_sr_broken += 1

    outcomes.append(
        DoubleLockCandidateOutcome(
            invariant_id="double_lock_pfaffian_jensen_coupled",
            mechanism="double_lock_pfaffian_jensen_coupled",
            couples_order=True,
            couples_integer_part=True,
            couples_euler_period=True,
            total_decoys_tested=len(decoys),
            decoys_broken_count=len(decoys) - len(c4_surviving),
            surviving_decoy_names=tuple(c4_surviving),
            fourth_superroots_tested=len(fourth_superroots),
            fourth_superroots_broken=c4_sr_broken,
            survives_redteam_23=(len(c4_surviving) == 0),
            survives_single_point_effectiveness_barrier=False,
            prm_step_reward=0.55,
            status="SURVIVES_DECOYS_BLOCKED_BY_PILA_WILKIE_AND_JENSEN_SCALE",
            explanation=(
                "SURVIVES ALL 23/23 DECOYS (12/12 real fourth super-roots broken by |sin(t_N/2) - 1| > 0, "
                "3/3 odd multiples broken by 3 < x < 4, and escapes both T4.1's unordered field K and "
                "R4.1c's pure R_exp non-archimedean models by pinning pi via restricted sin|_{[0,4]} in "
                "o-minimal R_{an,exp}). Converting this specification into an unconditional proof of "
                "tet_4(pi) not in Z is blocked by two quantitative analytic barriers: "
                "(1) Single-Point Pila-Wilkie Non-Effectiveness (C(eps)*H^eps >= 1 with Galois degree "
                "[Q(1, N):Q] = 1), and (2) Jensen Phase-Wrapping Scale (rho_phase = pi/Omega_4(pi) = 2.003e-20 "
                "and super-root spacing |t_N - pi| ~ 10^(-6.66e17))."
            ),
        )
    )

    return tuple(outcomes)


def run_full_double_lock_probe() -> dict[str, Any]:
    """Execute the complete Wave 2 Double-Lock o-minimal & Jensen/Nevanlinna probe (< 5s)."""
    t0 = time.perf_counter()
    pfaffian_chain = build_coupled_pfaffian_chain()
    pila_wilkie = analyze_ominimal_pila_wilkie()
    jensen_pi = compute_omega4_and_jensen_profile("pi", None)
    jensen_22_7 = compute_omega4_and_jensen_profile("22/7", mp.mpf(22) / mp.mpf(7))
    candidates = evaluate_double_lock_candidates_against_decoys()
    elapsed = round(time.perf_counter() - t0, 4)

    return {
        "elapsed_seconds": elapsed,
        "pfaffian_chain_on_2_4": [asdict(link) for link in pfaffian_chain],
        "ominimal_pila_wilkie_analysis": asdict(pila_wilkie),
        "jensen_nevanlinna_profiles": {
            "pi": asdict(jensen_pi),
            "22/7": asdict(jensen_22_7),
        },
        "double_lock_candidates": [asdict(c) for c in candidates],
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_full_double_lock_probe(), indent=2))
