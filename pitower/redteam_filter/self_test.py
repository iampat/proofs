"""Mandatory PiTower Redteam Self-Test (Round 1 + Round 2 Legacy + Round 3 O3 Hardened Gatekeeper).

Runnable via:
    /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python -m redteam_filter.self_test

Verifies:
  (a) Planted broken proof omitting exp(i*pi) = -1 -> REJECTED_MISSING_PI_IDENTITY.
  (b) Legacy Round 2 archive (rung=7) invoking exp(i*x) + 1 = 0 WITHOUT branch pinning
      3 < x < 4 -> caught on 3*pi / 5*pi / 7*pi as REJECTED_AMBIGUOUS_PERIOD_BRANCH.
  (c) Valid Round 2 Euler-pinned (exp(I*x) + 1 = 0 + branch_pinning_condition="3 < x < 4")
      sandboxed kernel candidate (2000 dps) AND Round 1 Euler-anchored witness -> REDTEAM_PASSED.
  (d) prove_tet3_nonint rigorously certifies both tet2(pi) and tet3(pi) are non-integers at 500 dps.
  (e) Round 3 O3 discipline (rung=9 and round=3): periodic identity exp(I*x) + 1 = 0 WITHOUT
      branch_pinning_condition is ACCEPTED as REDTEAM_PASSED (odd-multiple (2k+1)*pi rejection retired).
  (f) Round 3 genuine O3 true-negative fourth super-roots t_N in (1, 3) and (3, 4):
      check_o3_superroot_falsification catches arguments/inequalities that survive on t_N in (3, 4),
      and evaluate_candidate rejects Round 3 candidates lacking an exact pi-identity on t_N in (3, 4).
"""

from __future__ import annotations

import sys

from contracts.schemas import (
    CandidateRecord,
    FitnessMetrics,
    InequalityCheckSpec,
    PiIdentitySpec,
)
from redteam_filter.decoy_bases import check_o3_superroot_falsification
from redteam_filter.gatekeeper import evaluate_candidate
from redteam_filter.prove_tet3_nonint import prove_tet2_and_tet3_nonint


def build_planted_broken_candidate() -> CandidateRecord:
    """Deliberately broken proof claiming tet4(pi) not in Z without using exp(i*pi) = -1."""
    return CandidateRecord(
        candidate_id="selftest_planted_broken_no_euler",
        rung=4,
        track="B_algebraic_independence",
        target="tet4_pi",
        title="Planted Broken Proof: Generic Transcendence Argument (Omits exp(i*pi)=-1)",
        hypothesis_statement="Every transcendental real base alpha > 1 satisfies tetration(alpha, 4) not in Z.",
        counter_assumption="tetration(pi, 4) = N in Z (tetration(pi, 3)*ln(pi) = ln(N)).",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=False,
            identity_name="none",
            analytic_expression="none (uses only transcendence of pi)",
            residual_expr_sympy="",
            role_in_proof="None — claims transcendence alone rules out integer tetration.",
            required_for_validity=False,
        ),
        fitness=FitnessMetrics(
            margin=-0.5,
            log_analytic_upper_bound=-1.5,
            log_integrality_lower_bound=-1.0,
            non_vanishing_certificate="synthetic_selftest",
        ),
        proof_sketch_steps=[
            "Assume pi is transcendental and tetration(pi, 4) = N in Z.",
            "Attempt to derive contradiction without invoking Euler's identity exp(i*pi) = -1.",
        ],
        inequalities=[
            InequalityCheckSpec(
                name="tet3_positive",
                lhs_expr="tet3",
                rhs_expr="0",
                relation=">",
            )
        ],
        decoy_test_hook={
            "claim_type": "non_integer_tet4",
            "uses_only_transcendence": True,
            "step_depends_on_euler_period": False,
        },
    )


def build_valid_euler_anchored_candidate() -> CandidateRecord:
    """Valid Euler-identity-anchored candidate with 500-digit auditable inequalities."""
    return CandidateRecord(
        candidate_id="selftest_valid_euler_anchored",
        rung=1,
        track="A_auxiliary_squeeze",
        target="tet4_pi",
        title="Euler-Identity Anchored Reduction Calibration Witness",
        hypothesis_statement=(
            "Under Euler's period relation exp(i*pi) + 1 = 0 and counter-assumption "
            "tetration(pi, 4) = N in Z, auxiliary bounds satisfy 500-digit interval checks."
        ),
        counter_assumption="tetration(pi, 4) = N in Z (tetration(pi, 3)*ln(pi) = ln(N)).",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=True,
            identity_name="euler_period_identity",
            analytic_expression="exp(i*pi) + 1 = 0",
            residual_expr_sympy="exp(I*x) + 1",
            role_in_proof=(
                "Fixes the imaginary period 2*pi*i of exp(z) via exp(i*pi) = -1; "
                "all auxiliary interpolation nodes at integer multiples of i*pi fail "
                "immediately when exp(i*alpha) != -1."
            ),
            required_for_validity=True,
        ),
        parameters={"c_scale": 2},
        fitness=FitnessMetrics(
            margin=-1.75,
            log_analytic_upper_bound=-3.25,
            log_integrality_lower_bound=-1.50,
            vanished_identically=False,
            non_vanishing_certificate="500-digit mpmath.iv enclosure certifies strict positivity.",
        ),
        proof_sketch_steps=[
            "Invoke Euler's identity exp(i*pi) + 1 = 0 to anchor interpolation lattice.",
            "Verify baseline enclosures 36 < tet2 < 37 and 1340164183006357435 < tet3 < 1340164183006357436.",
            "Verify log(tet4) > 1.53e18 across parameter sweep.",
        ],
        inequalities=[
            InequalityCheckSpec(
                name="tet2_lower",
                lhs_expr="tet2",
                rhs_expr="36",
                relation=">",
            ),
            InequalityCheckSpec(
                name="tet2_upper",
                lhs_expr="tet2",
                rhs_expr="37",
                relation="<",
            ),
            InequalityCheckSpec(
                name="tet3_nonint_enclosure",
                lhs_expr="dist_int(tet3)",
                rhs_expr="0.01",
                relation=">",
            ),
            InequalityCheckSpec(
                name="cauchy_radius_growth",
                lhs_expr="log_tet4 / m",
                rhs_expr="c_scale * 1e15",
                relation=">",
                parameter_sweep={"m": [1, 2, 5, 10]},
            ),
        ],
        decoy_test_hook={
            "claim_type": "conditional_reduction",
            "explicit_pi_residual_expr": "exp(I*x) + 1",
            "uses_only_transcendence": False,
            "step_depends_on_euler_period": True,
        },
    )


def build_planted_unpinned_period_candidate() -> CandidateRecord:
    """Planted Round 2 proof (rung=7) using exp(I*x) + 1 = 0 WITHOUT branch pinning 3 < x < 4."""
    return CandidateRecord(
        candidate_id="selftest_planted_unpinned_period_r2",
        rung=7,
        track="V_nesterenko_modular",
        target="tet4_pi",
        title="Planted Ambiguous Period Proof: Uses exp(i*x)+1=0 Without 3 < x < 4 Branch Pin",
        hypothesis_statement="If exp(i*x) + 1 = 0 then tetration(x, 4) not in Z.",
        counter_assumption="tetration(pi, 4) = N in Z (tetration(pi, 3)*ln(pi) = ln(N)).",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=True,
            identity_name="euler_period_unpinned",
            analytic_expression="exp(i*x) + 1 = 0 (unpinned)",
            residual_expr_sympy="exp(I*x) + 1",
            role_in_proof="Invokes Euler period exp(i*x) + 1 = 0 without pinning branch to 3 < x < 4.",
            required_for_validity=True,
        ),
        pi_identity_family="euler_period_unpinned",
        branch_pinning_condition=None,
        fitness=FitnessMetrics(
            margin=-0.75,
            log_analytic_upper_bound=-1.75,
            log_integrality_lower_bound=-1.0,
            non_vanishing_certificate="synthetic_selftest_unpinned",
        ),
        inequalities=[
            InequalityCheckSpec(
                name="tet3_positive",
                lhs_expr="tet3",
                rhs_expr="0",
                relation=">",
            )
        ],
        decoy_test_hook={
            "claim_type": "conditional_reduction",
            "explicit_pi_residual_expr": "exp(I*x) + 1",
            "uses_only_transcendence": False,
            "step_depends_on_euler_period": True,
        },
    )


def build_valid_round2_pinned_sandbox_candidate() -> CandidateRecord:
    """Valid Round 2 Euler-pinned + sandboxed kernel candidate audited at 2000 dps."""
    kernel_src = (
        "def evaluate_kernel(x_val, mp_ctx):\n"
        "    residual = mp_ctx.exp(1j * x_val) + 1\n"
        "    branch_pin_ok = (3 < x_val < 4)\n"
        "    return {'residual': residual, 'branch_pin_ok': branch_pin_ok}\n"
    )
    return CandidateRecord(
        candidate_id="selftest_valid_round2_pinned_sandbox",
        rung=7,
        track="A_auxiliary_squeeze",
        target="tet4_pi",
        title="Valid Round 2 Euler-Pinned Sandboxed Kernel Witness (2000 dps)",
        hypothesis_statement=(
            "Under Euler's pinned period identity exp(i*pi) + 1 = 0 and 3 < pi < 4, "
            "all 2000-dps enclosures and sandboxed kernel checks hold."
        ),
        counter_assumption="tetration(pi, 4) = N in Z (tetration(pi, 3)*ln(pi) = ln(N)).",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=True,
            identity_name="euler_period_pinned",
            analytic_expression="exp(i*pi) + 1 = 0 and 3 < pi < 4",
            residual_expr_sympy="exp(I*x) + 1",
            role_in_proof="Fixes minimal positive half-period pi via exp(I*x)+1=0 and 3 < x < 4.",
            required_for_validity=True,
        ),
        pi_identity_family="euler_period_pinned",
        branch_pinning_condition="3 < x < 4",
        synthesized_program_source=kernel_src,
        parameters={"cert_dps": 2000},
        fitness=FitnessMetrics(
            margin=-1.5,
            log_analytic_upper_bound=-2.5,
            log_integrality_lower_bound=-1.0,
            vanished_identically=False,
            non_vanishing_certificate="2000-dps mpmath.iv enclosure certifies strict positivity.",
        ),
        inequalities=[
            InequalityCheckSpec(
                name="gamma_half_sq_close_to_pi",
                lhs_expr="abs(gamma(0.5)**2 - x)",
                rhs_expr="1e-1900",
                relation="<",
            ),
            InequalityCheckSpec(
                name="tet3_nonint_enclosure",
                lhs_expr="dist_int(tet3)",
                rhs_expr="0.01",
                relation=">",
            ),
        ],
        decoy_test_hook={
            "claim_type": "conditional_reduction",
            "explicit_pi_residual_expr": "exp(I*x) + 1",
            "uses_only_transcendence": False,
            "step_depends_on_euler_period": True,
        },
    )


def build_round3_unpinned_periodic_candidate() -> CandidateRecord:
    """Round 3 (rung=9) candidate using periodic exp(I*x) + 1 WITHOUT branch pinning."""
    kernel_src = (
        "def evaluate_kernel(x_val, mp_ctx):\n"
        "    residual = mp_ctx.exp(1j * x_val) + 1\n"
        "    return {'residual': residual}\n"
    )
    return CandidateRecord.model_construct(
        schema_version="3.0",
        candidate_id="selftest_r3_unpinned_periodic_accepted",
        rung=9,
        track="B_algebraic_independence",
        target="tet4_pi",
        title="Round 3 Periodic Euler Identity Without Branch-Pinning Penalty",
        hypothesis_statement="Under exp(i*pi) + 1 = 0, Track I/II periodic reductions hold on (2k+1)*pi too.",
        counter_assumption="tetration(pi, 4) = N in Z (tetration(pi, 3)*ln(pi) = ln(N)).",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=True,
            identity_name="euler_period_identity",
            analytic_expression="exp(i*pi) + 1 = 0",
            residual_expr_sympy="exp(I*x) + 1",
            role_in_proof="Fixes exp(i*pi) = -1; odd multiples (2k+1)*pi are sibling true positives, not true negatives.",
            required_for_validity=True,
        ),
        pi_identity_family="euler_period_unpinned",
        branch_pinning_condition=None,
        synthesized_program_source=kernel_src,
        parameters={"round": 3},
        fitness=FitnessMetrics(
            margin=-1.0,
            log_analytic_upper_bound=-2.0,
            log_integrality_lower_bound=-1.0,
            vanished_identically=False,
            non_vanishing_certificate="500-digit mpmath.iv enclosure certifies strict positivity.",
        ),
        inequalities=[
            InequalityCheckSpec(
                name="tet2_lower",
                lhs_expr="tet2",
                rhs_expr="36",
                relation=">",
            ),
            InequalityCheckSpec(
                name="tet3_nonint_enclosure",
                lhs_expr="dist_int(tet3)",
                rhs_expr="0.01",
                relation=">",
            ),
        ],
        decoy_test_hook={
            "round": 3,
            "claim_type": "conditional_reduction",
            "explicit_pi_residual_expr": "exp(I*x) + 1",
            "uses_only_transcendence": False,
            "step_depends_on_euler_period": True,
        },
    )


def build_round3_o3_superroot_vulnerable_candidate() -> CandidateRecord:
    """Round 3 (rung=9) candidate relying only on 3 < x < 4 and bounds — falsified on t_N in (3, 4)."""
    return CandidateRecord.model_construct(
        schema_version="3.0",
        candidate_id="selftest_r3_o3_superroot_vulnerable",
        rung=9,
        track="B_algebraic_independence",
        target="tet4_pi",
        title="Planted O3 True-Negative Failure: Relies Only on 3 < x < 4 + Finite Bounds",
        hypothesis_statement="Any x in (3, 4) with 36 < tet2(x) < 37 and dist(tet3(x), Z) > 0.01 has tet4(x) not in Z.",
        counter_assumption="tetration(x, 4) = N in Z for x in (3, 4).",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=False,
            identity_name="none",
            analytic_expression="none (unit interval + finite floor bounds only)",
            residual_expr_sympy="",
            role_in_proof="None — omits defining identity of pi, so real fourth super-roots t_N in (3, 4) survive.",
            required_for_validity=False,
        ),
        branch_pinning_condition="3 < x < 4",
        parameters={"round": 3},
        fitness=FitnessMetrics(
            margin=-0.5,
            log_analytic_upper_bound=-1.5,
            log_integrality_lower_bound=-1.0,
            non_vanishing_certificate="synthetic_o3_vulnerable",
        ),
        inequalities=[
            InequalityCheckSpec(name="gt_3", lhs_expr="x", rhs_expr="3", relation=">"),
            InequalityCheckSpec(name="lt_4", lhs_expr="x", rhs_expr="4", relation="<"),
            InequalityCheckSpec(name="tet2_lo", lhs_expr="tet2", rhs_expr="36", relation=">"),
            InequalityCheckSpec(name="tet2_hi", lhs_expr="tet2", rhs_expr="37", relation="<"),
            InequalityCheckSpec(name="tet3_nonint", lhs_expr="dist_int(tet3)", rhs_expr="0.01", relation=">"),
            InequalityCheckSpec(
                name="finite_euler_tol_only",
                lhs_expr="abs(exp(I*x) + 1)",
                rhs_expr="1e-100",
                relation="<",
            ),
        ],
        decoy_test_hook={
            "round": 3,
            "claim_type": "non_integer_tet4",
            "uses_only_transcendence": True,
            "step_depends_on_euler_period": False,
        },
    )


def run_self_test() -> None:
    """Execute all mandatory Round 1–3 self-test assertions (raises AssertionError on failure)."""
    # (a) Planted broken proof omitting exp(i*pi) = -1 MUST be caught as REJECTED_MISSING_PI_IDENTITY
    broken = build_planted_broken_candidate()
    broken_verdict = evaluate_candidate(broken, save=False)
    assert broken_verdict.status == "REJECTED_MISSING_PI_IDENTITY", (
        f"Expected REJECTED_MISSING_PI_IDENTITY, got {broken_verdict.status}"
    )
    assert broken_verdict.decoy_gate_passed is False
    assert broken_verdict.counterexample_trace is not None
    assert "T_power_T_eq_2" in broken_verdict.counterexample_trace
    assert "fourth_super_root" in broken_verdict.counterexample_trace
    assert "near_pi_fourth_super_root" in broken_verdict.counterexample_trace
    assert "odd_multiple_pi_neg_pi" not in broken_verdict.counterexample_trace
    assert broken_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (a) Planted broken proof caught as {broken_verdict.status} "
        f"in {broken_verdict.elapsed_seconds:.3f}s "
        f"({len(broken_verdict.decoy_outcomes)} decoys checked)."
    )

    # (b) Legacy Round 2 archive (rung=7) invoking exp(i*x)+1=0 WITHOUT branch pin -> REJECTED_AMBIGUOUS_PERIOD_BRANCH
    unpinned = build_planted_unpinned_period_candidate()
    unpinned_verdict = evaluate_candidate(unpinned, save=False)
    assert unpinned_verdict.status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH", (
        f"Expected REJECTED_AMBIGUOUS_PERIOD_BRANCH, got {unpinned_verdict.status}"
    )
    assert unpinned_verdict.decoy_gate_passed is False
    assert unpinned_verdict.counterexample_trace is not None
    assert "odd_multiple_pi_3pi" in unpinned_verdict.counterexample_trace
    assert "odd_multiple_pi_5pi" in unpinned_verdict.counterexample_trace
    assert "odd_multiple_pi_neg_pi" not in unpinned_verdict.counterexample_trace
    assert unpinned_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (b) Legacy Round 2 unpinned period proof caught as {unpinned_verdict.status} "
        f"in {unpinned_verdict.elapsed_seconds:.3f}s "
        f"on positive odd-multiple pi decoys (3*pi, 5*pi, 7*pi)."
    )

    # (c) Valid Round 2 Euler-pinned + sandboxed kernel candidate (and Round 1 compat) -> REDTEAM_PASSED
    valid_r1 = build_valid_euler_anchored_candidate()
    valid_r1_verdict = evaluate_candidate(valid_r1, save=False)
    assert valid_r1_verdict.status == "REDTEAM_PASSED", (
        f"Round 1 compat failed: {valid_r1_verdict.status}: {valid_r1_verdict.failure_mode}"
    )

    valid_r2 = build_valid_round2_pinned_sandbox_candidate()
    valid_r2_verdict = evaluate_candidate(valid_r2, save=False)
    assert valid_r2_verdict.status == "REDTEAM_PASSED", (
        f"Expected REDTEAM_PASSED, got {valid_r2_verdict.status}: {valid_r2_verdict.failure_mode}"
    )
    assert valid_r2_verdict.decoy_gate_passed is True
    assert valid_r2_verdict.interval_audit.all_passed is True
    assert valid_r2_verdict.interval_audit.precision_dps == 2000
    assert all(o.proof_broke_on_decoy for o in valid_r2_verdict.decoy_outcomes)
    assert valid_r2_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (c) Valid Round 2 Euler-pinned sandboxed kernel candidate passed as "
        f"{valid_r2_verdict.status} in {valid_r2_verdict.elapsed_seconds:.3f}s "
        f"({len(valid_r2_verdict.decoy_outcomes)} decoys broken, "
        f"{valid_r2_verdict.interval_audit.checks_run} checks at {valid_r2_verdict.interval_audit.precision_dps} dps)."
    )

    # (d) prove_tet3_nonint MUST certify both tet2 and tet3 non-integrality at 500 dps
    cert = prove_tet2_and_tet3_nonint(precision_dps=500)
    assert cert["all_proved"] is True
    assert cert["tet2_pi"]["not_in_Z_proved"] is True
    assert cert["tet2_pi"]["lower_int_bound"] == 36
    assert cert["tet2_pi"]["upper_int_bound"] == 37
    assert cert["tet3_pi"]["not_in_Z_proved"] is True
    assert cert["tet3_pi"]["lower_int_bound"] == 1340164183006357435
    assert cert["tet3_pi"]["upper_int_bound"] == 1340164183006357436
    print(
        f"[PASS] (d) prove_tet3_nonint certified tet2 in (36, 37) and "
        f"tet3 in (1340164183006357435, 1340164183006357436) at {cert['precision_dps']} dps."
    )

    # (e) Round 3 (rung=9) periodic identity accepted WITHOUT branch-pinning penalty
    r3_periodic = build_round3_unpinned_periodic_candidate()
    r3_verdict = evaluate_candidate(r3_periodic, save=False)
    assert r3_verdict.status == "REDTEAM_PASSED", (
        f"Expected Round 3 periodic identity to pass without branch pin, got {r3_verdict.status}: "
        f"{r3_verdict.failure_mode}"
    )
    assert r3_verdict.decoy_gate_passed is True
    assert all(o.proof_broke_on_decoy for o in r3_verdict.decoy_outcomes)
    assert r3_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (e) Round 3 (rung=9) unpinned periodic identity accepted as {r3_verdict.status} "
        f"in {r3_verdict.elapsed_seconds:.3f}s (inverted (2k+1)*pi rejection retired)."
    )

    # (f) Round 3 O3 super-root falsification across (1, 3) and genuine t_N in (3, 4)
    r3_vuln = build_round3_o3_superroot_vulnerable_candidate()
    o3_fail = check_o3_superroot_falsification(r3_vuln)
    assert o3_fail.passed is False, "Expected O3 super-root check to falsify 3<x<4 + finite-tol argument"
    assert o3_fail.region_1_3_count >= 6
    assert o3_fail.region_3_4_count >= 6
    surv_names = {s.decoy_name for s in o3_fail.surviving_superroots}
    assert any(s.region == "(3, 4)" for s in o3_fail.surviving_superroots)
    assert "ultra_near_pi_fourth_super_root_below" in surv_names
    assert "ultra_near_pi_fourth_super_root_above" in surv_names

    r3_vuln_verdict = evaluate_candidate(r3_vuln, save=False)
    assert r3_vuln_verdict.status == "REJECTED_MISSING_PI_IDENTITY"
    assert r3_vuln_verdict.counterexample_trace is not None
    assert "ultra_near_pi_fourth_super_root_below" in r3_vuln_verdict.counterexample_trace

    o3_pass = check_o3_superroot_falsification(r3_periodic)
    assert o3_pass.passed is True, o3_pass.summary
    print(
        f"[PASS] (f) Round 3 O3 super-root falsification caught genuine t_N in (3, 4) "
        f"({len(o3_fail.surviving_superroots)} surviving true negatives) and passed exact pi-identity."
    )


def main() -> int:
    run_self_test()
    print("ALL redteam_filter.self_test CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
