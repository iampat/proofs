"""Mandatory PiTower Redteam Self-Test (Round 1 + Round 2 Hardened Gatekeeper).

Runnable via:
    /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python -m redteam_filter.self_test

Verifies:
  (a) Planted broken proof omitting exp(i*pi) = -1 -> REJECTED_MISSING_PI_IDENTITY.
  (b) Planted Round 2 proof (rung=7) invoking exp(i*x) + 1 = 0 WITHOUT branch pinning
      3 < x < 4 -> caught on 3*pi / 5*pi / -pi as REJECTED_AMBIGUOUS_PERIOD_BRANCH.
  (c) Valid Round 2 Euler-pinned (exp(I*x) + 1 = 0 + branch_pinning_condition="3 < x < 4")
      sandboxed kernel candidate (2000 dps) AND Round 1 Euler-anchored witness -> REDTEAM_PASSED.
  (d) prove_tet3_nonint rigorously certifies both tet2(pi) and tet3(pi) are non-integers at 500 dps.
"""

from __future__ import annotations

import sys

from contracts.schemas import (
    CandidateRecord,
    FitnessMetrics,
    InequalityCheckSpec,
    PiIdentitySpec,
)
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


def run_self_test() -> None:
    """Execute all 4 mandatory Round 2 self-test assertions (raises AssertionError on failure)."""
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
    assert broken_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (a) Planted broken proof caught as {broken_verdict.status} "
        f"in {broken_verdict.elapsed_seconds:.3f}s "
        f"({len(broken_verdict.decoy_outcomes)} decoys checked)."
    )

    # (b) Planted Round 2 proof invoking exp(i*x)+1=0 WITHOUT branch pin -> REJECTED_AMBIGUOUS_PERIOD_BRANCH
    unpinned = build_planted_unpinned_period_candidate()
    unpinned_verdict = evaluate_candidate(unpinned, save=False)
    assert unpinned_verdict.status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH", (
        f"Expected REJECTED_AMBIGUOUS_PERIOD_BRANCH, got {unpinned_verdict.status}"
    )
    assert unpinned_verdict.decoy_gate_passed is False
    assert unpinned_verdict.counterexample_trace is not None
    assert "odd_multiple_pi_3pi" in unpinned_verdict.counterexample_trace
    assert "odd_multiple_pi_5pi" in unpinned_verdict.counterexample_trace
    assert unpinned_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (b) Unpinned Round 2 period proof caught as {unpinned_verdict.status} "
        f"in {unpinned_verdict.elapsed_seconds:.3f}s "
        f"on odd-multiple pi decoys (3*pi, 5*pi, -pi, 7*pi)."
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


def main() -> int:
    run_self_test()
    print("ALL redteam_filter.self_test CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
