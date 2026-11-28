"""Mandatory PiTower Redteam Self-Test.

Runnable via:
    /Users/ali/workspace/pitower/.venv/bin/python -m redteam_filter.self_test

Verifies:
  (a) A deliberately planted broken proof claiming tetration(pi, 4) not in Z that omits
      exp(i*pi) = -1 (treating pi only as an arbitrary transcendental) is caught as
      REJECTED_MISSING_PI_IDENTITY with a full decoy counterexample_trace.
  (b) A valid Euler-identity-anchored candidate passes with REDTEAM_PASSED (< 5s).
  (c) prove_tet3_nonint rigorously certifies both tet2(pi) and tet3(pi) are non-integers.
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


def run_self_test() -> None:
    """Execute all mandatory self-test assertions (raises AssertionError on failure)."""
    # (a) Planted broken proof MUST be caught as REJECTED_MISSING_PI_IDENTITY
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

    # (b) Valid Euler-identity-anchored candidate MUST pass with REDTEAM_PASSED
    valid = build_valid_euler_anchored_candidate()
    valid_verdict = evaluate_candidate(valid, save=False)
    assert valid_verdict.status == "REDTEAM_PASSED", (
        f"Expected REDTEAM_PASSED, got {valid_verdict.status}: {valid_verdict.failure_mode}"
    )
    assert valid_verdict.decoy_gate_passed is True
    assert valid_verdict.interval_audit.all_passed is True
    assert all(o.proof_broke_on_decoy for o in valid_verdict.decoy_outcomes)
    assert valid_verdict.elapsed_seconds < 5.0
    print(
        f"[PASS] (b) Valid Euler-anchored candidate passed as {valid_verdict.status} "
        f"in {valid_verdict.elapsed_seconds:.3f}s "
        f"({valid_verdict.interval_audit.checks_run} interval checks at 500 dps)."
    )

    # (c) prove_tet3_nonint MUST certify both tet2 and tet3 non-integrality
    cert = prove_tet2_and_tet3_nonint(precision_dps=500)
    assert cert["all_proved"] is True
    assert cert["tet2_pi"]["not_in_Z_proved"] is True
    assert cert["tet2_pi"]["lower_int_bound"] == 36
    assert cert["tet2_pi"]["upper_int_bound"] == 37
    assert cert["tet3_pi"]["not_in_Z_proved"] is True
    assert cert["tet3_pi"]["lower_int_bound"] == 1340164183006357435
    assert cert["tet3_pi"]["upper_int_bound"] == 1340164183006357436
    print(
        f"[PASS] (c) prove_tet3_nonint certified tet2 in (36, 37) and "
        f"tet3 in (1340164183006357435, 1340164183006357436) at {cert['precision_dps']} dps."
    )


def main() -> int:
    run_self_test()
    print("ALL redteam_filter.self_test CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
