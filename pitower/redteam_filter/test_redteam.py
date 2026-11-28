"""Comprehensive pytest suite for redteam_filter (Round 1 + Round 2 decoy gate, sandbox gate, 500-2000 dps audit)."""

from __future__ import annotations

from pathlib import Path

import mpmath as mp
import pytest

from contracts.schemas import (
    CANDIDATES_DIR,
    VERDICTS_DIR,
    CandidateRecord,
    FitnessMetrics,
    InequalityCheckSpec,
    PiIdentitySpec,
    load_candidate,
    load_verdict,
    save_candidate,
)
from redteam_filter.decoy_bases import (
    FOURTH_SUPER_ROOT_TARGETS,
    FOURTH_SUPER_ROOT_UNIT_EXPONENTS_10,
    ODD_MULTIPLE_PI_FACTORS,
    THIRD_SUPER_ROOT_TARGETS,
    check_o3_superroot_falsification,
    evaluate_decoy_gate,
    get_decoy_suite,
)
from redteam_filter.gatekeeper import (
    evaluate_candidate,
    evaluate_candidate_file,
    evaluate_candidates_dir,
)
from redteam_filter.interval_audit import audit_intervals, evaluate_iv_expression
from redteam_filter.prove_tet3_nonint import prove_tet2_and_tet3_nonint
from redteam_filter.sandbox_gate import audit_program_ast
from redteam_filter.self_test import (
    build_planted_broken_candidate,
    build_planted_unpinned_period_candidate,
    build_round3_o3_superroot_vulnerable_candidate,
    build_round3_unpinned_periodic_candidate,
    build_valid_euler_anchored_candidate,
    build_valid_round2_pinned_sandbox_candidate,
    run_self_test,
)


def _make_candidate(
    *,
    candidate_id: str = "test_cand",
    rung: int = 4,
    target: str = "tet4_pi",
    uses_pi_identity: bool = True,
    identity_name: str = "euler_identity",
    residual_expr_sympy: str = "exp(I*x) + 1",
    required_for_validity: bool = True,
    role_in_proof: str = "Anchors imaginary period 2*pi*i of exp(z).",
    branch_pinning_condition: str | None = None,
    synthesized_program_source: str | None = None,
    hook: dict | None = None,
    inequalities: list[InequalityCheckSpec] | None = None,
    fitness: FitnessMetrics | None = None,
    parameters: dict | None = None,
) -> CandidateRecord:
    return CandidateRecord(
        candidate_id=candidate_id,
        rung=rung,
        track="A_auxiliary_squeeze",
        target=target,  # type: ignore[arg-type]
        title=f"Test candidate {candidate_id}",
        hypothesis_statement="tetration(pi, 4) is not an integer",
        counter_assumption="tetration(pi, 4) = N in Z",
        pi_identity=PiIdentitySpec(
            uses_pi_identity=uses_pi_identity,
            identity_name=identity_name,
            analytic_expression="exp(i*pi) + 1 = 0" if uses_pi_identity else "none",
            residual_expr_sympy=residual_expr_sympy,
            role_in_proof=role_in_proof,
            required_for_validity=required_for_validity,
        ),
        branch_pinning_condition=branch_pinning_condition,
        synthesized_program_source=synthesized_program_source,
        parameters=parameters or {},
        fitness=fitness
        or FitnessMetrics(
            margin=-1.0,
            log_analytic_upper_bound=-2.0,
            log_integrality_lower_bound=-1.0,
            non_vanishing_certificate="verified_nonzero",
        ),
        inequalities=inequalities or [],
        decoy_test_hook=hook or {},
    )


def test_decoy_suite_high_precision_accuracy() -> None:
    decoys = get_decoy_suite()
    assert len(decoys) >= 21

    # Negative real bases (like -pi) must NOT appear in the decoy suite
    assert -1 not in ODD_MULTIPLE_PI_FACTORS
    assert ODD_MULTIPLE_PI_FACTORS == (3, 5, 7)
    assert all("neg_pi" not in d.name for d in decoys)

    by_family = {}
    for d in decoys:
        by_family.setdefault(d.family, []).append(d)

    assert len(by_family) == 8
    assert len(by_family["T_power_T_eq_2"]) == 1
    assert len(by_family["third_super_root"]) == len(THIRD_SUPER_ROOT_TARGETS)
    assert len(by_family["fourth_super_root"]) == (
        len(FOURTH_SUPER_ROOT_TARGETS) + len(FOURTH_SUPER_ROOT_UNIT_EXPONENTS_10)
    )
    assert len(by_family["near_pi_fourth_super_root"]) == 2
    assert len(by_family["odd_multiple_pi"]) == len(ODD_MULTIPLE_PI_FACTORS)
    assert len(by_family["ultra_near_pi_fourth_super_root"]) == 2
    assert len(by_family["algebraic_base"]) >= 1
    assert len(by_family["liouville_base"]) >= 1

    with mp.workdps(520):
        # All decoys are strictly positive real bases (valid for positive real tetration)
        for d in decoys:
            assert d.value_mpf(520) > 0, f"Invalid non-positive decoy {d.name}"

        # Verify T^T = 2 to 500 digits
        t_decoy = by_family["T_power_T_eq_2"][0]
        T = t_decoy.value_mpf(520)
        assert abs(T - mp.mpf("1.55961046946236934997")) < mp.mpf("1e-18")
        assert abs((T ** T) - 2) < mp.mpf("1e-490")
        assert abs(mp.exp(1j * T) + 1) > mp.mpf("1.0")

        # Verify third super-roots s_M^(s_M^s_M) = M to 490+ digits
        for d in by_family["third_super_root"]:
            s = d.value_mpf(520)
            assert d.target_integer_N is not None
            assert abs((s ** (s ** s)) - d.target_integer_N) < mp.mpf("1e-485")
            assert abs(mp.exp(1j * s) + 1) > mp.mpf("1e-2")

        # Verify fourth super-roots in both (1, 3) and (3, 4) solve tet3(t)*ln(t) = ln(N)
        unit_3_4_count = 0
        for d in by_family["fourth_super_root"]:
            t = d.value_mpf(520)
            log_target = d.log_target_mpf(520)
            assert log_target is not None
            t3 = mp.exp((t ** t) * mp.log(t))
            rel_err = abs(t3 * mp.log(t) - log_target) / abs(log_target)
            assert rel_err < mp.mpf("1e-485")
            assert abs(mp.exp(1j * t) + 1) > mp.mpf("1e-3")
            if 3 < t < 4:
                unit_3_4_count += 1
        assert unit_3_4_count == len(FOURTH_SUPER_ROOT_UNIT_EXPONENTS_10)

        # Verify near-pi fourth super-roots bracket pi in (3, 4) and violate Euler's identity
        near_vals = [d.value_mpf(520) for d in by_family["near_pi_fourth_super_root"]]
        assert any(3 < t < mp.pi for t in near_vals)
        assert any(mp.pi < t < 4 for t in near_vals)
        for d in by_family["near_pi_fourth_super_root"]:
            t_near = d.value_mpf(520)
            log_target = d.log_target_mpf(520)
            assert log_target is not None
            t3_near = mp.exp((t_near ** t_near) * mp.log(t_near))
            assert abs(t3_near * mp.log(t_near) - log_target) < mp.mpf("1e-485")
            dist = abs(t_near - mp.pi)
            assert mp.mpf("0") < dist < mp.mpf("1e-19")
            euler_res = abs(mp.exp(1j * t_near) + 1)
            assert euler_res > mp.mpf("1e-22")

        # Verify odd-multiple period decoys satisfy exp(i*alpha) + 1 == 0 identically
        for d in by_family["odd_multiple_pi"]:
            alpha = d.value_mpf(520)
            assert alpha > 0
            assert abs(mp.exp(1j * alpha) + 1) < mp.mpf("1e-500")

        # Verify genuine ultra-near-pi fourth super-roots in (3, 4) bracket pi with 0 < |t - pi| < 1e-100
        ultra_vals = [d.value_mpf(520) for d in by_family["ultra_near_pi_fourth_super_root"]]
        assert any(3 < t < mp.pi for t in ultra_vals)
        assert any(mp.pi < t < 4 for t in ultra_vals)
        for d in by_family["ultra_near_pi_fourth_super_root"]:
            t_u = d.value_mpf(520)
            log_target = d.log_target_mpf(520)
            assert log_target is not None
            t3_u = mp.exp((t_u ** t_u) * mp.log(t_u))
            assert abs(t3_u * mp.log(t_u) - log_target) < mp.mpf("1e-485")
            dist_u = abs(t_u - mp.pi)
            assert mp.mpf("0") < dist_u < mp.mpf("1e-100")
            assert abs(mp.exp(1j * t_u) + 1) > mp.mpf("1e-200")

        # Verify algebraic & Liouville decoys violate Euler's identity
        for d in by_family["algebraic_base"] + by_family["liouville_base"]:
            alpha = d.value_mpf(520)
            assert abs(mp.exp(1j * alpha) + 1) > mp.mpf("1e-3")

    # Also verify 2000+ dps equation residuals for (3, 4) fourth super-roots
    with mp.workdps(2040):
        for d in by_family["near_pi_fourth_super_root"] + by_family["ultra_near_pi_fourth_super_root"]:
            t_hi = d.value_mpf(2040)
            log_hi = d.log_target_mpf(2040)
            assert log_hi is not None
            t3_hi = mp.exp((t_hi ** t_hi) * mp.log(t_hi))
            assert abs(t3_hi * mp.log(t_hi) - log_hi) / abs(log_hi) < mp.mpf("1e-2015")


@pytest.mark.parametrize(
    "expr",
    [
        "exp(I*x) + 1",
        "exp(2*I*x) - 1",
        "sin(x)",
        "cos(x) + 1",
        "exp(I*x/2) - I",
    ],
)
def test_decoy_gate_accepts_genuine_pi_identities(expr: str) -> None:
    cand = _make_candidate(candidate_id="valid_id", residual_expr_sympy=expr)
    passed, outcomes, failure_mode, trace = evaluate_decoy_gate(cand)
    assert passed is True, f"Failed for {expr}: {failure_mode}"
    assert failure_mode is None
    assert trace is None
    assert len(outcomes) == len(get_decoy_suite())
    assert all(o.proof_broke_on_decoy for o in outcomes)


def test_decoy_gate_rejects_omitted_and_spoofed_identities() -> None:
    # 1. Planted broken proof omitting Euler identity
    broken = build_planted_broken_candidate()
    passed, outcomes, failure_mode, trace = evaluate_decoy_gate(broken)
    assert passed is False
    assert failure_mode is not None and "MISSING_PI_IDENTITY" in failure_mode
    assert trace is not None and "T_power_T_eq_2" in trace
    assert all(not o.proof_broke_on_decoy for o in outcomes)

    # 2. uses_only_transcendence=True even if residual string present
    c_trans = _make_candidate(
        candidate_id="trans_only",
        hook={"uses_only_transcendence": True},
    )
    assert evaluate_decoy_gate(c_trans)[0] is False

    # 3. step_depends_on_euler_period=False
    c_no_dep = _make_candidate(
        candidate_id="no_euler_dep",
        hook={"step_depends_on_euler_period": False},
    )
    assert evaluate_decoy_gate(c_no_dep)[0] is False

    # 4. required_for_validity=False
    c_not_req = _make_candidate(candidate_id="not_req", required_for_validity=False)
    assert evaluate_decoy_gate(c_not_req)[0] is False

    # 5. Constant zero cheat "0" or "x - x"
    for cheat in ("0", "x - x"):
        c_zero = _make_candidate(candidate_id="zero_cheat", residual_expr_sympy=cheat)
        assert evaluate_decoy_gate(c_zero)[0] is False

    # 6. Circular tautology referencing literal pi
    c_circ = _make_candidate(candidate_id="circular_pi", residual_expr_sympy="x - pi")
    p_circ, _, fm_circ, _ = evaluate_decoy_gate(c_circ)
    assert p_circ is False
    assert fm_circ is not None and "circularly" in fm_circ

    # 7. Truncated float approximation fails 1e-400 check at 500 dps
    c_trunc = _make_candidate(
        candidate_id="float_approx",
        residual_expr_sympy="x - 3.141592653589793",
    )
    assert evaluate_decoy_gate(c_trunc)[0] is False

    # 8. Expression that does not vanish at pi
    c_wrong = _make_candidate(candidate_id="wrong_id", residual_expr_sympy="exp(I*x) + 2")
    assert evaluate_decoy_gate(c_wrong)[0] is False


def test_interval_audit_500_dps_passes_and_catches_violations() -> None:
    # Valid inequalities including parameter sweep, transcendental functions, and !=
    cand_ok = _make_candidate(
        candidate_id="iv_ok",
        parameters={"alpha": 0.5},
        inequalities=[
            InequalityCheckSpec(name="tet2_lb", lhs_expr="tet2", rhs_expr="36", relation=">"),
            InequalityCheckSpec(name="tet2_ub", lhs_expr="tet2", rhs_expr="37", relation="<"),
            InequalityCheckSpec(
                name="tet3_lb",
                lhs_expr="tet3",
                rhs_expr="1340164183006357435",
                relation=">",
            ),
            InequalityCheckSpec(
                name="tet3_ub",
                lhs_expr="tet3",
                rhs_expr="1340164183006357436",
                relation="<",
            ),
            InequalityCheckSpec(
                name="triangle_sweep",
                lhs_expr="abs(sin(k * pi / 7) + cos(k * pi / 7))",
                rhs_expr="abs(sin(k * pi / 7)) + abs(cos(k * pi / 7)) + alpha",
                relation="<",
                parameter_sweep={"k": [1, 2, 3, 4]},
            ),
            InequalityCheckSpec(
                name="nonzero_tet2_frac",
                lhs_expr="tet2 - 36",
                rhs_expr="0",
                relation="!=",
            ),
            InequalityCheckSpec(
                name="log_tet4_scale",
                lhs_expr="log_tet4",
                rhs_expr="1.53e18",
                relation=">",
            ),
        ],
    )
    res_ok = audit_intervals(cand_ok, precision_dps=500)
    assert res_ok.all_passed is True
    assert res_ok.checks_run == 10  # 6 scalar checks + 4 sweep points
    assert res_ok.failures == []

    # Subtle false inequality caught at 500 dps (pi^pi = 36.46215960720791177099...)
    cand_bad = _make_candidate(
        candidate_id="iv_bad",
        inequalities=[
            InequalityCheckSpec(
                name="false_tight_bound",
                lhs_expr="tet2",
                rhs_expr="36.462159607207911771",
                relation=">",
            )
        ],
    )
    res_bad = audit_intervals(cand_bad, precision_dps=500)
    assert res_bad.all_passed is False
    assert len(res_bad.failures) == 1
    assert res_bad.failures[0]["failure_type"] == "INTERVAL_VIOLATION"

    # Parameter sweep failing on one point
    cand_sweep_fail = _make_candidate(
        candidate_id="iv_sweep_fail",
        inequalities=[
            InequalityCheckSpec(
                name="sweep_breaks_at_5",
                lhs_expr="m * m",
                rhs_expr="20",
                relation="<",
                parameter_sweep={"m": [1, 2, 3, 4, 5]},
            )
        ],
    )
    res_sweep = audit_intervals(cand_sweep_fail, precision_dps=500)
    assert res_sweep.all_passed is False
    assert res_sweep.failures[0]["parameters"] == {"m": 5}


def test_interval_exact_decimal_no_float_truncation() -> None:
    # Verify 0.1 is enclosed at 500 dps rather than IEEE-754 53-bit float
    val = evaluate_iv_expression("0.1 * 10 - 1", precision_dps=500)
    with mp.workdps(520):
        assert abs(mp.make_mpf(val._mpi_[0])) < mp.mpf("1e-490")
        assert abs(mp.make_mpf(val._mpi_[1])) < mp.mpf("1e-490")


def test_zero_estimate_rejection() -> None:
    cand = _make_candidate(
        candidate_id="zero_est_fail",
        fitness=FitnessMetrics(
            margin=None,
            vanished_identically=True,
            is_infinite_penalty=True,
            non_vanishing_certificate=None,
        ),
    )
    verdict = evaluate_candidate(cand, save=False)
    assert verdict.status == "REJECTED_ZERO_ESTIMATE"
    assert verdict.decoy_gate_passed is True
    assert verdict.interval_audit.all_passed is False


def test_gatekeeper_persistence_and_performance(tmp_path: Path) -> None:
    cdir = tmp_path / "candidates"
    vdir = tmp_path / "verdicts"

    valid = build_valid_euler_anchored_candidate()
    broken = build_planted_broken_candidate()
    cpath_valid = save_candidate(valid, cdir)
    save_candidate(broken, cdir)

    # Also test malformed file handling
    bad_json = cdir / "malformed_001.json"
    bad_json.write_text("{not valid json", encoding="utf-8")

    verdicts = evaluate_candidates_dir(cdir, save=True, verdicts_dir=vdir)
    by_id = {v.candidate_id: v for v in verdicts}

    assert by_id[valid.candidate_id].status == "REDTEAM_PASSED"
    assert by_id[valid.candidate_id].elapsed_seconds < 5.0
    assert by_id[broken.candidate_id].status == "REJECTED_MISSING_PI_IDENTITY"
    assert by_id[broken.candidate_id].elapsed_seconds < 5.0
    assert by_id["malformed_001"].status == "REJECTED_MALFORMED"

    # Verify saved JSON round-trips cleanly against RedteamVerdict schema
    reloaded = load_verdict(vdir / f"{valid.candidate_id}.json")
    assert reloaded.status == "REDTEAM_PASSED"
    assert reloaded.interval_audit.precision_dps == 500

    # Verify single-file entrypoint
    single = evaluate_candidate_file(cpath_valid, save=False)
    assert single.status == "REDTEAM_PASSED"


def test_prove_tet3_nonint_certificate() -> None:
    cert = prove_tet2_and_tet3_nonint(precision_dps=500)
    assert cert["all_proved"] is True
    assert cert["tet2_pi"]["not_in_Z_proved"] is True
    assert cert["tet2_pi"]["lower_int_bound"] == 36
    assert cert["tet2_pi"]["upper_int_bound"] == 37
    assert cert["tet3_pi"]["not_in_Z_proved"] is True
    assert cert["tet3_pi"]["lower_int_bound"] == 1340164183006357435
    assert cert["tet3_pi"]["upper_int_bound"] == 1340164183006357436
    assert cert["tet4_pi_scale"]["estimated_decimal_digits"] == 666262452970848504


def test_self_test_runner() -> None:
    run_self_test()


def test_round2_odd_multiple_period_branch_pinning() -> None:
    # Unpinned rung=7 periodic candidate MUST fail with REJECTED_AMBIGUOUS_PERIOD_BRANCH
    unpinned = build_planted_unpinned_period_candidate()
    v_unpinned = evaluate_candidate(unpinned, save=False)
    assert v_unpinned.status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH"
    assert v_unpinned.decoy_gate_passed is False

    # Weak branch pin "x > 0" fails to rule out 3*pi and 5*pi
    weak = _make_candidate(
        candidate_id="weak_pin_r2",
        rung=7,
        branch_pinning_condition="x > 0",
    )
    assert evaluate_candidate(weak, save=False).status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH"

    # Circular branch pin referencing literal pi is rejected
    circular = _make_candidate(
        candidate_id="circular_pin_r2",
        rung=7,
        branch_pinning_condition="abs(x - pi) < 0.5",
    )
    assert evaluate_candidate(circular, save=False).status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH"

    # Valid Euler-pinned candidates pass
    for pin in ("3 < x < 4", "(x - 3)*(4 - x) > 0"):
        pinned = _make_candidate(
            candidate_id="valid_pin_r2",
            rung=7,
            branch_pinning_condition=pin,
        )
        v_ok = evaluate_candidate(pinned, save=False)
        assert v_ok.status == "REDTEAM_PASSED", f"Pin '{pin}' failed: {v_ok.failure_mode}"
        assert all(o.proof_broke_on_decoy for o in v_ok.decoy_outcomes)

    # Unique non-periodic identities pass WITHOUT branch_pinning_condition
    for uniq_expr in ("gamma(1/2)**2 - x", "4*atan(1) - x"):
        uniq = _make_candidate(
            candidate_id="uniq_id_r2",
            rung=7,
            residual_expr_sympy=uniq_expr,
            branch_pinning_condition=None,
        )
        v_uniq = evaluate_candidate(uniq, save=False)
        assert v_uniq.status == "REDTEAM_PASSED", f"{uniq_expr} failed: {v_uniq.failure_mode}"


def test_round2_sandbox_gate_security_timeout_and_kernels() -> None:
    # AST check blocks dangerous imports and dunder escapes
    for bad_src in (
        "import os\ndef evaluate_kernel(x_val, mp_ctx): return os.getcwd()",
        "import subprocess\ndef evaluate_kernel(x_val, mp_ctx): return 0",
        "def evaluate_kernel(x_val, mp_ctx): return open('/etc/passwd').read()",
        "def evaluate_kernel(x_val, mp_ctx): return ().__class__.__bases__",
        "def build(x): return x",
    ):
        ok, err = audit_program_ast(bad_src)
        assert ok is False, f"Expected AST rejection for: {bad_src}"
        assert err is not None

        cand_bad = _make_candidate(
            candidate_id="bad_ast",
            rung=7,
            branch_pinning_condition="3 < x < 4",
            synthesized_program_source=bad_src,
        )
        v_bad = evaluate_candidate(cand_bad, save=False)
        assert v_bad.status == "REJECTED_MALFORMED"

    # Infinite loop triggers REJECTED_SANDBOX_TIMEOUT
    loop_src = "def evaluate_kernel(x_val, mp_ctx):\n    while True:\n        pass\n"
    cand_loop = _make_candidate(
        candidate_id="loop_timeout",
        rung=7,
        branch_pinning_condition="3 < x < 4",
        synthesized_program_source=loop_src,
    )
    v_loop = evaluate_candidate(cand_loop, save=False, sandbox_timeout=0.3)
    assert v_loop.status == "REJECTED_SANDBOX_TIMEOUT"

    # Constant 0 kernel cheat is caught
    zero_src = "def evaluate_kernel(x_val, mp_ctx):\n    return x_val - x_val\n"
    cand_zero = _make_candidate(
        candidate_id="zero_kernel",
        rung=7,
        branch_pinning_condition="3 < x < 4",
        synthesized_program_source=zero_src,
    )
    v_zero = evaluate_candidate(cand_zero, save=False)
    assert v_zero.status == "REJECTED_MISSING_PI_IDENTITY"

    # Valid Round 2 sandboxed kernel (both numeric and symbolic signatures) passes < 5s
    valid_r2 = build_valid_round2_pinned_sandbox_candidate()
    v_r2 = evaluate_candidate(valid_r2, save=False)
    assert v_r2.status == "REDTEAM_PASSED"
    assert v_r2.elapsed_seconds < 5.0

    sym_src = (
        "import sympy as sp\n"
        "def evaluate_kernel(x_sym, consts):\n"
        "    return {'residual': sp.exp(sp.I * x_sym) + 1, 'branch_pin': '3 < x < 4'}\n"
    )
    cand_sym = _make_candidate(
        candidate_id="valid_sym_kernel",
        rung=7,
        branch_pinning_condition="3 < x < 4",
        synthesized_program_source=sym_src,
    )
    v_sym = evaluate_candidate(cand_sym, save=False)
    assert v_sym.status == "REDTEAM_PASSED"
    assert v_sym.elapsed_seconds < 5.0


def test_round2_2000_dps_auto_precision_and_round1_backward_compat() -> None:
    # Auto-selects 2000 dps when cert_dps > 500 and catches a 1200-digit false inequality
    cand_2000 = _make_candidate(
        candidate_id="high_dps_2000",
        rung=7,
        branch_pinning_condition="3 < x < 4",
        parameters={"cert_dps": 2000},
        inequalities=[
            InequalityCheckSpec(
                name="gamma_half_sq_exact_2000",
                lhs_expr="abs(gamma(0.5)**2 - x)",
                rhs_expr="1e-1900",
                relation="<",
            )
        ],
    )
    v_2000 = evaluate_candidate(cand_2000, save=False)
    assert v_2000.status == "REDTEAM_PASSED"
    assert v_2000.interval_audit.precision_dps == 2000
    assert v_2000.elapsed_seconds < 5.0

    # Verify all 22 Round 1 candidates re-verify identically without regression
    cand_files = sorted(CANDIDATES_DIR.glob("*.json"))
    round1_files = [p for p in cand_files if load_candidate(p).rung <= 4]
    assert len(round1_files) == 22
    for cpath in round1_files:
        orig_verdict = load_verdict(VERDICTS_DIR / cpath.name)
        re_verdict = evaluate_candidate_file(cpath, save=False)
        assert re_verdict.status == orig_verdict.status, (
            f"Round 1 regression on {cpath.name}: expected {orig_verdict.status}, got {re_verdict.status}"
        )


def test_round3_retires_odd_multiple_pi_rejection() -> None:
    # rung=9 periodic candidate WITHOUT branch pinning MUST pass (no REJECTED_AMBIGUOUS_PERIOD_BRANCH)
    r3_unpinned = build_round3_unpinned_periodic_candidate()
    v_r3 = evaluate_candidate(r3_unpinned, save=False)
    assert v_r3.status == "REDTEAM_PASSED", f"Round 3 periodic failed: {v_r3.failure_mode}"
    assert v_r3.decoy_gate_passed is True
    assert all(o.proof_broke_on_decoy for o in v_r3.decoy_outcomes)

    # Also test schema-validated Round 3 candidate via parameters={"round": 3} and sin(x)
    r3_meta = _make_candidate(
        candidate_id="r3_round_meta_sin",
        rung=8,
        residual_expr_sympy="sin(x)",
        branch_pinning_condition=None,
        parameters={"round": 3},
    )
    v_meta = evaluate_candidate(r3_meta, save=False)
    assert v_meta.status == "REDTEAM_PASSED", f"Round 3 metadata failed: {v_meta.failure_mode}"

    # Legacy Round 2 (rung=7) unpinned periodic candidate STILL fails for archive compatibility
    v_r2_legacy = evaluate_candidate(build_planted_unpinned_period_candidate(), save=False)
    assert v_r2_legacy.status == "REJECTED_AMBIGUOUS_PERIOD_BRANCH"


def test_round3_o3_superroot_falsification_in_1_3_and_3_4() -> None:
    # 1. Generic Track II inequality claiming tet4(x) not in Z for x > 1 fails in BOTH (1, 3) and (3, 4)
    res_generic = check_o3_superroot_falsification(
        [
            InequalityCheckSpec(name="x_gt_1", lhs_expr="x", rhs_expr="1", relation=">"),
            InequalityCheckSpec(name="tet2_gt_1", lhs_expr="tet2", rhs_expr="1", relation=">"),
        ]
    )
    assert res_generic.passed is False
    assert res_generic.region_1_3_count >= 6
    assert res_generic.region_3_4_count >= 6
    assert any(s.region == "(1, 3)" for s in res_generic.surviving_superroots)
    assert any(s.region == "(3, 4)" for s in res_generic.surviving_superroots)

    # 2. Localized 3 < x < 4 + tet2/tet3 bounds + finite Euler tolerance fails on genuine t_N in (3, 4)
    vuln = build_round3_o3_superroot_vulnerable_candidate()
    res_vuln = check_o3_superroot_falsification(vuln)
    assert res_vuln.passed is False
    assert all(s.region == "(3, 4)" for s in res_vuln.surviving_superroots)
    surv_names = {s.decoy_name for s in res_vuln.surviving_superroots}
    assert "ultra_near_pi_fourth_super_root_below" in surv_names
    assert "ultra_near_pi_fourth_super_root_above" in surv_names

    v_vuln = evaluate_candidate(vuln, save=False)
    assert v_vuln.status == "REJECTED_MISSING_PI_IDENTITY"
    assert v_vuln.counterexample_trace is not None
    assert "ultra_near_pi_fourth_super_root_below" in v_vuln.counterexample_trace

    # 3. Valid exact pi-identity breaks on all super-roots in both (1, 3) and (3, 4)
    res_valid = check_o3_superroot_falsification(build_round3_unpinned_periodic_candidate())
    assert res_valid.passed is True, res_valid.summary
    assert res_valid.surviving_superroots == ()
