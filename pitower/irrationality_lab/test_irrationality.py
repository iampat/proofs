"""Comprehensive pytest suite for T3.1 Certified Irrationality-Measure Benchmark Suite."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest
import sympy as sp

from contracts.schemas import IRRATIONALITY_DIR, IrrationalityBenchmarkReport
from irrationality_lab.benchmarks import run_t3_1_benchmarks
from irrationality_lab.degeneracy_guard import (
    LinearFormDecomposition,
    ThreeTermDegeneracyError,
    assert_two_term_pi_form,
    check_rational_integral_3term_collapse,
)
from irrationality_lab.giraudin_analysis import (
    giraudin_ray_mu_from_window,
    giraudin_slice_series_iv,
    verify_bai_open_chamber,
    verify_machin_and_symmetry_necessity,
)
from irrationality_lab.hata_benchmark import certify_hata_asymptotics, verify_hata_exact_forms
from irrationality_lab.intervals import intervals_overlap
from irrationality_lab.period_probes import (
    certify_rv01_zeta3,
    certify_rv96_zeta2,
    certify_zudilin_zeta2_first,
    run_bounded_period_probe,
    verify_beukers_apery_dual_and_exact_forms,
)
from irrationality_lab.szzb_family import (
    SZZBParams,
    certify_szzb_asymptotics,
    verify_szzb_exact_forms,
)


def test_zero_hardcoded_exponents_in_library_source() -> None:
    """O4 kill criterion: library modules must derive bounds from parameters, never hardcode them."""
    lab_dir = Path(__file__).resolve().parent
    forbidden_literals = (
        "8.016045",
        "7.606308",
        "7.103205",
        "7.016045",
        "7.101862832356",
        "5.441242",
        "5.513890",
    )
    for py_path in sorted(lab_dir.glob("*.py")):
        if py_path.name.startswith("test_"):
            continue
        text = py_path.read_text(encoding="utf-8")
        for lit in forbidden_literals:
            assert lit not in text, f"Forbidden hardcoded exponent {lit!r} found in {py_path.name}"


def test_three_term_degeneracy_guard() -> None:
    """Reject non-collapsing (1, pi, ln 2) forms and accept genuine 2-term pi forms."""
    # 1. Explicit non-collapsing synthetic 3-term form: a_n + b_n*pi + c_n*ln(2) with c_n != 0
    bad_form = LinearFormDecomposition(
        label="synthetic_3term",
        a_re=Fraction(1, 3),
        a_im=Fraction(0),
        b_re=Fraction(1, 4),
        b_im=Fraction(0),
        c_ln2_re=Fraction(1, 2),
        c_ln2_im=Fraction(0),
    )
    with pytest.raises(ThreeTermDegeneracyError):
        assert_two_term_pi_form(bad_form)

    # 2. Real integral int_0^1 (1 + 2x)/(1 + x^2) dx = pi/4 + ln(2) has non-collapsing ln(2)
    x = sp.Symbol("x")
    with pytest.raises(ThreeTermDegeneracyError):
        check_rational_integral_3term_collapse(
            (1 + 2 * x) / (1 + x**2),
            x,
            sp.Integer(0),
            sp.Integer(1),
            label="asymmetric_real_arctan_log2",
        )

    # 3. Asymmetric SZZB(3,3,5) at odd n=1 breaks symmetry R(-t) = R(t) and fails Machin collapse
    odd_sal = 5 * x**3 * (x**4 + 6 * x**2 + 25) ** 3 / (25 - x**2) ** 6
    with pytest.raises(ThreeTermDegeneracyError):
        check_rational_integral_3term_collapse(
            odd_sal,
            x,
            -1 - 2 * sp.I,
            -1 + 2 * sp.I,
            label="odd_n_salikhov_non_symmetric",
        )

    # 4. Valid 2-term pi form (c_n == 0) passes
    good_form = LinearFormDecomposition(
        label="valid_2term_pi",
        a_re=Fraction(-22, 7),
        a_im=Fraction(0),
        b_re=Fraction(1, 1),
        b_im=Fraction(0),
        c_ln2_re=Fraction(0),
        c_ln2_im=Fraction(0),
    )
    assert_two_term_pi_form(good_form)


def test_hata_1993_benchmark() -> None:
    """Reproduce Hata (1993) mu(pi) <= 8.016045... < 8.0161 with n <= 200 exact & dual checks."""
    asym = certify_hata_asymptotics(dps=100)
    assert intervals_overlap(asym.saddle_decay_interval, asym.recurrence_decay_interval)
    assert abs(asym.mu_pi_interval.b - mp.mpf("8.01604539062965")) < mp.mpf("1e-12")
    assert asym.mu_pi_interval.b < mp.mpf("8.0161")

    exact = verify_hata_exact_forms(asym.dual_certification, max_n=200)
    assert exact.padic_all_passed
    assert exact.nonvanishing_all_passed
    assert exact.quadrature_all_passed
    assert exact.three_term_guard_rejected_unpaired


def test_salikhov_2008_benchmark() -> None:
    """Reproduce Salikhov (2008) mu(pi) <= 7.606308... < 7.6064 and check full 3-branch window."""
    params_pub = SZZBParams(a0=3, a1=3, b=5, P=5, u=1, v=2, window_mode="published_two_branch")
    asym = certify_szzb_asymptotics(params_pub, with_creative_telescoping=True, dps=120)
    assert asym.dual_certification is not None
    assert asym.recurrence_decay_interval is not None
    assert intervals_overlap(asym.saddle_decay_interval, asym.recurrence_decay_interval)
    assert abs(asym.mu_interval.b - mp.mpf("7.606308520711191")) < mp.mpf("1e-12")
    assert asym.mu_interval.b < mp.mpf("7.6064")

    exact = verify_szzb_exact_forms(params_pub, asym.dual_certification, max_step=200)
    assert exact.padic_all_passed
    assert exact.nonvanishing_all_passed
    assert exact.quadrature_all_passed

    # Full three-branch window on the same integrand yields ~7.4147395226
    params_full = SZZBParams(a0=3, a1=3, b=5, P=5, u=1, v=2, window_mode="full")
    asym_full = certify_szzb_asymptotics(params_full, with_creative_telescoping=False, dps=80)
    assert asym_full.mu_interval.b < mp.mpf("7.4148")


def test_zz_2020_benchmark_and_scale_invariance() -> None:
    """Reproduce ZZ (2020) mu(pi) <= 7.103205334137... < 7.103206 with 1 <= n <= 200 checks."""
    params = SZZBParams(a0=2, a1=2, b=3, P=5, u=1, v=2, window_mode="full")
    asym = certify_szzb_asymptotics(params, with_creative_telescoping=True, dps=120)
    assert asym.dual_certification is not None
    assert asym.recurrence_decay_interval is not None
    assert intervals_overlap(asym.saddle_decay_interval, asym.recurrence_decay_interval)
    assert abs(asym.mu_interval.b - mp.mpf("7.1032053341370017")) < mp.mpf("1e-14")
    assert asym.mu_interval.b < mp.mpf("7.103206")

    exact = verify_szzb_exact_forms(params, asym.dual_certification, max_step=200)
    assert exact.padic_all_passed
    assert exact.nonvanishing_all_passed
    assert exact.quadrature_all_passed

    # Scale invariance check: (4, 4, 6) = 2 * (2, 2, 3) yields identical mu
    scaled_params = SZZBParams(a0=4, a1=4, b=6, P=5, u=1, v=2, window_mode="full")
    scaled_asym = certify_szzb_asymptotics(scaled_params, with_creative_telescoping=False, dps=80)
    assert intervals_overlap(asym.mu_interval, scaled_asym.mu_interval)


def test_t3_1_artifacts_validate_against_schema(tmp_path: Path) -> None:
    """Emit reports into tmp_path and also validate committed contracts/irrationality JSONs."""
    reports = run_t3_1_benchmarks(output_dir=tmp_path, max_step=20, dps=100)
    assert len(reports) == 3
    assert all(r.reproduced_within_tolerance for r in reports)
    assert all(r.padic_denominator_check_passed for r in reports)
    assert all(r.three_term_degeneracy_rejected for r in reports)

    combined_path = IRRATIONALITY_DIR / "t3_1_benchmarks.json"
    assert combined_path.is_file(), f"Missing {combined_path}"
    raw_list = json.loads(combined_path.read_text(encoding="utf-8"))
    assert isinstance(raw_list, list) and len(raw_list) == 3
    validated = [IrrationalityBenchmarkReport.model_validate(item) for item in raw_list]
    for item in validated:
        assert item.deliverable_id == "T3.1"
        assert item.exact_forms_verified_up_to_n == 200
        assert item.padic_denominator_check_passed is True
        assert item.three_term_degeneracy_rejected is True
        assert item.reproduced_within_tolerance is True
        assert mp.mpf(item.certified_upper_bound) < mp.mpf(item.published_reference_bound)
        indiv_path = IRRATIONALITY_DIR / f"{item.report_id}.json"
        assert indiv_path.is_file()
        IrrationalityBenchmarkReport.model_validate_json(indiv_path.read_text(encoding="utf-8"))


def test_t3_2a_bai_giraudin_replication() -> None:
    """Replicate Bai (1857,1857,2785), Giraudin closed-form law, necessity, and local Q=3714 floor."""
    bai_params = SZZBParams(a0=1857, a1=1857, b=2785, P=5, u=1, v=2, window_mode="full")
    assert verify_bai_open_chamber(bai_params)

    bai_asym = certify_szzb_asymptotics(
        bai_params,
        with_creative_telescoping=False,
        with_modular_poincare_perron=True,
        dps=60,
    )
    assert bai_asym.recurrence_decay_interval is not None
    assert intervals_overlap(bai_asym.saddle_decay_interval, bai_asym.recurrence_decay_interval)
    assert abs(bai_asym.mu_interval.b - mp.mpf("7.1018628323563508")) < mp.mpf("1e-12")
    assert bai_asym.mu_interval.b < mp.mpf("7.101862832357")
    assert len(bai_asym.window_segments) == 2784

    # Scale invariance of W and mu on (2k, 2k, 3k)
    base_s = certify_szzb_asymptotics(
        SZZBParams(a0=2, a1=2, b=3, P=5, u=1, v=2), with_creative_telescoping=False, dps=60
    )
    triple_s = certify_szzb_asymptotics(
        SZZBParams(a0=6, a1=6, b=9, P=5, u=1, v=2), with_creative_telescoping=False, dps=60
    )
    assert intervals_overlap(base_s.mu_interval, triple_s.mu_interval)
    assert intervals_overlap(3 * base_s.W_interval, triple_s.W_interval)

    # Slice series consistency at Q = 10 -> (5, 5, 7)
    slice_w = giraudin_slice_series_iv(Fraction(10), dps=50, max_m=1500)
    win_eval = giraudin_ray_mu_from_window(5, 5, 7, dps=50)
    assert abs((slice_w.a + slice_w.b) / 2 - (win_eval.W_interval.a + win_eval.W_interval.b) / 2 / 5) < mp.mpf("1e-3")

    # Machin/symmetry necessity + degeneracy guard + x=1 cusp
    adm_count, guard_ok, cusp_ok = verify_machin_and_symmetry_necessity()
    assert adm_count == 32
    assert guard_ok and cusp_ok

    # Neighbor comparison confirming Bai (1857,1857,2785) beats adjacent primitive k=2 points
    left_nb = giraudin_ray_mu_from_window(1856, 1856, 2783, dps=50)
    right_nb = giraudin_ray_mu_from_window(1858, 1858, 2786, dps=50)
    assert bai_asym.mu_interval.b < left_nb.mu_interval.a
    assert bai_asym.mu_interval.b < right_nb.mu_interval.a

    # Validate committed artifact
    t3_2a_path = IRRATIONALITY_DIR / "t3_2a_bai_giraudin.json"
    assert t3_2a_path.is_file()
    rep = IrrationalityBenchmarkReport.model_validate_json(t3_2a_path.read_text(encoding="utf-8"))
    assert rep.deliverable_id == "T3.2a"
    assert rep.reproduced_within_tolerance is True
    assert mp.mpf(rep.certified_upper_bound) < mp.mpf("7.101862832357")


def test_t3_3_honest_period_probes_and_barrier() -> None:
    """Reproduce Beukers & Rhin-Viola zeta(2)/zeta(3) bounds and validate honest T3.3 report."""
    ok2, ok3 = verify_beukers_apery_dual_and_exact_forms(max_n=50, dps=60)
    assert ok2 and ok3

    b2 = certify_rv96_zeta2(1, 1, 1, 1, 1, dps=60)
    assert abs(b2.mu_interval.b - mp.mpf("11.8507821910523")) < mp.mpf("1e-10")

    rv96 = certify_rv96_zeta2(12, 12, 14, 14, 13, dps=60)
    assert abs(rv96.mu_interval.b - mp.mpf("5.44124250745141")) < mp.mpf("1e-10")

    zud = certify_zudilin_zeta2_first((7, 6, 5, 8), 14, dps=60)
    assert abs(zud.mu_interval.b - mp.mpf("5.57728968280464")) < mp.mpf("1e-10")

    b3 = certify_rv01_zeta3(1, 1, 1, 1, 1, 1, 1, 1, dps=60)
    assert abs(b3.mu_interval.b - mp.mpf("13.4178202333538")) < mp.mpf("1e-10")

    rv01 = certify_rv01_zeta3(16, 17, 19, 15, 12, 11, 9, 13, dps=60)
    assert abs(rv01.mu_interval.b - mp.mpf("5.51389062685301")) < mp.mpf("1e-10")

    probe = run_bounded_period_probe(dps=60)
    assert probe["beats_2026_baseline"] is False

    t3_3_path = IRRATIONALITY_DIR / "t3_3_probe_report.json"
    assert t3_3_path.is_file()
    rep = IrrationalityBenchmarkReport.model_validate_json(t3_3_path.read_text(encoding="utf-8"))
    assert rep.deliverable_id == "T3.3"
    assert rep.reproduced_within_tolerance is False
    assert rep.parameters["breakthrough_claimed"] is False
