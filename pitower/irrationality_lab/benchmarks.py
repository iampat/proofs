"""T3.1 benchmark suite runner and IrrationalityBenchmarkReport artifact emitter."""

from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

from contracts.schemas import IRRATIONALITY_DIR, IrrationalityBenchmarkReport, _write_json_strict
from irrationality_lab.hata_benchmark import certify_hata_asymptotics, verify_hata_exact_forms
from irrationality_lab.intervals import interval_to_str_pair, scalar_upper_bound_str
from irrationality_lab.szzb_family import SZZBParams, certify_szzb_asymptotics, verify_szzb_exact_forms


def run_t3_1_benchmarks(
    output_dir: Path | None = None,
    max_step: int = 200,
    dps: int = 120,
) -> list[IrrationalityBenchmarkReport]:
    """Run all three T3.1 refereed mu(pi) benchmarks and emit validated JSON artifacts."""
    target_dir = output_dir or IRRATIONALITY_DIR
    reports: list[IrrationalityBenchmarkReport] = []

    # 1. Hata (1993)
    hata_asym = certify_hata_asymptotics(dps=dps)
    hata_exact = verify_hata_exact_forms(hata_asym.dual_certification, max_n=max_step)
    hata_ub = scalar_upper_bound_str(hata_asym.mu_pi_interval, digits=18)
    hata_pub = "8.0161"
    hata_ok = bool(hata_asym.mu_pi_interval.b < mp.mpf(hata_pub))
    hata_report = IrrationalityBenchmarkReport(
        report_id="t3_1_hata_1993",
        deliverable_id="T3.1",
        benchmark_name="Hata (1993) Complexified Beukers Integral",
        target_constant="pi",
        parameters={"a1": [1, 0], "a2": [2, 0], "a3": [1, 1], "pole_order": 3},
        exact_forms_verified_up_to_n=hata_exact.max_n,
        padic_denominator_check_passed=hata_exact.padic_all_passed,
        three_term_degeneracy_rejected=hata_exact.three_term_guard_rejected_unpaired,
        saddle_point_exponent_interval=interval_to_str_pair(hata_asym.saddle_decay_interval),
        recurrence_root_exponent_interval=interval_to_str_pair(hata_asym.recurrence_decay_interval),
        certified_upper_bound=hata_ub,
        published_reference_bound=hata_pub,
        reproduced_within_tolerance=hata_ok,
        precision_dps=dps,
        notes=(
            "Reproduced Acta Arith. 63(4) (1993) Theorem 1.1 from integrand parameters alone; "
            "verified 3-term guard rejects unpaired Gamma_{1,1+i} while paired combination cancels ln 2."
        ),
    )
    reports.append(hata_report)

    # 2. Salikhov (2008 / 2010)
    sal_params = SZZBParams(a0=3, a1=3, b=5, P=5, u=1, v=2, window_mode="published_two_branch")
    sal_asym = certify_szzb_asymptotics(sal_params, with_creative_telescoping=True, dps=dps)
    assert sal_asym.dual_certification is not None and sal_asym.recurrence_decay_interval is not None
    sal_exact = verify_szzb_exact_forms(sal_params, sal_asym.dual_certification, max_step=max_step)
    sal_ub = scalar_upper_bound_str(sal_asym.mu_interval, digits=18)
    sal_pub = "7.6064"
    sal_ok = bool(sal_asym.mu_interval.b < mp.mpf(sal_pub))
    sal_report = IrrationalityBenchmarkReport(
        report_id="t3_1_salikhov_2008",
        deliverable_id="T3.1",
        benchmark_name="Salikhov (2008/2010) Symmetric Contour Integral",
        target_constant="pi",
        parameters={
            "a0": 3,
            "a1": 3,
            "b": 5,
            "P": 5,
            "w": [1, 2],
            "window_mode": "published_two_branch",
            "step_scale": sal_params.step_scale,
        },
        exact_forms_verified_up_to_n=sal_exact.max_step,
        padic_denominator_check_passed=sal_exact.padic_all_passed,
        three_term_degeneracy_rejected=sal_exact.three_term_collapsed,
        saddle_point_exponent_interval=interval_to_str_pair(sal_asym.saddle_decay_interval),
        recurrence_root_exponent_interval=interval_to_str_pair(sal_asym.recurrence_decay_interval),
        certified_upper_bound=sal_ub,
        published_reference_bound=sal_pub,
        reproduced_within_tolerance=sal_ok,
        precision_dps=dps,
        notes=(
            "Reproduced Russian Math. Surveys 63(3) (2008) with two-branch prime window; "
            "verified 200 even-step linear forms n=2..400."
        ),
    )
    reports.append(sal_report)

    # 3. Zeilberger-Zudilin (2020)
    zz_params = SZZBParams(a0=2, a1=2, b=3, P=5, u=1, v=2, window_mode="full")
    zz_asym = certify_szzb_asymptotics(zz_params, with_creative_telescoping=True, dps=dps)
    assert zz_asym.dual_certification is not None and zz_asym.recurrence_decay_interval is not None
    zz_exact = verify_szzb_exact_forms(zz_params, zz_asym.dual_certification, max_step=max_step)
    zz_ub = scalar_upper_bound_str(zz_asym.mu_interval, digits=18)
    zz_pub = "7.103206"
    zz_ok = bool(zz_asym.mu_interval.b < mp.mpf(zz_pub))
    zz_report = IrrationalityBenchmarkReport(
        report_id="t3_1_zz_2020",
        deliverable_id="T3.1",
        benchmark_name="Zeilberger-Zudilin (2020) Contour Integral",
        target_constant="pi",
        parameters={"a0": 2, "a1": 2, "b": 3, "P": 5, "w": [1, 2], "window_mode": "full"},
        exact_forms_verified_up_to_n=zz_exact.max_step,
        padic_denominator_check_passed=zz_exact.padic_all_passed,
        three_term_degeneracy_rejected=zz_exact.three_term_collapsed,
        saddle_point_exponent_interval=interval_to_str_pair(zz_asym.saddle_decay_interval),
        recurrence_root_exponent_interval=interval_to_str_pair(zz_asym.recurrence_decay_interval),
        certified_upper_bound=zz_ub,
        published_reference_bound=zz_pub,
        reproduced_within_tolerance=zz_ok,
        precision_dps=dps,
        notes=(
            "Reproduced Moscow J. Comb. Number Theory 9(4) (2020) arXiv:1912.06345 from "
            "(a0,a1,b)=(2,2,3) alone; verified all 1 <= n <= 200 Proposition 1 linear forms."
        ),
    )
    reports.append(zz_report)

    target_dir.mkdir(parents=True, exist_ok=True)
    for rep in reports:
        _write_json_strict(target_dir / f"{rep.report_id}.json", rep.model_dump())

    combined_text = json.dumps([rep.model_dump() for rep in reports], indent=2, sort_keys=True, allow_nan=False) + "\n"
    (target_dir / "t3_1_benchmarks.json").write_text(combined_text, encoding="utf-8")
    return reports


if __name__ == "__main__":
    emitted = run_t3_1_benchmarks()
    for r in emitted:
        print(f"{r.report_id}: certified={r.certified_upper_bound} < ref={r.published_reference_bound} ({r.reproduced_within_tolerance})")
