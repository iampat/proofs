"""Main entrypoint for PiTower Round 2 Track IV / Rung 7 Diophantine & PSLQ Laboratory.

Usage:
    python -m diophantine_lab.run_lab
"""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path
from typing import Any

from contracts.schemas import (
    DIOPHANTINE_DIR,
    DiophantineReport,
    save_diophantine_report,
)
from diophantine_lab.cf_scanner import (
    build_cf_report,
    scan_pi_tower_continued_fractions,
)
from diophantine_lab.modular_probes import build_prime_power_and_modular_report
from diophantine_lab.pslq_bounds import (
    build_pslq_report,
    run_pi_tower_pslq_suite,
)


def run_all_experiments(
    *,
    cf_precision_dps: int = 36000,
    pslq_precision_dps: int = 2000,
    prime_power_precision_dps: int = 10000,
    modular_precision_dps: int = 1000,
    output_dir: Path | None = None,
) -> dict[str, DiophantineReport]:
    """Execute the full Track IV (Rung 7) & Track V Diophantine/PSLQ suite and persist
    schema-validated `DiophantineReport` JSON files into `contracts/diophantine/`:
      - `cf_tet3_deep_scan.json`
      - `cf_lnpi_deep_scan.json`
      - `pslq_pi_tower_relations.json`
      - `prime_power_and_nesterenko_probes.json`
    """
    target_dir = output_dir or DIOPHANTINE_DIR
    target_dir.mkdir(parents=True, exist_ok=True)

    # 1. 25,000-50,000 digit Lehmer interval-certified CF scans
    cf_scans = scan_pi_tower_continued_fractions(precision_dps=cf_precision_dps)
    tet3_scan = cf_scans["tet3_pi"]
    lnpi_scan = cf_scans["ln_pi"]
    tet2_scan = cf_scans["tet2_pi"]
    log_tet4_scan = cf_scans["log_tet4"]
    pi_scan = cf_scans["pi"]

    tet3_report = build_cf_report(
        scan=tet3_scan,
        report_id="cf_tet3_deep_scan",
        target_quantity="tet3_pi = pi^(pi^pi)",
        extra_metrics={
            "companion_tet2_pi_scan": {
                "a0": tet2_scan.a0,
                "num_certified_partial_quotients": tet2_scan.num_certified_quotients,
                "khinchin_geometric_mean": round(tet2_scan.khinchin_geometric_mean, 8),
                "levy_growth_rate": round(tet2_scan.levy_growth_rate, 8),
                "max_partial_quotient": tet2_scan.max_partial_quotient,
                "max_partial_quotient_index": tet2_scan.max_partial_quotient_index,
                "log10_q_max": round(tet2_scan.log10_q_max, 4),
                "first_20_quotients": tet2_scan.quotients[:20],
            },
            "companion_log_tet4_scan": {
                "a0": log_tet4_scan.a0,
                "num_certified_partial_quotients": log_tet4_scan.num_certified_quotients,
                "khinchin_geometric_mean": round(log_tet4_scan.khinchin_geometric_mean, 8),
                "levy_growth_rate": round(log_tet4_scan.levy_growth_rate, 8),
                "max_partial_quotient": log_tet4_scan.max_partial_quotient,
                "max_partial_quotient_index": log_tet4_scan.max_partial_quotient_index,
                "log10_q_max": round(log_tet4_scan.log10_q_max, 4),
                "first_20_quotients": log_tet4_scan.quotients[:20],
            },
        },
    )

    lnpi_report = build_cf_report(
        scan=lnpi_scan,
        report_id="cf_lnpi_deep_scan",
        target_quantity="ln(pi)",
        extra_metrics={
            "companion_pi_scan": {
                "a0": pi_scan.a0,
                "num_certified_partial_quotients": pi_scan.num_certified_quotients,
                "khinchin_geometric_mean": round(pi_scan.khinchin_geometric_mean, 8),
                "levy_growth_rate": round(pi_scan.levy_growth_rate, 8),
                "max_partial_quotient": pi_scan.max_partial_quotient,
                "max_partial_quotient_index": pi_scan.max_partial_quotient_index,
                "log10_q_max": round(pi_scan.log10_q_max, 4),
                "first_20_quotients": pi_scan.quotients[:20],
            }
        },
    )

    # 2. 2,000-digit PSLQ integer-relation norm bounds
    pslq_certs = run_pi_tower_pslq_suite(precision_dps=pslq_precision_dps)
    pslq_report = build_pslq_report(
        certificates=pslq_certs,
        precision_dps=pslq_precision_dps,
        report_id="pslq_pi_tower_relations",
    )

    # 3. Prime-power CF probes & Nesterenko Eisenstein modular diagnostics
    modular_report = build_prime_power_and_modular_report(
        cf_precision_dps=prime_power_precision_dps,
        modular_precision_dps=modular_precision_dps,
        report_id="prime_power_and_nesterenko_probes",
    )

    reports = {
        tet3_report.report_id: tet3_report,
        lnpi_report.report_id: lnpi_report,
        pslq_report.report_id: pslq_report,
        modular_report.report_id: modular_report,
    }

    for report in reports.values():
        save_diophantine_report(report, directory=target_dir)

    return reports


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m diophantine_lab.run_lab",
        description="Run PiTower Round 2 Deep Diophantine & PSLQ Laboratory",
    )
    parser.add_argument(
        "--cf-dps",
        type=int,
        default=36000,
        help="Decimal digits of precision for deep continued-fraction scans (default: 36000).",
    )
    parser.add_argument(
        "--pslq-dps",
        type=int,
        default=2000,
        help="Decimal digits of precision for PSLQ integer-relation searches (default: 2000).",
    )
    parser.add_argument(
        "--prime-power-dps",
        type=int,
        default=10000,
        help="Decimal digits of precision for prime-power tet3_pi/k CF scans (default: 10000).",
    )
    parser.add_argument(
        "--modular-dps",
        type=int,
        default=1000,
        help="Decimal digits of precision for Ramanujan/Eisenstein modular evaluation (default: 1000).",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=DIOPHANTINE_DIR,
        help="Output directory for DiophantineReport JSONs.",
    )
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    reports = run_all_experiments(
        cf_precision_dps=args.cf_dps,
        pslq_precision_dps=args.pslq_dps,
        prime_power_precision_dps=args.prime_power_dps,
        modular_precision_dps=args.modular_dps,
        output_dir=args.output_dir,
    )
    elapsed = time.perf_counter() - t0

    summary_payload: dict[str, Any] = {
        "status": "DIOPHANTINE_READY",
        "elapsed_seconds": round(elapsed, 3),
        "reports_written": [str(args.output_dir / f"{rid}.json") for rid in reports],
        "headlines": {
            rid: {
                "target_quantity": rep.target_quantity,
                "precision_dps": rep.precision_dps,
                "certified_norm_lower_bound": rep.certified_norm_lower_bound,
                "summary": rep.summary,
            }
            for rid, rep in reports.items()
        },
    }
    print(json.dumps(summary_payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
