"""Standalone rigorous 500-digit mpmath.iv baseline proof that tet2(pi) and tet3(pi) are not integers.

Runnable via:
    python -m redteam_filter.prove_tet3_nonint

Proves rigorously using interval arithmetic at 500 decimal digits:
    36 < pi^pi < 37                                     ==> tet2(pi) not in Z
    1340164183006357435 < pi^(pi^pi) < 1340164183006357436 ==> tet3(pi) not in Z
"""

from __future__ import annotations

import json
import sys
from contextlib import contextmanager
from typing import Any, Iterator

import mpmath as mp
from mpmath import iv

EXPECTED_TET2_FLOOR = 36
EXPECTED_TET2_CEIL = 37
EXPECTED_TET3_FLOOR = 1340164183006357435
EXPECTED_TET3_CEIL = 1340164183006357436


@contextmanager
def iv_workdps(dps: int) -> Iterator[None]:
    """Temporarily set mpmath.iv decimal precision and restore it cleanly."""
    old_dps = iv.dps
    iv.dps = dps
    try:
        yield
    finally:
        iv.dps = old_dps


def prove_tet2_and_tet3_nonint(precision_dps: int = 500) -> dict[str, Any]:
    """Compute rigorous mpmath.iv enclosures certifying tet2(pi) and tet3(pi) are non-integers.

    Returns a structured certificate dictionary with verified strict integer bounds.
    """
    if precision_dps < 50:
        raise ValueError("precision_dps must be at least 50 for rigorous tet3 enclosure.")

    with iv_workdps(precision_dps):
        pi_iv = iv.pi
        tet2_iv = pi_iv ** pi_iv
        tet3_iv = pi_iv ** tet2_iv
        log_tet4_iv = tet3_iv * iv.log(pi_iv)
        log10_tet4_iv = log_tet4_iv / iv.log(iv.mpf(10))

        # Rigorous endpoint checks: every value in tet2_iv strictly lies in (36, 37)
        tet2_strict_lower = (tet2_iv > iv.mpf(EXPECTED_TET2_FLOOR)) is True
        tet2_strict_upper = (tet2_iv < iv.mpf(EXPECTED_TET2_CEIL)) is True
        tet2_proved = tet2_strict_lower and tet2_strict_upper

        # Rigorous endpoint checks: every value in tet3_iv strictly lies in (floor, ceil)
        tet3_strict_lower = (tet3_iv > iv.mpf(EXPECTED_TET3_FLOOR)) is True
        tet3_strict_upper = (tet3_iv < iv.mpf(EXPECTED_TET3_CEIL)) is True
        tet3_proved = tet3_strict_lower and tet3_strict_upper

        with mp.workdps(max(precision_dps + 20, 60)):
            tet2_lo_mp = mp.make_mpf(tet2_iv._mpi_[0])
            tet2_hi_mp = mp.make_mpf(tet2_iv._mpi_[1])
            tet3_lo_mp = mp.make_mpf(tet3_iv._mpi_[0])
            tet3_hi_mp = mp.make_mpf(tet3_iv._mpi_[1])
            log10_tet4_lo_mp = mp.make_mpf(log10_tet4_iv._mpi_[0])
            log10_tet4_hi_mp = mp.make_mpf(log10_tet4_iv._mpi_[1])

            tet2_width = tet2_hi_mp - tet2_lo_mp
            tet3_width = tet3_hi_mp - tet3_lo_mp

            tet2_frac_lo = tet2_lo_mp - EXPECTED_TET2_FLOOR
            tet2_frac_hi = tet2_hi_mp - EXPECTED_TET2_FLOOR
            tet3_frac_lo = tet3_lo_mp - EXPECTED_TET3_FLOOR
            tet3_frac_hi = tet3_hi_mp - EXPECTED_TET3_FLOOR

            tet2_dist_to_int_lower = min(tet2_frac_lo, mp.mpf(1) - tet2_frac_hi)
            tet3_dist_to_int_lower = min(tet3_frac_lo, mp.mpf(1) - tet3_frac_hi)

            cert: dict[str, Any] = {
                "precision_dps": precision_dps,
                "all_proved": bool(tet2_proved and tet3_proved),
                "tet2_pi": {
                    "expression": "pi^pi",
                    "lower_int_bound": EXPECTED_TET2_FLOOR,
                    "upper_int_bound": EXPECTED_TET2_CEIL,
                    "strict_lower_certified": tet2_strict_lower,
                    "strict_upper_certified": tet2_strict_upper,
                    "not_in_Z_proved": tet2_proved,
                    "interval_lower_str": mp.nstr(tet2_lo_mp, 40),
                    "interval_upper_str": mp.nstr(tet2_hi_mp, 40),
                    "interval_width_str": mp.nstr(tet2_width, 10),
                    "distance_to_Z_lower_bound": mp.nstr(tet2_dist_to_int_lower, 20),
                },
                "tet3_pi": {
                    "expression": "pi^(pi^pi)",
                    "lower_int_bound": EXPECTED_TET3_FLOOR,
                    "upper_int_bound": EXPECTED_TET3_CEIL,
                    "strict_lower_certified": tet3_strict_lower,
                    "strict_upper_certified": tet3_strict_upper,
                    "not_in_Z_proved": tet3_proved,
                    "interval_lower_str": mp.nstr(tet3_lo_mp, 45),
                    "interval_upper_str": mp.nstr(tet3_hi_mp, 45),
                    "interval_width_str": mp.nstr(tet3_width, 10),
                    "distance_to_Z_lower_bound": mp.nstr(tet3_dist_to_int_lower, 20),
                },
                "tet4_pi_scale": {
                    "expression": "log10(pi^(pi^(pi^pi))) = tet3(pi) * log10(pi)",
                    "log10_lower_str": mp.nstr(log10_tet4_lo_mp, 30),
                    "log10_upper_str": mp.nstr(log10_tet4_hi_mp, 30),
                    "estimated_decimal_digits": int(mp.floor(log10_tet4_lo_mp)) + 1,
                },
            }

    return cert


def main() -> int:
    cert = prove_tet2_and_tet3_nonint(precision_dps=500)
    t2 = cert["tet2_pi"]
    t3 = cert["tet3_pi"]
    t4 = cert["tet4_pi_scale"]

    print(f"=== PiTower Rigorous Interval Proof (mpmath.iv, {cert['precision_dps']} dps) ===")
    print(
        f"[tet2_pi] {t2['lower_int_bound']} < pi^pi < {t2['upper_int_bound']} : "
        f"PROVED={t2['not_in_Z_proved']}"
    )
    print(f"          enclosure : [{t2['interval_lower_str']}, {t2['interval_upper_str']}]")
    print(f"          width     : {t2['interval_width_str']}, dist(tet2, Z) >= {t2['distance_to_Z_lower_bound']}")
    print(
        f"[tet3_pi] {t3['lower_int_bound']} < pi^(pi^pi) < {t3['upper_int_bound']} : "
        f"PROVED={t3['not_in_Z_proved']}"
    )
    print(f"          enclosure : [{t3['interval_lower_str']}, {t3['interval_upper_str']}]")
    print(f"          width     : {t3['interval_width_str']}, dist(tet3, Z) >= {t3['distance_to_Z_lower_bound']}")
    print(
        f"[tet4_pi] decimal digits ~= {t4['estimated_decimal_digits']} "
        f"(log10 in [{t4['log10_lower_str']}, {t4['log10_upper_str']}])"
    )
    print(json.dumps(cert, indent=2))
    return 0 if cert["all_proved"] else 1


if __name__ == "__main__":
    sys.exit(main())
