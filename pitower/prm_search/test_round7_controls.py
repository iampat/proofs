"""Tests for prm_search.round7_controls: Round 7 Phase 0 controls (A5, A6), tet4(e) and trees.

Runtime target: under 15 s. The tet4(e) enclosure at 5.5 million bits is computed directly, with
its two directed-rounding chains in two worker processes. The mpmath.iv run of tet4(e) (about a
minute) is left to the benchmark command. On smaller rungs the two libraries are compared exactly:
the mpmath.iv enclosure must contain the MPFR one.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
from mpmath import iv
import pytest

from compute_frontier.ladder_check import FAST_RUNGS, compute_pi_cost_model
from prm_search.round7_controls import (
    DEFAULT_LADDER,
    SUPER_ROOT_TARGETS,
    TREE_HEIGHTS,
    TREE_M_MAX,
    Dyadic,
    base2_control,
    base3_control,
    bit_dependence_experiment,
    certify_fourth_super_root,
    certify_tower_fraction,
    compare_methods,
    exp_cost_model,
    extrapolate_cost,
    fit_power_law,
    multiplication_cost_model,
    odd_multiple_controls,
    p_adic_valuation,
    parse_base,
    pi_sensitivity,
    pi_target_precision,
    precision_bits,
    read_enclosure,
    run_rung_in_subprocess,
    tet3_pi_certificates,
    tower_parameters,
    tree_count_diagnostics,
    tree_counts,
    tree_function_order_profile,
    tree_counts_cauchy,
    tree_counts_from_tower_series,
    tree_height_census,
)
from redteam_filter.prove_tet3_nonint import EXPECTED_TET3_FLOOR

T5_1_REPORT = Path(__file__).resolve().parent.parent / "compute_frontier" / "t5_1_ladder_report.json"

# Certified in this module by both libraries (see phase0_controls_benchmark.md).
TET4_E_FRAC_40 = "2212029997921176538924919342159917956853"
TET3_PI_FRAC_40 = "2974491296401314150993749745734992377879"
TET4_5_2_FRAC_40 = "2650151911484744427099157034902718978227"


def _t5_1_prefixes() -> dict[str, str]:
    data = json.loads(T5_1_REPORT.read_text(encoding="utf-8"))
    return {r["base_label"]: r["frac_prefix_low"] for r in data["rungs"]}


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------


def test_dyadic_arithmetic_is_exact() -> None:
    x = Dyadic(5, -1)  # 2.5
    assert x.floor() == 2
    assert Dyadic(-5, -1).floor() == -3
    assert (x - Dyadic.from_int(2)).digits_after_point(4) == "5000"
    assert Dyadic(12, 3).normalized() == Dyadic(3, 5)
    assert Dyadic(0, 7).normalized() == Dyadic(0, 0)
    assert Dyadic(3, -2).compare(Dyadic(6, -3)) == 0
    big = Dyadic((1 << 200) + 1, -200)
    assert Dyadic.from_mpf(big.to_mpf()) == big  # to_mpf does not round


def test_read_enclosure_certifies_only_what_it_should() -> None:
    ok = read_enclosure(Dyadic(9, -2), Dyadic(11, -2), n_digits=3)  # [2.25, 2.75]
    assert ok.floor_equal and ok.certified_non_integer
    assert (ok.frac_digits_lower, ok.frac_digits_upper, ok.frac_digits_certified) == ("250", "750", "")
    assert ok.log2_distance_to_integers_lower_bound == -2.0
    straddle = read_enclosure(Dyadic(7, -2), Dyadic(9, -2))  # [1.75, 2.25] contains 2
    assert not straddle.floor_equal and not straddle.certified_non_integer
    exact_int = read_enclosure(Dyadic.from_int(3), Dyadic(13, -2))  # [3, 3.25]: may be the integer 3
    assert exact_int.floor_equal and not exact_int.certified_non_integer


def test_results_do_not_depend_on_global_precision() -> None:
    old_mp, old_iv = mp.mp.prec, iv.prec
    try:
        mp.mp.dps, iv.dps = 7, 9
        first = tower_parameters(parse_base("e"), 4)
        with precision_bits(400):
            pass
        assert (mp.mp.dps, iv.dps) == (7, 9)
        mp.mp.dps, iv.dps = 60, 3
        second = tower_parameters(parse_base("e"), 4)
        assert first == second
        assert (mp.mp.dps, iv.dps) == (60, 3)
    finally:
        mp.mp.prec, iv.prec = old_mp, old_iv


# ---------------------------------------------------------------------------
# A5: negative controls
# ---------------------------------------------------------------------------


def test_base2_control_exact_identity() -> None:
    out = base2_control()
    assert out["towers_exact"] == [2, 4, 16, 65536]
    assert out["tet3_times_log_base_equals_log_N_exactly"] is True
    for row in out["interval_residuals"]:
        assert row["contains_zero"] is True
        assert row["log2_width"] < -(row["precision_bits"] - 10)


def test_base3_control_digits_and_trailing_digits() -> None:
    out = base3_control()
    assert out["tet3_3"] == 3**27 == 7_625_597_484_987
    digits = {row["decimal_digits"] for row in out["per_precision"]}
    assert digits == {3_638_334_640_025}
    leads = [row["leading_digits_certified"] for row in out["per_precision"]]
    assert leads[0] == leads[1] == "12580142906274913178"
    assert out["trailing_digits_crt_agree"] is True
    assert out["trailing_digits"] == f"{pow(3, 3**27, 10**20):020d}"


@pytest.mark.parametrize("N", SUPER_ROOT_TARGETS)
def test_fourth_super_roots_are_certified(N: int) -> None:
    cert = certify_fourth_super_root(N)
    assert cert.sign_change_certified
    assert cert.euler_residual_positive
    assert float(cert.euler_residual_lower_bound) > 1.0  # t_N lies in (1, 3), far from pi
    assert float(cert.tet4_epsilon_upper_bound) < 1e-40
    assert cert.log2_width < -158
    assert cert.contains_two is (N == 65536)  # tet4(2) = 65536, so t_65536 = 2


@pytest.mark.parametrize("N", (2, 3, 10))
def test_super_root_matches_independent_bisection(N: int) -> None:
    cert = certify_fourth_super_root(N)
    with mp.workprec(200):
        target = mp.log(N)
        lo, hi = mp.mpf("1.01"), mp.mpf(3)
        for _ in range(180):
            mid = (lo + hi) / 2
            if mp.exp(mp.exp(mid * mp.log(mid)) * mp.log(mid)) * mp.log(mid) < target:
                lo = mid
            else:
                hi = mid
        assert abs(lo - mp.mpf(cert.approx)) < mp.mpf("1e-38")


def test_pi_sensitivity_matches_round3_cost_model() -> None:
    cost = compute_pi_cost_model()
    for prec in (256, 512):
        s = pi_sensitivity(prec)
        assert s.decimal_digits_tet4_pi == cost.total_decimal_digits_pi == 666_262_452_970_848_504
        assert s.bits_needed_tet4_pi == cost.p_star_bits_ceil == 2_213_275_961_092_431_623
        assert abs(float(s.sensitivity_bits_at_pi[0]) - cost.gap_to_round2_superroot_bits) < 1e-6
        assert s.containment_certified
        # A super-root agrees with pi to more than 6.66e17 decimal places.
        assert s.agreement_decimal_places_lower == 666_262_452_970_848_524
        assert s.agreement_decimal_places_lower > 6.66e17
        with mp.workdps(40):  # exponents near 6.7e17 need more than float precision
            lo, hi = (mp.mpf(v) for v in s.log10_spacing_bracket)
            centre = -mp.mpf(s.log10_derivative_at_pi[0])
            assert lo < centre < hi and hi - lo < 1
            assert mp.mpf(s.log10_euler_residual_at_nearest_root_upper) == mp.mpf(s.log10_nearest_root_distance_upper)
            assert mp.mpf(s.log10_nearest_root_distance_upper) < -mp.mpf("6.66e17")


def test_odd_multiples_satisfy_euler_but_leave_3_4() -> None:
    rows = {r["multiplier"]: r for r in odd_multiple_controls()}
    assert rows[1]["certified_inside_3_4"] and rows[1]["euler_residual_contains_zero"]
    for k in (3, 5, -1):
        assert rows[k]["euler_residual_contains_zero"]
        assert rows[k]["log2_euler_residual_upper"] < -240
        assert rows[k]["certified_outside_3_4"] and not rows[k]["certified_inside_3_4"]


# ---------------------------------------------------------------------------
# A6: positive controls
# ---------------------------------------------------------------------------


def test_tet3_pi_two_precisions_and_two_libraries() -> None:
    certs = tet3_pi_certificates()
    assert [c.method for c in certs] == ["iv", "iv", "mpfr"]
    assert certs[0].working_precision_bits < certs[1].working_precision_bits
    for c in certs:
        assert c.certified_non_integer
        assert int(c.integer_part_leading_digits) == EXPECTED_TET3_FLOOR
        assert c.frac_digits_certified == TET3_PI_FRAC_40
        assert c.log2_distance_to_integers_lower_bound is not None
        assert c.log2_distance_to_integers_lower_bound > -2  # distance to Z above 1/4
        assert c.log2_width < -(c.guard_bits + 60)
    cmp = compare_methods("pi", 3, 128)
    assert cmp["iv_contains_mpfr"]  # bit-identical endpoints were observed too, but mpmath does not promise it


def test_tet4_e_parameters_match_t5_1_ladder() -> None:
    spec = {s.label: s for s in FAST_RUNGS}["e"]
    for prec in (128, 256):
        p = tower_parameters(parse_base("e"), 4, prec)
        assert p.floor_log2 == spec.expected_k_bits == 5_502_841
        assert p.bits_needed == 5_502_842
        assert p.decimal_digits == spec.expected_decimal_digits == 1_656_521
        assert 27.04 < float(p.sensitivity_bits[0]) < 27.05


@pytest.mark.parametrize("label", ("3/2", "21/10", "23/10", "5/2", "13/5"))
def test_small_rungs_two_libraries_agree(label: str) -> None:
    cmp = compare_methods(label)
    # MPFR returns the closest bound at every step, so a valid mpmath.iv chain contains it.
    # (Bit-identical endpoints were observed with mpmath 1.3.0; that is not asserted.)
    assert cmp["iv_contains_mpfr"]
    assert cmp["log2_iv_width"] < -(128 + 50)
    low = certify_tower_fraction(label, 4, 128, method="mpfr")
    high = certify_tower_fraction(label, 4, 256, method="iv")
    assert low.certified_non_integer and high.certified_non_integer
    assert low.integer_part_leading_digits == high.integer_part_leading_digits
    assert low.integer_part_trailing_digits == high.integer_part_trailing_digits
    assert low.decimal_digits_checked_exactly and high.decimal_digits_checked_exactly
    n = min(len(low.frac_digits_certified), len(high.frac_digits_certified))
    assert n >= 35
    assert low.frac_digits_certified[:n] == high.frac_digits_certified[:n]


def test_rung_5_2_matches_t5_1_record() -> None:
    cert = certify_tower_fraction("5/2", 4, 128)
    assert cert.decimal_digits == 3_407 and cert.floor_log2 == 11_316
    assert cert.frac_digits_certified == TET4_5_2_FRAC_40
    assert ("0." + cert.frac_digits_certified).startswith(_t5_1_prefixes()["5/2"])


def test_tet4_e_certified_fraction_direct() -> None:
    """tet4(e) at 5.5 million bits by MPFR directed rounding (two chains in parallel)."""
    cert = certify_tower_fraction("e", 4, 128, method="mpfr", parallel=True)
    assert cert.certified_non_integer and cert.floor_equal
    assert cert.floor_log2 == 5_502_841 and cert.bits_needed == 5_502_842
    assert cert.decimal_digits == 1_656_521 and cert.decimal_digits_checked_exactly
    assert cert.frac_digits_certified == TET4_E_FRAC_40
    assert ("0." + cert.frac_digits_certified).startswith(_t5_1_prefixes()["e"])
    assert cert.log2_width < -190
    assert cert.log2_distance_to_integers_lower_bound > -3  # fraction near 0.2212
    assert len(cert.integer_part_leading_digits) == 20 and len(cert.integer_part_trailing_digits) == 20


def test_rung_command_in_subprocess() -> None:
    out = run_rung_in_subprocess("5/2", 4, 128, "iv")
    assert out["certified_non_integer"] and out["method"] == "iv"
    assert out["frac_digits_certified"] == TET4_5_2_FRAC_40
    assert out["peak_rss_bytes"] >= out["baseline_rss_bytes"] > 0


# ---------------------------------------------------------------------------
# Lens L1: bit dependence and cost model
# ---------------------------------------------------------------------------


def test_bit_dependence_follows_derivative() -> None:
    out = bit_dependence_experiment("5/2", offsets=(-8, 0, 8))
    for row in out["rows"]:
        assert row["certified_log2_change_lower"] is not None
        assert abs(row["certified_log2_change_lower"] - row["predicted_log2_change"]) < 1.0
        assert abs(row["certified_log2_change_upper"] - row["predicted_log2_change"]) < 1.0


def test_cost_model_fit_and_pi_target() -> None:
    assert multiplication_cost_model(2.0**20) == pytest.approx(2.0**20 * 20 * math.log2(20))
    assert exp_cost_model(2.0**20, 2) == pytest.approx(exp_cost_model(2.0**20, 1) * 20)
    ps = [1e5, 1e6, 1e7]
    alpha, c = fit_power_law(ps, [3e-9 * p**1.2 for p in ps])
    assert alpha == pytest.approx(1.2) and math.exp(c) == pytest.approx(3e-9)
    target = pi_target_precision()
    assert target["bits_needed"] == 2_213_275_961_092_431_623
    assert target["working_precision_bits"] == 2_213_275_961_092_431_623 + 128 + 64 + target["amplification_bits"]
    rows = [
        {
            "base_label": f"r{i}",
            "method": "mpfr",
            "working_precision_bits": p,
            "elapsed_lower_seconds": 1e-9 * p**1.2 / 2,
            "elapsed_upper_seconds": 1e-9 * p**1.2 / 2,
            "peak_rss_bytes": 50_000_000 + p,
            "baseline_rss_bytes": 50_000_000,
        }
        for i, p in enumerate(ps)
    ]
    ext = extrapolate_cost(rows)
    assert ext["power_law_alpha"] == pytest.approx(1.2)
    assert ext["pi_working_precision_bits"] == target["working_precision_bits"]  # exact, not via a float
    p_pi = ext["pi_working_precision_bits"]
    assert ext["predicted_core_seconds"]["power_law"] == pytest.approx(1e-9 * p_pi**1.2, rel=1e-9)
    assert ext["memory_operands_above_baseline_at_largest_rung"] == pytest.approx(8.0)
    assert "e" not in DEFAULT_LADDER[:4]


# ---------------------------------------------------------------------------
# Form F7: trees
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("k", TREE_HEIGHTS)
def test_tree_counts_two_exact_methods_agree(k: int) -> None:
    assert tree_counts(k, TREE_M_MAX) == tree_counts_from_tower_series(k, TREE_M_MAX)


def test_tree_counts_match_brute_force_census() -> None:
    census = tree_height_census(7)
    for m, by_height in census.items():
        assert sum(by_height.values()) == m ** (m - 1)  # Cayley
        for k in TREE_HEIGHTS:
            assert tree_counts(k, 7)[m] == sum(v for h, v in by_height.items() if h <= k)


def test_tree_count_anchor_values() -> None:
    assert tree_counts(1, TREE_M_MAX)[1:] == tuple(range(1, TREE_M_MAX + 1))  # root plus leaves
    assert tree_counts(2, 11)[1:] == (1, 2, 9, 40, 205, 1176, 7399, 50576, 372537, 2936080, 24617131)
    assert tree_counts(3, 11)[1:] == (1, 2, 9, 64, 505, 4536, 46249, 526352, 6604497, 90466480, 1341571561)
    assert tree_counts(4, 11)[1:] == (1, 2, 9, 64, 625, 7056, 89929, 1284032, 20351601, 354648160, 6736612201)
    for k in TREE_HEIGHTS:
        t = tree_counts(k, TREE_M_MAX)
        for m in range(1, TREE_M_MAX + 1):
            if m <= k + 1:
                assert t[m] == m ** (m - 1)  # every tree on m <= k+1 nodes has height <= k
            else:
                assert t[m] < m ** (m - 1)
        n = k + 2
        assert t[n] == n ** (n - 1) - math.factorial(n)  # only the n! rooted paths are too high
    for m in range(1, TREE_M_MAX + 1):
        assert tree_counts(1)[m] <= tree_counts(2)[m] <= tree_counts(3)[m] <= tree_counts(4)[m]


@pytest.mark.parametrize("k", TREE_HEIGHTS)
def test_tree_series_matches_tower_function_numerically(k: int) -> None:
    exact = tree_counts(k, TREE_M_MAX)
    numeric = tree_counts_cauchy(k, TREE_M_MAX)
    with mp.workdps(40):
        assert abs(numeric[0]) < mp.mpf("1e-50")
        for m in range(1, TREE_M_MAX + 1):
            assert abs(numeric[m] / exact[m] - 1) < mp.mpf("1e-25"), m


def test_tree_diagnostics() -> None:
    for k in TREE_HEIGHTS:
        rows = tree_count_diagnostics(k)
        assert [r["m"] for r in rows] == list(range(1, TREE_M_MAX + 1))
        for r in rows:
            assert r["t_mod_m"] == 0  # t = m * (forest number)
            for p, v in r["valuations"].items():
                assert r["t"] % p**v == 0 and r["t"] % p ** (v + 1) != 0
        assert rows[-1]["share_of_all_rooted_trees"] < 1e-3
    # k = 1: log(t/m!) / (m log m) is near -0.7 at m = 30 and tends to -1 (order 1).
    one = tree_count_diagnostics(1)[-1]["log_t_over_m_factorial_per_m_log_m"]
    four = tree_count_diagnostics(4)[-1]["log_t_over_m_factorial_per_m_log_m"]
    assert -0.75 < one < -0.65 and four > 0
    assert p_adic_valuation(2**5 * 3, 2) == 5


def test_tree_function_growth_order() -> None:
    """log log M(r) / log r tends to 1 for T_1 and grows without bound for T_2, T_3, T_4."""
    one = [float(r["order_ratio"]) for r in tree_function_order_profile(1)]
    assert all(a > b for a, b in zip(one, one[1:])) and 1.0 < one[-1] < 1.1
    with mp.workdps(30):
        r = mp.mpf(2)  # direct evaluation of T_h(2) = 2 tet_h(e^2) for h = 2, 3
        for h in (2, 3):
            x = mp.exp(r)
            tower = x
            for _ in range(h - 1):
                tower = mp.power(x, tower)
            direct = mp.log(mp.log(r * tower)) / mp.log(r)
            assert abs(direct / mp.mpf(tree_function_order_profile(h)[0]["order_ratio"]) - 1) < mp.mpf("1e-7")
    for h in (2, 3, 4):
        logs = [r["log10_order_ratio"] for r in tree_function_order_profile(h)]
        assert logs[-1] > logs[1] and logs[-1] > 0.8
    assert tree_function_order_profile(4)[-1]["log10_order_ratio"] > 6e7
