"""Deterministic tests for prm_search/fable_conformal_holonomy.py (arXiv:2510.04156 calculator)."""
from __future__ import annotations

import json
import math

import mpmath
import numpy as np
import pytest
from gmpy2 import mpq

from prm_search import fable_conformal_holonomy as fch
from prm_search import holonomy_blueprint as hb  # independent implementation, cross-checks only

PI = math.pi
NOVELTY_TAGS = {"new mathematics", "first formalization", "routine", "restatement (conditional)", "numerical"}
EVIDENCE_CLASSES = {"Lean kernel", "certified computation", "LLM-audited (unrefereed)"}


@pytest.fixture(scope="module")
def report():
    return fch.build_report()


def _mid(interval):
    return (float(interval[0]) + float(interval[1])) / 2


def _width(interval):
    return float(mpmath.mpf(interval[1]) - mpmath.mpf(interval[0]))


# ---------------------------------------------------------------- 1. the functional
@pytest.mark.parametrize("k", [1, 2, 3, 5, 8, 13])
def test_tau_closed_form_matches_definition(k):
    assert fch.tau_powers(k) == fch.tau_b(fch.b_matrix_powers(k))
    assert fch.tau_powers(k, (2, 2)) == fch.tau_b(fch.b_matrix_powers(k, (2, 2))) == 4 * fch.tau_powers(k)
    f = hb.tau_powers(k)  # blueprint value (Fraction)
    assert fch.tau_powers(k) == mpq(f.numerator, f.denominator)


def test_tau_b_rejects_bad_columns():
    with pytest.raises(ValueError):
        fch.tau_b([[1], [0]])


def test_mu_hol_edge_cases_and_bisection():
    assert fch.mu_hol(0.0, 3.0, 0.5) == math.inf
    assert fch.mu_hol(-1.0, 3.0, 0.5) == math.inf
    assert fch.mu_hol(5.0, 3.0, 0.5) == 0.5
    assert fch.mu_hol(0.2, 3.0, 0.5) > fch.mu_hol(0.4, 3.0, 0.5)
    # closed form == root of the Thm 2.6 inequality (m, I, L, tau chosen so that S = L - tau - I/m)
    m, I, L, tau, alpha, E = 3, 4.0, 3.0, 1.0, 4.5, 1.0
    S = L - tau - I / m
    root = fch.kappa_threshold_by_bisection(m, I, L, tau, alpha, E, dps=40)
    assert abs(float(root) - fch.mu_hol(S, alpha, E)) < 1e-12


def test_holonomy_quotient_requires_positive_slope():
    assert fch.holonomy_quotient(1.0, 2.0, 3.0) is None
    assert fch.holonomy_quotient(3.0, 4.0, 1.0) == 2.0


# ---------------------------------------------------------------- 2. printed benchmarks (O4)
@pytest.mark.parametrize("name, printed, tol", [
    ("L2_chi_minus3_thm_5_1", 24781.0, 0.5),
    ("zeta2_5_circle_eq_5_7", 22.0724, 5e-5),
    ("zeta2_5_lune", 19.7439, 5e-5),
    ("pi_section_3_3_printed_15_086", 15.086, 5e-4),
])
def test_printed_exponents_reproduced(report, name, printed, tol):
    row = report["printed_benchmarks"][name]
    assert abs(row["mu_functional"] - printed) <= tol
    assert row["matches_printed"] and row["methods_agree"]
    lo, hi = row["mu_functional_interval"]
    assert float(lo) <= row["mu_functional"] <= float(hi)
    assert _width(row["mu_functional_interval"]) <= fch.MAX_CERT_WIDTH


def test_l2_benchmark_quotient_matches_paper(report):
    q = report["printed_benchmarks"]["L2_chi_minus3_thm_5_1"]["qualitative_quotient_Q_interval"]
    assert abs(_mid(q) - 13.9938) < 5e-5  # "the RHS converges to 13.9938... < 14"


def test_printed_15_086_closed_form_independent():
    mpmath.mp.dps = 40
    L = mpmath.log(4 + 2 * mpmath.sqrt(2))
    alpha = -2 * mpmath.log(mpmath.tan(mpmath.pi / 16))
    mu = mpmath.mpf(1) / 2 / (1 - mpmath.sqrt(1 - (L / 2 - mpmath.mpf(3) / 4) / alpha))
    mpmath.mp.dps = 15
    assert abs(mu - mpmath.mpf("15.0857307142591317")) < 1e-15
    assert f"{float(mu):.3f}" == "15.086"
    cert = fch.certify_koebe_slit(4, 1)
    assert mpmath.mpf(cert["mu_interval"][0]) <= mu <= mpmath.mpf(cert["mu_interval"][1])
    assert cert["methods_agree"] and cert["slack_certified_positive"]


def test_koebe_certificate_other_roots():
    assert "mu_interval" not in fch.certify_koebe_slit(2, 1)  # a = -1: log 2 < 3/2, no contradiction
    assert not fch.certify_koebe_slit(2, 1)["slack_certified_positive"]
    six = fch.certify_koebe_slit(6, 1)
    assert abs(six["mu"] - 6.4803320031) < 1e-9 and _width(six["mu_interval"]) <= fch.MAX_CERT_WIDTH


def test_quadratic_step_identity():
    q = fch.quadratic_step_identity()
    assert q["max_abs_residual"] < 1e-30
    assert abs(q["abs_lambda"] - 2 ** -0.5) < 1e-15


def test_quadratic_step_two_adic_denominators():
    c = fch.quadratic_step_two_adic_check(400)
    assert c["first_coefficients"] == ["1", "-1", "2", "-4", "17/2", "-37/2"]
    assert c["violations_of_v2_ge_minus_n_over_2"] == []  # denominators are powers of 2, at most 2^(n/2)
    assert c["max_of_minus_v2_over_half_n_for_n_ge_N_over_2"] > 0.95  # and that rate is attained


def test_falsifier_log2_stays_above_the_classical_exponent():
    # The source says Prop 2.4 does not recover the standard bound when the usual Apery limit works.
    r = fch.koebe_k1_exponent_for_real_a(2.0)
    assert abs(r["mu_classical_same_approximants"] - 4.6221008) < 1e-6  # Alladi-Robinson value for log 2
    assert abs(r["mu_holonomy_k1"] - 5.6775770) < 1e-6
    assert r["mu_holonomy_k1"] > r["mu_classical_same_approximants"]


def test_koebe_map_energy_equals_conformal_size():
    # univalence => I(phi(r .)) = L + log r; measured by a brute-force double integral, not assumed
    s = fch.DihedralLog(4)
    f = fch.vstrip_map(s, PI / 2)
    L = fch.vstrip_family_eval(s, PI / 2)["L"]
    for r in (0.5, 0.9):
        assert abs(fch.energy_bruteforce(lambda z, r=r: f(r * z), 1500) - (L + math.log(r))) < 1e-3


def test_transcendence_recipe_numbers(report):
    audit = report["pi"]["section_3_3_audit"]
    assert abs(audit["exact_tau"]["mu"] - 121.267) < 0.01 and audit["exact_tau"]["k"] == 14
    assert abs(audit["paper_tau_Hk"]["mu"] - 246.56) < 0.1
    assert audit["printed_15_086"]["reproduced"] is True
    # blueprint cross-check: same energy for phi_{-1/2,1/2}(R^2 z)
    R = audit["exact_tau"]["R"]
    e = fch.mobius_family_eval(fch.DihedralLog(2), 2 * R * R, 0.0, 8192)
    assert abs(e["I"] - hb.energy_phi(R, 8192)) < 1e-9
    assert abs(e["L"] - 2 * math.log(R)) < 1e-12
    assert abs(e["alpha"] - math.log(8 * R * R / PI)) < 1e-12


# ---------------------------------------------------------------- 3. the dihedral system
def test_series_denominator_types_exact():
    v = fch.dihedral_series_type_violations(18)
    assert v == {"A_not_integral": [], "B_not_type_1": [], "B_squared_not_type_1_and_half": []}
    a = fch.A_poly_coeffs(8)
    val = lambda p, x: sum(c * x ** j for j, c in enumerate(p))
    # x = 2: A = (1 + 4y^2)^(-1/2) = sum (-1)^m C(2m, m) y^(2m)
    assert [int(val(a[n], 2)) for n in range(9)] == [1, 0, -2, 0, 6, 0, -20, 0, 70]


@pytest.mark.parametrize("n_root", [2, 3, 4, 6])
def test_pullback_closed_forms(n_root):
    s = fch.DihedralLog(n_root)
    a, b, h = s.series(120, dps=40)
    for zeta in (0.1 + 0.05j, -0.2 + 0.1j, 0.15j):
        v = complex(s.v_of_zeta(zeta))
        y = complex(s.y_of_v(v))
        assert abs(y) < 0.8 * s.abs_alpha  # inside the disc of convergence
        Hs = complex(sum(h[n] * mpmath.mpc(y) ** n for n in range(121)))
        As = complex(sum(a[n] * mpmath.mpc(y) ** n for n in range(121)))
        assert abs(Hs - complex(s.pull_H(v))) < 1e-9
        assert abs(As - complex(s.pull_A(v))) < 1e-9
    # normalisation phi(z) = z + O(z^2)
    hstep = 1e-6
    d = (complex(s.phi(hstep)) - complex(s.phi(-hstep))) / (2 * hstep)
    assert abs(d - 1) < 1e-8 and abs(complex(s.phi(0.0))) < 1e-15
    assert s.evenness_defect() < 1e-12
    assert s.evenness_defect(1j * (22 / 7) * 2 / n_root) > 1e-4


@pytest.mark.parametrize("n_root", [4, 6])
def test_overconvergence_and_decoy_rates(n_root):
    s = fch.DihedralLog(n_root)
    r = s.overconvergence_rates()
    assert abs(r["radius_A"] / s.abs_alpha - 1) < 0.02
    assert abs(r["radius_decoy_22_7"] / s.abs_alpha - 1) < 0.02  # the decoy is singular at alpha
    assert abs(r["radius_H"] / abs(s.beta) - 1) < 0.05  # the true H reaches beta


# ---------------------------------------------------------------- 4. admissibility gate, O3 decoys
@pytest.mark.parametrize("n_root", [2, 3, 4, 6])
def test_o3_decoys_are_rejected(n_root):
    d = fch.o3_decoy_report(fch.DihedralLog(n_root))
    assert d["all_decoys_rejected"]
    assert d["gates"]["true_constant_disc_map"]["admissible"]
    assert d["gates"]["true_constant_disc_map"]["max_defect"] < 1e-9
    for decoy in ("decoy_22_over_7", "naive_disc_crossing_branch_cut", "post_composition_perturbation"):
        assert not d["gates"][decoy]["admissible"]
        assert d["gates"][decoy]["max_defect"] > 1e-4
        assert d["reward_is_minus_infinity"][decoy]
    assert not d["reward_is_minus_infinity"]["true_constant_disc_map"]


def test_prm_reward_semantics():
    assert fch.prm_reward(15.0, True) == pytest.approx(-math.log(15.0))
    assert fch.prm_reward(15.0, False) == -math.inf
    assert fch.prm_reward(math.inf, True) == -math.inf


def test_gate_finds_singular_preimages():
    s = fch.DihedralLog(2)
    rho = 40.0
    f = lambda z: s.phi(s.alpha * rho * np.asarray(z))
    roots = np.sort(fch.singular_preimages(s, f, 0.9).real)
    expect = np.sort(np.concatenate([[s.zeta_branch], s.pole_zetas(6)]) / rho)
    expect = expect[np.abs(expect) < 0.9]
    assert len(roots) == len(expect) and np.allclose(roots, expect, atol=1e-6)


# ---------------------------------------------------------------- 5. strip (parabola) family
@pytest.mark.parametrize("n_root, c", [(2, 0.6), (2, 1.5), (2, 5.0), (4, 0.6), (4, 2.7), (6, 1.7)])
def test_strip_two_closed_forms_agree(n_root, c):
    th = 2 * PI / n_root
    assert abs(float(fch.strip_I_green(th, c, 4000)) - float(fch.strip_I_fourier(th, c))) < 1e-9


@pytest.mark.parametrize("n_root, c", [(2, 1.0), (4, 1.0), (4, 1.5)])
def test_strip_closed_forms_against_riemann_map(n_root, c):
    s = fch.DihedralLog(n_root)
    f = fch.strip_riemann_map(s, c)
    h = 1e-6
    d = (complex(f(h)) - complex(f(-h))) / (2 * h)
    assert abs(math.log(abs(d)) - float(fch.strip_L(s.theta, c))) < 1e-7
    assert abs(fch.energy_bruteforce(f, 1500) - float(fch.strip_I_fourier(s.theta, c))) < 2e-3
    # branch point: v = 0 <=> k(z) = 1
    psi0 = math.cosh(PI * s.theta / (4 * c))
    q = (1 - psi0) / (4 * (psi0 + 1))
    z0 = ((2 * q + 1) - math.sqrt((2 * q + 1) ** 2 - 4 * q * q)) / (2 * q)
    assert abs(-math.log(abs(z0)) - float(fch.strip_alpha(s.theta, c))) < 1e-9
    assert abs(complex(f(z0)) - s.alpha) < 1e-9
    assert float(fch.strip_pole_green(s.theta, c)) <= float(fch.strip_alpha(s.theta, c)) + 1e-12


def test_strip_certificates(report):
    for key, mu in (("2", 110.961322), ("4", 25.110556)):
        cert = report["pi"]["specialisations"][key]["certificates"]["strip"]
        assert cert["two_methods_overlap"] and cert["slack_certified_positive"]
        assert cert["branch_point_is_nearest_certified"]
        assert abs(cert["mu"] - mu) < 1e-5
        for name in ("L_interval", "I_green_interval", "I_fourier_interval", "alpha_interval", "S_interval", "mu_interval"):
            assert _width(cert[name]) <= fch.MAX_CERT_WIDTH
        assert cert["precision_dps"] >= 100


# ---------------------------------------------------------------- 6. disc / Moebius / vertical strip
def test_mobius_energy_dual_quadrature_and_bruteforce():
    s = fch.DihedralLog(4)
    rho, b = 30.0, -0.3
    coarse = [fch.mobius_family_eval(s, rho, b, n)["I"] for n in (128, 256)]
    fine = fch.mobius_family_eval(s, rho, b, 8192)["I"]
    assert abs(coarse[0] - coarse[1]) < 5e-3 and abs(coarse[1] - fine) < 5e-3
    f = lambda z: s.phi(s.alpha * rho * np.asarray(z) / (1 - b * np.asarray(z)))
    assert abs(fch.energy_bruteforce(f, 1500) - fine) < 3e-3


def test_vertical_strip_family():
    s = fch.DihedralLog(4)
    e = fch.vstrip_family_eval(s, PI / 2)
    assert e["univalent"] and e["I"] == e["L"]
    assert abs(e["L"] - math.log(4 * abs(s.beta))) < 1e-12 and abs(e["L"] - math.log(4 + 2 * math.sqrt(2))) < 1e-12
    assert abs(e["alpha"] + 2 * math.log(math.tan(PI / 16))) < 1e-12
    f = fch.vstrip_map(s, PI / 2)
    h = 1e-6
    assert abs(math.log(abs((complex(f(h)) - complex(f(-h))) / (2 * h))) - e["L"]) < 1e-7
    assert abs(complex(f(-math.tan(PI / 16) ** 2)) - s.alpha) < 1e-12  # Koebe preimage of alpha
    # multivalent member: Jensen energy against brute force, and the first-variation ratio dI = 3 dL
    d = 1.9
    e2 = fch.vstrip_family_eval(s, d, 4096)
    assert not e2["univalent"]
    assert abs(fch.energy_bruteforce(fch.vstrip_map(s, d), 1500) - e2["I"]) < 4e-3
    e3 = fch.vstrip_family_eval(s, PI / 2 * 1.01, 8192)
    ratio = (e3["I"] - e3["L"]) / (e3["L"] - e["L"])
    assert abs(ratio - 2.0) < 0.1


def test_koebe_is_local_optimum_for_k1(report):
    lo = report["pi"]["koebe_local_optimality_k1"]
    assert lo["koebe_is_minimum_of_both_sweeps"]
    centre = fch.tilted_slit_mu(PI / 2, 0.0)
    assert abs(centre - 15.0857307) < 1e-6
    assert all(fch.tilted_slit_mu(PI / 2, d) > centre for d in (-0.5, -0.05, 0.05, 0.5))


# ---------------------------------------------------------------- 7. the report: pi
def test_report_pi_answer(report):
    pi = report["pi"]
    best = pi["best"]
    assert best["family"] == "vertical_strip" and best["is_koebe_slit_map"] and best["k"] == 1
    assert best["specialisation"] == "exp(2*pi*i/4)" and best["number_field"] == "Q(i)"
    assert abs(best["mu"] - 15.0857307142) < 1e-9
    assert _width(best["certificate"]["mu_interval"]) <= fch.MAX_CERT_WIDTH
    for spec in pi["specialisations"].values():
        assert spec["o3_decoys"]["all_decoys_rejected"]
        for name, fam in spec["families"].items():
            if fam.get("mu") is None:
                continue
            assert fam["mu"] >= fch.MU_PI_RECORD  # nothing beats the literature record
            assert fam["mu"] >= best["mu"] - 1e-9  # nothing beats the Koebe value
            assert fam["gate"]["admissible"], (spec["a"], name)
            if not fam["rejected_reasons"]:
                assert not fam.get("boundary_hit", False)
    two, four = pi["specialisations"]["2"], pi["specialisations"]["4"]
    assert two["winner"] == "strip" and abs(two["best_mu"] - 110.9613) < 1e-3
    assert two["families"]["strip"]["smallest_k_with_contradiction"] == 6
    assert abs(four["families"]["strip"]["mu"] - 25.1106) < 1e-3 and four["families"]["strip"]["k"] == 2
    assert report["breakthrough_claimed"] is False and report["new_mathematics_claimed"] is False


def test_side_rows_pi_over_sqrt3(report):
    six = report["pi_over_sqrt3_side_rows"]["6"]
    assert six["winner"] == "vertical_strip" and abs(six["best_mu"] - 6.4803) < 1e-3
    assert six["best_mu"] > fch.MU_PI_SQRT3_RECORD


# ---------------------------------------------------------------- 8. Catalan and L(2, chi_-3)
def test_chart_identities(report):
    c = report["catalan"]["chart_checks"]
    assert c["max_abs_chart_minus_series"] < 1e-20
    assert c["catalan_at_P_minus_pi2_over_16"] < 1e-20
    assert c["mixed_period_at_P_minus_pi2_over_36"] < 1e-20
    assert c["residue_formula_max_abs_error"] < 1e-15
    b = c["brief_formula_half_int_arcsin_over_x"]
    assert not b["is_catalan"] and abs(b["value"] - PI / 4 * math.log(2)) < 1e-12


def test_hyperbolic_radius_two_methods_and_landau_constant():
    assert abs(fch.hyperbolic_radius_01(-1.0) - float(mpmath.gamma(0.25) ** 4 / (2 * mpmath.pi ** 2))) < 1e-12
    a, b = fch.hyperbolic_radius_01(-1 / 3), fch.hyperbolic_radius_01_via_lambda(-1 / 3)
    assert abs(a - b) < 1e-10 and abs(a - 3.0857783880435710) < 1e-12
    assert abs(fch.two_puncture_radius(-PI ** 2 / 4, -PI ** 2) - 22.841558969565941) < 1e-10


def test_catalan_obstruction(report):
    cat = report["catalan"]["hypergeometric_packaging"]
    cert = cat["certified"]
    ub = cert["sup_log_conformal_radius_upper_bound_interval"]
    assert abs(_mid(ub) - 3.128581638569060) < 1e-12 and float(ub[1]) < 4.0
    assert float(cert["deficit_lower_bound_interval"][0]) > 0.87
    assert float(cert["explicit_map_log_radius_P_slit_interval"][1]) < float(ub[0])  # 2.289 < 3.129
    assert abs(_mid(cert["explicit_map_log_radius_P_slit_interval"]) - 2 * math.log(PI)) < 1e-12
    for v in cert.values():
        assert _width(v) <= fch.MAX_CERT_WIDTH
    assert cat["holonomy_quotient_Q"] is None
    assert "log|phi'(0)| > 4" in cat["verdict"] and "never holds" not in cat["verdict"]
    for key in ("x0 = -1", "x0 = -1/3"):
        rows = cat["denominators"][key]["rows"]
        assert rows and all(3.8 < r["log_den_over_N"] < 4.06 for r in rows)
        assert all(r["primes_with_valuation_not_2"] == [] and r["primes_checked"] > 20 for r in rows)
        assert all(r["v2_of_denominator"] == 0 for r in rows)
        assert all(r["log_den_over_N"] <= r["two_log_lcm_odd_over_N"] + 1e-9 for r in rows)
    req = cat["required_conformal_size"]
    by = {r["system"]: r["required_L"] for r in req["rows"]}
    assert by["{1, H, ..., H^1}"] == pytest.approx(6.0) and by["{1, H, H'}"] == pytest.approx(16 / 3)
    assert req["universal_lower_bound"] == 4.0 and min(by.values()) > float(ub[1])


def test_dual_3f2_packaging(report):
    d = report["L2_chi_minus3"]["dual_3f2_packaging_at_3_over_4"]
    assert d["identity_residual"] < 1e-20 and d["chart_residual"] < 1e-15
    assert d["repo_string_with_lower_parameters_1_and_3_over_2_residual"] > 1e-3
    assert all(r["log_den_over_N"] > 6.3 for r in d["denominator_rows"])
    ub = d["certified"]["sup_log_conformal_radius_upper_bound_interval"]
    assert abs(_mid(ub) - 6.18885243326) < 1e-9
    assert all(r["log_den_over_N"] > float(ub[1]) for r in d["denominator_rows"])
    assert d["proved_slope_lower_bound"] < float(ub[0])  # only numerical, as the verdict says
    assert "numerical" in d["verdict"]


def test_cdt_catalan_ode(report):
    o = report["catalan"]["cdt_footnote_ode"]
    assert o["A_in_Z[[x]]"] and o["B_has_type_[1..n]^2"]
    assert o["A_first_coefficients"] == [1, 4, -28, 272, -3036, 36624]
    assert o["relation_residual_with_plus_G_over_2"] < 1e-25
    assert o["relation_residual_as_printed_minus_G_over_2"] > 0.1
    assert o["A_of_x(Q)_minus_theta3(Q)^2"] < 1e-25


def test_l2_sensitivity(report):
    sens = report["L2_chi_minus3"]["thm_5_1_sensitivity"]
    assert abs(sens["slack_S"] - 3.777e-4) < 1e-6
    rows = {r["energy_reduction_fraction"]: r["mu_functional"] for r in sens["sensitivity_rows"]}
    assert abs(rows[0.0] - 24780.97) < 0.05 and rows[0.01] < 1100 and rows[0.05] < 250
    assert 0 < sens["energy_margin_fraction"] < 1e-3


# ---------------------------------------------------------------- 9. contract, snapshot, runtime
def _strict_load(path):
    def reject(token):
        raise ValueError(f"non-finite JSON constant {token}")
    return json.loads(path.read_text(encoding="utf-8"), parse_constant=reject)


def test_report_intervals_and_ledger(report):
    intervals = fch.collect_intervals(report)
    assert len(intervals) >= 60
    for path, (lo, hi) in intervals:
        assert mpmath.mpf(lo) <= mpmath.mpf(hi), path
        assert _width((lo, hi)) <= fch.MAX_CERT_WIDTH, path
    assert report["certified_interval_max_width"] <= fch.MAX_CERT_WIDTH
    json.dumps(report, allow_nan=False)  # no NaN / Infinity anywhere
    for row in report["claims_ledger"]:
        assert row["novelty"] in NOVELTY_TAGS and row["evidence"] in EVIDENCE_CLASSES
        assert row["external_gate"] in {"yes", "no"} and row["literature_check"] == "2026-11-28"
    assert report["precision_dps"] >= 100


def test_default_run_is_fast(report):
    assert report["runtime_seconds"] < 10.0


def test_contract_file_matches_fresh_report(report):
    assert fch.CONTRACT_PATH.exists(), "run: python -m prm_search.fable_conformal_holonomy --write-contract --write-snapshot"
    disk = _strict_load(fch.CONTRACT_PATH)
    assert disk["report_id"] == "r4_fable_conformal_holonomy" and disk["breakthrough_claimed"] is False
    assert abs(disk["pi"]["best"]["mu"] - report["pi"]["best"]["mu"]) < 1e-9
    for name, row in report["printed_benchmarks"].items():
        assert disk["printed_benchmarks"][name]["mu_functional_interval"] == row["mu_functional_interval"]
    assert (disk["catalan"]["hypergeometric_packaging"]["certified"]
            == report["catalan"]["hypergeometric_packaging"]["certified"])
    for path, (lo, hi) in fch.collect_intervals(disk):
        assert _width((lo, hi)) <= fch.MAX_CERT_WIDTH, path


def test_snapshot_file():
    assert fch.SNAPSHOT_PATH.exists()
    snap = _strict_load(fch.SNAPSHOT_PATH)
    assert snap["agent"] == "fable52-r4-big-conformal-holonomy-003" and snap["breakthrough_claimed"] is False
    assert snap["checkpoint"] >= 1
    assert abs(snap["pi"]["best"]["mu"] - 15.0857307142) < 1e-9
    assert all(snap["o3_decoys_all_rejected"].values())
