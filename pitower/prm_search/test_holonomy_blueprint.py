"""Deterministic tests for prm_search/holonomy_blueprint.py (arXiv:2510.04156 §3.3 calculator)."""
from fractions import Fraction

import mpmath
import numpy as np
import pytest

from prm_search import holonomy_blueprint as hb


# ---------------------------------------------------------------- Lemma 3.2 maps
@pytest.mark.parametrize("z", [0.1 + 0.05j, -0.2j, 0.3, -0.4 + 0.1j])
def test_closed_forms_match_lemma_3_2(z):
    assert abs(hb.psi_general(-0.5, 0.5, z) - complex(hb.psi_pi(z))) < 1e-12
    assert abs(hb.phi_general(-0.5, 0.5, z) - complex(hb.phi_pi(z))) < 1e-12


def test_u_parameter_is_i_pi_over_4():
    a, b = mpmath.mpf(-0.5), mpmath.mpf(0.5)
    u = mpmath.log((mpmath.sqrt(b) + mpmath.sqrt(a)) / (mpmath.sqrt(b) - mpmath.sqrt(a))) / 2
    assert abs(u - 1j * mpmath.pi / 4) < 1e-14
    assert abs(mpmath.tanh(u) ** 2 - a / b) < 1e-14


def test_maps_are_normalized_z_plus_O_z2():
    for f in (hb.psi_pi, hb.phi_pi):
        assert abs(complex(f(0))) < 1e-15
        h = 1e-6
        d = (complex(f(h)) - complex(f(-h))) / (2 * h)
        assert abs(d - 1) < 1e-8


def test_phi_critical_values_are_branch_points():
    for c in hb.critical_values_phi(8):
        assert min(abs(c - 0.5), abs(c + 0.5)) < 1e-15
    # derivative of phi vanishes at v = n*pi, i.e. z = ((n pi)^2 - pi^2/4)/(2 pi)
    for n in (1, 2, 3):
        z0 = ((n * np.pi) ** 2 - np.pi ** 2 / 4) / (2 * np.pi)
        h = 1e-6
        d = (complex(hb.phi_pi(z0 + h)) - complex(hb.phi_pi(z0 - h))) / (2 * h)
        assert abs(d) < 1e-5


# ---------------------------------------------------------------- Eq. 3.13 + pullbacks
@pytest.mark.parametrize("z", [0.05 + 0.02j, -0.1j, 0.12, -0.15 + 0.05j])
def test_pullback_identities(z):
    w = complex(hb.phi_pi(z))
    assert abs(hb.H_closed(w) - hb.pullback_H_phi(z)) < 1e-10
    assert abs(hb.H_eval_series(w) - hb.pullback_H_phi(z)) < 1e-9
    w2 = complex(hb.psi_pi(z))
    assert abs(hb.H_closed(w2) - hb.pullback_H_psi(z)) < 1e-10


def test_infinite_dihedral_monodromy_via_deck_translation():
    # psi(z + pi) = psi(z): the deck translation realizes the monodromy H -> H - 4 pi A,
    # which has infinite order, so H is transcendental over C(z).
    for z in (0.1 + 0.03j, -0.2j, 0.25):
        A = 1 / mpmath.cos(2 * mpmath.mpc(z))
        lhs = hb.pullback_H_psi(z + np.pi)
        rhs = hb.pullback_H_psi(z) - 4 * np.pi * complex(A)
        assert abs(lhs - rhs) < 1e-10
        assert abs(complex(hb.psi_pi(z + np.pi)) - complex(hb.psi_pi(z))) < 1e-12


def test_pullback_is_even_in_v():
    # -2v/sin v is even in v, so H(phi(z)) is single-valued (entire up to poles) in z.
    for v in (0.3 + 0.2j, 1.1, 2.0 - 0.7j):
        f = lambda t: -2 * t / mpmath.sin(t)
        assert abs(f(v) - f(-v)) < 1e-14


def test_overconvergence_at_minus_half():
    # H = B - pi A is regular at z = -1/2 although A and B are singular there.
    vals = [hb.H_closed(-0.5 + eps) for eps in (1e-4, 1e-6, 1e-8)]
    assert all(abs(v - (-2.0)) < 1e-2 for v in vals)  # limit -2v/sin v at v -> 0 is -2
    assert abs(complex(mpmath.mpf(1) / mpmath.sqrt(1 - 4 * mpmath.mpf(-0.5 + 1e-8) ** 2))) > 1e3


def test_A_integral_B_denominators():
    A = hb.A_coeffs(40)
    assert all(x.denominator == 1 for x in A)
    B = hb.B_coeffs(40)
    for n, c in enumerate(B):
        assert (c * hb.lcm_upto(n)).denominator == 1


def test_denominator_type_of_powers():
    viol = hb.denominator_type_ok(36, 4)
    assert all(v == [] for v in viol.values())


# ---------------------------------------------------------------- tau(b)
def test_tau_closed_form_matches_theorem_2_1_definition():
    for k in range(0, 20):
        assert hb.tau_powers(k) == hb.tau_powers_matrix(k)
        assert hb.tau_powers(k) <= hb.harmonic(k)


def test_tau_b_rejects_bad_columns():
    with pytest.raises(ValueError):
        hb.tau_b([[Fraction(1)], [Fraction(0)]])
    with pytest.raises(ValueError):
        hb.tau_b([[Fraction(0)], [Fraction(1)], [Fraction(2)]])


def test_tau_b_basic_values():
    # single column, u = 0 => tau = b
    assert hb.tau_b([[Fraction(1)], [Fraction(1)]]) == 1
    # u = 1 of m = 2 => tau = b (1 - 1/4)
    assert hb.tau_b([[Fraction(0)], [Fraction(1)]]) == Fraction(3, 4)


# ---------------------------------------------------------------- energies
@pytest.mark.parametrize("R", [2.0, 5.0])
def test_jensen_energy_matches_bruteforce(R):
    e1 = hb.energy_psi(R)
    e2 = hb.energy_bruteforce(lambda z: hb.psi_pi(R * z), 1200)
    assert abs(e1 - e2) < 2e-3
    e3 = hb.energy_phi(R)
    e4 = hb.energy_bruteforce(lambda z: hb.phi_pi(R * R * z), 1200)
    assert abs(e3 - e4) < 2e-3


def test_energy_identity_map_is_zero():
    # sanity of the brute force: iint log|z - w| = 0
    assert abs(hb.energy_bruteforce(lambda z: z, 800)) < 5e-3


def test_energy_linear_growth():
    for R in (20.0, 40.0, 80.0, 400.0):
        assert 1.9 < hb.energy_phi(R) / R < 2.15
        assert 1.5 < hb.energy_psi(R) / R < 1.7


def test_no_overflow_large_R():
    assert np.isfinite(hb.energy_phi(1500.0))
    assert np.isfinite(hb.energy_psi(1500.0))


# ---------------------------------------------------------------- §3.3 contradiction
def test_d1_certificate():
    c = hb.contradiction_certificate(1)
    assert c is not None and c["contradiction"]
    assert c["k"] == 6 and c["quotient"] < c["m"] and c["slope"] > 0


def test_d1_certificate_paper_tau():
    c = hb.contradiction_certificate(1, sharp_tau=False)
    assert c is not None and c["k"] == 11


def test_d2_certificate():
    c = hb.contradiction_certificate(2, kmax=80, R_grid=list(np.geomspace(5, 80, 40)))
    assert c is not None and 30 <= c["k"] <= 45


def test_small_k_has_no_contradiction():
    for k in (1, 2, 3):
        best = min(hb.holonomy_quotient(1, k, R, n_theta=2048)["quotient"] for R in np.geomspace(1.5, 40, 30))
        assert best >= k + 1


def test_quotient_positive_slope_required():
    q = hb.holonomy_quotient(1, 50, 2.0, n_theta=1024)
    assert q["slope"] < 0 and q["quotient"] == float("inf") and not q["contradiction"]


# ---------------------------------------------------------------- Prop. 2.4 solver
def test_mu_bound_eq24():
    assert hb.mu_bound_eq24(5, 100.0, 2.0, 1.0, 0.5, 0.5) == float("inf")
    mu = hb.mu_bound_eq24(10, 5.0, 2.0, 1.0, 0.5, 0.5)
    assert 1.0 <= mu < float("inf")
    # larger log(1/rho) penalty => weaker (larger) bound
    mu2 = hb.mu_bound_eq24(10, 5.0, 2.0, 1.0, 0.5, 0.2)
    assert mu2 >= mu
