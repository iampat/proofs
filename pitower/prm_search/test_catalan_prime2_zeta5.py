"""Tests for prm_search/catalan_prime2_zeta5_probe.py (Wachs prime-2 ledger + Ball--Rivoal 2-adic audit)."""
from math import log

import pytest

from prm_search import catalan_prime2_zeta5_probe as cp


def test_v_p_helpers():
    assert cp.v_p(48, 2) == 4 and cp.v_p(-81, 3) == 4
    with pytest.raises(ValueError):
        cp.v_p(0, 2)


@pytest.mark.parametrize("B", [5, 20, 37, 64, 100])
def test_v2_FB_legendre_exact(B):
    assert cp.v2_FB(B) == cp.v2_FB_direct(B)
    # v_2(F_B) = 2B^2 - B - sum_{r<2B} s_2(r) = 2B^2 + O(B log B)
    assert cp.v2_FB(B) == 2 * B * B - B - sum(cp.s2(r) for r in range(2 * B))
    assert abs(cp.v2_FB(B) - 2 * B * B) <= B * (log(2 * B, 2) + 2)


# Wachs (arXiv:2609.22339) Table 1: (B, S, A, log H_B, log|q_B(G)|, T_B, v_3(H_B))
WACHS = [
    (20, 1, (0,), 5888.3, -5243.3, 645.0, 550),
    (21, 1, (1,), 6498.8, -5795.3, 703.4, 593),
    (25, 1, (0,), 9263.4, -8299.6, 963.8, 808),
    (40, 2, (0, 1), 24972.9, -22233.5, 2739.3, 1897),
]


@pytest.mark.parametrize("B,S,A,logH,logq,T,v3", WACHS)
def test_reproduces_wachs_table_1(B, S, A, logH, logq, T, v3):
    r = cp.sun_scalar_general(B, S, A)
    assert abs(r["logH"] - logH) < 0.06
    assert abs(r["logq"] - logq) < 0.06
    assert abs(r["T"] - T) < 0.06
    assert r["v3H"] == v3
    assert r["H_odd"]


@pytest.mark.parametrize("B", [20, 21, 25])
def test_best_row_matches_wachs(B):
    exp = {20: (0,), 21: (1,), 25: (0,)}[B]
    assert cp.sun_best_general(B)["A"] == exp


def test_S1_wrapper_agrees():
    a = cp.sun_scalar(20, 0)
    b = cp.sun_scalar_general(20, 1, (0,))
    assert abs(a["T"] - b["T"]) < 1e-9


@pytest.mark.parametrize("B,S,A", [(20, 1, (0,)), (25, 1, (0,)), (40, 2, (0, 1))])
def test_prime2_is_pure_loss_and_twist_does_not_rescue(B, S, A):
    r = cp.sun_scalar_general(B, S, A)
    # H_B odd => the whole 2-part of F_B is loss; it is (2 log 2 + o(1)) B^2
    assert abs(r["two_adic_loss"] - cp.v2_FB(B) * log(2)) < 1e-9
    assert 1.1 < r["two_adic_loss"] / B ** 2 < 2 * log(2)
    # binomial (all-prime) twist = 2-adic twist: odd part of F_B is fully absorbed by H_B
    assert abs(r["T_binomial"] - r["T_twisted2"]) < 1e-6
    # even after removing the prime-2 loss, T_B stays positive: no contradiction 0<|N_B|<1
    assert r["T_twisted2"] > 0
    assert 0.2 < r["T_twisted2"] / B ** 2 < 0.5


def test_S1_residual_is_subquadratic_positive():
    vals = [cp.sun_best_general(B, S=1) for B in (20, 30, 40)]
    ratios = [v["T_twisted2"] / v["B"] ** 2 for v in vals]
    assert ratios[0] > ratios[1] > ratios[2] > 0
    # residual grows roughly linearly (~9 B), i.e. o(B^2) but positive
    for v in vals:
        assert 7 * v["B"] < v["T_twisted2"] < 11 * v["B"]


# ------------------------------------------------------------- Ball--Rivoal forms
@pytest.mark.parametrize("n,a,r", [(3, 5, 1), (5, 7, 2), (7, 7, 2)])
def test_ball_rivoal_partial_fractions_match_direct_sum(n, a, r):
    p = cp.ball_rivoal_coeffs(n, a, r)
    v1 = cp.ball_rivoal_from_coeffs(p)
    v2 = cp.ball_rivoal_value(n, a, r, K=1500)
    assert v1 > 0 and abs(v1 - v2) <= 1e-9 * abs(v2)


def test_parity_selection():
    L = cp.two_adic_ledger_zeta(5, 7, 2)  # n odd: even zetas vanish
    assert L["even_zero"] and not L["odd_zero"] and L["p1_zero"]
    L2 = cp.two_adic_ledger_zeta(4, 5, 1)  # n even: odd zetas vanish instead
    assert L2["odd_zero"] and not L2["even_zero"]


@pytest.mark.parametrize("n", [3, 5, 7, 9, 11, 13, 15, 17, 21, 25, 31])
def test_two_adic_saving_is_logarithmic(n):
    L = cp.two_adic_ledger_zeta(n, 7, 2)
    ex = L["extra_2_saving"]
    assert all(v >= 0 for v in ex.values())  # 2-integral relative to d_n^{a-j}
    assert max(ex.values()) <= 5 * log(n, 2) + 6  # O(log n): no linear-in-n 2-adic saving


def test_two_adic_saving_resets_after_power_of_two():
    a = cp.two_adic_ledger_zeta(15, 7, 2)["extra_2_saving"][3]
    b = cp.two_adic_ledger_zeta(17, 7, 2)["extra_2_saving"][3]
    assert a > b
