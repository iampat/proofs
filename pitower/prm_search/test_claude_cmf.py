"""Tests for the clean-room CMF trajectory engine (``claude_cmf_search.py``), Round 4 R4.2a/b.

Deterministic certification layer: exact symbolic flatness, exact gmpy2 walks reproducing the
Apery numbers, mpmath.iv spectral enclosures, exact p-adic denominator profiles, and the
contract JSON produced by the sweep.  Run:  .venv/bin/pytest prm_search/test_claude_cmf.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath
import pytest
import sympy as sp
from gmpy2 import mpq

try:
    from prm_search import claude_cmf_search as C
except ImportError:  # pragma: no cover - run from inside prm_search/
    import claude_cmf_search as C

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "contracts" / "irrationality" / "r4_claude_cmf_trajectories.json"
LOG_SILVER = math.log(1 + math.sqrt(2))
LOG_PHI = math.log((1 + math.sqrt(5)) / 2)


# ---------------------------------------------------------------- flatness (exact, symbolic)
def test_zeta2_field_flat_and_b():
    F = C.field_zeta2()
    assert F.is_conservative()
    assert sp.expand(sp.sympify(F.meta["b"]) + 4 * C.X**4) == 0


def test_zeta3_field_flat_and_b():
    F = C.field_zeta3()
    assert F.is_conservative()
    assert sp.expand(sp.sympify(F.meta["b"]) + C.X**6) == 0


def test_linear_condition_violation_rejected():
    with pytest.raises(ValueError):
        C.Field2D.from_f_fbar(C.X**2 + C.Y, C.X - C.Y)


def test_shift_and_coboundary_twist_preserve_flatness():
    F = C.field_zeta2().shifted(sp.Rational(1, 2), sp.Rational(1, 3))
    assert F.is_conservative()
    U = sp.Matrix([[1, C.X + C.Y], [0, 1]])
    G = C.field_zeta3().twisted(U, "unipotent x+y")
    assert G.is_conservative()


def test_twist_requires_constant_determinant():
    with pytest.raises(ValueError):
        C.field_zeta2().twisted(sp.Matrix([[C.X, 0], [0, 1]]))


def test_gauss_2f1_3d_field_flat():
    F = C.Field3D.gauss_2f1(sp.Rational(1, 2), 3)
    assert F.is_conservative()


# ---------------------------------------------------------------- spectral (mpmath.iv)
def test_spectral_gap_iv_enclosures():
    s3 = C.spectral_gap(C.field_zeta3().trajectory_matrix((1, 1), (1, 1)))
    assert s3.kind == "exp" and s3.gap_iv[0] <= 8 * LOG_SILVER + 1e-12 and s3.gap_iv[1] >= 8 * LOG_SILVER - 1e-12
    s2 = C.spectral_gap(C.field_zeta2().trajectory_matrix((1, 1), (1, 1)))
    assert abs(s2.gap - 10 * LOG_PHI) < 1e-12
    assert C.spectral_gap(C.field_zeta3().trajectory_matrix((1, 0), (1, 1))).kind == "flat"


# ---------------------------------------------------------------- exact walks
def test_apery_numbers_exact():
    W = C.companion_walk(C.apery_zeta3_matrix(), [[0, 6], [1, 5]], 4)
    fr = [mpq(p, q) for p, q in zip(W.p, W.q)]
    assert fr[0] == mpq(351, 4) / 73
    assert fr[1] == mpq(62531, 36) / 1445
    W2 = C.companion_walk(C.apery_zeta2_matrix(), [[0, 5], [1, 3]], 2)
    assert mpq(W2.p[0], W2.q[0]) == mpq(125, 4) / 19  # 4 u_2 = 25 u_1 + u_0: q_2 = 19, p_2 = 125/4


def test_cmf_diagonal_is_apery_zeta3():
    F = C.field_zeta3()
    r = C.evaluate_trajectory(F, (1, 1), (1, 1), N=300)
    assert r.target == "zeta3"
    assert abs(r.score["consistency"]) < 1e-3          # gap_emp vs iv gap
    assert r.score["sigma_arith"] == pytest.approx(3.0)  # p-adic profile e(t)=3 on (0,1]
    assert r.score["padic_profile"][:8] == [3.0] * 8


def test_apery_benchmark_mu_hat():
    b = C.apery_benchmarks(1200)
    z3, z2 = b["zeta3"]["score"], b["zeta2"]["score"]
    assert z3["sigma_arith"] == pytest.approx(3.0) and z2["sigma_arith"] == pytest.approx(2.0)
    assert abs(z3["mu_hat"] - b["zeta3"]["mu_theory"]) < 1.5
    assert abs(z2["mu_hat"] - b["zeta2"]["mu_theory"]) < 1.5
    assert abs(z3["gap_emp"] - 8 * LOG_SILVER) < 1e-3


def test_catalan_ray_identified_without_irrationality():
    F = C.field_zeta2().shifted(0, sp.Rational(1, 2))
    r = C.evaluate_trajectory(F, (1, 1), (1, 1), N=300)
    assert r.target == "catalan"
    c0, c1, c2, c3 = r.relation
    W = C.walk(C.IntPolyMatrix(C.clear_denominators(F.trajectory_matrix((1, 1), (1, 1)))), 200)
    Lw, digits = C.walk_limit(W, dps=120)
    assert digits > 60
    with mpmath.mp.workdps(120):
        G = +mpmath.catalan
        L = -(c0 + c1 * G) / (c2 + c3 * G)
        assert abs(L - Lw) < mpmath.mpf(10) ** -60
    assert r.score["tau"] < 0 and r.score["mu_hat"] is None and C.prm_reward(r) == 0.0


def test_log2_3d_ray_alladi_robinson():
    F = C.Field3D.gauss_2f1(sp.Rational(1, 2), 3)
    r = C.evaluate_trajectory(F, (1, 1, 2), (1, 1, 0), N=300)
    assert r.target == "log2"
    assert abs(r.spectral["gap"] - 4 * LOG_SILVER) < 1e-9


def test_degree2_enumeration_contains_zeta2_class():
    pairs = C.enumerate_degree2_pairs(2)
    assert ("2*x**2 + 2*x*y + y**2", "-2*x**2 + 2*x*y - y**2") in pairs
    F = C.Field2D.from_f_fbar(*pairs[len(pairs) // 2])
    assert F.is_conservative()


def test_field3f2_flatness_and_dual_l2_identity():
    F = C.Field3F2.from_z(sp.Rational(3, 4))
    assert F.is_conservative()
    p0 = ("1", "1", "1/2", "3/2", "3/2")
    hist = F.exact_walk(p0, (1, 1, 1, 2, 2), 4)
    V0 = F.initial_vector(p0, dps=120)
    with mpmath.mp.workdps(120):
        V4 = F.initial_vector([sp.Rational(x) + 4 * dv for x, dv in zip(p0, (1, 1, 1, 2, 2))], dps=120)
        P4 = hist[-1][1]
        for j in range(3):
            lhs = sum(V0[i] * (mpmath.mpf(int(P4[i][j].numerator)) / int(P4[i][j].denominator)) for i in range(3))
            assert abs(lhs - V4[j]) < mpmath.mpf(10) ** -90
        l2 = C.constant("L2chi3", 120)
        f1 = mpmath.hyper([1, 1, mpmath.mpf(1) / 2], [mpmath.mpf(3) / 2, mpmath.mpf(3) / 2], mpmath.mpf(3) / 4)
        f2 = mpmath.hyper([mpmath.mpf(1) / 2] * 3, [mpmath.mpf(3) / 2, mpmath.mpf(3) / 2], mpmath.mpf(3) / 4)
        assert abs((f1 + f2) / 3 - l2) < mpmath.mpf(10) ** -100


# ---------------------------------------------------------------- contract
def test_contract_json():
    data = json.loads(CONTRACT.read_text())
    assert data["round"] == 4 and data["track"] == "R4.2a/R4.2b"
    assert data["evidence_class"] == "numerical"
    assert data["clean_room"] is True
    for t in ("zeta2", "zeta3", "catalan", "L2chi3"):
        assert t in data["baselines"]
        best = data["best_by_target"].get(t)
        if best and best.get("mu_eff") is not None:
            # never claim a record without the explicit flag
            if best["mu_eff"] < data["baselines"][t]:
                assert data["beats_baseline"][t] is True
    assert data["benchmarks"]["apery_zeta3"]["sigma_arith"] == 3.0
    assert data["dual_3f2_l2_identity"]["residual_err_120dps"] < 1e-100
    assert len(data["cmf3f2_rank3_l2_g_probe"]) >= 10
    assert data["n_rays"] > 100
