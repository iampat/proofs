"""Unit and integration tests for Extended PRM & Conservative Matrix Field cocycle search."""

from __future__ import annotations

import math
from fractions import Fraction

import mpmath as mp
import sympy as sp
from gmpy2 import mpq

from prm_search.cmf_cocycle import (
    ConservativeMatrixField,
    build_apery_zeta2_cmf,
    build_apery_zeta3_cmf,
    build_exterior_square_cmf,
    build_hypergeometric_cmf,
    build_projected_sublattice_cmf,
    mpq_mat_exterior2,
    mpq_mat_inv,
    mpq_mat_mul,
)
from prm_search.prm_beam import (
    BeamCandidateSpec,
    PRMBeamSearch,
    PRMStepScorer,
)


def _z2_fn(dps: int) -> mp.mpf:
    with mp.workdps(dps):
        return (mp.pi ** 2) / 6


def _z3_fn(dps: int) -> mp.mpf:
    with mp.workdps(dps):
        return mp.zeta(3)


def test_cmf_symbolic_and_numeric_conservativity() -> None:
    """Verify 5D 3F2(1) CMF symbolic conservativity and 2D/3D projected multi-axis path independence."""
    cmf_5d = build_hypergeometric_cmf(3, 2, 1, verify_symbolic=True)
    assert cmf_5d.dim == 5
    assert cmf_5d.rank == 2
    assert cmf_5d.verify_conservativity_symbolic()

    x0_5 = (mpq(1), mpq(1), mpq(1), mpq(5), mpq(5))
    assert cmf_5d.verify_conservativity_at(x0_5)
    assert cmf_5d.verify_trajectory_path_independence(x0_5, (1, 1, 0, 2, 2))
    assert cmf_5d.verify_trajectory_path_independence(x0_5, (1, 0, 1, 1, 1))

    proj_2d = build_projected_sublattice_cmf(
        cmf_5d,
        directions=[(1, 1, 0, 2, 2), (0, 0, 1, 1, 1)],
        base_offset=[1, 1, 1, 5, 5],
        verify_symbolic=False,
    )
    assert proj_2d.dim == 2
    assert proj_2d.verify_conservativity_at((mpq(0), mpq(0)))
    assert proj_2d.verify_trajectory_path_independence((mpq(0), mpq(0)), (2, 3))


def test_coboundary_twist_preserves_conservativity_and_cocycle_law() -> None:
    """Verify G(x+e_i)^(-1) M_i(x) G(x) preserves conservativity and tracks G(x_n)^(-1) P_n G(x_0)."""
    x, y = sp.symbols("x y")
    mx = sp.Matrix([[2 * x**2 - 2 * x * y + y**2, 1], [y**4, 2 * x**2 + 2 * x * y + y**2]])
    my = sp.Matrix([[0, 1], [y**4, 4 * x * y + 2 * x - 2 * y - 1]])
    cmf = ConservativeMatrixField("z2_2d_test", (x, y), (mx, my), verify_symbolic=True)

    gauge = sp.Matrix([[1, x + 2], [0, x + y + 1]])
    twisted = cmf.apply_coboundary_twist(gauge, verify_symbolic=True)
    assert twisted.verify_conservativity_symbolic()

    x0 = (mpq(1), mpq(2))
    v = (1, 2)
    w_orig = cmf.walk_cocycle(x0=x0, v=v, n_steps=6, record_steps=(6,), verify_path_indep=True)
    w_tw = twisted.walk_cocycle(x0=x0, v=v, n_steps=6, record_steps=(6,), verify_path_indep=True)

    def _g_mpq(pt: tuple[mpq, mpq]) -> list[list[mpq]]:
        return [[mpq(1), pt[0] + 2], [mpq(0), pt[0] + pt[1] + 1]]

    x_end = (x0[0] + 6 * v[0], x0[1] + 6 * v[1])
    expected_p = mpq_mat_mul(mpq_mat_inv(_g_mpq(x_end)), mpq_mat_mul(w_orig.final_matrix, _g_mpq(x0)))
    assert w_tw.final_matrix == expected_p


def test_apery_zeta2_and_zeta3_cocycle_benchmarks() -> None:
    """Reproduce exact Apery zeta(2) and zeta(3) exponents via exact mpq walk + dual iv scorer."""
    scorer = PRMStepScorer(n_walk_steps=60, dps=80)

    cmf_z2 = build_apery_zeta2_cmf()
    n_z2 = scorer.score_candidate(
        BeamCandidateSpec(
            "apery_z2", "zeta(2)", cmf_z2, (mpq(1),), (1,), init_basis=cmf_z2.default_init_basis
        ),
        _z2_fn,
        baseline_mu=12.0,
    )
    assert n_z2.passed_gate
    assert n_z2.dual_roots_agreed
    assert n_z2.elapsed_seconds < 5.0
    assert n_z2.s_lcm_slope is not None and abs(n_z2.s_lcm_slope - 2.0) < 1e-9
    assert n_z2.mu_hat_upper is not None
    # Exact Apery zeta(2) bound: 10*log(phi) / (5*log(phi) - 2)
    mp.mp.dps = 50
    phi = (1 + mp.sqrt(5)) / 2
    expected_mu2 = float((10 * mp.log(phi)) / (5 * mp.log(phi) - 2))
    assert abs(n_z2.mu_hat_upper - expected_mu2) < 1e-8

    cmf_z3 = build_apery_zeta3_cmf()
    n_z3 = scorer.score_candidate(
        BeamCandidateSpec(
            "apery_z3", "zeta(3)", cmf_z3, (mpq(1),), (1,), init_basis=cmf_z3.default_init_basis
        ),
        _z3_fn,
        baseline_mu=14.0,
    )
    assert n_z3.passed_gate
    assert n_z3.dual_roots_agreed
    assert n_z3.elapsed_seconds < 5.0
    assert n_z3.s_lcm_slope is not None and abs(n_z3.s_lcm_slope - 3.0) < 1e-9
    assert n_z3.mu_hat_upper is not None
    lam1 = 17 + 12 * mp.sqrt(2)
    expected_mu3 = float((2 * mp.log(lam1)) / (mp.log(lam1) - 3))
    assert abs(n_z3.mu_hat_upper - expected_mu3) < 1e-8


def test_hard_degeneracy_and_superroot_gates() -> None:
    """Verify O3 true-negative gate rejects b_n=0, rational collapse, wrong target, and super-roots."""
    scorer = PRMStepScorer(n_walk_steps=40, dps=80)
    cmf_z2 = build_apery_zeta2_cmf()

    # 1. b_n == 0 (target coefficient cancels)
    bad_bn0 = BeamCandidateSpec(
        "bad_bn0",
        "zeta(2)",
        cmf_z2,
        (mpq(1),),
        (1,),
        init_basis=[[mpq(0), mpq(0)], [mpq(0), mpq(0)]],
    )
    r1 = scorer.score_candidate(bad_bn0, _z2_fn)
    assert not r1.passed_gate
    assert r1.reward == -math.inf

    # 2. Exact rational collapse (p_n = q_n -> determinant 0)
    bad_rat = BeamCandidateSpec(
        "bad_rat",
        "zeta(2)",
        cmf_z2,
        (mpq(1),),
        (1,),
        init_basis=[[mpq(1), mpq(1)], [mpq(3), mpq(3)]],
    )
    r2 = scorer.score_candidate(bad_rat, _z2_fn)
    assert not r2.passed_gate
    assert r2.reward == -math.inf

    # 3. Target constant mismatch / cancellation (score zeta(2) CMF against zeta(3))
    bad_tgt = BeamCandidateSpec(
        "bad_tgt",
        "zeta(3)",
        cmf_z2,
        (mpq(1),),
        (1,),
        init_basis=cmf_z2.default_init_basis,
    )
    r3 = scorer.score_candidate(bad_tgt, _z3_fn)
    assert not r3.passed_gate
    assert r3.reward == -math.inf

    # 4. Tower ansatz surviving redteam_filter super-roots
    bad_sr = BeamCandidateSpec(
        "bad_sr",
        "tet4_pi",
        cmf_z2,
        (mpq(1),),
        (1,),
        tower_branch_pin="3 < x < 4",
    )
    r4 = scorer.score_candidate(bad_sr, _z2_fn)
    assert not r4.passed_gate
    assert r4.reward == -math.inf
    assert "super-root" in (r4.rejection_reason or "").lower()


def test_prm_beam_search_width_and_ranking() -> None:
    """Verify PRMBeamSearch maintains beam_width=4, deduplicates rays, and ranks valid nodes."""
    raw = build_hypergeometric_cmf(3, 2, 1)
    _a1, a2, a3, b1, b2 = raw.variables
    scales = [sp.Integer(1), a2 / (b1 - a2 - 1), a3 / (b2 - a3 - 1), (b1 - a2) / b1, (b2 - a3) / b2]
    cmf_beta = ConservativeMatrixField(
        "beukers_5d_test",
        raw.variables,
        [sp.Matrix(m * s).applyfunc(sp.cancel) for m, s in zip(raw.matrices, scales)],
    ).apply_coboundary_twist(sp.diag(1, b1), name_suffix="bal")
    basis = [[mpq(2), mpq(3)], [mpq(-1), mpq(-5, 3)]]
    x0 = (mpq(1), mpq(1), mpq(1), mpq(3), mpq(3))

    scorer = PRMStepScorer(n_walk_steps=35, dps=80)
    search = PRMBeamSearch(scorer=scorer, beam_width=4)

    seeds = [
        BeamCandidateSpec("seed_11122", "zeta(2)", cmf_beta, x0, (1, 1, 1, 2, 2), init_basis=basis),
        BeamCandidateSpec("seed_22244_dup", "zeta(2)", cmf_beta, x0, (2, 2, 2, 4, 4), init_basis=basis),
        BeamCandidateSpec("seed_11022", "zeta(2)", cmf_beta, x0, (1, 1, 0, 2, 2), init_basis=basis),
    ]

    def _nbr(parent: BeamNode) -> list[BeamCandidateSpec]:
        assert parent.spec is not None
        v = parent.spec.direction
        children = []
        for ax in range(5):
            cand = list(v)
            cand[ax] += 1
            children.append(
                BeamCandidateSpec(
                    f"c_{parent.depth+1}_{ax}",
                    "zeta(2)",
                    cmf_beta,
                    x0,
                    tuple(cand),
                    init_basis=basis,
                    depth=parent.depth + 1,
                    parent_id=parent.node_id,
                )
            )
        return children

    res = search.run(seeds, _nbr, _z2_fn, baseline_mu=12.0, max_depth=1)
    assert len(res["beam"]) <= 4
    assert res["best"] is not None
    assert res["best"].passed_gate
    # Verify proportional duplicate (2,2,2,4,4) was deduplicated
    dirs = [n.direction for n in res["all_valid"] + res["pruned"]]
    assert (2, 2, 2, 4, 4) not in dirs


def test_exterior_square_functoriality() -> None:
    """Verify Lambda^2 exterior square homomorphism and CMF conservativity on rank-3 CMF."""
    a = [[mpq(2), mpq(1), mpq(3)], [mpq(0), mpq(5), mpq(-1)], [mpq(1), mpq(2), mpq(4)]]
    b = [[mpq(1), mpq(-2), mpq(0)], [mpq(3), mpq(1), mpq(2)], [mpq(-1), mpq(4), mpq(1)]]
    assert mpq_mat_exterior2(mpq_mat_mul(a, b)) == mpq_mat_mul(
        mpq_mat_exterior2(a), mpq_mat_exterior2(b)
    )

    cmf3 = build_hypergeometric_cmf(3, 2, Fraction(-1))
    ext = build_exterior_square_cmf(cmf3)
    assert ext.rank == 3
    assert ext.verify_conservativity_at((mpq(1), mpq(1, 2), mpq(1, 2), mpq(5, 2), mpq(5, 2)))
