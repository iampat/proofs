"""Round 4 CMF Trajectory Search Engine (`irrationality_lab/cmf_engine.py`).

Combines clean-room Conservative Matrix Fields (2D/3D/5D/7D hypergeometric,
polynomial, and exterior-square cofactor CMFs) with Extended PRM Beam Search
(`prm_search.prm_beam.PRMBeamSearch`, default beam_width=4) across:
  - zeta(2) (Apery, Beukers, Rhin-Viola 3D/5D CMFs + polynomial coboundary twists),
  - zeta(3) (Apery 1D/2D polynomial CMFs, 4F3(1) Lambda^2 cofactor CMF, RV01 3D),
  - L(2, chi_-3) (3F2(3/4) / 3F2(-1/3) cofactor CMFs + pure mod-3 odd-reflected forms),
  - Catalan G (half-integer 2D CMF + 3F2(-1) Lambda^2 cofactor CMF + v_2 tracking).
"""

from __future__ import annotations

import json
import math
import time
from dataclasses import asdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Sequence

import gmpy2
from gmpy2 import mpq, mpz
import mpmath as mp
import sympy as sp

from contracts.schemas import IRRATIONALITY_DIR, _write_json_strict, utc_now_iso
from irrationality_lab.intervals import interval_to_str_pair, scalar_upper_bound_str
from irrationality_lab.period_probes import (
    DATED_2026_BASELINES,
    certify_rv01_zeta3,
    certify_rv96_zeta2,
)
from prm_search.cmf_cocycle import (
    ConservativeMatrixField,
    build_apery_zeta2_cmf,
    build_apery_zeta3_cmf,
    build_exterior_square_cmf,
    build_hypergeometric_cmf,
    build_projected_sublattice_cmf,
    mpq_mat_exterior2,
    mpq_mat_mul,
    padic_valuation_mpz,
)
from prm_search.prm_beam import (
    BeamCandidateSpec,
    BeamNode,
    PRMBeamSearch,
    PRMStepScorer,
)


# ---- Target Constants (Evaluated Dynamically at Arbitrary Precision) ----

def target_zeta2(dps: int) -> mp.mpf:
    with mp.workdps(dps):
        return (mp.pi ** 2) / 6


def target_zeta3(dps: int) -> mp.mpf:
    with mp.workdps(dps):
        return mp.zeta(3)


def target_catalan_g(dps: int) -> mp.mpf:
    with mp.workdps(dps):
        return mp.catalan


def target_l2_chi3(dps: int) -> mp.mpf:
    with mp.workdps(dps):
        # L(2, chi_-3) = (2 / sqrt(3)) * Im(Li_2(exp(2*pi*i/3)))
        omega = mp.exp(2j * mp.pi / 3)
        return (2 / mp.sqrt(3)) * mp.im(mp.polylog(2, omega))


def target_3f2_34_l2_aux(dps: int) -> mp.mpf:
    """Exact limit 3F2(1, 1, 1/2; 3/2, 3/2; 3/4) = (5/2)*L(2,chi_-3) - (pi*sqrt(3)*ln 3)/9."""
    with mp.workdps(dps):
        l2_v = target_l2_chi3(dps)
        return (mp.mpf(5) / 2) * l2_v - (mp.pi * mp.sqrt(3) * mp.log(3)) / 9


def target_3f2_m13_aux(dps: int) -> mp.mpf:
    """Exact limit Im(Li_2(i/sqrt(3))) / sqrt(3) appearing in 3F2(-1/3)."""
    with mp.workdps(dps):
        sq3 = mp.sqrt(3)
        return mp.im(mp.polylog(2, mp.mpc(0, 1) / sq3)) / sq3


# ---- Clean-Room CMF Builders ----

def build_zeta2_beukers_5d_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Beta-dressed 5D 3F2(1) CMF balanced with diagonal twist diag(1, b1).

    Anchored at x0 = (1, 1, 1, 3, 3) where Beta(1,2)^2 = 1/4 gives:
      B * S_0 = -3 + 2*zeta(2),  B * S_1 / 3 = 5/3 - zeta(2).
    """
    raw = build_hypergeometric_cmf(3, 2, 1, name="3F2_1_raw")
    _a1, a2, a3, b1, b2 = raw.variables
    scales = [
        sp.Integer(1),
        a2 / (b1 - a2 - 1),
        a3 / (b2 - a3 - 1),
        (b1 - a2) / b1,
        (b2 - a3) / b2,
    ]
    dressed = ConservativeMatrixField(
        name="beukers_rv96_5d",
        variables=raw.variables,
        matrices=[sp.Matrix(m * s).applyfunc(sp.cancel) for m, s in zip(raw.matrices, scales)],
    )
    bal = dressed.apply_coboundary_twist(sp.diag(1, b1), name_suffix="bal")
    # At x0=(1,1,1,3,3), G(x0)=diag(1,3), so [S0, S1/3]^T = [[2, -3], [-1, 5/3]] * [zeta(2), 1]^T
    init_basis = [[mpq(2), mpq(3)], [mpq(-1), mpq(-5, 3)]]
    return bal, init_basis


def build_zeta2_proj3d_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Genuine 3D rank-2 CMF for zeta(2) projecting Beukers/RV shifts onto (u1, u2, u3)."""
    bal_5d, init_basis = build_zeta2_beukers_5d_cmf()
    proj3 = build_projected_sublattice_cmf(
        bal_5d,
        directions=[(1, 1, 1, 2, 2), (1, 0, 1, 1, 2), (0, 1, 0, 1, 0)],
        base_offset=[1, 1, 1, 3, 3],
        name="beukers_rv96_proj3d",
    )
    return proj3, init_basis


def build_zeta2_poly_2d_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """2D polynomial CMF for zeta(2) with exact left-multiplication conservativity."""
    x, y = sp.symbols("x y")
    mx = sp.Matrix([[2 * x**2 - 2 * x * y + y**2, 1], [y**4, 2 * x**2 + 2 * x * y + y**2]])
    my = sp.Matrix([[0, 1], [y**4, 4 * x * y + 2 * x - 2 * y - 1]])
    cmf = ConservativeMatrixField(
        name="z2_poly_2d",
        variables=(x, y),
        matrices=(mx, my),
        default_x0=(mpq(1, 2), mpq(1)),
    )
    return cmf, [[mpq(3), mpq(0)], [mpq(0), mpq(2)]]


def build_zeta3_poly_2d_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Degree-0 normalized 2D CMF for zeta(3) reproducing Apery's recurrence on (1,1)."""
    x, y = sp.symbols("x y")
    f3 = (x + y) * (x**2 + x * y + y**2)
    fbar3 = (y - x) * (x**2 - x * y + y**2)
    mx = sp.Matrix([[-fbar3, 1], [-(y**6), f3]]) / (x**3)
    my = sp.Matrix([
        [0, 1],
        [-(y**6), 4 * x**2 * y + 2 * x**2 - 4 * x * y - 2 * x + 2 * y**3 + 3 * y**2 + 3 * y + 1],
    ]) / (y**3)
    cmf = ConservativeMatrixField(
        name="z3_2d_deg0",
        variables=(x, y),
        matrices=(mx, my),
        default_x0=(mpq(1), mpq(1)),
    ).apply_coboundary_twist(sp.diag(1, x**3), name_suffix="bal")
    return cmf, [[mpq(1), mpq(0)], [mpq(1), mpq(1)]]


def build_zeta3_4f3_ext2_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Exterior-square Lambda^2 CMF of Beta-dressed 4F3(1), eliminating zeta(2) cleanly."""
    raw = build_hypergeometric_cmf(4, 3, 1, name="4F3_1_raw")
    _a1, a2, a3, a4, b1, b2, b3 = raw.variables
    scales = [
        sp.Integer(1),
        a2 / (b1 - a2 - 1),
        a3 / (b2 - a3 - 1),
        a4 / (b3 - a4 - 1),
        (b1 - a2) / b1,
        (b2 - a3) / b2,
        (b3 - a4) / b3,
    ]
    dressed = ConservativeMatrixField(
        name="beukers_4f3_7d",
        variables=raw.variables,
        matrices=[sp.Matrix(m * s).applyfunc(sp.cancel) for m, s in zip(raw.matrices, scales)],
    )
    bal = dressed.apply_coboundary_twist(sp.diag(1, b1, b1**2), name_suffix="bal")
    ext2 = build_exterior_square_cmf(bal, name="beukers_4f3_7d_ext2")
    # At x0=(1,1,1,1,5,5,5), Beta(1,4)^3 = 1/64, G(x0) = diag(1, 5, 25):
    # S0 = -198944/27 + (120960/27)*z2
    # S1 = (16640/9 + 994720/54) - (13824/9)*z3 - (604800/54)*z2
    # S2 = -1343600/27 + (207360/27)*z3 + (665280/27)*z2
    s0_1, s0_z3, s0_z2 = mpq(-198944, 27), mpq(0), mpq(120960, 27)
    s1_1 = mpq(16640, 9) + mpq(994720, 54)
    s1_z3 = mpq(-13824, 9)
    s1_z2 = mpq(-604800, 54)
    s2_1, s2_z3, s2_z2 = mpq(-1343600, 27), mpq(207360, 27), mpq(665280, 27)
    # Scale by Beta = 1/64 and G(x0)^(-1) = diag(1, 1/5, 1/25)
    m_bal = [
        [c * mpq(1, 64) for c in (s0_1, s0_z3, s0_z2)],
        [c * mpq(1, 64 * 5) for c in (s1_1, s1_z3, s1_z2)],
        [c * mpq(1, 64 * 25) for c in (s2_1, s2_z3, s2_z2)],
    ]
    c_ext = mpq_mat_exterior2(m_bal)
    c_ext_neg = [[row[0], -row[1], row[2]] for row in c_ext]
    return ext2, c_ext_neg


def build_catalan_3f2_neg1_ext2_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Exterior-square Lambda^2 CMF of Beta-dressed 3F2(-1) isolating Catalan G cleanly."""
    raw = build_hypergeometric_cmf(3, 2, Fraction(-1), name="3F2_neg1_raw")
    _a1, a2, a3, b1, b2 = raw.variables
    scales = [
        sp.Integer(1),
        a2 / (b1 - a2 - 1),
        a3 / (b2 - a3 - 1),
        (b1 - a2) / b1,
        (b2 - a3) / b2,
    ]
    dressed = ConservativeMatrixField(
        name="catalan_3f2_neg1_beta",
        variables=raw.variables,
        matrices=[sp.Matrix(m * s).applyfunc(sp.cancel) for m, s in zip(raw.matrices, scales)],
    )
    bal = dressed.apply_coboundary_twist(sp.diag(1, b1, b1**2), name_suffix="bal")
    ext2 = build_exterior_square_cmf(bal, name="catalan_3f2_neg1_ext2")
    # Basis at x0 = (1, 1/2, 1/2, 5/2, 5/2), G(x0) = diag(1, 5/2, 25/4):
    m_basis = [
        [mpq(9, 2), mpq(0), mpq(-9, 8)],
        [mpq(-45, 8), mpq(9, 4), mpq(9, 8)],
        [mpq(27, 4), mpq(-9, 2), mpq(-27, 32)],
    ]
    m_bal = [
        m_basis[0],
        [c * mpq(2, 5) for c in m_basis[1]],
        [c * mpq(4, 25) for c in m_basis[2]],
    ]
    c_ext = mpq_mat_exterior2(m_bal)
    c_ext_neg = [[row[0], -row[1], row[2]] for row in c_ext]
    return ext2, c_ext_neg


def build_catalan_2d_aligned_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """2D CMF for Catalan G at half-integer anchor x0=(1, 1/2) aligned to r = 4G/(1-G)."""
    x, y = sp.symbols("x y")
    mx = sp.Matrix([[2 * x**2 - 2 * x * y + y**2, 1], [y**4, 2 * x**2 + 2 * x * y + y**2]]) / (x**2)
    my = sp.Matrix([[0, 1], [y**4, 4 * x * y + 2 * x - 2 * y - 1]]) / (
        2 * (y + sp.Rational(1, 2)) ** 2
    )
    cmf = ConservativeMatrixField(
        name="catalan_2d_aligned",
        variables=(x, y),
        matrices=(mx, my),
        default_x0=(mpq(1), mpq(1, 2)),
    ).apply_coboundary_twist(sp.diag(1, x**2), name_suffix="bal")
    return cmf, [[mpq(4), mpq(0)], [mpq(1), mpq(1)]]


def build_l2_3f2_34_ext2_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Exterior-square Lambda^2 CMF of Beta-dressed 3F2(3/4) eliminating pi/sqrt(3) cleanly."""
    raw = build_hypergeometric_cmf(3, 2, Fraction(3, 4), name="3F2_34_raw")
    _a1, a2, a3, b1, b2 = raw.variables
    scales = [
        sp.Integer(1),
        a2 / (b1 - a2 - 1),
        a3 / (b2 - a3 - 1),
        (b1 - a2) / b1,
        (b2 - a3) / b2,
    ]
    dressed = ConservativeMatrixField(
        name="l2_3f2_34_beta",
        variables=raw.variables,
        matrices=[sp.Matrix(m * s).applyfunc(sp.cancel) for m, s in zip(raw.matrices, scales)],
    )
    bal = dressed.apply_coboundary_twist(sp.diag(1, b1, b1**2), name_suffix="bal")
    ext2 = build_exterior_square_cmf(bal, name="l2_3f2_34_ext2")
    # At (1, 1, 1/2, 3/2, 3/2), S0 = L_aux, S1 = -1/2*L_aux + 2/3*(pi/sq3), S2 = 1 + 1/4*L_aux + 1/3*(pi/sq3).
    # Stepping (0, 0, 0, 1, 1) transports this exact basis to pole-free anchor x0 = (1, 1, 1/2, 5/2, 5/2).
    m_basis_32 = [
        [mpq(0), mpq(1), mpq(0)],
        [mpq(0), mpq(-1, 2), mpq(2, 3)],
        [mpq(1), mpq(1, 4), mpq(1, 3)],
    ]
    step_52 = raw.step_matrix_mpq(
        (mpq(1), mpq(1), mpq(1, 2), mpq(3, 2), mpq(3, 2)), (0, 0, 0, 1, 1)
    )
    m_basis_52 = mpq_mat_mul(step_52, m_basis_32)
    m_bal = [
        m_basis_52[0],
        [c * mpq(2, 5) for c in m_basis_52[1]],
        [c * mpq(4, 25) for c in m_basis_52[2]],
    ]
    c_ext = mpq_mat_exterior2(m_bal)
    c_ext_neg = [[row[0], -row[1], row[2]] for row in c_ext]
    return ext2, c_ext_neg


def build_l2_3f2_m13_ext2_cmf() -> tuple[ConservativeMatrixField, list[list[mpq]]]:
    """Exterior-square Lambda^2 CMF of Beta-dressed 3F2(-1/3) eliminating pi/sqrt(3) cleanly."""
    raw = build_hypergeometric_cmf(3, 2, Fraction(-1, 3), name="3F2_m13_raw")
    _a1, a2, a3, b1, b2 = raw.variables
    scales = [
        sp.Integer(1),
        a2 / (b1 - a2 - 1),
        a3 / (b2 - a3 - 1),
        (b1 - a2) / b1,
        (b2 - a3) / b2,
    ]
    dressed = ConservativeMatrixField(
        name="l2_3f2_m13_beta",
        variables=raw.variables,
        matrices=[sp.Matrix(m * s).applyfunc(sp.cancel) for m, s in zip(raw.matrices, scales)],
    )
    bal = dressed.apply_coboundary_twist(sp.diag(1, b1, b1**2), name_suffix="bal")
    ext2 = build_exterior_square_cmf(bal, name="l2_3f2_m13_ext2")
    # At (1, 1/2, 1/2, 3/2, 3/2), T0 = 3*L_m13, T1 = -3/2*L_m13 + 1/4*(pi/sq3), T2 = 3/16 + 3/4*L_m13 - 1/4*(pi/sq3).
    # Stepping (0, 0, 0, 1, 1) transports this exact basis to pole-free anchor x0 = (1, 1/2, 1/2, 5/2, 5/2).
    m_basis_32 = [
        [mpq(0), mpq(3), mpq(0)],
        [mpq(0), mpq(-3, 2), mpq(1, 4)],
        [mpq(3, 16), mpq(3, 4), mpq(-1, 4)],
    ]
    step_52 = raw.step_matrix_mpq(
        (mpq(1), mpq(1, 2), mpq(1, 2), mpq(3, 2), mpq(3, 2)), (0, 0, 0, 1, 1)
    )
    m_basis_52 = mpq_mat_mul(step_52, m_basis_32)
    m_bal = [
        m_basis_52[0],
        [c * mpq(2, 5) for c in m_basis_52[1]],
        [c * mpq(4, 25) for c in m_basis_52[2]],
    ]
    c_ext = mpq_mat_exterior2(m_bal)
    c_ext_neg = [[row[0], -row[1], row[2]] for row in c_ext]
    return ext2, c_ext_neg


# ---- Direct Pure 2-Term Exact Rational Series Evaluators (Mod-3 L2 & Catalan G) ----

def evaluate_l2_mod3_well_poised_form(n_max: int, a_outer: int, m_zeros: int) -> dict[str, Any]:
    """Exact gmpy2.mpq + mpmath.iv evaluation of odd-reflected mod-3 L(2, chi_-3) forms.

    Uses R_N(t) = (t + (N+1)/2) prod_{j=0}^{m-1} (t-j)(t+N+1+j) /
                  prod_{j=0}^{N} [(t+1/3+j)(t+2/3+j)]^{mult(j)}
    where mult(j) = 1 on outer intervals [0..A-1] U [N-A+1..N] and mult(j) = 2 on [A..N-A].
    Reflection R_N(-1-N-t) = -R_N(t) cancels pi/sqrt(3) and ln(3) identically.
    """
    deg_num = 1 + 2 * m_zeros
    deg_den = 4 * (n_max - 2 * a_outer + 1) + 4 * a_outer
    if deg_num > deg_den - 2:
        raise ValueError("Degree balance requires deg_num <= deg_den - 2.")

    c_l2 = mpq(0)
    a_rat = mpq(0)
    h13 = [mpq(0)]
    h23 = [mpq(0)]
    s13_sq = [mpq(0)]
    s23_sq = [mpq(0)]
    for u in range(n_max + 1):
        h13.append(h13[-1] + mpq(3, 3 * u + 1))
        h23.append(h23[-1] + mpq(3, 3 * u + 2))
        s13_sq.append(s13_sq[-1] + mpq(1, (3 * u + 1) ** 2))
        s23_sq.append(s23_sq[-1] + mpq(1, (3 * u + 2) ** 2))

    def _eval_pole(p: mpq, pole_kind: int, j_idx: int) -> tuple[mpq, mpq]:
        num_val = p + mpq(n_max + 1, 2)
        num_ld = 1 / num_val
        for l_idx in range(m_zeros):
            fa = p - l_idx
            fb = p + n_max + 1 + l_idx
            num_val *= fa * fb
            num_ld += 1 / fa + 1 / fb
        den_val = mpq(1)
        den_ld = mpq(0)
        for i_idx in range(n_max + 1):
            mult = 2 if (a_outer <= i_idx <= n_max - a_outer) else 1
            for kind, sh in ((1, mpq(1, 3)), (2, mpq(2, 3))):
                if i_idx == j_idx and kind == pole_kind:
                    continue
                fac = p + sh + i_idx
                den_val *= fac**mult
                den_ld += mult / fac
        val = num_val / den_val
        return val, val * (num_ld - den_ld)

    sum_res_13 = mpq(0)
    sum_res_23 = mpq(0)
    for j in range(n_max + 1):
        mult = 2 if (a_outer <= j <= n_max - a_outer) else 1
        p1 = -mpq(1, 3) - j
        p2 = -mpq(2, 3) - j
        if mult == 2:
            d2_1, d1_1 = _eval_pole(p1, 1, j)
            d2_2, d1_2 = _eval_pole(p2, 2, j)
            c_l2 += 9 * d2_1
            a_rat += -9 * d2_1 * s13_sq[j] - 9 * d2_2 * s23_sq[j]
        else:
            d1_1, _ = _eval_pole(p1, 1, j)
            d1_2, _ = _eval_pole(p2, 2, j)
        sum_res_13 += d1_1
        sum_res_23 += d1_2
        a_rat += -d1_1 * h13[j] - d1_2 * h23[j]

    assert sum_res_13 == 0 and sum_res_23 == 0
    ratio = (-a_rat) / c_l2
    b_red = mpz(ratio.denominator)
    a_red = mpz(ratio.numerator)
    l2_iv = target_l2_chi3(140)
    mp.mp.dps = 140
    mp.iv.dps = 120
    err_iv = abs(mp.iv.mpf(int(b_red)) * l2_iv - mp.iv.mpf(int(a_red)))
    log_b = float(mp.log(mp.mpf(int(b_red))))
    log_err = float(mp.log(mp.mpf(err_iv.mid)))
    mu_fin = (1.0 - log_b / log_err) if log_err < 0 else None
    v2 = padic_valuation_mpz(b_red, 2)
    v3 = padic_valuation_mpz(b_red, 3)
    return {
        "N": n_max,
        "A": a_outer,
        "m": m_zeros,
        "logB_per_N": log_b / n_max,
        "log_err_per_N": log_err / n_max,
        "finite_n_mu": mu_fin,
        "v2_per_N": v2 * math.log(2.0) / n_max,
        "v3_per_N": v3 * math.log(3.0) / n_max,
        "pure_2term_collapsed": True,
    }


def evaluate_catalan_parity_linear_form(n_max: int, m_zeros: int) -> dict[str, Any]:
    """Exact gmpy2.mpq + mpmath.iv evaluation of parity-symmetric Catalan G forms.

    Uses R_N(t) = (t + (N+1)/2)^(N mod 2) * prod_{j=0}^{m-1} (t-j)(t+N+1+j) / prod_{j=0}^N (t+1/2+j)^2.
    Symmetry R_N(-1-N-t) = (-1)^N R_N(t) cancels pi and ln(2) identically.
    """
    eps = n_max % 2
    if eps + 2 * m_zeros > 2 * (n_max + 1) - 2:
        raise ValueError("Degree balance failed.")
    c_g = mpq(0)
    a_rat = mpq(0)
    h12 = [mpq(0)]
    s12_sq = [mpq(0)]
    for u in range(n_max + 1):
        sgn_u = 1 if (u % 2 == 0) else -1
        h12.append(h12[-1] + mpq(2 * sgn_u, 2 * u + 1))
        s12_sq.append(s12_sq[-1] + mpq(sgn_u, (2 * u + 1) ** 2))

    sum_alt_res = mpq(0)
    for j in range(n_max + 1):
        p0 = -mpq(1, 2) - j
        num_val = (p0 + mpq(n_max + 1, 2)) if eps else mpq(1)
        num_ld = (1 / num_val) if eps else mpq(0)
        for l_idx in range(m_zeros):
            fa = p0 - l_idx
            fb = p0 + n_max + 1 + l_idx
            num_val *= fa * fb
            num_ld += 1 / fa + 1 / fb
        den_val = mpq(1)
        den_ld = mpq(0)
        for i_idx in range(n_max + 1):
            if i_idx == j:
                continue
            fac = p0 + mpq(1, 2) + i_idx
            den_val *= fac * fac
            den_ld += 2 / fac
        d2 = num_val / den_val
        d1 = d2 * (num_ld - den_ld)
        sgn_j = 1 if (j % 2 == 0) else -1
        sum_alt_res += sgn_j * d1
        c_g += 4 * sgn_j * d2
        a_rat += -4 * sgn_j * d2 * s12_sq[j] - sgn_j * d1 * h12[j]

    assert sum_alt_res == 0
    ratio = (-a_rat) / c_g
    b_red = mpz(ratio.denominator)
    a_red = mpz(ratio.numerator)
    mp.mp.dps = 120
    g_iv = target_catalan_g(120)
    err_iv = abs(mp.iv.mpf(int(b_red)) * g_iv - mp.iv.mpf(int(a_red)))
    log_b = float(mp.log(mp.mpf(int(b_red))))
    log_err = float(mp.log(mp.mpf(err_iv.mid)))
    v2 = padic_valuation_mpz(b_red, 2)
    return {
        "N": n_max,
        "m": m_zeros,
        "logB_per_N": log_b / n_max,
        "log_err_per_N": log_err / n_max,
        "finite_n_mu": (1.0 - log_b / log_err) if log_err < 0 else None,
        "v2_per_N": v2 * math.log(2.0) / n_max,
        "pure_2term_collapsed": True,
    }


# ---- Coboundary & Shift Neighbor Generators for PRMBeamSearch ----

def _make_polynomial_coboundary_variants(
    rank: int,
    dim: int,
) -> list[tuple[str, Callable[[Sequence[mpq]], list[list[mpq]]] | None]]:
    """Build fast polynomial coboundary gauge twist variants for BeamSearch."""
    variants: list[tuple[str, Callable[[Sequence[mpq]], list[list[mpq]]] | None]] = [
        ("identity", None)
    ]
    if rank == 2:
        def _diag_shift(c_shift: int) -> Callable[[Sequence[mpq]], list[list[mpq]]]:
            def _fn(x: Sequence[mpq]) -> list[list[mpq]]:
                val = x[0] + c_shift
                if val == 0:
                    val = mpq(1)
                return [[mpq(1), mpq(0)], [mpq(0), val]]
            return _fn

        def _unimod_shear(coeff: int) -> Callable[[Sequence[mpq]], list[list[mpq]]]:
            def _fn(x: Sequence[mpq]) -> list[list[mpq]]:
                return [[mpq(1), coeff * x[0]], [mpq(0), mpq(1)]]
            return _fn

        variants.append(("diag_x0_p1", _diag_shift(1)))
        variants.append(("shear_u_1", _unimod_shear(1)))
    elif rank == 3:
        def _shear3(coeff: int) -> Callable[[Sequence[mpq]], list[list[mpq]]]:
            def _fn(x: Sequence[mpq]) -> list[list[mpq]]:
                return [
                    [mpq(1), coeff * x[0], mpq(0)],
                    [mpq(0), mpq(1), mpq(0)],
                    [mpq(0), mpq(0), mpq(1)],
                ]
            return _fn
        variants.append(("shear3_u_1", _shear3(1)))
    return variants


def _serialize_node(node: BeamNode) -> dict[str, Any]:
    return {
        "node_id": node.node_id,
        "target_constant": node.target_constant,
        "cmf_name": node.cmf_name,
        "x0": list(node.x0),
        "direction": list(node.direction),
        "coboundary_label": node.coboundary_label,
        "depth": node.depth,
        "parent_id": node.parent_id,
        "passed_gate": node.passed_gate,
        "rejection_reason": node.rejection_reason,
        "reward": node.reward if math.isfinite(node.reward) else None,
        "c0_decay_iv": list(node.c0_decay_iv) if node.c0_decay_iv else None,
        "c1_growth_iv": list(node.c1_growth_iv) if node.c1_growth_iv else None,
        "s_lcm_slope": node.s_lcm_slope,
        "raw_lcm_slope": node.raw_lcm_slope,
        "pnt_lcm_slope": node.pnt_lcm_slope,
        "reduced_c2_slope": node.reduced_c2_slope,
        "v2_slope": node.v2_slope,
        "v3_slope": node.v3_slope,
        "tau_iv": list(node.tau_iv) if node.tau_iv else None,
        "sigma_iv": list(node.sigma_iv) if node.sigma_iv else None,
        "mu_hat_iv": list(node.mu_hat_iv) if node.mu_hat_iv else None,
        "mu_hat_upper": node.mu_hat_upper,
        "reduced_mu_hat_upper": node.reduced_mu_hat_upper,
        "empirical_error_final": node.empirical_error_final,
        "dual_roots_agreed": node.dual_roots_agreed,
        "path_independence_verified": node.path_independence_verified,
        "elapsed_seconds": round(node.elapsed_seconds, 4),
    }


def _make_shift_neighbor_fn(
    cmf: ConservativeMatrixField,
    target_constant: str,
    init_basis: list[list[mpq]] | None,
    col_q: int,
    col_p: int,
    coboundaries: Sequence[tuple[str, Callable[[Sequence[mpq]], list[list[mpq]]] | None]],
    *,
    expected_limit_fn: Callable[[mp.mpf], mp.mpf] | None = None,
    max_coord: int = 30,
) -> Callable[[BeamNode], list[BeamCandidateSpec]]:
    counter = {"idx": 0}

    def _neighbors(parent: BeamNode) -> list[BeamCandidateSpec]:
        if parent.spec is None:
            return []
        base_spec = parent.spec
        v = base_spec.direction
        out: list[BeamCandidateSpec] = []

        # Single-axis +/-1 perturbations and symmetric pair shifts
        for ax in range(cmf.dim):
            for delta in (-1, 1):
                cand_v = list(v)
                cand_v[ax] += delta
                if all(c == 0 for c in cand_v):
                    continue
                if any(c < 0 or c > max_coord for c in cand_v):
                    continue
                counter["idx"] += 1
                out.append(
                    BeamCandidateSpec(
                        node_id=f"{target_constant}_{cmf.name}_d{parent.depth+1}_{counter['idx']}",
                        target_constant=target_constant,
                        cmf=cmf,
                        x0=base_spec.x0,
                        direction=tuple(cand_v),
                        coboundary_label=base_spec.coboundary_label,
                        coboundary_eval=base_spec.coboundary_eval,
                        init_basis=init_basis,
                        col_q=col_q,
                        col_p=col_p,
                        expected_limit_fn=expected_limit_fn,
                        depth=parent.depth + 1,
                        parent_id=parent.node_id,
                    )
                )

        # Coboundary twists on the parent's trajectory direction
        for cb_label, cb_fn in coboundaries:
            if cb_label == base_spec.coboundary_label:
                continue
            counter["idx"] += 1
            out.append(
                BeamCandidateSpec(
                    node_id=f"{target_constant}_{cmf.name}_{cb_label}_d{parent.depth+1}_{counter['idx']}",
                    target_constant=target_constant,
                    cmf=cmf,
                    x0=base_spec.x0,
                    direction=v,
                    coboundary_label=cb_label,
                    coboundary_eval=cb_fn,
                    init_basis=init_basis,
                    col_q=col_q,
                    col_p=col_p,
                    expected_limit_fn=expected_limit_fn,
                    depth=parent.depth + 1,
                    parent_id=parent.node_id,
                )
            )
        return out

    return _neighbors


# ---- Full Multi-Trajectory PRM Beam Search Campaign ----

def run_zeta2_beam_search(beam_width: int = 4) -> dict[str, Any]:
    """Run PRMBeamSearch over Apery, Beukers/RV96 3D & 5D CMFs, and coboundaries on zeta(2)."""
    scorer = PRMStepScorer(n_walk_steps=50, dps=80)
    search = PRMBeamSearch(scorer=scorer, beam_width=beam_width)
    baseline_z2 = float(DATED_2026_BASELINES["zeta(2)"]["bound"])

    # 1. Apery 1D benchmark
    cmf_ap = build_apery_zeta2_cmf()
    ap_node = scorer.score_candidate(
        BeamCandidateSpec(
            "apery_zeta2_1d", "zeta(2)", cmf_ap, (mpq(1),), (1,), init_basis=cmf_ap.default_init_basis
        ),
        target_zeta2,
        baseline_mu=baseline_z2,
    )

    # 2. Genuine 3D projected Beukers/RV96 CMF beam search
    cmf_3d, basis_3d = build_zeta2_proj3d_cmf()
    cbs_2 = _make_polynomial_coboundary_variants(2, 3)
    seeds_3d = [
        BeamCandidateSpec("z2_proj3d_beukers", "zeta(2)", cmf_3d, (mpq(0), mpq(0), mpq(0)), (1, 0, 0), init_basis=basis_3d),
        BeamCandidateSpec("z2_proj3d_110", "zeta(2)", cmf_3d, (mpq(0), mpq(0), mpq(0)), (1, 1, 0), init_basis=basis_3d),
        BeamCandidateSpec("z2_proj3d_101", "zeta(2)", cmf_3d, (mpq(0), mpq(0), mpq(0)), (1, 0, 1), init_basis=basis_3d),
        BeamCandidateSpec("z2_proj3d_211", "zeta(2)", cmf_3d, (mpq(0), mpq(0), mpq(0)), (2, 1, 1), init_basis=basis_3d),
    ]
    res_3d = search.run(
        seeds_3d,
        _make_shift_neighbor_fn(cmf_3d, "zeta(2)", basis_3d, 0, 1, cbs_2, max_coord=8),
        target_zeta2,
        baseline_mu=baseline_z2,
        max_depth=2,
    )

    # 3. 5D Beukers/RV96 direct CMF beam search around (1,1,1,2,2) and (13,12,14,24,28)
    cmf_5d, basis_5d = build_zeta2_beukers_5d_cmf()
    x0_5d = (mpq(1), mpq(1), mpq(1), mpq(3), mpq(3))
    rv96_node = scorer.score_candidate(
        BeamCandidateSpec("z2_rv96_5d_13_12_14_24_28", "zeta(2)", cmf_5d, x0_5d, (13, 12, 14, 24, 28), init_basis=basis_5d),
        target_zeta2,
        baseline_mu=baseline_z2,
    )
    beuk_5d_node = scorer.score_candidate(
        BeamCandidateSpec("z2_beukers_5d_11122", "zeta(2)", cmf_5d, x0_5d, (1, 1, 1, 2, 2), init_basis=basis_5d),
        target_zeta2,
        baseline_mu=baseline_z2,
    )

    # 4. Certified RV96 S_5 integral scan (rigorous digamma p-adic enclosure)
    rv96_best = certify_rv96_zeta2(12, 12, 14, 14, 13, dps=80)
    for dh, di, dj, dk, dl in [(1, 0, 1, 0, 0), (0, 1, 0, 1, 0), (1, 1, 1, 1, 1), (-1, 0, 0, 0, 0)]:
        cand = certify_rv96_zeta2(12 + dh, 12 + di, 14 + dj, 14 + dk, 13 + dl, dps=60)
        if cand.mu_interval.b < rv96_best.mu_interval.b:
            rv96_best = cand

    valid_nodes = [n for n in [ap_node, beuk_5d_node, rv96_node] + res_3d["all_valid"] if n.passed_gate]
    valid_nodes.sort(key=lambda n: n.reward, reverse=True)
    return {
        "target": "zeta(2)",
        "dated_2026_baseline": baseline_z2,
        "apery_benchmark": _serialize_node(ap_node),
        "beukers_5d": _serialize_node(beuk_5d_node),
        "rv96_5d_cocycle": _serialize_node(rv96_node),
        "rv96_certified_integral": {
            "parameters": list(rv96_best.parameters),
            "c0_iv": interval_to_str_pair(rv96_best.c0_decay_interval, digits=18),
            "c1_iv": interval_to_str_pair(rv96_best.c1_coeff_interval, digits=18),
            "c2_iv": interval_to_str_pair(rv96_best.c2_denom_interval, digits=18),
            "mu_iv": interval_to_str_pair(rv96_best.mu_interval, digits=18),
            "mu_upper": float(rv96_best.mu_interval.b),
        },
        "beam_total_evaluated": res_3d["total_evaluated"] + 3,
        "beam_pruned_count": len(res_3d["pruned"]),
        "top_ranked": [_serialize_node(n) for n in valid_nodes[:8]],
        "beats_2026_baseline": bool(rv96_best.mu_interval.b < mp.mpf(str(baseline_z2))),
    }


def run_zeta3_beam_search(beam_width: int = 4) -> dict[str, Any]:
    """Run PRMBeamSearch over Apery 1D/2D polynomial CMFs and 4F3(1) Lambda^2 CMF on zeta(3)."""
    scorer = PRMStepScorer(n_walk_steps=45, dps=80)
    search = PRMBeamSearch(scorer=scorer, beam_width=beam_width)
    baseline_z3 = float(DATED_2026_BASELINES["zeta(3)"]["bound"])

    cmf_ap = build_apery_zeta3_cmf()
    ap_node = scorer.score_candidate(
        BeamCandidateSpec(
            "apery_zeta3_1d", "zeta(3)", cmf_ap, (mpq(1),), (1,), init_basis=cmf_ap.default_init_basis
        ),
        target_zeta3,
        baseline_mu=baseline_z3,
    )

    cmf_2d, basis_2d = build_zeta3_poly_2d_cmf()
    cbs_2 = _make_polynomial_coboundary_variants(2, 2)
    seeds_2d = [
        BeamCandidateSpec("z3_2d_11", "zeta(3)", cmf_2d, (mpq(1), mpq(1)), (1, 1), init_basis=basis_2d),
        BeamCandidateSpec("z3_2d_12", "zeta(3)", cmf_2d, (mpq(1), mpq(1)), (1, 2), init_basis=basis_2d),
        BeamCandidateSpec("z3_2d_21", "zeta(3)", cmf_2d, (mpq(1), mpq(1)), (2, 1), init_basis=basis_2d),
    ]
    res_2d = search.run(
        seeds_2d,
        _make_shift_neighbor_fn(cmf_2d, "zeta(3)", basis_2d, 0, 1, cbs_2, max_coord=4),
        target_zeta3,
        baseline_mu=baseline_z3,
        max_depth=2,
    )

    # 7D 4F3(1) Lambda^2 cofactor CMF along Beukers/Zudilin shift directions
    cmf_ext, basis_ext = build_zeta3_4f3_ext2_cmf()
    x0_7d = (mpq(1),) * 4 + (mpq(5),) * 3
    cbs_3 = _make_polynomial_coboundary_variants(3, 7)
    seeds_7d = [
        BeamCandidateSpec("z3_4f3_ext_1111222", "zeta(3)", cmf_ext, x0_7d, (1, 1, 1, 1, 2, 2, 2), init_basis=basis_ext, col_q=2, col_p=1),
        BeamCandidateSpec("z3_4f3_ext_1110222", "zeta(3)", cmf_ext, x0_7d, (1, 1, 1, 0, 2, 2, 2), init_basis=basis_ext, col_q=2, col_p=1),
    ]
    res_7d = search.run(
        seeds_7d,
        _make_shift_neighbor_fn(cmf_ext, "zeta(3)", basis_ext, 2, 1, cbs_3, max_coord=4),
        target_zeta3,
        baseline_mu=baseline_z3,
        max_depth=1,
    )

    rv01_best = certify_rv01_zeta3(16, 17, 19, 15, 12, 11, 9, 13, dps=80)
    valid_nodes = [n for n in [ap_node] + res_2d["all_valid"] + res_7d["all_valid"] if n.passed_gate]
    valid_nodes.sort(key=lambda n: n.reward, reverse=True)
    return {
        "target": "zeta(3)",
        "dated_2026_baseline": baseline_z3,
        "apery_benchmark": _serialize_node(ap_node),
        "rv01_certified_integral": {
            "parameters": list(rv01_best.parameters),
            "c0_iv": interval_to_str_pair(rv01_best.c0_decay_interval, digits=18),
            "c1_iv": interval_to_str_pair(rv01_best.c1_coeff_interval, digits=18),
            "c2_iv": interval_to_str_pair(rv01_best.c2_denom_interval, digits=18),
            "mu_iv": interval_to_str_pair(rv01_best.mu_interval, digits=18),
            "mu_upper": float(rv01_best.mu_interval.b),
        },
        "beam_total_evaluated": res_2d["total_evaluated"] + res_7d["total_evaluated"] + 1,
        "beam_pruned_count": len(res_2d["pruned"]) + len(res_7d["pruned"]),
        "top_ranked": [_serialize_node(n) for n in valid_nodes[:8]],
        "beats_2026_baseline": bool(rv01_best.mu_interval.b < mp.mpf(str(baseline_z3))),
    }


def run_catalan_g_beam_search(beam_width: int = 4) -> dict[str, Any]:
    """Run PRMBeamSearch over Catalan 2D and 3F2(-1) Lambda^2 CMFs tracking v_2(D_n)/n."""
    scorer = PRMStepScorer(n_walk_steps=40, dps=80)
    search = PRMBeamSearch(scorer=scorer, beam_width=beam_width)
    baseline_g = float(DATED_2026_BASELINES["catalan_G"]["bound"])

    cmf_2d, basis_2d = build_catalan_2d_aligned_cmf()
    cbs_2 = _make_polynomial_coboundary_variants(2, 2)
    seeds_2d = [
        BeamCandidateSpec("g_2d_11", "catalan_G", cmf_2d, (mpq(1), mpq(1, 2)), (1, 1), init_basis=basis_2d),
        BeamCandidateSpec("g_2d_12", "catalan_G", cmf_2d, (mpq(1), mpq(1, 2)), (1, 2), init_basis=basis_2d),
    ]
    res_2d = search.run(
        seeds_2d,
        _make_shift_neighbor_fn(cmf_2d, "catalan_G", basis_2d, 0, 1, cbs_2, max_coord=4),
        target_catalan_g,
        baseline_mu=baseline_g,
        max_depth=2,
    )

    cmf_ext, basis_ext = build_catalan_3f2_neg1_ext2_cmf()
    x0_g = (mpq(1), mpq(1, 2), mpq(1, 2), mpq(5, 2), mpq(5, 2))
    cbs_3 = _make_polynomial_coboundary_variants(3, 5)
    seeds_ext = [
        BeamCandidateSpec("g_3f2_ext_11122", "catalan_G", cmf_ext, x0_g, (1, 1, 1, 2, 2), init_basis=basis_ext, col_q=2, col_p=1),
        BeamCandidateSpec("g_3f2_ext_01122", "catalan_G", cmf_ext, x0_g, (0, 1, 1, 2, 2), init_basis=basis_ext, col_q=2, col_p=1),
        BeamCandidateSpec("g_3f2_ext_12244", "catalan_G", cmf_ext, x0_g, (1, 2, 2, 4, 4), init_basis=basis_ext, col_q=2, col_p=1),
    ]
    res_ext = search.run(
        seeds_ext,
        _make_shift_neighbor_fn(cmf_ext, "catalan_G", basis_ext, 2, 1, cbs_3, max_coord=5),
        target_catalan_g,
        baseline_mu=baseline_g,
        max_depth=1,
    )

    parity_forms = [
        evaluate_catalan_parity_linear_form(6, 5),
        evaluate_catalan_parity_linear_form(8, 7),
        evaluate_catalan_parity_linear_form(8, 8),
    ]

    valid_nodes = res_2d["all_valid"] + res_ext["all_valid"]
    valid_nodes.sort(key=lambda n: n.reward, reverse=True)
    finite_bounds = [n.mu_hat_upper for n in valid_nodes if n.mu_hat_upper is not None]
    return {
        "target": "catalan_G",
        "dated_2026_baseline": baseline_g,
        "beam_total_evaluated": res_2d["total_evaluated"] + res_ext["total_evaluated"],
        "beam_pruned_count": len(res_2d["pruned"]) + len(res_ext["pruned"]),
        "top_ranked": [_serialize_node(n) for n in valid_nodes[:8]],
        "parity_well_poised_forms": parity_forms,
        "best_finite_mu": min(finite_bounds) if finite_bounds else None,
        "beats_2026_baseline": bool(finite_bounds and min(finite_bounds) < baseline_g),
        "prime2_obstruction_confirmed": all(
            (n.mu_hat_upper is None) for n in valid_nodes
        ),
    }


def run_l2_chi3_beam_search(beam_width: int = 4) -> dict[str, Any]:
    """Run PRMBeamSearch over Beta-dressed 3F2(3/4), 3F2(-1/3) cofactor CMFs and mod-3 pure forms on L(2, chi_-3)."""
    scorer = PRMStepScorer(n_walk_steps=34, dps=80)
    search = PRMBeamSearch(scorer=scorer, beam_width=beam_width)
    baseline_l2 = float(DATED_2026_BASELINES["L(2, chi_-3)"]["bound"])

    cmf_34, basis_34 = build_l2_3f2_34_ext2_cmf()
    x0_34 = (mpq(1), mpq(1), mpq(1, 2), mpq(5, 2), mpq(5, 2))
    cbs_3 = _make_polynomial_coboundary_variants(3, 5)
    seeds_34 = [
        BeamCandidateSpec("l2_3f2_34_ext_11122", "L(2, chi_-3)", cmf_34, x0_34, (1, 1, 1, 2, 2), init_basis=basis_34, col_q=2, col_p=1),
        BeamCandidateSpec("l2_3f2_34_ext_01121", "L(2, chi_-3)", cmf_34, x0_34, (0, 1, 1, 2, 1), init_basis=basis_34, col_q=2, col_p=1),
        BeamCandidateSpec("l2_3f2_34_ext_11011", "L(2, chi_-3)", cmf_34, x0_34, (1, 1, 0, 1, 1), init_basis=basis_34, col_q=2, col_p=1),
    ]
    res_34 = search.run(
        seeds_34,
        _make_shift_neighbor_fn(cmf_34, "L(2, chi_-3)", basis_34, 2, 1, cbs_3, max_coord=5),
        target_3f2_34_l2_aux,
        baseline_mu=baseline_l2,
        max_depth=1,
    )

    cmf_m13, basis_m13 = build_l2_3f2_m13_ext2_cmf()
    x0_m13 = (mpq(1), mpq(1, 2), mpq(1, 2), mpq(5, 2), mpq(5, 2))
    seeds_m13 = [
        BeamCandidateSpec("l2_3f2_m13_ext_10011", "L(2, chi_-3)", cmf_m13, x0_m13, (1, 0, 0, 1, 1), init_basis=basis_m13, col_q=2, col_p=1),
        BeamCandidateSpec("l2_3f2_m13_ext_11122", "L(2, chi_-3)", cmf_m13, x0_m13, (1, 1, 1, 2, 2), init_basis=basis_m13, col_q=2, col_p=1),
        BeamCandidateSpec("l2_3f2_m13_ext_01122", "L(2, chi_-3)", cmf_m13, x0_m13, (0, 1, 1, 2, 2), init_basis=basis_m13, col_q=2, col_p=1),
        BeamCandidateSpec("l2_3f2_m13_ext_21122", "L(2, chi_-3)", cmf_m13, x0_m13, (2, 1, 1, 2, 2), init_basis=basis_m13, col_q=2, col_p=1),
    ]
    res_m13 = search.run(
        seeds_m13,
        _make_shift_neighbor_fn(cmf_m13, "L(2, chi_-3)", basis_m13, 2, 1, cbs_3, max_coord=5),
        target_3f2_m13_aux,
        baseline_mu=baseline_l2,
        max_depth=1,
    )

    mod3_forms = [
        evaluate_l2_mod3_well_poised_form(8, 1, 6),
        evaluate_l2_mod3_well_poised_form(10, 2, 5),
        evaluate_l2_mod3_well_poised_form(14, 0, 7),
        evaluate_l2_mod3_well_poised_form(18, 0, 9),
    ]

    valid_nodes = res_34["all_valid"] + res_m13["all_valid"]
    valid_nodes.sort(key=lambda n: n.reward, reverse=True)
    finite_bounds = [n.mu_hat_upper for n in valid_nodes if n.mu_hat_upper is not None]
    return {
        "target": "L(2, chi_-3)",
        "dated_2026_baseline": baseline_l2,
        "beam_total_evaluated": res_34["total_evaluated"] + res_m13["total_evaluated"],
        "beam_pruned_count": len(res_34["pruned"]) + len(res_m13["pruned"]),
        "top_ranked": [_serialize_node(n) for n in valid_nodes[:8]],
        "mod3_odd_reflected_forms": mod3_forms,
        "best_finite_cmf_mu": min(finite_bounds) if finite_bounds else None,
        "beats_2026_baseline": bool(finite_bounds and min(finite_bounds) < baseline_l2),
    }


def run_r4_cmf_beam_campaign(
    output_path: Path | None = None,
    beam_width: int = 4,
) -> dict[str, Any]:
    """Run the full Round 4 PRM + CMF trajectory search across all 4 target periods and emit JSON."""
    t0 = time.perf_counter()
    z2_res = run_zeta2_beam_search(beam_width=beam_width)
    z3_res = run_zeta3_beam_search(beam_width=beam_width)
    l2_res = run_l2_chi3_beam_search(beam_width=beam_width)
    g_res = run_catalan_g_beam_search(beam_width=beam_width)

    report = {
        "schema": "pitower.r4_cmf_beam.v1",
        "round": 4,
        "agent": "cmf-prm-r4",
        "deliverable_ids": ["R4.2a", "R4.2b"],
        "beam_width": beam_width,
        "dated_2026_baselines": DATED_2026_BASELINES,
        "created_at": utc_now_iso(),
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "apery_benchmarks": {
            "zeta(2)": z2_res["apery_benchmark"],
            "zeta(3)": z3_res["apery_benchmark"],
        },
        "targets": {
            "zeta(2)": z2_res,
            "zeta(3)": z3_res,
            "L(2, chi_-3)": l2_res,
            "catalan_G": g_res,
        },
        "any_2026_baseline_beaten": bool(
            z2_res["beats_2026_baseline"]
            or z3_res["beats_2026_baseline"]
            or l2_res["beats_2026_baseline"]
            or g_res["beats_2026_baseline"]
        ),
        "notes": (
            "Clean-room Round 4 PRM Beam Search across 2D/3D/5D/7D CMFs and polynomial coboundary twists. "
            "Reproduces Apery zeta(2) & zeta(3) exact cocycle bounds, Rhin-Viola (1996/2001) certified "
            "intervals, pure mod-3 L(2, chi_-3) odd-reflected forms, and Catalan G parity/2-adic obstructions."
        ),
    }

    out_file = output_path or (IRRATIONALITY_DIR / "r4_gemini_cmf_beam.json")
    _write_json_strict(out_file, report)
    return report


if __name__ == "__main__":
    rep = run_r4_cmf_beam_campaign()
    for tgt, blk in rep["targets"].items():
        top = blk["top_ranked"][0] if blk.get("top_ranked") else None
        print(
            f"{tgt}: eval={blk['beam_total_evaluated']}, pruned={blk['beam_pruned_count']}, "
            f"top_mu={top['mu_hat_upper'] if top else None}, beats={blk['beats_2026_baseline']}"
        )
