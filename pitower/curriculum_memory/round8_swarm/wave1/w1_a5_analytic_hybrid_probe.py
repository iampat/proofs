"""Round 8 Wave 1 micro-worker: w1_a5_analytic_hybrid_probe.

Track A: tet4_pi | Niche: N5_hybrid_transcendence.
High-variance lateral exploration of 3 non-standard analytic/combinatorial
candidates for `^4 pi not in Z` outside Baker / Six-Exponentials / Pade.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Callable

import mpmath as mp

ROOT_DIR = Path(__file__).resolve().parents[3]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from prm_search.round8_archive import compute_super_root4, evaluate_python_decoy_probe

DPS = 160


# ---------------------------------------------------------------------------
# Exact Taylor-jet arithmetic in mpmath (no finite-difference cancellation)
# ---------------------------------------------------------------------------

def jet_add(a: list[mp.mpc], b: list[mp.mpc]) -> list[mp.mpc]:
    return [x + y for x, y in zip(a, b)]


def jet_mul(a: list[mp.mpc], b: list[mp.mpc]) -> list[mp.mpc]:
    n = len(a)
    out = [mp.mpc(0)] * n
    for i in range(n):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(n - i):
            out[i + j] += ai * b[j]
    return out


def jet_exp(a: list[mp.mpc]) -> list[mp.mpc]:
    """Compute exp(a(t)) as a truncated Taylor series of the same length."""
    n = len(a)
    out = [mp.mpc(0)] * n
    out[0] = mp.exp(a[0])
    for k in range(1, n):
        s = mp.mpc(0)
        for j in range(1, k + 1):
            s += j * a[j] * out[k - j]
        out[k] = s / k
    return out


def tower_jets(s0: mp.mpc, order: int) -> dict[str, list[mp.mpc]]:
    """Return Taylor jets around s0 of f_1, f_2, f_3, L_4 = log(f_4), and f_4_norm = f_4(s0+t)/f_4(s0)."""
    n = order + 1
    s_jet = [mp.mpc(0)] * n
    s_jet[0] = mp.mpc(s0)
    if n > 1:
        s_jet[1] = mp.mpc(1)

    f1 = jet_exp(s_jet)
    f2 = jet_exp(jet_mul(s_jet, f1))
    f3 = jet_exp(jet_mul(s_jet, f2))
    L4 = jet_mul(s_jet, f3)
    L4_shifted = [mp.mpc(0)] + L4[1:]
    f4_norm = jet_exp(L4_shifted)
    return {
        "s": s_jet,
        "f1": f1,
        "f2": f2,
        "f3": f3,
        "L4": L4,
        "f4_norm": f4_norm,
    }


def schwarzian_from_jet(jet: list[mp.mpc]) -> mp.mpc:
    """Compute {h, s}|_{s=s0} = h'''/h' - (3/2)*(h''/h')^2 from Taylor coefficients."""
    h1 = jet[1]
    h2 = 2 * jet[2]
    h3 = 6 * jet[3]
    return h3 / h1 - mp.mpf("1.5") * (h2 / h1) ** 2


def det_mp(mat: list[list[mp.mpc]]) -> mp.mpc:
    return mp.det(mp.matrix(mat))


# ---------------------------------------------------------------------------
# Candidate 1: Schwarzian & Coupled Riccati Invariants of f_k(s) and g(s)=exp(i*alpha*e^s)
# ---------------------------------------------------------------------------

def candidate1_schwarzian_riccati(b: mp.mpf, alpha: mp.mpf) -> dict[str, mp.mpc | mp.mpf]:
    s0 = mp.log(b)
    jets = tower_jets(s0, order=4)
    # {f4, s} = {f4_norm, s} because Schwarzian is invariant under constant scaling
    S_f4 = schwarzian_from_jet(jets["f4_norm"])
    S_f3 = schwarzian_from_jet(jets["f3"])
    S_f2 = schwarzian_from_jet(jets["f2"])
    # For g(s) = exp(i * alpha * e^s): {g, s} = (alpha^2 * e^(2s) - 1) / 2
    S_g = (alpha**2 * b**2 - 1) / 2
    # Riccati logarithmic-derivative ratio: u = (f4'/f4) / (g'/g) = L4'(s0) / (i * alpha * b)
    L4_1 = jets["L4"][1]
    L4_2 = 2 * jets["L4"][2]
    riccati_u = L4_1 / (mp.mpc(0, 1) * alpha * b)
    # Log-derivative of u: u'/u = L4''/L4' - 1
    riccati_gap = L4_2 / L4_1 - 1
    # Coupled invariant: S_f4 / S_g and (S_f4 + 0.5 * L4_1^2) / S_g
    # Note {f4, s} + 0.5 * (L4')^2 = {L4, s}
    S_L4 = S_f4 + mp.mpf("0.5") * L4_1**2
    return {
        "S_f2": mp.re(S_f2),
        "S_f3": mp.re(S_f3),
        "S_f4": mp.re(S_f4),
        "S_L4": mp.re(S_L4),
        "S_g": mp.re(S_g),
        "S_L4_over_S_g": mp.re(S_L4 / S_g),
        "abs_riccati_u": abs(riccati_u),
        "riccati_gap": mp.re(riccati_gap),
    }


# ---------------------------------------------------------------------------
# Candidate 2: Hankel, Toeplitz, and Wronskian Determinants of Tower Jets
# ---------------------------------------------------------------------------

def candidate2_determinants(b: mp.mpf, alpha: mp.mpf) -> dict[str, mp.mpf]:
    s0 = mp.log(b)
    jets = tower_jets(s0, order=8)
    a = jets["f4_norm"]  # a[n] = f4^(n)(s0) / (n! f4(s0)), with a[0] = 1

    # Hankel H_m = det[a[i+j]]_{0<=i,j<m}
    H2 = det_mp([[a[i + j] for j in range(2)] for i in range(2)])
    H3 = det_mp([[a[i + j] for j in range(3)] for i in range(3)])
    H4 = det_mp([[a[i + j] for j in range(4)] for i in range(4)])

    # Toeplitz T_m = det[a[|i-j|]]_{0<=i,j<m}
    T3 = det_mp([[a[abs(i - j)] for j in range(3)] for i in range(3)])
    T4 = det_mp([[a[abs(i - j)] for j in range(4)] for i in range(4)])

    # Wronskian of (f1, f2, f3, f4_norm) at s0 (normalized by f4(s0))
    cols = [jets["f1"], jets["f2"], jets["f3"], jets["f4_norm"]]
    W4_mat = [[mp.factorial(r) * cols[c][r] for c in range(4)] for r in range(4)]
    W4 = det_mp(W4_mat)

    # Coupled Wronskian with g(s) = sin(alpha * e^s)
    # Build jet of sin(alpha * e^s) = Im(exp(i * alpha * f1))
    ia_f1 = [mp.mpc(0, alpha) * x for x in jets["f1"][:5]]
    exp_ia_f1 = jet_exp(ia_f1)
    sin_jet = [(x - mp.conj(x)) / mp.mpc(0, 2) for x in exp_ia_f1]
    cols5 = [jets["f1"][:5], jets["f2"][:5], jets["f3"][:5], jets["f4_norm"][:5], sin_jet]
    W5_mat = [[mp.factorial(r) * cols5[c][r] for c in range(5)] for r in range(5)]
    W5_sin = det_mp(W5_mat)

    return {
        "H2": mp.re(H2),
        "H3": mp.re(H3),
        "H4": mp.re(H4),
        "T3": mp.re(T3),
        "T4": mp.re(T4),
        "W4": mp.re(W4),
        "W5_sin": mp.re(W5_sin),
    }


# ---------------------------------------------------------------------------
# Candidate 3 (Wild-Card): Complex-Shift Mahler/Euler-Phase Tower Coupling
# ---------------------------------------------------------------------------

def candidate3_wildcard_complex_shift(b: mp.mpf, alpha: mp.mpf) -> dict[str, mp.mpf]:
    """Evaluate complex-shifted tower coupling at s0 = log(b) and s1 = log(b) + i*alpha*b.

    At (pi, 1) and (t_10, pi/t_10), e^(s1) = -b, so f_1(s1) = -b.
    We measure:
    1) Phase-defect of f_2(s1) / f_2(s0): exp(i*alpha*b*...)
    2) Alternating Euler-Mellin sum over n=1..12 of (-1)^n / n^2 * (f_3(s0 + i*alpha*b/n) / f_3(s0) - 1)
    3) Log-norm ratio log|f_3(s1)| / f_3(s0)
    """
    s0 = mp.mpc(mp.log(b))
    s1 = s0 + mp.mpc(0, alpha * b)

    # f3 at s0
    u0 = mp.exp(s0)
    f2_0 = mp.exp(s0 * u0)
    f3_0 = mp.exp(s0 * f2_0)

    # f3 at s1 = log(b) + i*alpha*b
    u1 = mp.exp(s1)
    f2_1 = mp.exp(s1 * u1)
    log_f3_1 = s1 * f2_1

    # Alternating sum over n = 1..12
    total = mp.mpc(0)
    for n in range(1, 13):
        sn = s0 + mp.mpc(0, alpha * b / n)
        un = mp.exp(sn)
        f2_n = mp.exp(sn * un)
        # f3(sn) / f3(s0) = exp(sn * f2_n - s0 * f2_0)
        ratio_n = mp.exp(sn * f2_n - s0 * f2_0)
        total += ((-1) ** n) / (mp.mpf(n) ** 2) * (ratio_n - 1)

    return {
        "re_f2_1": mp.re(f2_1),
        "im_f2_1": mp.im(f2_1),
        "re_log_f3_1": mp.re(log_f3_1),
        "re_alt_sum": mp.re(total),
        "im_alt_sum": mp.im(total),
        "abs_alt_sum": abs(total),
    }


def build_points(dps: int) -> dict[str, tuple[mp.mpf, mp.mpf]]:
    with mp.workdps(dps):
        t2 = compute_super_root4(2, dps=dps)
        t3 = compute_super_root4(3, dps=dps)
        t10 = compute_super_root4(10, dps=dps)
        return {
            "base_2": (mp.mpf(2), mp.mpf(1)),
            "base_3": (mp.mpf(3), mp.mpf(1)),
            "t_2": (t2, mp.mpf(1)),
            "t_10": (t10, mp.mpf(1)),
            "E_alpha_t10": (t10, mp.pi / t10),
            "e_standard": (mp.e, mp.mpf(1)),
            "pi_standard": (mp.pi, mp.mpf(1)),
        }


def fmt(x: mp.mpf) -> str:
    return mp.nstr(x, 12)


def main() -> None:
    with mp.workdps(DPS):
        points = build_points(DPS)

        print(f"=== Candidate 1: Schwarzian & Coupled Riccati Invariants (dps={DPS}) ===")
        for label, (b, alpha) in points.items():
            res = candidate1_schwarzian_riccati(b, alpha)
            print(
                f"{label:12s} | S_L4={fmt(res['S_L4']):>18s} | "
                f"S_g={fmt(res['S_g']):>15s} | "
                f"S_L4/S_g={fmt(res['S_L4_over_S_g']):>18s} | "
                f"|u|={fmt(res['abs_riccati_u']):>18s} | "
                f"gap={fmt(res['riccati_gap']):>18s}"
            )

        print(f"\n=== Candidate 2: Hankel / Toeplitz / Wronskian Determinants (dps={DPS}) ===")
        print("--- At s = 0 (universal base-independent check) ---")
        jets0 = tower_jets(mp.mpc(0), order=8)
        a0 = jets0["f4_norm"]
        H2_0 = det_mp([[a0[i + j] for j in range(2)] for i in range(2)])
        H3_0 = det_mp([[a0[i + j] for j in range(3)] for i in range(3)])
        cols0 = [jets0["f1"][:4], jets0["f2"][:4], jets0["f3"][:4], jets0["f4_norm"][:4]]
        W4_0 = det_mp([[mp.factorial(r) * cols0[c][r] for c in range(4)] for r in range(4)])
        print(f"s=0          | H2={fmt(mp.re(H2_0)):>14s} | H3={fmt(mp.re(H3_0)):>14s} | W4={fmt(mp.re(W4_0)):>14s}")

        for label, (b, alpha) in points.items():
            res = candidate2_determinants(b, alpha)
            print(
                f"{label:12s} | H2={fmt(res['H2']):>18s} | "
                f"H3={fmt(res['H3']):>18s} | "
                f"T3={fmt(res['T3']):>18s} | "
                f"W4={fmt(res['W4']):>18s} | "
                f"W5_sin={fmt(res['W5_sin']):>18s}"
            )

        print(f"\n=== Candidate 3 (Wild-Card): Complex-Shift Euler-Mellin Coupling (dps={DPS}) ===")
        for label, (b, alpha) in points.items():
            res = candidate3_wildcard_complex_shift(b, alpha)
            print(
                f"{label:12s} | re_f2_1={fmt(res['re_f2_1']):>15s} | "
                f"im_f2_1={fmt(res['im_f2_1']):>15s} | "
                f"re_log_f3_1={fmt(res['re_log_f3_1']):>15s} | "
                f"|alt_sum|={fmt(res['abs_alt_sum']):>18s}"
            )

        # Decoy probe checks for any candidate separating predicates
        print("\n=== Decoy Probe Checks (evaluate_python_decoy_probe, dps=100) ===")
        # Probe A: Does S_g vanish or hit a rational? No, S_g = (alpha^2*b^2 - 1)/2 is smooth.
        # Probe B: Check if W5_sin vanishes at sin(alpha*b) = 0? No, W5_sin != 0.
        # Probe C: Check sign/vanishing/threshold predicates to confirm no accidental separation.
        def pred_schwarzian_gap_gt_1(b: mp.mpf, alpha: mp.mpf) -> bool:
            return candidate1_schwarzian_riccati(b, alpha)["riccati_gap"] > 100

        def pred_hankel_neg_H2(b: mp.mpf, alpha: mp.mpf) -> bool:
            return candidate2_determinants(b, alpha)["H2"] < 0

        def pred_sin_zero_and_log_f4_gt_100(b: mp.mpf, alpha: mp.mpf) -> bool:
            s0 = mp.log(b)
            f2 = mp.exp(s0 * b)
            f3 = mp.exp(s0 * f2)
            log_f4 = s0 * f3
            return abs(mp.sin(alpha * b)) < mp.mpf("1e-30") and log_f4 > 100

        for name, fn in [
            ("riccati_gap_gt_100", pred_schwarzian_gap_gt_1),
            ("hankel_H2_lt_0", pred_hankel_neg_H2),
            ("sin_zero_and_log_f4_gt_100", pred_sin_zero_and_log_f4_gt_100),
        ]:
            probe = evaluate_python_decoy_probe(fn, dps=100)
            print(f"{name:28s} -> bucket={probe['bucket']}, score={probe['score']}, decoys_broken={probe['decoys_broken']}, outcomes={probe['outcomes']}")


if __name__ == "__main__":
    main()
