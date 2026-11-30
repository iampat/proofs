"""
Fallback model: Gemini 4 Neon (xhigh), replacing Claude Fable 5.2 after provider quota error.

Reproducible symbolic and numerical checks for Lens L11 (kill_L11.md).
Runs in under 5 seconds with the main checkout venv:
    /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L11/l11_checks.py
"""

from __future__ import annotations

import math
from itertools import product
from math import comb, gcd

import mpmath as mp
import sympy as sp
from sympy import ZZ
from sympy.matrices.normalforms import smith_normal_decomp
from sympy.polys.matrices import DomainMatrix


def compute_forests(k_max: int, m_max: int):
    """Exact tree counts t_{k,m} and forest counts F_{k-1}(m) = y_k^{(m)}(0)."""
    t = [[0] * (m_max + 2) for _ in range(k_max + 1)]
    F = [[0] * (m_max + 1) for _ in range(k_max + 1)]
    t[0][1] = 1
    for k in range(k_max):
        Fk = [0] * (m_max + 1)
        Fk[0] = 1
        for n in range(1, m_max + 1):
            Fk[n] = sum(comb(n - 1, j - 1) * t[k][j] * Fk[n - j] for j in range(1, n + 1))
        F[k] = Fk
        for m in range(1, m_max + 2):
            if m - 1 <= m_max:
                t[k + 1][m] = m * Fk[m - 1]
    return t, F


def egf_mul(a: list[int], b: list[int], M: int) -> list[int]:
    return [sum(comb(m, j) * a[j] * b[m - j] for j in range(m + 1)) for m in range(M + 1)]


def egf_pow(a: list[int], p: int, M: int) -> list[int]:
    res = [1 if m == 0 else 0 for m in range(M + 1)]
    base = a[: M + 1]
    while p > 0:
        if p & 1:
            res = egf_mul(res, base, M)
        base = egf_mul(base, base, M)
        p >>= 1
    return res


def solve_R_logspace(k: int, log_M_over_D: float) -> float:
    """Solve log(T_{k-1}(R)) = log_M_over_D for R > 0."""
    if log_M_over_D <= 0:
        return 0.0
    if k == 1:
        return math.exp(min(log_M_over_D, 700.0))
    lo = 1e-6
    hi = max(10.0, log_M_over_D + 5.0) if k == 2 else (50.0 if k == 3 else 6.0)

    def f(R: float) -> float:
        if k == 2:
            return R + math.log(R)
        if k == 3:
            return 1e300 if R > 500 else R * math.exp(R) + math.log(R)
        if R > 6.5:
            return 1e300
        v = R * math.exp(R)
        return 1e300 if v > 500 else R * math.exp(v) + math.log(R)

    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) < log_M_over_D:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def check_denominators(t, y):
    print("=== 1. Reduced denominators of f_{k,m}/m! and t_{k,m}/m! ===")
    for m in [10, 20, 30, 40, 50, 60]:
        fac = math.factorial(m)
        lfac = math.log(fac)
        rf = [math.log(fac // gcd(y[k][m], fac)) / lfac for k in (2, 3, 4)]
        rt = [math.log(fac // gcd(t[k][m], fac)) / lfac for k in (2, 3, 4)]
        print(
            f"  m={m:2d} log(m!)={lfac:7.3f} | "
            f"f_k/m! ratios=({rf[0]:.4f}, {rf[1]:.4f}, {rf[2]:.4f}) | "
            f"t_k/m! ratios=({rt[0]:.4f}, {rt[1]:.4f}, {rt[2]:.4f})"
        )


def check_bell_decoupling():
    print("\n=== 2. Derivatives of e^{i*e^s} at s=0 (Bell polynomials B_m(i)) ===")
    s_sym = sp.Symbol("s")
    expr = sp.exp(sp.I * sp.exp(s_sym))
    for m in range(7):
        val = sp.expand(sp.simplify(sp.diff(expr, s_sym, m).subs(s_sym, 0) / sp.exp(sp.I)))
        print(f"  m={m}: (d^m/ds^m e^(i e^s))|_0 / e^i = {val}")


def check_exact_hermite_pade(y):
    print("\n=== 3. Exact Hermite-Pade (M = U - 1): log H vs sum log(m!) ===")

    def run(name, funcs, D):
        n = len(funcs)
        U = (D + 1) ** n
        M = U - 1
        pows = [[egf_pow(funcs[k], j, M) for j in range(D + 1)] for k in range(n)]
        cols = []
        for idx in product(range(D + 1), repeat=n):
            prod = pows[0][idx[0]]
            for k in range(1, n):
                prod = egf_mul(prod, pows[k][idx[k]], M)
            cols.append(prod)
        mat = sp.Matrix([[cols[u][m] for u in range(U)] for m in range(M)])
        ns = mat.nullspace()
        assert len(ns) == 1
        vec = ns[0]
        L = math.lcm(*[int(v.q) for v in vec])
        ivec = [int(v * L) for v in vec]
        g_v = gcd(*[abs(x) for x in ivec])
        ivec = [x // g_v for x in ivec]
        log_H = math.log(max(abs(x) for x in ivec))
        sum_fac = sum(math.lgamma(m + 1) for m in range(M))
        FM = sum(ivec[u] * cols[u][M] for u in range(U))
        log_aM = math.log(abs(FM)) - math.lgamma(M + 1)
        print(
            f"  [{name:8s}] D={D} U={U:2d} M={M:2d} | log H={log_H:7.3f} | "
            f"sum_fac={sum_fac:8.3f} | logH/MlogM={log_H/(M*math.log(M)):6.4f} | "
            f"logH/sum_fac={log_H/sum_fac:.4f} | log|a_M|={log_aM:7.3f}"
        )

    for D in (1, 2, 3, 4, 5):
        run("(s, e^s)", [y[0], y[1]], D)
    for D in (1, 2, 3, 4, 5):
        run("(s, y_2)", [y[0], y[2]], D)
    for D in (1, 2, 3, 4):
        run("(s, y_3)", [y[0], y[3]], D)
    for D in (1, 2, 3, 4):
        run("(s, y_4)", [y[0], y[4]], D)


def check_snf_and_controls(y):
    print("\n=== 4. Exact SNF, Bombieri-Vaaler, and LLL evaluation at A5/A6 controls (5 towers, D=1, M=16) ===")
    mp.mp.dps = 80
    M, U = 16, 32
    cols = []
    for mask in range(U):
        prod = [1 if m == 0 else 0 for m in range(21)]
        for k in range(5):
            if (mask >> k) & 1:
                prod = egf_mul(prod, y[k], 20)
        cols.append(prod)
    rows = [[cols[u][m] for u in range(U)] for m in range(M)]
    mat = sp.Matrix(rows)
    S_snf, _, R_snf = smith_normal_decomp(mat, domain=ZZ)
    invs = [int(S_snf[i, i]) for i in range(M)]
    log_g = math.log(math.prod(invs))
    log_bv = 0.5 * math.log(int((mat * mat.T).det()))
    sum_fac = sum(math.lgamma(m + 1) for m in range(M))
    ker_rows = [[ZZ(int(R_snf[i, j])) for i in range(U)] for j in range(M, U)]
    ker_dm = DomainMatrix(ker_rows, (U - M, U), ZZ)
    G_ker = (ker_dm * ker_dm.transpose()).to_Matrix()
    log_det_ker = 0.5 * math.log(int(G_ker.det()))
    lll_dm = ker_dm.lll()
    shortest = [int(lll_dm[0, j].element) for j in range(U)]
    assert all(sum(rows[m][u] * shortest[u] for u in range(U)) == 0 for m in range(M))
    F16 = sum(shortest[u] * cols[u][16] for u in range(U))
    H_short = max(abs(v) for v in shortest)
    print(f"  SNF invariant factors = {invs}")
    print(
        f"  sum_fac={sum_fac:.3f}, log_bv={log_bv:.3f}, log_g={log_g:.3f}, "
        f"log_det_ker={log_det_ker:.3f}, BV_bound={(log_bv-log_g)/(U-M):.3f}, "
        f"LLL_logH={math.log(H_short):.3f} (H={H_short})"
    )
    print(f"  F^(16)(0)={F16}, log|F^(16)(0)/16!|={math.log(abs(F16)) - math.lgamma(17):.3f}")

    def find_tN(N: int):
        lo, hi = mp.mpf("1.1"), mp.mpf("2.5")
        target = mp.log(N)
        for _ in range(250):
            mid = (lo + hi) / 2
            lx = mp.log(mid)
            val = mp.exp(mp.exp(mid * lx) * lx) * lx
            if val < target:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    def eval_log_abs(coeffs, s0):
        e_val = mp.exp(s0)
        y2_val = mp.exp(s0 * e_val)
        y3_val = mp.exp(s0 * y2_val)
        log_y4 = s0 * y3_val
        if log_y4 < 1000:
            vals = [s0, e_val, y2_val, y3_val, mp.exp(log_y4)]
            total = mp.mpf(0)
            for u, c in enumerate(coeffs):
                if c:
                    term = mp.mpf(c)
                    for k in range(5):
                        if (u >> k) & 1:
                            term *= vals[k]
                    total += term
            return mp.log(abs(total))
        vals = [s0, e_val, y2_val, y3_val]
        A_val = mp.mpf(0)
        for u, c in enumerate(coeffs):
            if c and ((u >> 4) & 1):
                term = mp.mpf(c)
                for k in range(4):
                    if (u >> k) & 1:
                        term *= vals[k]
                A_val += term
        return log_y4 + mp.log(abs(A_val))

    for label, s0 in [
        ("s=0.1", mp.mpf("0.1")),
        ("t_2 (A5)", mp.log(find_tN(2))),
        ("t_3 (A5)", mp.log(find_tN(3))),
        ("t_10 (A5)", mp.log(find_tN(10))),
        ("base 2 (A5)", mp.log(2)),
        ("base e (^4 e, A6)", mp.mpf(1)),
        ("base 3 (A5)", mp.log(3)),
        ("base pi (target)", mp.log(mp.pi)),
    ]:
        print(f"  {label:20s}: s0={float(s0):.6f}, log|F(s0)|={mp.nstr(eval_log_abs(shortest, s0), 10)}")


def check_master_wall():
    print("\n=== 5. Master Wall optimization (S / Philippon threshold) across regimes ===")

    def scan(name, n, d, k_height, s0, log10_D_list):
        print(f"  [{name}] n={n}, d={d}, k={k_height}, s0={s0:.4f}, asymptotic exponent={(n - 2*d - 1)/2:+.1f}")
        for lD in log10_D_list:
            logD = lD * math.log(10)
            logU = n * logD
            best = None
            for i in range(1, 400):
                logM = logD + (i / 400.0) * (logU - math.log(2) - logD)
                log_h = 2 * logM + math.log(logM) - math.log(2) - logU
                R = solve_R_logspace(k_height, logM - logD)
                if R <= s0 * 1.0001:
                    continue
                gM = math.log(R / s0)
                log_S = logM + math.log(gM)
                log_P = d * logD + max(log_h, logD)
                lrat = (log_S - log_P) / math.log(10)
                if best is None or lrat > best[5]:
                    best = (logM / math.log(10), R, gM, log_S / math.log(10), log_P / math.log(10), lrat)
            if best is None:
                print(f"    D=10^{lD:<4d}: R <= s0 for all M < U/2 (zero smallness)")
            else:
                lM, R, gM, lS, lP, lrat = best
                print(
                    f"    D=10^{lD:<4d}: M=10^{lM:6.2f}, R={R:7.3f}, log(R/s0)={gM:6.3f}, "
                    f"log10(S)={lS:7.2f}, log10(Phil)={lP:7.2f}, log10(S/Phil)={lrat:+8.2f}"
                )

    scan("5 towers at log(pi)", 5, 4, 4, math.log(math.pi), [2, 4, 8, 16, 100, 1000])
    scan("6 funcs (hyp. arith Y5) at log(pi)", 6, 4, 4, math.log(math.pi), [4, 8, 16, 100, 1000])
    scan("4 funcs height-2 (pi^pi)", 4, 2, 2, math.log(math.pi), [2, 8, 16, 100, 1000])
    scan("4 towers (^3 pi, A6)", 4, 3, 3, math.log(math.pi), [2, 8, 16, 100, 1000])
    scan("5 towers (^4 e, A6)", 5, 3, 4, 1.0, [2, 8, 16, 100, 1000])
    scan("O4 benchmark: (s, e^s) at s0=1", 2, 0, 1, 1.0, [2, 8, 16, 100])
    scan("Control: (s, e^s, y2, y3) at log(2)", 4, 1, 3, math.log(2), [2, 8, 16, 100, 1000])


def check_forced_vanishing_calibration():
    print("\n=== 6. Wall 3 calibration: (s, e^s, e^{s^2}, e^{s^3}) at s0=1 with M = D^{2.5} ===")
    for D in [10, 100, 1000, 10000]:
        U = (D + 1) ** 4
        M = int(D ** 2.5)
        # Closed-form upper bound on sum_{m=0}^{M-1} log B_m via integral of m*log(m) - (m/3)*log(m/(3D))
        # Use exact sum for D <= 1000 and Euler-Maclaurin upper bound for D = 10000
        if D <= 100:
            sum_logB = 0.0
            for m in range(M):
                r = max(1.0, (m / (3.0 * D)) ** (1.0 / 3.0))
                sum_logB += math.log(U) + math.lgamma(m + 1) + D * math.log(r) + D * (r + r**2 + r**3) - m * math.log(r)
        else:
            # Analytic upper bound: for m >= 3D, log(m!) - (m/3)log(m/(3D)) + m/3 + D*(log r + r + r^2) + log U
            # Integral of (2/3) m log m + (1/3) m log(3D) - (2/3) m from 0 to M
            sum_logB = (
                M * math.log(U)
                + (1.0 / 3.0) * M * M * math.log(M)
                - (1.0 / 2.0) * M * M
                + (1.0 / 6.0) * M * M * math.log(3.0 * D)
                + 2.0 * M * D * ((M / (3.0 * D)) ** (2.0 / 3.0))
            )
        h = sum_logB / (U - M)
        R = (M / (3.0 * D)) ** (1.0 / 3.0)
        logF = math.log(U) + h + D * (math.log(R) + R + R**2 + R**3) - M * math.log(R)
        thresh = 3 * D * h + 9 * D * D
        print(f"  D={D:5d} M={M:10d} h={h:9.1f} -log|F(1)|={-logF:13.1f} 3Dh+9D^2={thresh:13.1f} ratio={(-logF)/thresh:.2f}")


def check_borel_and_conformal(t):
    print("\n=== 7. Inverse-Borel Laplace identity for T_2(s) and conformal radii 4 s_*^(k) ===")
    mp.mp.dps = 50
    for s_test in [mp.mpf("0.25"), mp.mpf("0.5"), mp.log(2)]:
        T2_exact = s_test * mp.exp(s_test * mp.exp(s_test))

        def Phi2(u):
            acc = mp.mpf(0)
            up = u
            f = mp.mpf(1)
            for m in range(1, 55):
                f *= m
                acc += mp.mpf(t[2][m]) / (f * f) * up
                up *= u
            return acc

        I_quad = mp.quad(lambda tt: mp.exp(-tt) * Phi2(s_test * tt), [0, 5, 15, 30])
        rel = abs(I_quad - T2_exact) / abs(T2_exact)
        print(f"  s={float(s_test):.4f}: T_2(s)={mp.nstr(T2_exact, 12)}, quad={mp.nstr(I_quad, 12)}, rel_err={mp.nstr(rel, 4)}")

    for p10 in [2, 6, 10, 100, 1000]:
        val = p10 * math.log(10)
        r2 = solve_R_logspace(2, val)
        r3 = solve_R_logspace(3, val)
        r4 = solve_R_logspace(4, val)
        print(
            f"  log(M_val)=10^{p10:<4d}: s_*^(2)={r2:8.3f} (4s*={4*r2:9.3f}), "
            f"s_*^(3)={r3:6.3f} (4s*={4*r3:7.3f}), s_*^(4)={r4:6.3f} (4s*={4*r4:7.3f})"
        )


def check_nesterenko_and_jensen():
    print("\n=== 8. O4 Nesterenko calibration (no 1/m!) and Wall 3 Jensen vs Cauchy gap ===")
    for lD in [2, 4, 8, 16]:
        logD = lD * math.log(10)
        logM = 4 * logD - math.log(48)
        log_h = math.log(12) + logD + math.log(logD)
        log_S = logM + math.log(2 * math.pi)
        log_P2 = 2 * logD + log_h
        log_P3 = 3 * logD + log_h
        print(
            f"  Nesterenko D=10^{lD:<2d}: log10(S)={log_S/math.log(10):6.2f}, "
            f"log10(S/Phil_d2)={(log_S-log_P2)/math.log(10):+6.2f}, "
            f"log10(S/Phil_d3)={(log_S-log_P3)/math.log(10):+6.2f}"
        )
    for label, log10M, gM in [
        ("5 towers D=10^8", 26.62, 0.003),
        ("5 towers D=10^16", 47.21, 0.058),
        ("5 towers D=10^100", 298.85, 0.209),
        ("5 towers D=10^1000", 2999.85, 0.337),
        ("Control (s,e^s,y2,y3) log2 D=10^100", 249.10, 1.839),
    ]:
        logM = log10M * math.log(10)
        kmax_over_M = gM / logM
        kJ_over_M = logM / gM
        print(
            f"  Jensen vs Cauchy [{label:35s}]: "
            f"k_max/M={kmax_over_M:.3e}, k_J/M={kJ_over_M:.3e}, k_J/k_max={kJ_over_M/kmax_over_M:.3e}"
        )


def main():
    t, F = compute_forests(4, 60)
    y = [
        [1 if m == 1 else 0 for m in range(61)],
        [1 for m in range(61)],
        F[1],
        F[2],
        F[3],
    ]
    check_denominators(t, y)
    check_bell_decoupling()
    check_exact_hermite_pade(y)
    check_snf_and_controls(y)
    check_master_wall()
    check_forced_vanishing_calibration()
    check_borel_and_conformal(t)
    check_nesterenko_and_jensen()


if __name__ == "__main__":
    main()
