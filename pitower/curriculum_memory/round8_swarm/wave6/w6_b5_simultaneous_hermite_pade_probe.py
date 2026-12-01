#!/usr/bin/env python3
"""
Round 8 Wave 6 — Track B (two_pow_two_sqrt2_irrational) / Niche N3_integral_functional
w6_b5_simultaneous_hermite_pade_probe.py

Probe testing Simultaneous Type II Hermite-Pade Approximation on
(1, e^{alpha z}, e^{alpha^2 z}, ..., e^{alpha^k z}) at:
  - Target 1: z = log 2, alpha = 2^{sqrt(2)}
    vs Decoy 1: z = log 2, alpha_decoy = log_2 6  (where e^{alpha z} = 6 in Z)
  - Target 2: z = log pi, alpha = pi
    vs Decoy 2: z = log r_0, alpha = r_0 where r_0^{r_0} = 36  (where e^{alpha z} = 36 in Z)
  - Positive control: Classical Hermite for e at z = 1, lambda = (0, 1, 2) in Z

Measures:
  1. Exact symbolic Type II Hermite-Pade polynomials (Q_n, P_{1,n}, ..., P_{m,n}) in Z[alpha, z]
     for m = 2 and m = 3 across n = 1..6, verified independently against:
     (a) Taylor order O(z^{(m+1)n + 1}) at z = 0, and
     (b) 120-digit mpmath quadrature of the exact Hermite remainder integral.
  2. Monic approximation error log10 |e^{lambda_j z} - P_{j,n}(z)/Q_n(z)|
     (super-exponential decay ~ -((m+1)n) log10 n) vs cleared polynomial height
     log10 H(Q_n) and exact bidegrees (deg_alpha, deg_z) in Z[alpha, z].
  3. Exact breakdown of Hermite's transcendence mechanism when (alpha, z) are two
     transcendental variables instead of integers, plus target vs decoy comparison
     and honest Bucket 0 / 1 verdict.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

import mpmath as mp
import sympy as sp

T_SYM, A_SYM, Z_SYM = sp.symbols("t a z")


@dataclass
class PolyStats:
    deg_a: int
    deg_z: int
    total_deg: int
    num_terms: int
    height: int
    log10_height: float


@dataclass
class SystemSpec:
    key: str
    label: str
    m: int
    lambdas: List[sp.Expr]
    shift: sp.Expr = sp.Integer(0)


def exact_hermite_type2(lambdas: Sequence[sp.Expr], n: int) -> Tuple[sp.Expr, List[sp.Expr]]:
    """
    Construct exact simultaneous Type II Hermite-Pade polynomials (Q_n, P_{1,n}, ..., P_{m,n})
    for (1, e^{lambda_1 z}, ..., e^{lambda_m z}) with lambdas[0] == 0.

    Using f_n(t) = (1/n!) * t^n * prod_{j=1}^m (t - lambda_j)^n of degree D = (m+1)*n:
        Q_n(z)     = sum_{r=n}^D z^{D-r} f_n^{(r)}(0)
        P_{j,n}(z) = sum_{r=n}^D z^{D-r} f_n^{(r)}(lambda_j)
    so that:
        Q_n(z) e^{lambda_j z} - P_{j,n}(z)
            = (z^{D+1} / n!) * int_0^{lambda_j} e^{z(lambda_j - t)} t^n prod_{k=1}^m (t - lambda_k)^n dt
            = O(z^{(m+1)n + 1}).
    Notice every f_n^{(r)}(0) and f_n^{(r)}(lambda_j) for r >= n has INTEGER coefficients
    in Z[lambda_1, ..., lambda_m], and Q_n is primitive in Z[alpha, z].
    """
    assert lambdas[0] == 0, "lambdas[0] must be 0"
    m = len(lambdas) - 1
    D = (m + 1) * n

    # g(t) = n! * f_n(t) = t^n * prod_{k=1}^m (t - lambda_k)^n
    g = T_SYM**n
    for lam in lambdas[1:]:
        g = sp.expand(g * (T_SYM - lam) ** n)

    coeffs_0 = sp.Poly(g, T_SYM).all_coeffs()[::-1]
    Q_expr = sp.Integer(0)
    fact_ratio = 1  # r! / n!
    for r in range(n, D + 1):
        if r > n:
            fact_ratio *= r
        Q_expr += fact_ratio * coeffs_0[r] * (Z_SYM ** (D - r))
    Q_expr = sp.expand(Q_expr)

    P_exprs: List[sp.Expr] = []
    for lam in lambdas[1:]:
        g_shift = sp.expand(g.subs(T_SYM, T_SYM + lam))
        coeffs_j = sp.Poly(g_shift, T_SYM).all_coeffs()[::-1]
        P_expr = sp.Integer(0)
        fr = 1
        for r in range(n, D + 1):
            if r > n:
                fr *= r
            P_expr += fr * coeffs_j[r] * (Z_SYM ** (D - r))
        P_exprs.append(sp.expand(P_expr))

    return Q_expr, P_exprs


def bivariate_stats(expr: sp.Expr) -> PolyStats:
    """Compute exact bidegrees and integer coefficient height in Z[a, z]."""
    poly = sp.Poly(expr, A_SYM, Z_SYM, domain="ZZ")
    deg_a = poly.degree(A_SYM)
    deg_z = poly.degree(Z_SYM)
    total_deg = max((mon[0] + mon[1] for mon in poly.monoms()), default=0)
    coeffs = [abs(int(c)) for c in poly.coeffs()]
    height = max(coeffs) if coeffs else 0
    log10_h = math.log10(height) if height > 0 else float("-inf")
    return PolyStats(
        deg_a=deg_a,
        deg_z=deg_z,
        total_deg=total_deg,
        num_terms=len(poly.terms()),
        height=height,
        log10_height=log10_h,
    )


def eval_bivariate_mp(expr: sp.Expr, aval: mp.mpf, zval: mp.mpf) -> mp.mpf:
    """Evaluate a Z[a, z] polynomial cleanly at high precision using Horner/monomial dict."""
    poly = sp.Poly(expr, A_SYM, Z_SYM, domain="ZZ")
    # Precompute powers of aval and zval
    deg_a = max(0, poly.degree(A_SYM))
    deg_z = max(0, poly.degree(Z_SYM))
    a_pows = [mp.mpf(1)] * (deg_a + 1)
    z_pows = [mp.mpf(1)] * (deg_z + 1)
    for i in range(1, deg_a + 1):
        a_pows[i] = a_pows[i - 1] * aval
    for j in range(1, deg_z + 1):
        z_pows[j] = z_pows[j - 1] * zval

    total = mp.mpf(0)
    for (ea, ez), c in poly.terms():
        total += mp.mpf(int(c)) * a_pows[ea] * z_pows[ez]
    return total


def eval_numeric_type2_mp(
    lambdas_mp: Sequence[mp.mpf], zval: mp.mpf, n: int
) -> Tuple[mp.mpf, List[mp.mpf]]:
    """
    Fast pure-mpmath evaluation of (Q_n(z), P_{1,n}(z), ..., P_{m,n}(z)) for arbitrary n
    using exact polynomial coefficient convolution in mpmath (no SymPy overhead).
    """
    assert lambdas_mp[0] == 0
    m = len(lambdas_mp) - 1
    D = (m + 1) * n

    def poly_mul(p: List[mp.mpf], q: List[mp.mpf]) -> List[mp.mpf]:
        res = [mp.mpf(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            if pi == 0:
                continue
            for j, qj in enumerate(q):
                res[i + j] += pi * qj
        return res

    def poly_pow(base: List[mp.mpf], exp: int) -> List[mp.mpf]:
        res = [mp.mpf(1)]
        b = list(base)
        e = exp
        while e > 0:
            if e & 1:
                res = poly_mul(res, b)
            e >>= 1
            if e:
                b = poly_mul(b, b)
        return res

    def eval_shifted(shift: mp.mpf) -> mp.mpf:
        # g(t + shift) = (t + shift)^n * prod_{k=1}^m (t + shift - lam_k)^n
        g_coeffs = [mp.mpf(0)] * n + [mp.mpf(1)]  # t^n from whichever factor equals shift
        # Factor 0: (t + shift - 0)^n if shift != 0 else already accounted
        used_zero = False
        for lam in lambdas_mp:
            diff = shift - lam
            if diff == 0 and not used_zero:
                used_zero = True
                continue
            g_coeffs = poly_mul(g_coeffs, poly_pow([diff, mp.mpf(1)], n))

        # Sum_{r=n}^D (r!/n!) g_coeffs[r] * z^{D-r}
        z_pows = [mp.mpf(1)] * (D - n + 1)
        for k in range(1, D - n + 1):
            z_pows[k] = z_pows[k - 1] * zval

        acc = mp.mpf(0)
        fr = mp.mpf(1)
        for r in range(n, D + 1):
            if r > n:
                fr *= r
            acc += fr * g_coeffs[r] * z_pows[D - r]
        return acc

    Q_val = eval_shifted(mp.mpf(0))
    P_vals = [eval_shifted(lam) for lam in lambdas_mp[1:]]
    return Q_val, P_vals


def verify_o4_dual_checks(systems: List[SystemSpec]) -> None:
    """
    O4 verification:
    1. Symbolic Taylor series check: Q_n(z) e^{lambda_j z} - P_{j,n}(z) == O(z^{(m+1)n + 1})
       for n = 1, 2, 3 across all systems.
    2. 120-digit quadrature check: polynomial evaluation Q_n e^{lambda_j z} - P_{j,n}
       matches exact integral (z^{D+1}/n!) int_0^{lambda_j} e^{z(lambda_j-t)} prod(t-lam_k)^n dt
       to > 100 decimal digits.
    """
    print("=" * 92)
    print("SECTION 1: O4 DUAL VERIFICATION (SYMBOLIC TAYLOR ORDER + 120-DIGIT QUADRATURE)")
    print("=" * 92)

    # 1a. Symbolic Taylor order check for n = 1, 2, 3
    for sys_spec in systems:
        m = sys_spec.m
        for n in (1, 2, 3):
            Q_expr, P_exprs = exact_hermite_type2(sys_spec.lambdas, n)
            D = (m + 1) * n
            for j, (lam, P_expr) in enumerate(zip(sys_spec.lambdas[1:], P_exprs), start=1):
                # Check coefficient of z^0 .. z^D vanishes identically
                series_rem = sp.series(Q_expr * sp.exp(lam * Z_SYM) - P_expr, Z_SYM, 0, D + 2)
                low_part = series_rem.removeO().coeff(Z_SYM, D)
                # Confirm all powers <= D vanish
                poly_trunc = sp.expand(series_rem.removeO())
                min_deg = min(
                    (e for e in sp.Poly(poly_trunc, Z_SYM).as_dict().keys() for e in [e[0]])
                )
                assert min_deg == D + 1, (
                    f"Taylor order mismatch for {sys_spec.key} n={n} j={j}: got {min_deg}, expected {D+1}"
                )
        print(
            f"  [PASS] {sys_spec.key:11s} ({sys_spec.label}): "
            f"symbolic Q_n*exp(lam_j*z) - P_{{j,n}} = O(z^{{({m+1})n+1}}) verified for n=1,2,3"
        )

    # 1b. 120-digit quadrature check at Target 1 (alpha = 2^{sqrt(2)}, z = log 2)
    alpha1 = mp.power(2, mp.sqrt(2))
    z1 = mp.log(2)
    for sys_spec in systems:
        n_test = 3
        m = sys_spec.m
        D = (m + 1) * n_test
        Q_expr, P_exprs = exact_hermite_type2(sys_spec.lambdas, n_test)
        Q_val = eval_bivariate_mp(Q_expr, alpha1, z1)
        lams_mp = [mp.mpf(str(lam.subs(A_SYM, alpha1).evalf(120))) for lam in sys_spec.lambdas]

        max_diff = mp.mpf(0)
        for j, (lam_mp, P_expr) in enumerate(zip(lams_mp[1:], P_exprs), start=1):
            P_val = eval_bivariate_mp(P_expr, alpha1, z1)
            rem_poly = Q_val * mp.exp(lam_mp * z1) - P_val

            def integrand(u: mp.mpf) -> mp.mpf:
                prod_val = u**n_test
                for lk in lams_mp[1:]:
                    prod_val *= (u - lk) ** n_test
                return mp.exp(z1 * (lam_mp - u)) * prod_val

            rem_quad = (z1 ** (D + 1) / mp.factorial(n_test)) * mp.quad(integrand, [0, lam_mp])
            diff = abs(rem_poly - rem_quad)
            rel = diff / max(abs(rem_quad), mp.mpf("1e-100"))
            max_diff = max(max_diff, rel)
            assert rel < mp.mpf("1e-100"), f"Quadrature mismatch on {sys_spec.key} j={j}: rel={rel}"
        print(
            f"  [PASS] {sys_spec.key:11s} n={n_test}: 120-digit quadrature vs polynomial "
            f"max relative diff = {mp.nstr(max_diff, 4)}"
        )


def run_symbolic_ring_analysis(systems: List[SystemSpec]) -> Dict[Tuple[str, int], Tuple[sp.Expr, List[sp.Expr]]]:
    """
    Compute exact (Q_n, P_{1,n}, ..., P_{m,n}) in Z[alpha, z] for n = 1..6 and
    report exact bidegrees (deg_alpha, deg_z), term counts, and coefficient heights.
    """
    print("\n" + "=" * 92)
    print("SECTION 2: EXACT COEFFICIENT-RING GROWTH IN Z[alpha, z] (n = 1..6)")
    print("=" * 92)

    cache: Dict[Tuple[str, int], Tuple[sp.Expr, List[sp.Expr]]] = {}

    for sys_spec in systems:
        print(f"\n--- System {sys_spec.key}: {sys_spec.label} (m = {sys_spec.m}) ---")
        print(
            "  n | deg_a(Q) | deg_z(Q) | tot_deg | terms(Q) | log10 H(Q) | "
            "deg_a(P1) | deg_z(P1) | log10 H(P1) | ((m+1)n)!/n! digits"
        )
        print("  " + "-" * 102)
        for n in range(1, 7):
            Q_expr, P_exprs = exact_hermite_type2(sys_spec.lambdas, n)
            cache[(sys_spec.key, n)] = (Q_expr, P_exprs)
            stQ = bivariate_stats(Q_expr)
            stP1 = bivariate_stats(P_exprs[0])
            fact_ratio = math.factorial((sys_spec.m + 1) * n) // math.factorial(n)
            fr_digits = math.log10(fact_ratio)
            print(
                f"  {n:1d} | {stQ.deg_a:8d} | {stQ.deg_z:8d} | {stQ.total_deg:7d} | "
                f"{stQ.num_terms:8d} | {stQ.log10_height:10.3f} | "
                f"{stP1.deg_a:9d} | {stP1.deg_z:9d} | {stP1.log10_height:11.3f} | {fr_digits:10.3f}"
            )

    # Print explicit n=1 polynomials for m2_tower for transparency
    Q1, P1s = cache[("m2_tower", 1)]
    print("\nExplicit n=1 Type II polynomials for m2_tower (1, e^{a*z}, e^{a^2*z}):")
    print(f"  Q_1(a, z)   = {sp.collect(Q1, Z_SYM)}")
    print(f"  P_1,1(a, z) = {sp.collect(P1s[0], Z_SYM)}")
    print(f"  P_2,1(a, z) = {sp.collect(P1s[1], Z_SYM)}")

    return cache


def run_positive_control_hermite() -> None:
    """
    Positive control: Classical Hermite transcendence setup for (1, e, e^2) at z = 1,
    lambda = (0, 1, 2). Here (alpha, z) specialization maps Z[lambda, z] -> Z!
    """
    print("\n" + "=" * 92)
    print("SECTION 3: POSITIVE CONTROL — CLASSICAL HERMITE FOR (1, e, e^2) AT z = 1")
    print("=" * 92)
    print("  Because lambda = (0, 1, 2) in Z^3 and z = 1 in Z:")
    print("  Q_n(1), P_{1,n}(1), P_{2,n}(1) lie in Z (deg_alpha = 0, deg_z = 0)!")
    print("  Thus any nonzero integer combination c_0 Q_n + c_1 P_{1,n} + c_2 P_{2,n} has |.| >= 1.\n")
    print(
        "   n |       Q_n(1) (Z)       | log10|R1| | log10|R2| | log10|e - P1/Q| | log10|e^2 - P2/Q|"
    )
    print("  " + "-" * 86)

    lams = [mp.mpf(0), mp.mpf(1), mp.mpf(2)]
    zval = mp.mpf(1)
    e1 = mp.e
    e2 = mp.e**2
    for n in [1, 2, 3, 4, 5, 6, 10, 15, 20]:
        Qv, Pvs = eval_numeric_type2_mp(lams, zval, n)
        R1 = abs(Qv * e1 - Pvs[0])
        R2 = abs(Qv * e2 - Pvs[1])
        err1 = abs(e1 - Pvs[0] / Qv)
        err2 = abs(e2 - Pvs[1] / Qv)
        q_int = int(mp.nint(Qv))
        assert abs(Qv - q_int) < mp.mpf("1e-100"), "Q_n(1) must be an exact integer"
        q_str = str(q_int) if len(str(abs(q_int))) <= 22 else f"~10^{float(mp.log10(abs(Qv))):.2f}"
        print(
            f"  {n:2d} | {q_str:>22s} | {float(mp.log10(R1)):9.3f} | {float(mp.log10(R2)):9.3f} | "
            f"{float(mp.log10(err1)):15.3f} | {float(mp.log10(err2)):17.3f}"
        )


def run_target_vs_decoy_comparison(
    cache: Dict[Tuple[str, int], Tuple[sp.Expr, List[sp.Expr]]]
) -> None:
    """
    Compare Targets vs Decoys across n = 1..6 for both m=2 and m=3 systems:
      - Pair A (z = log 2): Target alpha = 2^{sqrt(2)} vs Decoy alpha_decoy = log_2 6 (e^{alpha z} = 6)
      - Pair B (z = log alpha): Target alpha = pi vs Decoy r_0 where r_0^{r_0} = 36 (e^{alpha z} = 36)
    """
    print("\n" + "=" * 92)
    print("SECTION 4: TARGET VS DECOY HERMITE-PADE APPROXIMATION ERRORS (n = 1..6)")
    print("=" * 92)

    alpha_t1 = mp.power(2, mp.sqrt(2))
    z_t1 = mp.log(2)
    alpha_d1 = mp.log(6) / mp.log(2)
    z_d1 = mp.log(2)

    alpha_t2 = mp.pi
    z_t2 = mp.log(mp.pi)
    r0 = mp.findroot(lambda x: x**x - 36, mp.mpf("3.1"))
    alpha_d2 = r0
    z_d2 = mp.log(r0)

    print(f"  Target 1: alpha = 2^sqrt(2) = {mp.nstr(alpha_t1, 15)}, z = log(2) = {mp.nstr(z_t1, 15)}, "
          f"y1 = e^(alpha*z) = {mp.nstr(mp.exp(alpha_t1 * z_t1), 15)}")
    print(f"  Decoy  1: alpha = log_2(6)  = {mp.nstr(alpha_d1, 15)}, z = log(2) = {mp.nstr(z_d1, 15)}, "
          f"y1 = e^(alpha*z) = {mp.nstr(mp.exp(alpha_d1 * z_d1), 15)} (EXACT INTEGER 6)")
    print(f"  Target 2: alpha = pi        = {mp.nstr(alpha_t2, 15)}, z = log(pi)= {mp.nstr(z_t2, 15)}, "
          f"y1 = e^(alpha*z) = {mp.nstr(mp.exp(alpha_t2 * z_t2), 15)}")
    print(f"  Decoy  2: alpha = r0        = {mp.nstr(alpha_d2, 15)}, z = log(r0)= {mp.nstr(z_d2, 15)}, "
          f"y1 = e^(alpha*z) = {mp.nstr(mp.exp(alpha_d2 * z_d2), 15)} (EXACT INTEGER 36)")

    points = [
        ("T1(2^sqrt2, log2)", alpha_t1, z_t1),
        ("D1(log2(6), log2)", alpha_d1, z_d1),
        ("T2(pi, log pi)", alpha_t2, z_t2),
        ("D2(r0, log r0)", alpha_d2, z_d2),
    ]

    for sys_key, sys_title, target_idx in [
        ("m2_tower", "m = 2: (1, e^{a*z}, e^{a^2*z})", 0),
        ("m2_shifted", "m = 2: (e^z, e^{a*z}, e^{a^2*z}) [normalized by e^z]", 0),
        ("m3_ext", "m = 3: (1, e^z, e^{a*z}, e^{a^2*z}) [j=2 is e^{a*z}]", 1),
        ("m3_tower", "m = 3: (1, e^{a*z}, e^{a^2*z}, e^{a^3*z})", 0),
    ]:
        print(f"\n--- {sys_title} ---")
        print(
            "  Point             | n | log10|Q_n| | log10|R_{y1}| | log10|err(y1)| | "
            "log10|err(y2)| | slope / -((m+1)n log10 n)"
        )
        print("  " + "-" * 100)

        for pname, aval, zval in points:
            for n in range(1, 7):
                Q_expr, P_exprs = cache[(sys_key, n)]
                Qv = eval_bivariate_mp(Q_expr, aval, zval)
                Pvs = [eval_bivariate_mp(P, aval, zval) for P in P_exprs]

                if sys_key == "m2_tower":
                    lams = [aval, aval**2]
                    m = 2
                elif sys_key == "m2_shifted":
                    lams = [aval - 1, aval**2 - 1]
                    m = 2
                elif sys_key == "m3_ext":
                    lams = [mp.mpf(1), aval, aval**2]
                    m = 3
                else:
                    lams = [aval, aval**2, aval**3]
                    m = 3

                t1 = mp.exp(lams[target_idx] * zval)
                t2 = mp.exp(lams[target_idx + 1] * zval)
                R_y1 = abs(Qv * t1 - Pvs[target_idx])
                err_y1 = abs(t1 - Pvs[target_idx] / Qv)
                err_y2 = abs(t2 - Pvs[target_idx + 1] / Qv)

                l_err1 = float(mp.log10(err_y1))
                l_err2 = float(mp.log10(err_y2))
                asym_scale = (m + 1) * n * math.log10(n) if n >= 2 else float("nan")
                ratio = (-l_err1 / asym_scale) if n >= 2 else float("nan")
                ratio_str = f"{ratio:8.3f}" if n >= 2 else "     n/a"

                print(
                    f"  {pname:17s} | {n:1d} | {float(mp.log10(abs(Qv))):9.3f} | "
                    f"{float(mp.log10(R_y1)):11.3f} | {l_err1:14.3f} | "
                    f"{l_err2:14.3f} | {ratio_str}"
                )

    # Fast asymptotic confirmation up to n = 30 on m2_tower and m3_ext
    print("\n--- Asymptotic Slope Check (n = 10, 15, 20, 30) for m2_tower (1, e^{a*z}, e^{a^2*z}) ---")
    print("  Point             |  n | log10|Q_n| | log10|R1| | log10|err1| | -(m+1)n log10 n | ratio")
    print("  " + "-" * 88)
    for pname, aval, zval in points:
        lams_mp = [mp.mpf(0), aval, aval**2]
        y1 = mp.exp(aval * zval)
        for n in (10, 15, 20, 30):
            Qv, Pvs = eval_numeric_type2_mp(lams_mp, zval, n)
            R1 = abs(Qv * y1 - Pvs[0])
            err1 = abs(y1 - Pvs[0] / Qv)
            l_err1 = float(mp.log10(err1))
            asym = -3 * n * math.log10(n)
            print(
                f"  {pname:17s} | {n:2d} | {float(mp.log10(abs(Qv))):9.3f} | "
                f"{float(mp.log10(R1)):9.3f} | {l_err1:11.3f} | {asym:15.3f} | {l_err1 / asym:5.3f}"
            )


def run_barrier_and_verdict(cache: Dict[Tuple[str, int], Tuple[sp.Expr, List[sp.Expr]]]) -> None:
    """
    Quantify the exact reason Hermite's proof fails here:
    Cleared polynomial degree & height in Z[alpha, z] vs Hermite remainder decay,
    plus explicit decoy falsification and Bucket 0 / 1 verdict.
    """
    print("\n" + "=" * 92)
    print("SECTION 5: HERMITE BREAKDOWN QUANTIFICATION & BUCKET 0 / 1 VERDICT")
    print("=" * 92)

    alpha_d1 = mp.log(6) / mp.log(2)
    z_d1 = mp.log(2)
    r0 = mp.findroot(lambda x: x**x - 36, mp.mpf("3.1"))
    z_d2 = mp.log(r0)

    print("\n1. Decoy Trap Demonstration (m2_tower, n = 1..6):")
    print("   At Decoy 1 (y1 = 6 in Z) and Decoy 2 (y1 = 36 in Z), the cleared expression")
    print("   F_n(a, z) = y1 * Q_n(a, z) - P_{1,n}(a, z) in Z[a, z] is IDENTICAL to the")
    print("   Hermite remainder R_{1,n}, so it decays toward 0 instead of obeying |F_n| >= 1:")
    print("   n | deg_tot(F_n) | log10 H(F_n) | log10|6*Q_n - P_1,n| (D1) | log10|36*Q_n - P_1,n| (D2)")
    print("   " + "-" * 84)
    for n in range(1, 7):
        Q_expr, P_exprs = cache[("m2_tower", n)]
        F_d1 = sp.expand(6 * Q_expr - P_exprs[0])
        stF = bivariate_stats(F_d1)
        val_d1 = abs(eval_bivariate_mp(F_d1, alpha_d1, z_d1))
        F_d2 = sp.expand(36 * Q_expr - P_exprs[0])
        val_d2 = abs(eval_bivariate_mp(F_d2, r0, z_d2))
        print(
            f"   {n:1d} | {stF.total_deg:12d} | {stF.log10_height:12.3f} | "
            f"{float(mp.log10(val_d1)):25.3f} | {float(mp.log10(val_d2)):26.3f}"
        )

    print("\n2. Exponent Scaling Mismatch (Why Hermite -> Z Fails in Z[alpha, z]):")
    print("   * Classical Hermite (lambda_j = j in Z, z = 1 in Z):")
    print("       - Ring of values: Z  (deg_alpha = 0, deg_z = 0).")
    print("       - Lower bound on nonzero integer linear form: |Lambda_n| >= 1 (log10 >= 0).")
    print("       - Analytic upper bound: log10 |R_{j,n}(1)| ~ -n log10 n -> -inf < 0. CONTRADICTION.")
    print("   * Tower Exponentials (lambda_j = alpha^j, two transcendentals alpha, z):")
    print("       - Ring of values: Z[alpha, z] with:")
    print("           deg_alpha(Q_n) = m(m+1)n / 2  (= 3n for m=2; 6n for m=3_tower)")
    print("           deg_z(Q_n)     = m n          (= 2n for m=2; 3n for m=3)")
    print("           total deg D_n  = m(m+3)n / 2  (= 5n for m=2; 9n for m=3_tower)")
    print("           log10 H(Q_n)   ~ m n log10 n  (since ((m+1)n)!/n! divides constant term)")
    print("       - Optimal Dirichlet/Philippon-type lower-bound scale for a nonzero bivariate")
    print("         polynomial F_n(alpha, z) of total degree D_n ~ n and log-height ~ n log n:")
    print("           Even in ONE variable (alpha alone):  -O(D_n * log H)    ~ -O(n^2 log n)")
    print("           In TWO variables (alpha, z):         -O(D_n^2 * log H)  ~ -O(n^3 log n)")
    print("       - Hermite-Mahler Type II remainder decay:")
    print("           Cleared remainder |R_{j,n}|:         -O(n log n)")
    print("           Monic error |e^{lam_j z} - P/Q|:     -O((m+1)n log n)")
    print("       - Conclusion: n log n << n^2 log n << n^3 log n.")
    print("         The analytic decay is polynomially TOO WEAK by factors of n (1-var) and n^2 (2-var)")
    print("         to overcome the algebraic height-degree lower bound in Z[alpha, z].")

    print("\n3. Brutally Honest Verdict (O3 Decoy Filter + Niche N3):")
    print("   * Decoys Broken: 0 / 2")
    print("       - alpha_decoy = log_2(6), z = log(2)  [y1 = 6 in Z]:  SURVIVES identically.")
    print("       - alpha_decoy = r_0 (r_0^{r_0} = 36), z = log(r_0) [y1 = 36 in Z]: SURVIVES identically.")
    print("   * Verdict as a standalone proof / separator: BUCKET 0")
    print("       (Cannot distinguish transcendental y_1 = 2^{2^{sqrt(2)}} or pi^pi from integers 6 or 36.)")
    print("   * Verdict as an obstruction / barrier probe: BUCKET 1")
    print("       (Quantifies the exact deg_alpha = m(m+1)n/2, deg_z = m*n, log H ~ m*n*log(n) blow-up")
    print("        and O(n log n) vs O(n^3 log n) deficit killing naive Hermite-Mahler Type II on towers.)")


def main() -> None:
    t0 = time.time()
    mp.mp.dps = 120

    systems = [
        SystemSpec("m2_tower", "(1, e^{a*z}, e^{a^2*z})", 2, [sp.Integer(0), A_SYM, A_SYM**2]),
        SystemSpec(
            "m2_shifted",
            "(e^z, e^{a*z}, e^{a^2*z}) [rel to e^z]",
            2,
            [sp.Integer(0), A_SYM - 1, A_SYM**2 - 1],
            shift=sp.Integer(1),
        ),
        SystemSpec("m3_ext", "(1, e^z, e^{a*z}, e^{a^2*z})", 3, [sp.Integer(0), sp.Integer(1), A_SYM, A_SYM**2]),
        SystemSpec(
            "m3_tower",
            "(1, e^{a*z}, e^{a^2*z}, e^{a^3*z})",
            3,
            [sp.Integer(0), A_SYM, A_SYM**2, A_SYM**3],
        ),
    ]

    verify_o4_dual_checks(systems)
    cache = run_symbolic_ring_analysis(systems)
    run_positive_control_hermite()
    run_target_vs_decoy_comparison(cache)
    run_barrier_and_verdict(cache)

    elapsed = time.time() - t0
    print(f"\nCompleted cleanly in {elapsed:.2f}s (budget: <15s).")
    assert elapsed < 15.0, f"Exceeded 15s runtime budget: {elapsed:.2f}s"


if __name__ == "__main__":
    main()
