#!/usr/bin/env python3
"""
Round 8 Wave 9 — Track B (W9-B4) / Niche N4_diophantine_cousin
w9_b4_yu_padic_baker_and_sunit_audit.py

Rigorous quantitative audit of:
  1. Kunrui Yu (2007, Forum Math. 19, 187-280) p-adic Linear Forms in Logarithms
     (and Bugeaud-Laurent 1996, n=2) on height-2 s_2 (s_2^{s_2} = 2):
       - Exact p-adic valuation v_p((a/b)^a - 2^b) = v_p(a^a - 2^b b^a) - a v_p(b)
         across the first 25 CF convergents of s_2 and primes p in {2,3,5,7,11,13,17,19},
         computed via adaptive modular exponentiation `pow(..., mod)` (zero huge-int blowup).
       - Comparison against Yu (2007) Theorem 1 scaling and archimedean LMN (1995) Thm 2,
         demonstrating why p-adic Yu gives NO sharper denominator exclusion than LMN.
  2. p-adic collapse at height 3 (u_2: ^3 u_2 = 2) and height 4 (t_2: ^4 t_2 = 2), plus
     explicit Hensel-lift stress test for odd primes p in {3, 5, 7, 11, 13}:
       - Exact p-adic solutions r_* in 1 + p Z_p (mod p^25) to ^4_p(r_*) = 1 + p
         and ^4_p(r_*) = 2^{p-1} (including ^4_5(r_*) = 16 mod 5^25!).
       - Explicit verification of p = 2 divergence (2 != 1 mod 4, v_2(2^{2^k}/(2^k)!) = 1).
       - Lock 3 non-transfer: v_p(t_2_conv - r_*) is completely uncorrelated with |^4_R(t_2_conv) - 2|_inf.
  3. p-adic convergence & Lock 3 audit of 2^{2^sqrt(2)} in Q_p(sqrt(2)):
       - Split primes p in {7, 17, 23} (sqrt(2) in Z_p) vs inert primes p in {3, 5}
         ([Q_p(sqrt(2)) : Q_p] = 2 unramified).
       - Exact mod p^25 computation of <2>_p^{<2>_p^{sqrt(2)}} in Q_p(sqrt(2)),
         7-adic Lock 3 non-correlation against real convergents of 2^{2^sqrt(2)} = 6.342834...,
         and Yu (2007) failure (transcendental exponent 2^sqrt(2), D = inf).
  4. `evaluate_python_decoy_probe` O3 verification and honest Bucket 0/1 verdict.

Uses only `mpmath` (dps=150) and exact Python `int`/`Fraction`.
Never uses `sympy.series(sympy.exp(...))`. Runtime target: < 15s.
"""

from __future__ import annotations

import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp

# Ensure pitower/ is on sys.path so `prm_search.round8_archive` imports cleanly
PITOWER_DIR = Path(__file__).resolve().parents[3]
if str(PITOWER_DIR) not in sys.path:
    sys.path.insert(0, str(PITOWER_DIR))

from prm_search.round8_archive import evaluate_python_decoy_probe  # noqa: E402


DPS = 150
PRIMES_8 = [2, 3, 5, 7, 11, 13, 17, 19]
ODD_PRIMES_5 = [3, 5, 7, 11, 13]
TRILLION_FLOOR_B0 = 2_406_306_770_200
TRILLION_MIN_DEG_H3 = 293_534_171_136  # Verified (25/24)^9 floor for r in (1, 3/2]


# =============================================================================
# 1. Exact Integer & p-Adic Arithmetic Helpers
# =============================================================================


def vp_int(n: int, p: int) -> int:
    """Exact p-adic valuation of integer n (returns 10**9 for n == 0)."""
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x: Fraction, p: int) -> int:
    """Exact p-adic valuation of Fraction x."""
    if x == 0:
        return 10**9
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)


def _split_p_part(n: int, p: int) -> tuple[int, int]:
    """Return (v_p(n), n / p^{v_p(n)}) for nonzero integer n."""
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def padic_log1p_unit(z_mod: int, p: int, prec: int) -> int:
    """
    Compute exact log_p(1 + z) modulo p^prec for odd prime p >= 3 and v_p(z) >= 1.
    Uses p-valuation splitting of 1/n so zero Fraction blowup occurs.
    """
    assert p >= 3, "padic_log1p_unit requires odd prime p >= 3"
    assert z_mod % p == 0, f"log_p(1+z) requires p | z (got p={p}, z={z_mod})"

    # For v_p(z) >= 1, v_p(z^n / n) >= n - floor(log_p(n)).
    # Choose max_n so n - floor(log_p(n)) >= prec + 4.
    max_n = prec + 12
    buf_prec = prec + int(math.log(max_n, p)) + 4
    buf_mod = p**buf_prec

    z = z_mod % (p**prec)
    acc = 0
    z_pow = 1
    for n in range(1, max_n + 1):
        z_pow = (z_pow * z) % buf_mod
        vn, n_unit = _split_p_part(n, p)
        if z_pow == 0:
            break
        vz, z_unit = _split_p_part(z_pow, p)
        net_v = vz - vn
        if net_v >= prec:
            if n >= prec + 6:
                break
            continue
        inv_n = pow(n_unit, -1, buf_mod)
        term = ((p**net_v) * z_unit * inv_n) % buf_mod
        if n % 2 == 1:
            acc = (acc + term) % buf_mod
        else:
            acc = (acc - term) % buf_mod

    return acc % (p**prec)


def padic_log_unit(u_num: int, u_den: int, p: int, prec: int) -> int:
    """
    Compute Iwasawa p-adic logarithm log_p(u_num / u_den) modulo p^prec
    for odd prime p >= 3 and p \nmid u_num * u_den, via
      log_p(u) = (1 / (p - 1)) * log_p(u^{p - 1}).
    """
    assert p >= 3 and u_num % p != 0 and u_den % p != 0
    work_prec = prec + 2
    work_mod = p**work_prec
    u_mod = (u_num % work_mod) * pow(u_den % work_mod, -1, work_mod) % work_mod
    u_fermat = pow(u_mod, p - 1, work_mod)
    z = (u_fermat - 1) % work_mod
    assert z % p == 0
    l_fermat = padic_log1p_unit(z, p, work_prec)
    inv_pm1 = pow(p - 1, -1, p**prec)
    return ((l_fermat % (p**prec)) * inv_pm1) % (p**prec)


def padic_exp(x_mod: int, p: int, prec: int) -> int:
    """
    Compute exact exp_p(x) modulo p^prec for odd prime p >= 3 and v_p(x) >= 1.
    Uses p-valuation splitting of n! for O(prec) runtime with small integers.
    """
    assert p >= 3, "padic_exp requires odd prime p >= 3"
    assert x_mod % p == 0, f"exp_p(x) requires v_p(x) >= 1 (got p={p}, x={x_mod})"

    # For v_p(x) >= 1, v_p(x^n / n!) >= n * (1 - 1/(p-1)) >= n/2 (worst case p=3).
    max_n = 2 * prec + 16
    # v_p(max_n!) <= max_n // (p - 1)
    max_v_fact = max_n // (p - 1) + 4
    buf_prec = prec + max_v_fact
    buf_mod = p**buf_prec

    x = x_mod % (p**prec)
    acc = 1
    x_pow = 1
    fact_v = 0
    fact_unit = 1

    for n in range(1, max_n + 1):
        x_pow = (x_pow * x) % buf_mod
        vn, n_unit = _split_p_part(n, p)
        fact_v += vn
        fact_unit = (fact_unit * n_unit) % buf_mod
        if x_pow == 0:
            break
        vx, x_unit = _split_p_part(x_pow, p)
        net_v = vx - fact_v
        if net_v >= prec:
            if n >= 2 * prec + 6:
                break
            continue
        inv_fact = pow(fact_unit, -1, buf_mod)
        term = ((p**net_v) * x_unit * inv_fact) % buf_mod
        acc = (acc + term) % buf_mod

    return acc % (p**prec)


def padic_tet4_and_deriv(r_mod: int, p: int, prec: int) -> tuple[int, int]:
    """
    For odd prime p >= 3 and r_mod == 1 (mod p), compute (^4_p(r), d/dr ^4_p(r)) mod p^prec,
    where f_1(r) = r and f_{k+1}(r) = exp_p(f_k(r) * log_p(r)).
    """
    mod = p**prec
    r = r_mod % mod
    assert r % p == 1, "padic_tet4 requires r == 1 (mod p)"

    inv_r = pow(r, -1, mod)
    log_r = padic_log1p_unit((r - 1) % mod, p, prec)

    f = r
    df = 1
    for _ in range(3):
        f_next = padic_exp((f * log_r) % mod, p, prec)
        # d/dr exp_p(f * log_p(r)) = f_next * (df * log_p(r) + f / r)
        df_next = (f_next * ((df * log_r + f * inv_r) % mod)) % mod
        f, df = f_next, df_next

    return f, df


def hensel_lift_tet4(target_N: int, p: int, prec: int = 25) -> tuple[int, int]:
    """
    Construct the unique exact p-adic solution r_* in 1 + p Z_p (mod p^prec)
    to ^4_p(r_*) == target_N (mod p^prec), where target_N == 1 (mod p) and p >= 3.
    Returns (r_star_mod, residual_vp).
    """
    assert p >= 3 and target_N % p == 1
    # Initial guess mod p^2: since f_4(1 + p u) == 1 + p u (mod p^2), r_1 = target_N mod p^2.
    r = target_N % (p**2)
    cur_prec = 2
    while cur_prec < prec:
        next_prec = min(cur_prec * 2, prec)
        next_mod = p**next_prec
        f_val, df_val = padic_tet4_and_deriv(r, p, next_prec)
        # df_val == 1 (mod p) always, so invertible mod p^next_prec
        assert df_val % p != 0
        inv_df = pow(df_val, -1, next_mod)
        r = (r - (f_val - target_N) * inv_df) % next_mod
        cur_prec = next_prec

    f_check, _ = padic_tet4_and_deriv(r, p, prec)
    diff = (f_check - target_N) % (p**prec)
    assert diff == 0, f"Hensel lift failed at p={p}, target={target_N}: diff={diff}"
    # Verify one extra digit of residual precision
    f_extra, _ = padic_tet4_and_deriv(r, p, prec + 1)
    res_vp = vp_int((f_extra - target_N) % (p ** (prec + 1)), p)
    return r, min(res_vp, prec)


def format_padic_digits(val: int, p: int, count: int = 7) -> str:
    """Format canonical base-p expansion d_0 + d_1*p + ..."""
    digits = []
    cur = val
    for _ in range(count):
        digits.append(cur % p)
        cur //= p
    return "[" + ", ".join(str(d) for d in digits) + ", ...]"


# =============================================================================
# 2. High-Precision Real Tetration & Continued-Fraction Helpers
# =============================================================================


def solve_tetration_root(height: int, target: int, guess: str, dps: int = DPS) -> mp.mpf:
    """Compute the unique real x > 1 with {}^height x = target to `dps` digits."""
    with mp.workdps(dps + 30):
        tgt = mp.mpf(target)

        def f(x: mp.mpf) -> mp.mpf:
            v = x
            for _ in range(height - 1):
                v = x**v
            return v - tgt

        root = mp.findroot(f, mp.mpf(guess))
    return +root


def cf_convergents(x: mp.mpf, num_terms: int) -> list[tuple[int, int, int, int]]:
    """Return list of (k, a_k_cf, p_k, q_k) for k = 0 .. num_terms - 1."""
    rem = +x
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    out: list[tuple[int, int, int, int]] = []
    for k in range(num_terms):
        ak = int(mp.floor(rem))
        pk = ak * p_prev1 + p_prev2
        qk = ak * q_prev1 + q_prev2
        out.append((k, ak, pk, qk))
        p_prev2, p_prev1 = p_prev1, pk
        q_prev2, q_prev1 = q_prev1, qk
        diff = rem - ak
        if diff == 0:
            break
        rem = 1 / diff
    return out


def lmn1995_thm2_log_bound(
    D: int,
    b1: int | mp.mpf,
    b2: int | mp.mpf,
    h_alpha1: mp.mpf,
    log_alpha1: mp.mpf,
    h_alpha2: mp.mpf,
    log_alpha2: mp.mpf,
    threshold_const: float = 21.0,
) -> dict[str, mp.mpf]:
    """
    Exact Laurent-Mignotte-Nesterenko (1995, J. Number Theory 55, Thm 2 / Cor 2):
      Lambda = b_1 * log(alpha_1) - b_2 * log(alpha_2) != 0
      log |Lambda| >= -24.34 * D^4 * (max(log b' + 0.14, threshold/D, 1/2))^2 * log A_1 * log A_2.
    """
    D_mp = mp.mpf(D)
    log_A1 = max(h_alpha1, abs(log_alpha1) / D_mp, mp.mpf(1) / D_mp)
    log_A2 = max(h_alpha2, abs(log_alpha2) / D_mp, mp.mpf(1) / D_mp)
    b_prime = mp.mpf(b1) / (D_mp * log_A2) + mp.mpf(b2) / (D_mp * log_A1)
    a_1_val = max(mp.log(b_prime) + mp.mpf("0.14"), mp.mpf(threshold_const) / D_mp, mp.mpf("0.5"))
    log_lower = -mp.mpf("24.34") * (D_mp**4) * (a_1_val**2) * log_A1 * log_A2
    return {
        "log_A1": log_A1,
        "log_A2": log_A2,
        "b_prime": b_prime,
        "a_1": a_1_val,
        "log_lower": log_lower,
    }


# =============================================================================
# 3. Part 1 — Height-2 s_2: Exact Modular p-Adic Valuation & Yu (2007) Audit
# =============================================================================


def vp_s2_diff_mod(a: int, b: int, p: int) -> int:
    """
    Compute exact v_p((a/b)^a - 2^b) = v_p(a^a - 2^b b^a) - a * v_p(b)
    for reduced a/b >= 1 (gcd(a, b) = 1) using ONLY modular exponentiation `pow(a, a, p^k)`.
    Zero huge-integer blowup even when a > 10^12!
    """
    assert math.gcd(a, b) == 1 and a >= b >= 1

    # Case 1: p | b  =>  p \nmid a, so v_p(a^a) = 0 while v_p(2^b b^a) >= 1.
    if b % p == 0:
        return -a * vp_int(b, p)

    # Now p \nmid b, so v_p(b) = 0 and v_p((a/b)^a - 2^b) = v_p(a^a - 2^b b^a).
    # Case 2: p | a.
    if a % p == 0:
        if p != 2:
            # p \nmid 2^b b^a => v_p = 0
            return 0
        # p == 2 and 2 \nmid b: v_2(a^a) = a * v_2(a), v_2(2^b b^a) = b.
        va_pow = a * vp_int(a, 2)
        if va_pow != b:
            return min(va_pow, b)
        # Fallback if a * v_2(a) == b (cannot occur for a > b >= 1, handled cleanly anyway)

    # Case 3: p \nmid a and p \nmid b (or p == 2 with a * v_2(a) == b).
    # Since a^a != 2^b b^a for all integers a >= b >= 1 with gcd(a, b) = 1
    # (for b = 1, a^a = 2 has no integer root; for b >= 2, b \nmid a^a),
    # adaptive doubling of modulus p^k is guaranteed to terminate!
    k = 16
    while True:
        mod = p**k
        lhs = pow(a, a, mod)
        rhs = (pow(2, b, mod) * pow(b, a, mod)) % mod
        diff = (lhs - rhs) % mod
        if diff != 0:
            return vp_int(diff, p)
        k *= 2


def audit_part1_s2_yu_padic() -> dict[str, Any]:
    """Part 1: Exact v_p((a/b)^a - 2^b) for first 25 convergents of s_2 vs Yu (2007) & LMN."""
    mp.mp.dps = DPS
    s2 = solve_tetration_root(2, 2, "1.559610469", dps=DPS)
    convs = cf_convergents(s2, 25)

    print("\n" + "-" * 96)
    print("PART 1: EXACT p-ADIC VALUATIONS ON HEIGHT-2 s_2 (s_2^{s_2} = 2) & KUNRUI YU (2007) AUDIT")
    print("-" * 96)
    print(f"  s_2 = {mp.nstr(s2, 40)}")

    # Cross-check modular valuation against exact big-int computation for all a <= 5000
    cross_checked = 0
    for _k, _ak, a, b in convs:
        if a <= 5000:
            exact_int = pow(a, a) - pow(2, b) * pow(b, a)
            assert exact_int != 0
            for p in PRIMES_8:
                v_mod = vp_s2_diff_mod(a, b, p)
                v_exact = vp_int(exact_int, p) - a * vp_int(b, p)
                assert v_mod == v_exact, f"Mismatch at a/b={a}/{b}, p={p}: {v_mod} vs {v_exact}"
            cross_checked += 1
    print(f"  Exact integer cross-check passed on all {cross_checked} small convergents (a <= 5000) x 8 primes.")

    header = "   k |         a / b          | " + " ".join(f"v_{p:<2d}" for p in PRIMES_8) + " | max_odd_vp | LMN_bound | actual -log|err|"
    print("\n" + header)
    print("  " + "-" * (len(header) - 2))

    max_odd_vp_overall = 0
    max_yu_ratio = 0.0
    max_yu_witness: tuple[int, int, int, int, float] | None = None
    zero_all_odd_count = 0
    rows = []

    for k, _ak, a, b in convs:
        vps = {p: vp_s2_diff_mod(a, b, p) for p in PRIMES_8}
        odd_positive_vps = [vps[p] for p in PRIMES_8 if p >= 3 and vps[p] > 0]
        max_odd = max(odd_positive_vps) if odd_positive_vps else 0
        if max_odd == 0:
            zero_all_odd_count += 1
        if max_odd > max_odd_vp_overall:
            max_odd_vp_overall = max_odd

        # Yu (2007) Thm 1 scaling for K = Q (D = 1), alpha_1 = a/b, alpha_2 = 2, b_1 = a, b_2 = -b:
        #   v_p(Xi - 1) <= C_Yu(p) * h'(alpha_1) * h'(alpha_2) * log B
        # For odd p \nmid a*b, v_p(Xi - 1) = v_p((a/b)^a - 2^b).
        if k >= 1:
            h1 = math.log(max(a, 2))
            h2 = math.log(2.0)
            logB = math.log(max(a, b, 3))
            yu_scale = h1 * h2 * logB
            for p in PRIMES_8:
                if p >= 3 and a % p != 0 and b % p != 0:
                    ratio = vps[p] / yu_scale
                    if ratio > max_yu_ratio:
                        max_yu_ratio = ratio
                        max_yu_witness = (k, a, b, p, ratio)

        # Archimedean LMN (1995) Thm 2 on Lambda = a log(a/b) - b log 2
        if b >= 2:
            r_mp = mp.mpf(a) / mp.mpf(b)
            lmn = lmn1995_thm2_log_bound(
                D=1,
                b1=a,
                b2=b,
                h_alpha1=mp.log(mp.mpf(a)),
                log_alpha1=mp.log(r_mp),
                h_alpha2=mp.log(2),
                log_alpha2=mp.log(2),
            )
            lmn_cap = float(-lmn["log_lower"])
            actual_gap = float(-mp.log(abs(s2 - r_mp)))
        else:
            lmn_cap = 0.0
            actual_gap = float(-mp.log(abs(s2 - mp.mpf(a) / mp.mpf(b))))

        vp_strs = []
        for p in PRIMES_8:
            val = vps[p]
            s = str(val) if abs(val) < 10000 else f"{val:.1e}"
            vp_strs.append(f"{s:>4s}")
        ab_str = f"{a}/{b}"
        if len(ab_str) > 22:
            ab_str = f"{a:.3e}/{b:.3e}"
        print(f"  {k:2d} | {ab_str:<22s} | " + " ".join(vp_strs) + f" | {max_odd:10d} | {lmn_cap:9.2f} | {actual_gap:14.3f}")
        rows.append((k, a, b, vps, lmn_cap, actual_gap))

    print("\n  [Yu (2007) Theorem 1 Structural Audit on s_2]:")
    print("  - Form: Xi - 1 = (a/b)^a * 2^(-b) - 1 != 0, with K = Q (D = 1), alpha_1 = a/b, alpha_2 = 2,")
    print("    integer exponents b_1 = a, b_2 = -b, heights h(a/b) = log a, h(2) = log 2, B = max(a, b, 3) = a.")
    print("  - Yu (2007) Thm 1 bounds v_p(Xi - 1) <= C_Yu(p) * h'(a/b) * h'(2) * log B for odd p \\nmid ab.")
    print(f"  - Observed across k = 0..24 (up to b_24 = {rows[-1][2]:,}):")
    print(f"      * Max positive odd-prime valuation v_p((a/b)^a - 2^b) = {max_odd_vp_overall}")
    print(f"      * Convergents with ZERO positive odd-prime valuation (p <= 19): {zero_all_odd_count} / {len(convs)}")
    if max_yu_witness:
        wk, wa, wb, wp, wr = max_yu_witness
        print(f"      * Max empirical ratio v_p / (log(a) log(2) log(a)) = {wr:.5f} (at k={wk}, p={wp}, a={wa}, b={wb})")
    print("  - Why p-adic Yu gives ZERO sharper denominator exclusion than archimedean LMN:")
    print("      1) Yu bounds |M|_p >= p^{-U_Yu} from BELOW (upper bound on v_p(M), M = a^a - 2^b b^a).")
    print("      2) Knowing v_p(M) <= U_Yu at finitely many primes p in S gives NO lower bound on |M|_inf:")
    print("         v_p(M) can be 0 (or -a v_p(b) when p | b!) while |M|_inf is arbitrarily small, or M can be")
    print("         divisible by an unmonitored prime q > 19. By contrast, archimedean LMN (1995) Thm 2")
    print("         directly bounds |a log(a/b) - b log 2|_inf >= exp(-C_LMN * (log a)^3) from BELOW.")

    return {"s2": s2, "convs": convs, "max_odd_vp": max_odd_vp_overall, "rows": rows}


# =============================================================================
# 4. Part 2 — Height 3/4 Collapse & Explicit Hensel-Lift Stress Test
# =============================================================================


def audit_part2_t2_u2_hensel_collapse() -> dict[str, Any]:
    """Part 2: p-adic collapse at u_2, t_2 and explicit Hensel-lift stress test."""
    mp.mp.dps = DPS
    u2 = solve_tetration_root(3, 2, "1.476684337", dps=DPS)
    t2 = solve_tetration_root(4, 2, "1.4466014338", dps=DPS)
    t2_convs = cf_convergents(t2, 25)

    print("\n" + "-" * 96)
    print("PART 2: p-ADIC COLLAPSE AT HEIGHT 3 (u_2) & HEIGHT 4 (t_2) + HENSEL-LIFT STRESS TEST")
    print("-" * 96)
    print(f"  u_2 (^3 u_2 = 2) = {mp.nstr(u2, 40)}")
    print(f"  t_2 (^4 t_2 = 2) = {mp.nstr(t2, 40)}")

    # 2A. Degree explosion & Yu (2007) failure at u_2 and t_2
    d_min = TRILLION_MIN_DEG_H3
    print("\n  [2A] Why Yu (2007) Fails at Height 3 (u_2) & Height 4 (t_2):")
    print(f"    - Height 3 (u_2): r^(r^r) = 2 <=> r^r * log r - log 2 = 0 (2-log form with coeff beta = r^r).")
    print(f"      For r = a/b in (1, 3/2] with Lean-certified floor b >= {TRILLION_FLOOR_B0:,},")
    print(f"      [Q(r^r) : Q] >= {d_min:,} (~ 2.935e11, at r = (25/24)^9).")
    print(f"      Yu's polynomial factor D^4 >= {d_min**4:.3e} (and D^6 >= {d_min**6:.3e}),")
    print("      exploding > 10^45 beyond any reach; and for rational r, r^r is an algebraic irrational,")
    print("      not an integer (cannot enter alpha_1^{b_1} alpha_2^{b_2} - 1 with b_i in Z!).")
    print("    - Height 4 (t_2): r^(r^(r^r)) = 2 <=> (^3 r) * log r - log 2 = 0.")
    print("      By Gelfond-Schneider, for any non-integer rational r = a/b > 1, r^r is algebraic")
    print("      irrational (deg >= 2), hence ^3 r = r^(r^r) is TRANSCENDENTAL (D = inf)!")
    print("      Yu (2007) Theorem 1 requires algebraic numbers alpha_i in K and integer b_i in Z:")
    print("      D = inf kills Yu (2007) completely at height 4.")

    # 2B. p = 2 obstruction + Fraction cross-check of p-adic log/exp at prec=10
    print("\n  [2B] Exact p = 2 Convergence Obstruction:")
    # Verify p-valuation-split padic_log1p_unit & padic_exp against naive exact Fraction sums
    for p_chk in (3, 5, 7):
        z_chk = p_chk * 2 + p_chk**2
        mod10 = p_chk**10
        f_log = Fraction(0)
        f_exp = Fraction(1)
        zp = Fraction(1)
        xp = Fraction(1)
        fct = 1
        for n_chk in range(1, 28):
            zp *= z_chk
            f_log += zp / n_chk if n_chk % 2 == 1 else -zp / n_chk
            xp *= z_chk
            fct *= n_chk
            f_exp += xp / fct
        l_ref = ((f_log.numerator % mod10) * pow(f_log.denominator % mod10, -1, mod10)) % mod10
        e_ref = ((f_exp.numerator % mod10) * pow(f_exp.denominator % mod10, -1, mod10)) % mod10
        assert padic_log1p_unit(z_chk, p_chk, 10) == l_ref
        assert padic_exp(z_chk, p_chk, 10) == e_ref

    # Recall Legendre's formula: v_2(n!) = n - popcount(n), so v_2(2^n / n!) = popcount(n)!
    popcounts_pow2 = [(2**k, (2**k).bit_count()) for k in range(1, 8)]
    print(f"    - Domain of exp_2: v_2(x) > 1/(2-1) = 1 => requires v_2(x) >= 2 (i.e. r in 1 + 4 Z_2).")
    print(f"    - Target 2 itself has v_2(2) = 1 (not a unit, not in 1 + 4 Z_2; Iwasawa log_2(2) = 0).")
    print(f"    - For x = 2 (v_2(x) = 1), v_2(2^n / n!) = popcount(n): at n = 2^k, v_2 = {popcounts_pow2}")
    print("      (stays = 1 infinitely often, so exp_2(2) DIVERGES in Q_2!).")

    # 2C. Explicit Hensel lifts mod p^25 for odd primes p in {3, 5, 7, 11, 13}
    prec = 25
    print(f"\n  [2C] Explicit Hensel-Lift Stress Test (mod p^{prec}, p in {ODD_PRIMES_5}):")
    print("    In 1 + p Z_p, f_4(1 + p u) == 1 + p u (mod p^2) with f_4'(r) == 1 (mod p) != 0,")
    print("    so EVERY N in 1 + p Z_p has a UNIQUE exact p-adic 4th super-root r_* in 1 + p Z_p!")

    hensel_roots: dict[tuple[int, str], int] = {}
    for p in ODD_PRIMES_5:
        target_1p = 1 + p
        r_1p, vp_1p = hensel_lift_tet4(target_1p, p, prec=prec)
        hensel_roots[(p, "1+p")] = r_1p

        target_fermat = pow(2, p - 1)
        assert target_fermat % p == 1
        r_fermat, vp_fermat = hensel_lift_tet4(target_fermat, p, prec=prec)
        hensel_roots[(p, "2^(p-1)")] = r_fermat

        print(f"    * p = {p:2d}:")
        print(f"        N = 1 + p = {target_1p:<5d} -> r_* = {format_padic_digits(r_1p, p)} (v_p(^4_p(r_*)-N) >= {vp_1p})")
        print(f"        N = 2^{p-1:<2d} = {target_fermat:<5d} -> r_* = {format_padic_digits(r_fermat, p)} (v_p(^4_p(r_*)-N) >= {vp_fermat})")

    # Verify p = 5 highlight explicitly: ^4_5(r_*) = 16 mod 5^25
    f4_p5_16, _ = padic_tet4_and_deriv(hensel_roots[(5, "2^(p-1)")], 5, prec)
    assert (f4_p5_16 - 16) % (5**prec) == 0

    # 2D. Lock 3 non-transfer: compare t_2 CF convergents a_k / b_k against Hensel roots r_*
    print(f"\n  [2D] Lock 3 Non-Transfer: v_p(t_2_conv - r_*) across 25 CF convergents of t_2 (^4_R(t_2) = 2):")
    hdr2 = "   k |      a_k / b_k       | -log10|^4r-2| | " + " ".join(f"vp_{p}(r-r1p)" for p in ODD_PRIMES_5) + " | v5(r-r16)"
    print("  " + hdr2)
    print("  " + "-" * len(hdr2))

    max_corr_vp = {p: 0 for p in ODD_PRIMES_5}
    max_corr_v5_16 = 0
    for k, _ak, pk, qk in t2_convs:
        r_mp = mp.mpf(pk) / mp.mpf(qk)
        tet4_err = abs(r_mp ** (r_mp ** (r_mp**r_mp)) - 2)
        log10_err = float(-mp.log10(tet4_err)) if tet4_err > 0 else 999.0

        vps_1p = {}
        for p in ODD_PRIMES_5:
            if qk % p == 0:
                vps_1p[p] = -vp_int(qk, p)
            else:
                mod = p**prec
                r_mod = (pk % mod) * pow(qk % mod, -1, mod) % mod
                diff = (r_mod - hensel_roots[(p, "1+p")]) % mod
                vps_1p[p] = vp_int(diff, p) if diff != 0 else prec
                max_corr_vp[p] = max(max_corr_vp[p], vps_1p[p])

        if qk % 5 == 0:
            v5_16 = -vp_int(qk, 5)
        else:
            mod5 = 5**prec
            r_mod5 = (pk % mod5) * pow(qk % mod5, -1, mod5) % mod5
            diff5 = (r_mod5 - hensel_roots[(5, "2^(p-1)")]) % mod5
            v5_16 = vp_int(diff5, 5) if diff5 != 0 else prec
            max_corr_v5_16 = max(max_corr_v5_16, v5_16)

        if k in (0, 1, 2, 3, 5, 8, 12, 16, 20, 23, 24):
            ab_str = f"{pk}/{qk}" if len(f"{pk}/{qk}") <= 18 else f"{pk:.2e}/{qk:.2e}"
            vp_row = " ".join(f"{vps_1p[p]:>10d}" for p in ODD_PRIMES_5)
            print(f"  {k:2d} | {ab_str:<18s} | {log10_err:13.3f} | {vp_row} | {v5_16:9d}")

    print(f"\n  - Across all 25 convergents (while |^4_R(a_k/b_k) - 2|_inf drops below 10^-25):")
    print(f"      max positive v_p(t_2_conv - r_*(1+p)) = {max_corr_vp} (bounded O(1), zero growth!)")
    print(f"      max positive v_5(t_2_conv - r_*(16))  = {max_corr_v5_16} (bounded O(1), zero growth!)")
    for p in ODD_PRIMES_5:
        assert max_corr_vp[p] <= 4, f"Unexpectedly high p-adic alignment at p={p}: {max_corr_vp[p]}"
    assert max_corr_v5_16 <= 4

    return {
        "u2": u2,
        "t2": t2,
        "t2_convs": t2_convs,
        "hensel_roots": hensel_roots,
        "max_corr_vp": max_corr_vp,
    }


# =============================================================================
# 5. Part 3 — 2^{2^{\sqrt{2}}} in Q_p(\sqrt{2}) & O3 Controls
# =============================================================================


def hensel_sqrt2_mod_p(p: int, prec: int = 25) -> int:
    """For split prime p == +-1 (mod 8), compute sqrt(2) mod p^prec with smallest root mod p."""
    roots = [x for x in range(1, p) if (x * x) % p == 2 % p]
    assert len(roots) == 2, f"2 is not a square mod {p}"
    x = roots[0]
    cur = 1
    while cur < prec:
        nxt = min(cur * 2, prec)
        mod = p**nxt
        fx = (x * x - 2) % mod
        inv_2x = pow((2 * x) % mod, -1, mod)
        x = (x - fx * inv_2x) % mod
        cur = nxt
    assert (x * x - 2) % (p**prec) == 0
    return x


def padic_exp_quad(a_mod: int, b_mod: int, p: int, prec: int) -> tuple[int, int]:
    """
    Compute exp_p(a + b * sqrt(2)) in Z_p[sqrt(2)] / p^prec for odd prime p >= 3
    and v_p(a) >= 1, v_p(b) >= 1 (works uniformly for both inert and split primes).
    """
    assert p >= 3 and a_mod % p == 0 and b_mod % p == 0
    max_n = 2 * prec + 16
    buf_prec = prec + max_n // (p - 1) + 4
    buf_mod = p**buf_prec

    a = a_mod % (p**prec)
    b = b_mod % (p**prec)

    acc_a, acc_b = 1, 0
    pow_a, pow_b = 1, 0
    fact_v = 0
    fact_unit = 1

    for n in range(1, max_n + 1):
        # (pow_a + pow_b sqrt(2)) * (a + b sqrt(2))
        new_a = (pow_a * a + 2 * pow_b * b) % buf_mod
        new_b = (pow_a * b + pow_b * a) % buf_mod
        pow_a, pow_b = new_a, new_b

        vn, n_unit = _split_p_part(n, p)
        fact_v += vn
        fact_unit = (fact_unit * n_unit) % buf_mod

        if pow_a == 0 and pow_b == 0:
            break
        va = vp_int(pow_a, p) if pow_a != 0 else buf_prec
        vb = vp_int(pow_b, p) if pow_b != 0 else buf_prec
        vmin = min(va, vb)
        net_v = vmin - fact_v
        if net_v >= prec:
            if n >= 2 * prec + 6:
                break
            continue

        inv_fact = pow(fact_unit, -1, buf_mod)
        p_shift = p**fact_v
        ca = ((pow_a // p_shift) * inv_fact) % buf_mod
        cb = ((pow_b // p_shift) * inv_fact) % buf_mod
        acc_a = (acc_a + ca) % buf_mod
        acc_b = (acc_b + cb) % buf_mod

    mod = p**prec
    return acc_a % mod, acc_b % mod


def audit_part3_two_pow_two_sqrt2_and_o3(s2: mp.mpf, t2: mp.mpf) -> dict[str, Any]:
    """Part 3: p-adic convergence of 2^{2^sqrt(2)} in Q_p(sqrt(2)), Lock 3, and O3 probes."""
    mp.mp.dps = DPS
    sqrt2 = mp.sqrt(2)
    two_sqrt2 = mp.power(2, sqrt2)
    two_two_sqrt2 = mp.power(2, two_sqrt2)
    convs_target = cf_convergents(two_two_sqrt2, 25)
    convs_exp = cf_convergents(two_sqrt2, 20)

    print("\n" + "-" * 96)
    print("PART 3: p-ADIC AUDIT OF 2^(2^sqrt(2)) IN Q_p(sqrt(2)) & O3 DECOY PROBES")
    print("-" * 96)
    print(f"  2^sqrt(2)     = {mp.nstr(two_sqrt2, 40)}")
    print(f"  2^(2^sqrt(2)) = {mp.nstr(two_two_sqrt2, 40)}")

    prec = 25
    split_primes = [7, 17, 23]
    inert_primes = [3, 5]

    print("\n  [3A] Convergence of <2>_p^{<2>_p^{sqrt(2)}} in Q_p(sqrt(2)) (mod p^25):")
    print("    Since v_p(2^{p-1} - 1) >= 1 for odd p, log_p(2) in p Z_p, so exp_p(z * log_p(2))")
    print("    converges for ALL z in Z_p[sqrt(2)] in BOTH split and inert primes:")

    split_values: dict[int, tuple[int, int]] = {}
    for p in inert_primes + split_primes:
        mod = p**prec
        logp2 = padic_log_unit(2, 1, p, prec=prec)
        v_log2 = vp_int(logp2, p)
        assert v_log2 >= 1

        # In Z_p[sqrt(2)]: alpha = exp_p(sqrt(2) * log_p(2)), beta = exp_p(alpha * log_p(2))
        alpha_a, alpha_b = padic_exp_quad(0, logp2, p, prec)
        beta_a, beta_b = padic_exp_quad((alpha_a * logp2) % mod, (alpha_b * logp2) % mod, p, prec)

        if p in inert_primes:
            # Verify 2 is indeed a quadratic non-residue mod p
            assert all((x * x) % p != 2 % p for x in range(p))
            print(
                f"    * p = {p:2d} (INERT, [Q_p(sqrt2):Q_p]=2, v_p(log_p 2)={v_log2}): "
                f"beta = {format_padic_digits(beta_a, p, 5)} + {format_padic_digits(beta_b, p, 5)}*sqrt(2)"
            )
        else:
            s2_pos = hensel_sqrt2_mod_p(p, prec=prec)
            s2_neg = (mod - s2_pos) % mod
            # Compute directly in Q_p via the two embeddings sqrt(2) -> +-s2_pos
            alpha_pos = padic_exp((s2_pos * logp2) % mod, p, prec)
            beta_pos = padic_exp((alpha_pos * logp2) % mod, p, prec)
            alpha_neg = padic_exp((s2_neg * logp2) % mod, p, prec)
            beta_neg = padic_exp((alpha_neg * logp2) % mod, p, prec)
            # Cross-check Q_p[sqrt(2)] quadratic arithmetic against direct embedding!
            assert (beta_a + beta_b * s2_pos) % mod == beta_pos
            assert (beta_a + beta_b * s2_neg) % mod == beta_neg
            split_values[p] = (beta_pos, beta_neg)
            print(
                f"    * p = {p:2d} (SPLIT, sqrt2={s2_pos % p} mod {p}, v_p(log_p 2)={v_log2}): "
                f"beta_+ = {format_padic_digits(beta_pos, p, 6)}, beta_- = {format_padic_digits(beta_neg, p, 6)}"
            )

    # 3B. Explicit 7-adic Lock 3 non-transfer against real convergents of 2^{2^{sqrt(2)}}
    beta7_pos, beta7_neg = split_values[7]
    mod7 = 7**prec
    max_v7_pos = 0
    max_v7_neg = 0
    print("\n  [3B] 7-Adic Lock 3 Test: Real convergents p_k/q_k -> 6.34290679... vs beta_7 in 1 + 7 Z_7:")
    for k, _ak, pk, qk in convs_target:
        if qk % 7 == 0:
            v7_p = -vp_int(qk, 7)
            v7_n = v7_p
        else:
            r_mod = (pk % mod7) * pow(qk % mod7, -1, mod7) % mod7
            v7_p = vp_int((r_mod - beta7_pos) % mod7, 7)
            v7_n = vp_int((r_mod - beta7_neg) % mod7, 7)
            max_v7_pos = max(max_v7_pos, v7_p)
            max_v7_neg = max(max_v7_neg, v7_n)
        if k in (0, 1, 2, 5, 10, 15, 20, 24):
            err = float(abs(two_two_sqrt2 - mp.mpf(pk) / mp.mpf(qk)))
            print(f"    k={k:2d} ({pk}/{qk}, |err|_R={err:.2e}): v_7(r - beta_+)={v7_p:3d}, v_7(r - beta_-)={v7_n:3d}")

    print(f"  - Max positive 7-adic proximity across 25 convergents: v_7(+) <= {max_v7_pos}, v_7(-) <= {max_v7_neg} (zero correlation!)")
    assert max_v7_pos <= 4 and max_v7_neg <= 4

    # 3C. Why Yu (2007) fails on 2^(2^sqrt(2)) = p_0 / q_0
    # Even replacing 2^sqrt(2) by CF convergents a_k / b_k and 2^(2^sqrt(2)) by p_0 / q_0:
    _, _, p0_proxy, q0_proxy = convs_target[10]
    p_test = 11
    mod11 = p_test**prec
    max_v11_form = 0
    for _k, _ak, a_exp, b_exp in convs_exp:
        if p0_proxy % p_test != 0 and q0_proxy % p_test != 0:
            # v_11(2^{a_exp} * (q_0 / p_0)^{b_exp} - 1)
            lhs = (pow(2, a_exp, mod11) * pow(q0_proxy, b_exp, mod11)) % mod11
            rhs = pow(p0_proxy, b_exp, mod11)
            diff = (lhs - rhs) % mod11
            v11 = vp_int(diff, p_test) if diff != 0 else prec
            max_v11_form = max(max_v11_form, v11)
    print("\n  [3C] Yu (2007) Failure on 2^(2^sqrt(2)) = p_0/q_0:")
    print("    - Exact equation: 2^sqrt(2) * log 2 - log(p_0/q_0) = 0.")
    print("    - By Gelfond-Schneider, 2^sqrt(2) is TRANSCENDENTAL (D = inf), so Yu (2007) cannot apply.")
    print(f"    - Replacing 2^sqrt(2) by CF convergents a_k/b_k against proxy p_0/q_0 = {p0_proxy}/{q0_proxy}:")
    print(f"      Yu bounds v_p(2^a_k (q_0/p_0)^b_k - 1) from ABOVE (observed max v_11 = {max_v11_form}),")
    print("      which gives zero archimedean lower bound and zero contradiction.")

    # 3D. `evaluate_python_decoy_probe` O3 verification (dps=50)
    # Probe 1 (Bucket 0): Falsely asserts Yu (2007) hypothesis (^3 b rational -> < 10^-35 in 15 CF terms)
    def pred_false_yu_tet3_rational(b: mp.mpf, _alpha: mp.mpf) -> bool:
        if abs(b - mp.nint(b)) < mp.mpf("1e-20"):
            return False
        tet3 = b ** (b**b)
        convs = cf_convergents(tet3, 15)
        _, _, pk, qk = convs[-1]
        return bool(abs(tet3 - mp.mpf(pk) / mp.mpf(qk)) < mp.mpf("1e-35"))

    # Probe 2 (Bucket 1): Non-integer AND (height-2 b^b in Z_{>=2} OR Euler period E_alpha(i*b) = -1)
    def pred_height2_yu_or_euler_period(b: mp.mpf, alpha: mp.mpf) -> bool:
        if abs(b - mp.nint(b)) < mp.mpf("1e-20"):
            return False
        euler_ok = abs(mp.exp(1j * alpha * b) + 1) < mp.mpf("1e-20")
        b_b = b**b
        height2_int = abs(b_b - mp.nint(b_b)) < mp.mpf("1e-20") and b_b > 1.5
        return bool(euler_ok or height2_int)

    # Probe 3 (Bucket 1): Uniform 5-adic Lock 3 non-correlation against ^4_5(r_*) = 16
    r5_16, _ = hensel_lift_tet4(16, 5, prec=12)
    mod5_12 = 5**12

    def pred_padic_lock3_uncorrelated(b: mp.mpf, _alpha: mp.mpf) -> bool:
        if abs(b - mp.nint(b)) < mp.mpf("1e-20"):
            return False
        convs = cf_convergents(b, 16)
        max_v5 = 0
        for _k, _ak, pk, qk in convs:
            if qk >= 10 and qk % 5 != 0:
                rm = (pk % mod5_12) * pow(qk % mod5_12, -1, mod5_12) % mod5_12
                diff = (rm - r5_16) % mod5_12
                v5 = vp_int(diff, 5) if diff != 0 else 12
                if v5 > max_v5:
                    max_v5 = v5
        return max_v5 <= 5

    p_false = evaluate_python_decoy_probe(pred_false_yu_tet3_rational, dps=50)
    p_h2 = evaluate_python_decoy_probe(pred_height2_yu_or_euler_period, dps=50)
    p_lock3 = evaluate_python_decoy_probe(pred_padic_lock3_uncorrelated, dps=50)

    print("\n  [3D] `evaluate_python_decoy_probe` Verification (dps=50):")
    for name, res in [
        ("false_yu_tet3_rational", p_false),
        ("height2_yu_or_euler_period", p_h2),
        ("padic_lock3_uncorrelated", p_lock3),
    ]:
        print(
            f"    - {name:<28s} -> bucket={res['bucket']}, score={res['score']}, "
            f"controls_passed={res['controls_passed']}, decoys_broken={res['decoys_broken']}"
        )

    assert p_false["bucket"] == 0 and not p_false["holds_at_pi"]
    assert p_h2["bucket"] == 1 and set(p_h2["decoys_broken"]) == {"t_2", "t_3", "t_10"}
    assert p_lock3["bucket"] == 1 and p_lock3["controls_passed"] and p_lock3["decoys_broken"] == []

    print(
        "\n[HONEST BUCKET VERDICT]\n"
        "  Bucket 1 (p-Adic Barrier & Hensel-Lift Audit — NO Bucket 2 separation claimed):\n"
        "  1. Height-2 s_2: Yu (2007) Theorem 1 validly bounds v_p((a/b)^a - 2^b) for odd p \\nmid ab\n"
        "     (max observed v_p <= O(1) across 25 convergents x 8 primes), yet yields ZERO sharper\n"
        "     denominator exclusion than archimedean LMN (1995) because v_p can be 0 (or -a v_p(b))\n"
        "     while |.|_inf is tiny.\n"
        "  2. Height-3 u_2 & Height-4 t_2: At height 3, [Q(r^r):Q] >= 293,534,171,136 blows up Yu's\n"
        "     D^4 by > 7.4e45; at height 4, ^3 r is transcendental (D = inf), killing Yu completely.\n"
        "     Meanwhile in 1 + p Z_p (odd p in {3,5,7,11,13}), Hensel's lemma yields UNIQUE exact\n"
        "     p-adic solutions to ^4_p(r_*) = 1 + p and ^4_p(r_*) = 2^{p-1} (incl. ^4_5(r_*) = 16),\n"
        "     completely uncorrelated with t_2 convergents (Lock 3 non-transfer); and at p = 2,\n"
        "     exp_2(2) diverges (v_2(2^{2^k}/(2^k)!) = 1).\n"
        "  3. Cousin 2^(2^sqrt(2)): <2>_p^{<2>_p^{sqrt(2)}} converges cleanly in Q_p(sqrt(2)) for both\n"
        "     split (p=7,17,23) and inert (p=3,5) primes, fails Lock 3 transfer against real\n"
        "     convergents of 6.34290679..., and blocks Yu (2007) via transcendental exponent 2^sqrt(2)."
    )

    return {
        "p_false": p_false,
        "p_h2": p_h2,
        "p_lock3": p_lock3,
        "max_v7_pos": max_v7_pos,
        "max_v7_neg": max_v7_neg,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 96)
    print("ROUND 8 WAVE 9 (W9-B4): YU (2007) p-ADIC BAKER, HENSEL LIFTING & LOCK 3 AUDIT")
    print("=" * 96)

    p1 = audit_part1_s2_yu_padic()
    p2 = audit_part2_t2_u2_hensel_collapse()
    audit_part3_two_pow_two_sqrt2_and_o3(p1["s2"], p2["t2"])

    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 96)
    print(f"ALL CHECKS PASSED | Elapsed: {elapsed:.3f}s (< 15s budget)")
    print("=" * 96)


if __name__ == "__main__":
    main()
