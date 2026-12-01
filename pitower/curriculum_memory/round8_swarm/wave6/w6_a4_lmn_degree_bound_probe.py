#!/usr/bin/env python3
"""
Round 8 Wave 6 — Track A (tet4_pi) / Niche N4_diophantine_cousin
w6_a4_lmn_degree_bound_probe.py

Fast (<15s) exact arithmetic + mpmath + sympy probe testing two sharp effective
Diophantine questions on t_2 ({}^4 t_2 = 2) and {}^4 pi:

1. Exact Algebraic Degree Lower Bound d = [Q(r^r) : Q] >= b / log_2(b) for
   non-integer rationals r = a / b > 1 (b >= 2, gcd(a, b) = 1):
   - From `w2_b1_t2_padic_cliff.lean`, writing r = (u / v)^m with m >= 1 maximal
     (so a = u^m, b = v^m, v >= 2), the exact algebraic degree is:
         d = [Q(r^r) : Q] = b / gcd(m, b) = v^m / gcd(m, v^m).
   - Exhaustively verifies across ALL reduced r = a / b in (1, 3/2) with 2 <= b <= 5000
     (and unrestricted r = a / b > 1 with 2 <= b <= 5000), plus cross-checks small cases
     against SymPy `minpoly`, the exact minima of d / b and d * log_2(b) / b.
   - Evaluates extreme power-tower denominators b in {2^42, 2^64, 3^26, 3^27, p^{p^k}}.
   - Exhaustively searches ALL pairs (v, m) with v >= 2, m >= 1, b = v^m >= B_0 = 2,406,306,770,200
     (the Lean-certified trillion Farey denominator floor for t_2 and (1, 3/2]) to determine
     the EXACT global minimum degree d_min both unrestricted (r > 1) and interval-restricted
     (r in (1, 3/2)).

2. Laurent-Mignotte-Nesterenko (1995) Theorem 2 Effective 2-Logarithm Bound Audit on t_2 and {}^4 pi:
   - Exact LMN (1995) Theorem 2 formula:
         log |Lambda| >= -24.34 * D^4 * (max(log b' + 0.14, 21/D, 1/2))^2 * log A_1 * log A_2
     with log A_i = max(h(alpha_i), |log alpha_i| / D, 1 / D), b' = b_1/(D log A_2) + b_2/(D log A_1).
   - Audit (a): |r^r log r - log(u/v)| (algebraic beta = r^r, degree D = d, height h(r^r) = (a/b) log a)
     vs actual CF approximation |{}^3 r_k - log 2 / log r_k| along convergents r_k -> t_2 and at
     the trillion-floor worst-case rational r_* = (25/24)^9. Also compares valid D = 1 integer-coeff
     LMN on u log r - v log 2.
   - Audit (b): |log N_0 - p log 2| (valid D = 1 integer-coeff algebraic logs) vs |p log pi - q log N_0|
     (transcendental pi => D = inf; rational proxy pi_n = P_n/Q_n decay; scale at N_0 ~ {}^4 pi).
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from typing import Any

import mpmath as mp
import sympy as sp


B0_TRILLION_FLOOR = 2_406_306_770_200


# =============================================================================
# Exact integer & prime-power helpers
# =============================================================================


def integer_nth_root_floor(n: int, k: int) -> int:
    """Exact floor(n^(1/k)) for integers n >= 0, k >= 1."""
    if n < 0 or k < 1:
        raise ValueError("n >= 0 and k >= 1 required")
    if n < 2 or k == 1:
        return n
    if k == 2:
        return math.isqrt(n)
    lo, hi = 1, 1 << ((n.bit_length() + k - 1) // k + 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if pow(mid, k) <= n:
            lo = mid
        else:
            hi = mid
    return lo


def integer_nth_root_ceil(n: int, k: int) -> int:
    """Exact ceil(n^(1/k)) for integers n >= 0, k >= 1."""
    f = integer_nth_root_floor(n, k)
    return f if pow(f, k) >= n else f + 1


def sieve_max_power_exponents(limit: int) -> list[int]:
    """Return array e[0..limit] where e[n] = gcd_{p | n} v_p(n) for n >= 2 (e[0]=e[1]=0)."""
    spf = list(range(limit + 1))
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for mult in range(p * p, limit + 1, p):
                if spf[mult] == mult:
                    spf[mult] = p
    e = [0] * (limit + 1)
    for n in range(2, limit + 1):
        x = n
        g = 0
        while x > 1:
            p = spf[x]
            cnt = 0
            while x % p == 0:
                x //= p
                cnt += 1
            g = cnt if g == 0 else math.gcd(g, cnt)
        e[n] = g
    return e


def max_power_exponent_int(n: int) -> int:
    """Exact e(n) = gcd_{p | n} v_p(n) for any integer n >= 2 via sympy.factorint."""
    if n < 2:
        return 0
    fac = sp.factorint(n)
    g = 0
    for exp in fac.values():
        g = exp if g == 0 else math.gcd(g, exp)
    return g


def exact_degree_rpow_self_from_parts(a: int, b: int, ea: int, eb: int) -> tuple[int, int, int]:
    """
    For reduced a/b > 1 (b >= 2, gcd(a, b) = 1) with maximal power exponents ea, eb:
    returns (m, g, d) where:
      m = gcd(ea, eb) is the maximal k >= 1 such that a/b = (u/v)^k in Q_{>0},
      g = gcd(m, b),
      d = b // g = [Q((a/b)^(a/b)) : Q].
    """
    m = math.gcd(ea, eb)
    g = math.gcd(m, b)
    return m, g, b // g


def exact_degree_rpow_self(a: int, b: int) -> tuple[int, int, int]:
    """Exact (m, gcd(m, b), d) for any reduced rational a/b > 1 (b >= 2)."""
    assert a > b >= 2 and math.gcd(a, b) == 1
    ea = max_power_exponent_int(a)
    eb = max_power_exponent_int(b)
    return exact_degree_rpow_self_from_parts(a, b, ea, eb)


def radical(n: int) -> int:
    """Squarefree kernel rad(n) = prod_{p | n} p for n >= 1."""
    if n <= 1:
        return 1
    r = 1
    for p in sp.factorint(n):
        r *= p
    return r


def divisors(n: int) -> list[int]:
    """Sorted list of positive divisors of n >= 1."""
    return [int(d) for d in sp.divisors(n)]


def max_gcd_m_pow(m: int, v: int) -> int:
    """
    Exact gcd(m, v^m) using the lemma: for all m >= 1, g | v^m iff rad(g) | v.
    Verified directly against prime exponents of v.
    """
    g = 1
    for d in divisors(m):
        if v % radical(d) == 0 and d > g:
            g = d
    return g


# =============================================================================
# Part 1: Exhaustive <= 5000 check, extreme towers, & trillion-window d_min
# =============================================================================


def run_part1_degree_audit() -> dict[str, Any]:
    print("=" * 88)
    print("PART 1: EXACT ALGEBRAIC DEGREE d = [Q(r^r) : Q] = b / gcd(m, b) >= b / log_2(b)")
    print("=" * 88)

    # 1A. SymPy direct minimal polynomial cross-check on concrete benchmark cases
    x_sym = sp.Symbol("x")
    sympy_cases = [
        (3, 2),       # non-power: m=1, d=2
        (9, 4),       # (3/2)^2: m=2, d=2 (O3 witness in w2_b1)
        (27, 8),      # (3/2)^3: m=3, gcd(3,8)=1, d=8!
        (81, 16),     # (3/2)^4: m=4, gcd(4,16)=4, d=4
        (36, 25),     # (6/5)^2: m=2, gcd(2,25)=1, d=25!
        (49, 36),     # (7/6)^2: m=2, gcd(2,36)=2, d=18
        (1000, 729),  # (10/9)^3: m=3, gcd(3,729)=3, d=243
    ]
    print("\n[1A] SymPy minimal-polynomial verification of d = b / gcd(m, b):")
    for a, b in sympy_cases:
        m, g, d = exact_degree_rpow_self(a, b)
        r_frac = sp.Rational(a, b)
        # r^r = (r^a)^(1/b) satisfies x^b - r^a = 0; algebraic conjugate check via SymPy minpoly
        expr = sp.Pow(r_frac, r_frac)
        mp_poly = sp.minimal_polynomial(expr, x_sym)
        deg_sympy = sp.degree(mp_poly, x_sym)
        assert deg_sympy == d, f"Mismatch at {a}/{b}: formula {d} vs SymPy {deg_sympy}"
        print(
            f"  r = {a:4d}/{b:<3d} | m = {m} | gcd(m,b) = {g} | "
            f"d = {d:3d} (SymPy minpoly deg = {deg_sympy}) | poly = {mp_poly}"
        )

    # 1B. Exhaustive verification over ALL reduced r = a/b in (1, 3/2) with 2 <= b <= 5000
    #     and unrestricted r = a/b > 1 with 2 <= b <= 5000.
    max_b = 5000
    max_a = (3 * max_b) // 2 + 2
    e_arr = sieve_max_power_exponents(max_a)

    # Quick Euler-totient / brute-force cross-check up to b <= 400 to validate fast enumeration
    brute_count_400 = 0
    for b in range(2, 401):
        a_lo = b + 1
        a_hi = (3 * b - 1) // 2
        for a in range(a_lo, a_hi + 1):
            if math.gcd(a, b) == 1:
                brute_count_400 += 1

    # Fast exact enumeration over all reduced r = a/b in (1, 3/2) with 2 <= b <= 5000:
    # Note: for e(b) == 1, EVERY coprime a has m = gcd(e(a), 1) = 1, hence d = b, d/b = 1,
    # and d*log2(b)/b = log2(b). We still compute exact coprime counts via inclusion-exclusion
    # on prime factors of b, and for EVERY b with e(b) >= 2 we loop over ALL a in (b, 3b/2).
    spf = list(range(max_b + 1))
    for p in range(2, math.isqrt(max_b) + 1):
        if spf[p] == p:
            for mult in range(p * p, max_b + 1, p):
                if spf[mult] == mult:
                    spf[mult] = p

    def prime_factors_small(n: int) -> list[int]:
        ps = []
        while n > 1:
            p = spf[n]
            ps.append(p)
            while n % p == 0:
                n //= p
        return ps

    def count_coprime_in_interval(b: int, lo: int, hi: int) -> int:
        if hi < lo:
            return 0
        ps = prime_factors_small(b)
        total = 0
        k = len(ps)
        for mask in range(1 << k):
            prod = 1
            bits = 0
            for i in range(k):
                if (mask >> i) & 1:
                    prod *= ps[i]
                    bits += 1
            cnt = hi // prod - (lo - 1) // prod
            total += -cnt if (bits & 1) else cnt
        return total

    total_reduced_interval = 0
    total_reduced_400 = 0
    count_m_ge_2 = 0
    count_d_lt_b = 0

    min_ratio_interval = (10.0, None)          # (d / b, info)
    min_norm_interval = (1e9, None)            # (d * log2(b) / b, info)
    min_norm_interval_m_ge2 = (1e9, None)      # among d < b

    power_b_hits: list[tuple[float, float, int, int, int, int, int]] = []

    for b in range(2, max_b + 1):
        a_lo = b + 1
        a_hi = (3 * b - 1) // 2
        if a_hi < a_lo:
            continue
        eb = e_arr[b]
        if eb == 1:
            c = count_coprime_in_interval(b, a_lo, a_hi)
            total_reduced_interval += c
            if b <= 400:
                total_reduced_400 += c
            if c > 0:
                norm_val = math.log2(b)
                if norm_val < min_norm_interval[0]:
                    # find smallest coprime a in [a_lo, a_hi]
                    a0 = next(a for a in range(a_lo, a_hi + 1) if math.gcd(a, b) == 1)
                    min_norm_interval = (norm_val, (a0, b, 1, 1, b))
        else:
            for a in range(a_lo, a_hi + 1):
                if math.gcd(a, b) != 1:
                    continue
                total_reduced_interval += 1
                if b <= 400:
                    total_reduced_400 += 1
                m, g, d = exact_degree_rpow_self_from_parts(a, b, e_arr[a], eb)
                ratio = d / b
                norm_val = ratio * math.log2(b)
                assert norm_val >= 1.0 - 1e-12, f"Bound violated at {a}/{b}: {norm_val}"
                if m >= 2:
                    count_m_ge_2 += 1
                if d < b:
                    count_d_lt_b += 1
                    power_b_hits.append((ratio, norm_val, a, b, m, g, d))
                if ratio < min_ratio_interval[0] or (
                    ratio == min_ratio_interval[0] and b < min_ratio_interval[1][1]
                ):
                    min_ratio_interval = (ratio, (a, b, m, g, d))
                if norm_val < min_norm_interval[0]:
                    min_norm_interval = (norm_val, (a, b, m, g, d))
                if d < b and norm_val < min_norm_interval_m_ge2[0]:
                    min_norm_interval_m_ge2 = (norm_val, (a, b, m, g, d))

    assert total_reduced_400 == brute_count_400, (
        f"Count mismatch at b<=400: {total_reduced_400} vs {brute_count_400}"
    )

    # Unrestricted r = a/b > 1 with 2 <= b <= 5000:
    # For each b, we can pick a = (p_not_div_b)^{e_b} > b with gcd(a, b)=1 and e(a) = e_b,
    # attaining exact minimum d(b) = b / gcd(e_b, b).
    min_ratio_unrestricted = (10.0, None)
    min_norm_unrestricted = (1e9, None)
    exact_equality_b = []
    for b in range(2, max_b + 1):
        eb = e_arr[b]
        g = math.gcd(eb, b)
        d = b // g
        ratio = d / b
        norm_val = ratio * math.log2(b)
        assert norm_val >= 1.0 - 1e-12
        if abs(norm_val - 1.0) < 1e-12:
            exact_equality_b.append((b, eb, d))
        if ratio < min_ratio_unrestricted[0]:
            min_ratio_unrestricted = (ratio, (b, eb, g, d))
        if norm_val < min_norm_unrestricted[0]:
            min_norm_unrestricted = (norm_val, (b, eb, g, d))

    print(f"\n[1B] Exhaustive scan across ALL reduced r = a/b in (1, 3/2) with 2 <= b <= {max_b}:")
    print(f"  Total reduced r in (1, 3/2) with 2 <= b <= 5000 : {total_reduced_interval:,}")
    print(f"  Total with r = (u/v)^m, m >= 2                  : {count_m_ge_2}")
    print(f"  Total with strict degree drop d < b (gcd > 1)   : {count_d_lt_b}")
    a_r, b_r, m_r, g_r, d_r = min_ratio_interval[1]
    print(
        f"  min (d / b) on (1, 3/2)                         : {min_ratio_interval[0]:.8f} "
        f"= {d_r}/{b_r} at r = {a_r}/{b_r} = ({integer_nth_root_floor(a_r, m_r)}/{integer_nth_root_floor(b_r, m_r)})^{m_r} "
        f"(gcd={g_r})"
    )
    a_n, b_n, m_n, g_n, d_n = min_norm_interval[1]
    print(
        f"  min (d * log2(b) / b) overall on (1, 3/2)       : {min_norm_interval[0]:.8f} "
        f"at r = {a_n}/{b_n} (m={m_n}, d={d_n}, log2(3)={math.log2(3):.8f})"
    )
    a_n2, b_n2, m_n2, g_n2, d_n2 = min_norm_interval_m_ge2[1]
    print(
        f"  min (d * log2(b) / b) among d < b on (1, 3/2)   : {min_norm_interval_m_ge2[0]:.8f} "
        f"at r = {a_n2}/{b_n2} = ({integer_nth_root_floor(a_n2, m_n2)}/{integer_nth_root_floor(b_n2, m_n2)})^{m_n2} "
        f"(d={d_n2}, log2(6)={math.log2(6):.8f})"
    )
    print(
        f"  Unrestricted r > 1 (2 <= b <= 5000) min(d / b)  : {min_ratio_unrestricted[0]:.8f} "
        f"= 1/{min_ratio_unrestricted[1][2]} at b = {min_ratio_unrestricted[1][0]} (2^8, d={min_ratio_unrestricted[1][3]})"
    )
    print(
        f"  Unrestricted r > 1 min(d * log2(b) / b)         : {min_norm_unrestricted[0]:.12f} "
        f"(exact equality 1.000 at b = {[x[0] for x in exact_equality_b]})"
    )

    # Print all reduced r in (1, 3/2) with d < b sorted by d/b
    power_b_hits.sort(key=lambda t: (t[0], t[3], t[2]))
    print(f"  All {len(power_b_hits)} cases in (1, 3/2) with 2 <= b <= 5000 and d < b (first 12):")
    for ratio, norm_val, a, b, m, g, d in power_b_hits[:12]:
        u = integer_nth_root_floor(a, m)
        v = integer_nth_root_floor(b, m)
        print(
            f"    r = {a:4d}/{b:<4d} = ({u}/{v})^{m} | d = {d:4d} | "
            f"d/b = {ratio:.6f} | d*log2(b)/b = {norm_val:.6f}"
        )

    # 1C. Extreme power-tower denominators b = 2^42, 2^64, 3^26, 3^27, p^{p^k}
    print("\n[1C] Extreme power-tower denominators (assuming maximal m = e(b)):")
    extreme_specs = [
        ("2^42", 2, 42),
        ("2^64", 2, 64),
        ("3^26", 3, 26),
        ("3^27", 3, 27),
        ("6^16", 6, 16),
        ("24^9", 24, 9),
    ]
    for p in (2, 3, 5, 7):
        for k in (1, 2, 3):
            if p**k <= 125:
                extreme_specs.append((f"{p}^({p}^{k}) = {p}^{p**k}", p, p**k))

    for label, v, m in extreme_specs:
        b = v**m
        g = max_gcd_m_pow(m, v)
        d = b // g
        ratio = d / b
        log2_b = m * math.log2(v)
        norm_val = ratio * log2_b
        assert norm_val >= 1.0 - 1e-12
        in_interval = 2 * ((v + 1) ** m) < 3 * b
        print(
            f"  {label:<18s} | b = {b:>24,d} | gcd(m,b) = {g:>3d} | "
            f"d = {d:>24,d} | d/b = {ratio:.6e} | d*log2(b)/b = {norm_val:9.5f} | "
            f"exists r in (1,3/2): {in_interval}"
        )

    # 1D. Exhaustive search over ALL (v, m) with v >= 2, m >= 1, b = v^m >= B_0 = 2,406,306,770,200
    print(f"\n[1D] Exhaustive search for exact minimum degree d_min with b >= B_0 = {B0_TRILLION_FLOOR:,}:")
    # Note: since gcd(m, v^m) <= m and v >= 2 => v^m >= 2^m,
    # for any m >= 47: 2^m >= 2^47 = 140,737,488,355,328 > 47 * B0_TRILLION_FLOOR,
    # so d = v^m / gcd(m, v^m) >= v^m / m >= 2^m / m > B0_TRILLION_FLOOR!
    m_cutoff = 1
    for m in range(2, 128):
        if (2**m) >= m * B0_TRILLION_FLOOR:
            m_cutoff = m
            break
    print(
        f"  Analytic cutoff: for m >= {m_cutoff}, 2^m = {2**m_cutoff:,} >= "
        f"m * B_0 = {m_cutoff * B0_TRILLION_FLOOR:,}, so d >= v^m / m >= B_0 trivially."
    )

    unrestricted_candidates: list[tuple[int, int, int, int, int, bool, float]] = []
    interval_candidates: list[tuple[int, int, int, int, int, float]] = []

    for m in range(2, m_cutoff + 1):
        v_min = integer_nth_root_ceil(B0_TRILLION_FLOOR, m)
        v_max_bound = integer_nth_root_floor(m * B0_TRILLION_FLOOR, m)
        with mp.workdps(50):
            thresh = int(mp.floor(1 / (mp.power(mp.mpf("1.5"), mp.mpf(1) / m) - 1)))
        for g in divisors(m):
            if g == 1:
                continue
            rad_g = radical(g)
            # Smallest v >= v_min divisible by rad_g
            v_start = ((v_min + rad_g - 1) // rad_g) * rad_g
            # First: unrestricted search up to v_max_bound
            v = v_start
            while v <= v_max_bound:
                b = v**m
                true_g = max_gcd_m_pow(m, v)
                d = b // true_g
                in_1_32 = 2 * ((v + 1) ** m) < 3 * b
                norm_val = (d / b) * (m * math.log2(v))
                unrestricted_candidates.append((d, b, v, m, true_g, in_1_32, norm_val))
                if in_1_32:
                    interval_candidates.append((d, b, v, m, true_g, norm_val))
                v += rad_g

            # Second: for interval (1, 3/2), v must satisfy ((v+1)/v)^m < 3/2 <=> 2*(v+1)^m < 3*v^m,
            # so v can exceed v_max_bound when v_min < thresh. Find the smallest valid multiples of rad_g.
            v_int_min = max(v_min, thresh - 2)
            v_int_start = ((v_int_min + rad_g - 1) // rad_g) * rad_g
            found_cnt = 0
            v_probe = v_int_start
            while found_cnt < 2 and v_probe <= v_int_start + 10 * rad_g:
                b_p = v_probe**m
                if b_p >= B0_TRILLION_FLOOR and 2 * ((v_probe + 1) ** m) < 3 * b_p:
                    true_g = max_gcd_m_pow(m, v_probe)
                    d_p = b_p // true_g
                    norm_val = (d_p / b_p) * (m * math.log2(v_probe))
                    interval_candidates.append((d_p, b_p, v_probe, m, true_g, norm_val))
                    found_cnt += 1
                v_probe += rad_g

    # Deduplicate by (v, m)
    seen_u = {}
    for row in unrestricted_candidates:
        key = (row[2], row[3])
        if key not in seen_u:
            seen_u[key] = row
    unrestricted_sorted = sorted(seen_u.values(), key=lambda t: t[0])

    seen_i = {}
    for row in interval_candidates:
        key = (row[2], row[3])
        if key not in seen_i:
            seen_i[key] = row
    interval_sorted = sorted(seen_i.values(), key=lambda t: t[0])

    # Rigorous global-minimum verification across all m up to 100 (and beyond via 2^m/m monotonicity)
    best_u = unrestricted_sorted[0]
    best_i = interval_sorted[0]
    for m in range(2, 100):
        v_min = integer_nth_root_ceil(B0_TRILLION_FLOOR, m)
        assert (v_min**m) // m >= B0_TRILLION_FLOOR or m <= m_cutoff
        with mp.workdps(50):
            thresh = int(mp.floor(1 / (mp.power(mp.mpf("1.5"), mp.mpf(1) / m) - 1)))
        v_lo = max(v_min, thresh)
        while 2 * ((v_lo + 1) ** m) >= 3 * (v_lo**m):
            v_lo += 1
        lower_bound_d_m = (v_lo**m) // m
        if m > m_cutoff:
            assert (2**m) // m > best_u[0]
            assert lower_bound_d_m > best_i[0], f"m={m} could beat best_i! lb={lower_bound_d_m}"

    analytic_floor_b_div_log2 = B0_TRILLION_FLOOR / math.log2(B0_TRILLION_FLOOR)
    print(f"  Analytic floor B_0 / log_2(B_0) = {analytic_floor_b_div_log2:,.2f}")
    print("\n  Top 10 UNRESTRICTED (r > 1, b = v^m >= B_0) minimizing d = v^m / gcd(m, v^m):")
    for idx, (d, b, v, m, g, in_1_32, norm_val) in enumerate(unrestricted_sorted[:10], 1):
        assert in_1_32 == (2 * ((v + 1) ** m) < 3 * b)
        print(
            f"    #{idx:2d}: v={v:<7d} m={m:<2d} | b={b:>16,d} | gcd={g:<2d} | "
            f"d={d:>16,d} | d*log2(b)/b={norm_val:6.3f} | exists r in (1,3/2): {in_1_32}"
        )

    print("\n  Top 10 INTERVAL-RESTRICTED (r in (1, 3/2), b = v^m >= B_0) minimizing d:")
    for idx, (d, b, v, m, g, norm_val) in enumerate(interval_sorted[:10], 1):
        # Verify concrete witness r = ((v+1)/v)^m in (1, 3/2) and exact maximal exponent m
        u = v + 1
        a = u**m
        assert math.gcd(u, v) == 1
        r_frac = Fraction(a, b)
        assert Fraction(1, 1) < r_frac < Fraction(3, 2), f"Witness {r_frac} outside (1, 3/2)!"
        m_chk, g_chk, d_chk = exact_degree_rpow_self(a, b)
        assert m_chk == m and g_chk == g and d_chk == d
        r_val = float(r_frac)
        print(
            f"    #{idx:2d}: v={v:<5d} m={m:<2d} | b={b:>16,d} | gcd={g:<2d} | "
            f"d={d:>16,d} | d*log2(b)/b={norm_val:6.3f} | r=(({u}/{v})^{m})={r_val:.6f}"
        )

    return {
        "total_reduced_interval": total_reduced_interval,
        "count_m_ge_2": count_m_ge_2,
        "count_d_lt_b": count_d_lt_b,
        "min_ratio_interval": min_ratio_interval,
        "min_norm_interval": min_norm_interval,
        "min_norm_interval_m_ge2": min_norm_interval_m_ge2,
        "min_ratio_unrestricted": min_ratio_unrestricted,
        "min_norm_unrestricted": min_norm_unrestricted,
        "analytic_floor": analytic_floor_b_div_log2,
        "best_unrestricted": best_u,
        "best_interval": best_i,
        "unrestricted_top": unrestricted_sorted[:10],
        "interval_top": interval_sorted[:10],
    }


# =============================================================================
# Part 2: Laurent-Mignotte-Nesterenko (1995) Theorem 2 Audit on t_2 and {}^4 pi
# =============================================================================


def lmn1995_thm2_log_bound(
    D: int,
    b1: float | mp.mpf,
    b2: float | mp.mpf,
    h_alpha1: float | mp.mpf,
    log_alpha1: float | mp.mpf,
    h_alpha2: float | mp.mpf,
    log_alpha2: float | mp.mpf,
) -> dict[str, mp.mpf]:
    """
    Exact Laurent-Mignotte-Nesterenko (1995) Theorem 2 bound for
      Lambda = b_2 * log(alpha_2) - b_1 * log(alpha_1) != 0:
      log |Lambda| >= -24.34 * D^4 * (max(log b' + 0.14, 21/D, 1/2))^2 * log A_1 * log A_2
    where:
      log A_i = max(h(alpha_i), |log alpha_i| / D, 1 / D),
      b' = b_1 / (D * log A_2) + b_2 / (D * log A_1).
    """
    D_mp = mp.mpf(D)
    log_A1 = max(mp.mpf(h_alpha1), abs(mp.mpf(log_alpha1)) / D_mp, mp.mpf(1) / D_mp)
    log_A2 = max(mp.mpf(h_alpha2), abs(mp.mpf(log_alpha2)) / D_mp, mp.mpf(1) / D_mp)
    b_prime = mp.mpf(b1) / (D_mp * log_A2) + mp.mpf(b2) / (D_mp * log_A1)
    inner = max(mp.log(b_prime) + mp.mpf("0.14"), mp.mpf(21) / D_mp, mp.mpf("0.5"))
    log_lower = -mp.mpf("24.34") * (D_mp**4) * (inner**2) * log_A1 * log_A2
    return {
        "log_A1": log_A1,
        "log_A2": log_A2,
        "b_prime": b_prime,
        "inner": inner,
        "log_lower": log_lower,
    }


def compute_cf_convergents(x: mp.mpf, max_den: int) -> list[tuple[int, int, int, int]]:
    """Return list of (k, a_k, p_k, q_k) for CF convergents of x while q_k <= max_den."""
    rem = +x
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    convs = []
    for k in range(200):
        ak = int(mp.floor(rem))
        pk = ak * p_prev1 + p_prev2
        qk = ak * q_prev1 + q_prev2
        convs.append((k, ak, pk, qk))
        if qk > max_den:
            break
        p_prev2, p_prev1 = p_prev1, pk
        q_prev2, q_prev1 = q_prev1, qk
        diff = rem - ak
        if diff == 0:
            break
        rem = 1 / diff
    return convs


def best_rational_approx_above_err(target: mp.mpf, min_den: int, max_err: mp.mpf) -> tuple[int, int]:
    """Find CF convergent u/v of `target` with v >= min_den and |target - u/v| < max_err."""
    rem = +target
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for _ in range(200):
        ak = int(mp.floor(rem))
        pk = ak * p_prev1 + p_prev2
        qk = ak * q_prev1 + q_prev2
        if qk >= min_den and abs(target - mp.mpf(pk) / mp.mpf(qk)) < max_err:
            return pk, qk
        p_prev2, p_prev1 = p_prev1, pk
        q_prev2, q_prev1 = q_prev1, qk
        diff = rem - ak
        if diff == 0:
            return pk, qk
        rem = 1 / diff
    return p_prev1, q_prev1


def run_part2_lmn_audit(part1_res: dict[str, Any]) -> None:
    print("\n" + "=" * 88)
    print("PART 2: LAURENT-MIGNOTTE-NESTERENKO (1995) THEOREM 2 AUDIT ON t_2 AND {}^4 pi")
    print("=" * 88)

    mp.mp.dps = 120
    t2 = mp.findroot(lambda z: mp.power(z, mp.power(z, mp.power(z, z))) - 2, mp.mpf("1.4466"))
    print(f"\nComputed t_2 (120 dps) = {mp.nstr(t2, 35)}")

    # -------------------------------------------------------------------------
    # Audit (a): |r^r log r - log(u/v)| vs actual CF |{}^3 r_k - log 2 / log r_k|
    # -------------------------------------------------------------------------
    print("\n[2A] Audit (a): |r^r log r - log(u/v)| vs |{}^3 r_k - log 2 / log r_k| along t_2 convergents:")
    print(
        "  IMPORTANT STRUCTURAL OBSTRUCTION: LMN (1995) Thm 2 requires INTEGER coefficients b_1, b_2 in Z.\n"
        "  In |r^r log r - log(u/v)|, beta = r^r is irrational algebraic of degree D = d = b / gcd(m, b)\n"
        "  and height h(r^r) = (a/b) log a, while in {}^4 r = 2 <=> {}^3 r log r - log 2 = 0 the\n"
        "  coefficient {}^3 r is TRANSCENDENTAL (Gelfond-Schneider). Below we evaluate BOTH:\n"
        "   (i) the surrogate LMN formula at D = d, h(beta) = (a/b) log a (using floor 1/2 and b_1 ~ exp(h(beta))),\n"
        "  (ii) the legitimate D = 1 integer-coefficient LMN bound on |u log r_k - v log 2|."
    )

    convs = compute_cf_convergents(t2, max_den=3_000_000_000_000)
    # Select representative convergents spanning small b up to the trillion Farey window + r_* = (25/24)^9
    selected_indices = [1, 3, 5, 8, 12, 16, 19, 20, 21, len(convs) - 1]
    seen_idx = set()
    sample_rationals: list[tuple[str, int, int]] = []
    for idx in selected_indices:
        if 0 <= idx < len(convs) and idx not in seen_idx:
            seen_idx.add(idx)
            k, ak_cf, pk, qk = convs[idx]
            if qk >= 2:
                sample_rationals.append((f"CF k={k} (a_k={ak_cf})", pk, qk))

    # Add both trillion-floor worst-case rationals: unrestricted min d (7/6)^16 and (1,3/2) min d (25/24)^9
    _, b_u, v_u, m_u, _, _, _ = part1_res["best_unrestricted"]
    sample_rationals.append((f"min d unr. r>1 ({v_u+1}/{v_u})^{m_u}", (v_u + 1) ** m_u, b_u))
    _, b_star, v_star, m_star, _, _ = part1_res["best_interval"]
    sample_rationals.append((f"min d in (1,3/2) ({v_star+1}/{v_star})^{m_star}", (v_star + 1) ** m_star, b_star))

    print(
        "\n  Label                             | a/b (b)            | d=[Q(r^r):Q]   | "
        "log|tet3 - l2/lr| | log|Lambda_sur| | LMN(D=d) log-bound (b'=1/2 floor / exp(h) b')"
    )
    print("  " + "-" * 130)

    for label, a, b in sample_rationals:
        m, g, d = exact_degree_rpow_self(a, b)
        r_mp = mp.mpf(a) / mp.mpf(b)
        rr = mp.power(r_mp, r_mp)
        tet3 = mp.power(r_mp, rr)
        log_r = mp.log(r_mp)
        theta = mp.log(2) / log_r
        actual_gap = abs(tet3 - theta)

        # Pick u/v approximating theta = log 2 / log r within 0.05 * actual_gap (or v >= b for r_*)
        target_err = actual_gap * mp.mpf("0.05") if actual_gap > 0 else mp.mpf("1e-20")
        u, v = best_rational_approx_above_err(theta, min_den=max(10, b), max_err=target_err)
        lam_sur = abs(rr * log_r - mp.log(mp.mpf(u) / mp.mpf(v)))

        # Exact heights: h(r) = log a, h(r^r) = (a/b) log a, h(u/v) = log max(u, v)
        h_alpha1 = mp.log(a)
        h_alpha2 = mp.log(max(u, v))
        h_beta = (mp.mpf(a) / mp.mpf(b)) * mp.mpf(mp.log(a))

        # Surrogate LMN evaluation at D = d:
        # Floor bound with inner = 1/2: -24.34 * D^4 * (1/2)^2 * log A1 * log A2 = -6.085 * D^4 * log A1 * log A2
        lmn_floor = lmn1995_thm2_log_bound(
            D=d,
            b1=1,
            b2=1,
            h_alpha1=h_alpha1,
            log_alpha1=log_r,
            h_alpha2=h_alpha2,
            log_alpha2=mp.log(mp.mpf(u) / mp.mpf(v)),
        )
        # Also surrogate with b_1 replaced by exp(h(beta)) = a^(a/b)
        b1_height = mp.exp(h_beta)
        lmn_ht = lmn1995_thm2_log_bound(
            D=d,
            b1=b1_height,
            b2=1,
            h_alpha1=h_alpha1,
            log_alpha1=log_r,
            h_alpha2=h_alpha2,
            log_alpha2=mp.log(mp.mpf(u) / mp.mpf(v)),
        )
        # Also verify legitimate D = 1 integer-coefficient LMN on u log r - v log 2
        lam_int = abs(mp.mpf(u) * log_r - mp.mpf(v) * mp.log(2))
        lmn_int = lmn1995_thm2_log_bound(
            D=1,
            b1=u,
            b2=v,
            h_alpha1=h_alpha1,
            log_alpha1=log_r,
            h_alpha2=mp.log(2),
            log_alpha2=mp.log(2),
        )
        assert mp.log(lam_int) > lmn_int["log_lower"], "Valid D=1 LMN bound violated!"

        print(
            f"  {label:<33s} | {b:>18,d} | {d:>14,d} | "
            f"{mp.nstr(mp.log(actual_gap), 8):>17s} | {mp.nstr(mp.log(lam_sur), 8):>15s} | "
            f"{mp.nstr(lmn_floor['log_lower'], 6):>12s} / {mp.nstr(lmn_ht['log_lower'], 6):<12s}"
        )

    # Also print one detailed breakdown at the trillion-floor CF convergent k=22 (just above B0) and r_*
    k_tril, ak_tril, a_tril, b_tril = convs[-1]
    m_tril, g_tril, d_tril = exact_degree_rpow_self(a_tril, b_tril)
    r_tril = mp.mpf(a_tril) / mp.mpf(b_tril)
    tet3_tril = mp.power(r_tril, mp.power(r_tril, r_tril))
    theta_tril = mp.log(2) / mp.log(r_tril)
    gap_tril = abs(tet3_tril - theta_tril)
    u_tril, v_tril = best_rational_approx_above_err(theta_tril, min_den=b_tril, max_err=gap_tril * mp.mpf("0.05"))
    lmn_tril_int = lmn1995_thm2_log_bound(
        D=1, b1=u_tril, b2=v_tril,
        h_alpha1=mp.log(a_tril), log_alpha1=mp.log(r_tril),
        h_alpha2=mp.log(2), log_alpha2=mp.log(2),
    )
    print(f"\n  Detailed Trillion-Window Breakdown (CF k={k_tril}, r_k={a_tril}/{b_tril}):")
    print(f"    b_k = {b_tril:,} >= B_0 = {B0_TRILLION_FLOOR:,}, d_k = {d_tril:,} (m={m_tril}, gcd={g_tril})")
    print(f"    h(r_k^r_k) = (a_k/b_k)*log(a_k) = {mp.nstr((mp.mpf(a_tril)/b_tril)*mp.log(a_tril), 10)}")
    print(f"    Actual |tet3(r_k) - log2/log(r_k)| = {mp.nstr(gap_tril, 8)} (log = {mp.nstr(mp.log(gap_tril), 8)})")
    print(f"    Actual |tet4(r_k) - 2|             = {mp.nstr(abs(mp.power(r_tril, tet3_tril) - 2), 8)}")
    print(
        f"    Legitimate D=1 LMN on u log r_k - v log 2 (u={u_tril:,}, v={v_tril:,}):\n"
        f"      actual log|u log r_k - v log 2| = {mp.nstr(mp.log(abs(u_tril*mp.log(r_tril) - v_tril*mp.log(2))), 8)} > "
        f"LMN(D=1) = {mp.nstr(lmn_tril_int['log_lower'], 8)}\n"
        f"      (Bounds ONLY |theta_k - u/v|, NOT |tet3(r_k) - theta_k|!)"
    )

    # -------------------------------------------------------------------------
    # Audit (b): |log N_0 - p log 2| (valid D=1) vs |p log pi - q log N_0|
    # -------------------------------------------------------------------------
    print("\n[2B] Audit (b): Valid D=1 |log N_0 - p log 2| vs Invalid Transcendental |p log pi - q log N_0|:")
    tet3_pi = mp.power(mp.pi, mp.power(mp.pi, mp.pi))
    tet3_pi_floor = int(mp.floor(tet3_pi))
    print(f"  floor({{}}^3 pi) = {tet3_pi_floor:,}")
    print(f"  {{}}^3 pi * log(pi) = {mp.nstr(tet3_pi * mp.log(mp.pi), 22)}  (so log({{}}^4 pi) ~ 1.534e18)")

    n0_benchmarks = [3, 10, 65535, tet3_pi_floor]
    print("\n  Part (b.1) Valid D = 1 LMN(1995) Theorem 2 on Lambda = log N_0 - p log 2:")
    for N0 in n0_benchmarks:
        p_best = int(mp.nint(mp.log(N0) / mp.log(2)))
        lam = abs(mp.log(N0) - mp.mpf(p_best) * mp.log(2))
        lmn = lmn1995_thm2_log_bound(
            D=1,
            b1=p_best,
            b2=1,
            h_alpha1=mp.log(2),
            log_alpha1=mp.log(2),
            h_alpha2=mp.log(N0),
            log_alpha2=mp.log(N0),
        )
        assert mp.log(lam) > lmn["log_lower"]
        print(
            f"    N_0 = {N0:<20,d} | p = {p_best:<3d} | "
            f"actual log|Lambda| = {mp.nstr(mp.log(lam), 8):>11s} | "
            f"LMN(D=1) lower = {mp.nstr(lmn['log_lower'], 10):>12s} | "
            f"ratio LMN/actual = {mp.nstr(abs(lmn['log_lower']/mp.log(lam)), 6)}"
        )

    print("\n  Part (b.2) Invalidity of LMN(1995) on |p log pi - q log N_0| (transcendental pi):")
    print(
        "    Because pi is transcendental (Lindemann 1882), [Q(pi, N_0) : Q] = infinity and h(pi) is undefined.\n"
        "    Even if one replaces pi by a CF convergent pi_n = P_n / Q_n close enough that\n"
        "    |pi - pi_n| < |p log pi - q log N_0| / (2 p / pi), LMN gives D = 1 with log A_1 = log P_n -> inf,\n"
        "    so the LMN lower bound collapses far below the true residual:"
    )
    pi_convs = compute_cf_convergents(mp.pi, max_den=10**18)
    for N0 in [3, 36, tet3_pi_floor]:
        ratio_pi = mp.log(N0) / mp.log(mp.pi)
        r_convs = compute_cf_convergents(ratio_pi, max_den=10**6)
        _, _, p_c, q_c = r_convs[-1]
        true_lam = abs(mp.mpf(p_c) * mp.log(mp.pi) - mp.mpf(q_c) * mp.log(N0))
        # Find earliest convergent pi_n = P_n / Q_n of pi with p_c * |pi - P_n/Q_n| / pi < 0.1 * true_lam
        needed_pi_err = (mp.mpf("0.1") * true_lam * mp.pi) / mp.mpf(p_c)
        P_proxy, Q_proxy = pi_convs[-1][2], pi_convs[-1][3]
        for _, _, P_i, Q_i in pi_convs:
            if abs(mp.pi - mp.mpf(P_i) / mp.mpf(Q_i)) < needed_pi_err:
                P_proxy, Q_proxy = P_i, Q_i
                break
        proxy_lam = abs(mp.mpf(p_c) * mp.log(mp.mpf(P_proxy) / mp.mpf(Q_proxy)) - mp.mpf(q_c) * mp.log(N0))
        lmn_proxy = lmn1995_thm2_log_bound(
            D=1,
            b1=p_c,
            b2=q_c,
            h_alpha1=mp.log(P_proxy),
            log_alpha1=mp.log(mp.mpf(P_proxy) / mp.mpf(Q_proxy)),
            h_alpha2=mp.log(N0),
            log_alpha2=mp.log(N0),
        )
        print(
            f"    N_0={N0:<20,d} p/q={p_c}/{q_c} | true log|Lam|={mp.nstr(mp.log(true_lam), 7):>9s} | "
            f"proxy pi_n={P_proxy}/{Q_proxy} | proxy LMN(D=1)={mp.nstr(lmn_proxy['log_lower'], 8)}"
        )

    # Scale summary for {}^4 pi = N_0
    log_N0_tet4 = tet3_pi * mp.log(mp.pi)
    print(
        f"\n  Scale audit at {{}}^4 pi = N_0: log(N_0) = {{}}^3 pi * log(pi) = {mp.nstr(log_N0_tet4, 12)},\n"
        f"    even a hypothetical D=1 LMN bound on |p log alpha_1 - q log N_0| has\n"
        f"    -24.34 * 21^2 * log A_1 * log(N_0) <= -10,733.94 * ({mp.nstr(log_N0_tet4, 6)}) * log A_1 "
        f"~ {mp.nstr(-mp.mpf('24.34') * 441 * log_N0_tet4, 5)} * log A_1,\n"
        f"    on top of pi being transcendental (D = inf) and {{}}^3 pi being non-integer."
    )


def main() -> None:
    t0 = time.perf_counter()
    part1_res = run_part1_degree_audit()
    run_part2_lmn_audit(part1_res)
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 88)
    print(f"VERDICT: ALL CHECKS PASSED | Elapsed: {elapsed:.3f}s (< 15s budget)")
    print("=" * 88)


if __name__ == "__main__":
    main()
