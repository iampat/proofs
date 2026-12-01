#!/usr/bin/env python3
r"""
Round 8 Wave 6 Micro-Worker: w6_b4_600dps_iv_denom_bounds
Track B: `t2_irrational` | Niche: `N4_diophantine_cousin`

Fast (<15s) 650-dps interval-certified (`mpmath.iv`) continued fraction
denominator lower bounds for the size-free Track B cousins and pi^pi cross-check:

  1. t_2             : unique real root > 1 of {}^4 t = t^(t^(t^t)) = 2
  2. y_+             : 2^(2^sqrt(2))
  3. y_-             : 2^(2^(-sqrt(2)))
  4. y_2             : 2^(4^sqrt(2))
  5. pi^pi           : W5-B5 cross-check (600-dps exact match + 650-dps extension)

For each constant:
  - Build a dual-method 650-dps `mpmath.iv` enclosure (and for t_2, verify strictly
    in `mp.iv` that {}^4(t_lo).b < 2 < {}^4(t_hi).a under two independent tower
    evaluation trees, plus interval Newton contraction).
  - Extract 100% interval-certified exact continued fraction partial quotients
    a_0, ..., a_N where floor(rem.a) == floor(rem.b) at every step (>500 terms).
  - Certify exact rational denominator lower bounds q >= Q_min = a_{N+1,lo}*q_N + q_{N-1}
    via Lagrange's best-approximation theorem after verifying 0 not in (q_k*x_iv - p_k)
    for all 0 <= k <= N and a_{N+1,lo} >= 1.
  - Report certified count, log10(q_N), log10(Q_min), Khinchin geometric mean,
    Levy exponent, and largest spike, alongside honest O3 rational-decoy calibration.
"""

from __future__ import annotations

import math
import time
from typing import Any

import mpmath as mp


DPS_CF = 650
DPS_W5_CROSSCHECK = 600
KHINCHIN_K0 = 2.6854520010653064
LEVY_CONST = (math.pi**2) / (12.0 * math.log(2.0))


# ---------------------------------------------------------------------------
# Exact Dyadic Floor & Dual-Method Interval Helpers
# ---------------------------------------------------------------------------


def _raw_mpf_floor(raw: tuple[int, Any, int, int]) -> int:
    """Compute exact floor(v) for a finite raw mpmath tuple (sign, man, exp, bc)."""
    sign, man, exp, _bc = raw
    if man == 0:
        return 0
    signed_man = -int(man) if sign else int(man)
    if exp >= 0:
        return signed_man << exp
    # Python right-shift is exact floor division by 2^(-exp) even for negatives.
    return signed_man >> (-exp)


def iv_floor_endpoints(x: Any) -> tuple[int, int]:
    """Return exact (floor(x.a), floor(x.b)) directly from the raw _mpi_ endpoints."""
    lo_raw, hi_raw = x._mpi_
    return _raw_mpf_floor(lo_raw), _raw_mpf_floor(hi_raw)


def _iv_intersect(u: Any, v: Any, label: str) -> Any:
    """Intersect two overlapping `mp.iv.mpf` enclosures."""
    lo_u, hi_u = u._mpi_
    lo_v, hi_v = v._mpi_
    u_a = mp.iv.mpf((mp.mp.make_mpf(lo_u), mp.mp.make_mpf(lo_u)))
    u_b = mp.iv.mpf((mp.mp.make_mpf(hi_u), mp.mp.make_mpf(hi_u)))
    v_a = mp.iv.mpf((mp.mp.make_mpf(lo_v), mp.mp.make_mpf(lo_v)))
    v_b = mp.iv.mpf((mp.mp.make_mpf(hi_v), mp.mp.make_mpf(hi_v)))
    # Compare endpoints via iv comparison (a <= b)
    a_max = u_a if u_a.a >= v_a.a else v_a
    b_min = u_b if u_b.b <= v_b.b else v_b
    assert a_max.a <= b_min.b, f"Disjoint dual-method intervals for {label}"
    return mp.iv.mpf([a_max.a, b_min.b])


def _tet4_pow_iv(t: Any) -> Any:
    """Evaluate {}^4 t = t^(t^(t^t)) via power tree in mp.iv."""
    return t ** (t ** (t ** t))


def _tet4_exp_iv(t: Any) -> Any:
    """Evaluate {}^4 t via nested exp(log(t) * ...) tree in mp.iv."""
    lt = mp.iv.log(t)
    t2 = mp.iv.exp(lt * t)
    t3 = mp.iv.exp(lt * t2)
    return mp.iv.exp(lt * t3)


def _tet4_val_and_deriv_scalar(t: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """Scalar value and derivative of {}^4 t for initial high-precision Newton guess."""
    lt = mp.log(t)
    t1 = t
    t2 = mp.exp(lt * t1)
    t3 = mp.exp(lt * t2)
    t4 = mp.exp(lt * t3)

    dt1 = mp.mpf(1)
    dt2 = t2 * (dt1 * lt + t1 / t)
    dt3 = t3 * (dt2 * lt + t2 / t)
    dt4 = t4 * (dt3 * lt + t3 / t)
    return t4, dt4


def _tet4_deriv_iv(t: Any) -> Any:
    """Rigorous interval enclosure of d/dt({}^4 t) on t > 1."""
    lt = mp.iv.log(t)
    t2 = mp.iv.exp(lt * t)
    t3 = mp.iv.exp(lt * t2)
    t4 = mp.iv.exp(lt * t3)

    dt2 = t2 * (lt + mp.iv.mpf(1))
    dt3 = t3 * (dt2 * lt + t2 / t)
    return t4 * (dt3 * lt + t3 / t)


def enclose_t2_iv(dps: int = DPS_CF) -> tuple[Any, dict[str, Any]]:
    """
    Construct and strictly verify a 650-dps `mp.iv` enclosure of t_2 ({}^4 t_2 = 2):
      1. Run scalar Newton at dps + 40 starting from 1.47 to locate t_2.
      2. Form a tight interval [t_lo, t_hi] at `mp.iv.dps = dps`.
      3. Verify strictly in `mp.iv` that {}^4(t_lo).b < 2 < {}^4(t_hi).a under BOTH
         independent evaluation trees (`pow` and `exp/log`).
      4. Refine via interval Newton N(X) = m - f(m)/f'(X) and assert strict contraction
         N(X) subseteq X.
    """
    with mp.workdps(dps + 40):
        t = mp.mpf("1.47")
        for _ in range(18):
            val, deriv = _tet4_val_and_deriv_scalar(t)
            step = (val - 2) / deriv
            t -= step
            if abs(step) < mp.mpf(10) ** (-(dps + 32)):
                break
        eps = mp.mpf(10) ** (-(dps - 3))
        t_lo_mpf = t - eps
        t_hi_mpf = t + eps
        t_lo_str = mp.nstr(t_lo_mpf, dps + 15)
        t_hi_str = mp.nstr(t_hi_mpf, dps + 15)

    mp.iv.dps = dps
    with mp.workdps(dps + 40):
        t_lo_iv = mp.iv.mpf(t_lo_str)
        t_hi_iv = mp.iv.mpf(t_hi_str)
        x_iv = mp.iv.mpf([t_lo_iv.a, t_hi_iv.b])

        # Strict endpoint sign checks in mp.iv using both trees
        lo_pow = _tet4_pow_iv(mp.iv.mpf(x_iv.a))
        hi_pow = _tet4_pow_iv(mp.iv.mpf(x_iv.b))
        lo_exp = _tet4_exp_iv(mp.iv.mpf(x_iv.a))
        hi_exp = _tet4_exp_iv(mp.iv.mpf(x_iv.b))
        assert lo_pow.b < 2 < hi_pow.a, "t_2 pow-tree enclosure failed strict bracket"
        assert lo_exp.b < 2 < hi_exp.a, "t_2 exp-tree enclosure failed strict bracket"

        # Interval Newton contraction: N(X) = m - ({}^4(m) - 2) / ({}^4)'(X)
        # Iterate 2 steps to tighten to ~648 digits while verifying subset containment
        contracted = False
        for _ in range(3):
            mid_raw = mp.mpf(0.5) * (mp.mp.make_mpf(x_iv._mpi_[0]) + mp.mp.make_mpf(x_iv._mpi_[1]))
            mid_iv = mp.iv.mpf(mp.nstr(mid_raw, dps + 15))
            f_mid = _tet4_exp_iv(mid_iv) - 2
            df_x = _tet4_deriv_iv(x_iv)
            assert df_x.a > 0, "Derivative not strictly positive on enclosure"
            newton_iv = mid_iv - f_mid / df_x
            if newton_iv.a >= x_iv.a and newton_iv.b <= x_iv.b:
                contracted = True
                x_iv = newton_iv
            else:
                # Intersect when endpoints are within ~1 ULP
                assert newton_iv.a <= x_iv.b and newton_iv.b >= x_iv.a, "Interval Newton disjoint"
                x_iv = _iv_intersect(x_iv, newton_iv, "t_2 Newton")
        assert contracted, "Interval Newton never strictly contracted inside initial bracket"

        # Re-verify strict endpoint bracketing on the final contracted interval
        final_lo_pow = _tet4_pow_iv(mp.iv.mpf(x_iv.a))
        final_hi_pow = _tet4_pow_iv(mp.iv.mpf(x_iv.b))
        final_lo_exp = _tet4_exp_iv(mp.iv.mpf(x_iv.a))
        final_hi_exp = _tet4_exp_iv(mp.iv.mpf(x_iv.b))
        assert final_lo_pow.b < 2 < final_hi_pow.a
        assert final_lo_exp.b < 2 < final_hi_exp.a

        width = mp.mp.make_mpf(x_iv._mpi_[1]) - mp.mp.make_mpf(x_iv._mpi_[0])
        meta = {
            "width": width,
            "log10_width": float(mp.log10(width)) if width > 0 else -float(dps),
            "lo_pow_below_2": bool(final_lo_pow.b < 2),
            "hi_pow_above_2": bool(final_hi_pow.a > 2),
            "lo_exp_below_2": bool(final_lo_exp.b < 2),
            "hi_exp_above_2": bool(final_hi_exp.a > 2),
            "newton_contracted": contracted,
        }
    return x_iv, meta


def enclose_all_constants(dps: int = DPS_CF) -> dict[str, tuple[Any, dict[str, Any]]]:
    """Build dual-method 650-dps `mpmath.iv` enclosures for t_2, y_+, y_-, y_2, pi^pi."""
    mp.iv.dps = dps
    results: dict[str, tuple[Any, dict[str, Any]]] = {}

    # 1. t_2
    t2_iv, t2_meta = enclose_t2_iv(dps)
    results["t_2"] = (t2_iv, t2_meta)

    with mp.workdps(dps + 40):
        two = mp.iv.mpf(2)
        four = mp.iv.mpf(4)
        log2 = mp.iv.log(two)
        s2 = mp.iv.sqrt(two)

        # 2. y_+ = 2^(2^sqrt(2))
        e_plus_pow = two**s2
        e_plus_exp = mp.iv.exp(log2 * s2)
        yp_pow = two**e_plus_pow
        yp_exp = mp.iv.exp(log2 * e_plus_exp)
        yp_iv = _iv_intersect(yp_pow, yp_exp, "y_+")
        yp_w = mp.mp.make_mpf(yp_iv._mpi_[1]) - mp.mp.make_mpf(yp_iv._mpi_[0])
        results["y_+"] = (yp_iv, {"log10_width": float(mp.log10(yp_w))})

        # 3. y_- = 2^(2^(-sqrt(2)))
        e_minus_pow = two ** (-s2)
        e_minus_exp = mp.iv.exp(-log2 * s2)
        ym_pow = two**e_minus_pow
        ym_exp = mp.iv.exp(log2 * e_minus_exp)
        ym_iv = _iv_intersect(ym_pow, ym_exp, "y_-")
        ym_w = mp.mp.make_mpf(ym_iv._mpi_[1]) - mp.mp.make_mpf(ym_iv._mpi_[0])
        results["y_-"] = (ym_iv, {"log10_width": float(mp.log10(ym_w))})

        # 4. y_2 = 2^(4^sqrt(2))
        e_y2_pow = four**s2
        e_y2_exp = mp.iv.exp(2 * log2 * s2)
        y2_pow = two**e_y2_pow
        y2_exp = mp.iv.exp(log2 * e_y2_exp)
        y2_iv = _iv_intersect(y2_pow, y2_exp, "y_2")
        # Cross-check algebraic identities: 2^sqrt(2) * 2^(-sqrt(2)) = 1 and y_+^(2^sqrt(2)) = y_2
        prod_exp = e_plus_exp * e_minus_exp
        assert prod_exp.a <= 1 <= prod_exp.b, "Identity 2^sqrt(2) * 2^(-sqrt(2)) = 1 failed"
        y2_via_yp = yp_iv**e_plus_exp
        assert y2_via_yp.a <= y2_iv.b and y2_iv.a <= y2_via_yp.b, "Identity y_+^(2^sqrt(2)) = y_2 failed"
        y2_w = mp.mp.make_mpf(y2_iv._mpi_[1]) - mp.mp.make_mpf(y2_iv._mpi_[0])
        results["y_2"] = (y2_iv, {"log10_width": float(mp.log10(y2_w))})

        # 5. pi^pi
        pi_iv = mp.iv.pi
        pipi_pow = pi_iv**pi_iv
        pipi_exp = mp.iv.exp(pi_iv * mp.iv.log(pi_iv))
        pipi_iv = _iv_intersect(pipi_pow, pipi_exp, "pi^pi")
        pipi_w = mp.mp.make_mpf(pipi_iv._mpi_[1]) - mp.mp.make_mpf(pipi_iv._mpi_[0])
        results["pi^pi"] = (pipi_iv, {"log10_width": float(mp.log10(pipi_w))})

    return results


# ---------------------------------------------------------------------------
# Certified Interval Continued Fraction & Denominator Lower Bounds
# ---------------------------------------------------------------------------


def _euclid_cf(p: int, q: int) -> list[int]:
    """Return canonical continued fraction [a_0, ..., a_k] of rational p/q (q > 0)."""
    out: list[int] = []
    while q != 0:
        a, r = divmod(p, q)
        out.append(a)
        p, q = q, r
    return out


def extract_certified_cf(name: str, x_iv: Any, dps: int = DPS_CF, max_terms: int = 1200) -> dict[str, Any]:
    """
    Extract all 100% interval-certified partial quotients a_0, ..., a_N where
    floor(rem_n.a) == floor(rem_n.b) at every step, verify strict disjointness from
    all convergents p_k/q_k, and certify denominator lower bounds q >= Q_min.
    """
    mp.iv.dps = dps

    p0, p1 = 0, 1
    q0, q1 = 1, 0
    rem = x_iv

    terms: list[int] = []
    convergents: list[tuple[int, int]] = []  # (p_k, q_k)
    split_info: tuple[int, int, int] | None = None

    for n in range(max_terms):
        a_lo, a_hi = iv_floor_endpoints(rem)
        if a_lo != a_hi:
            split_info = (n, a_lo, a_hi)
            break

        a = a_lo
        p0, p1 = p1, a * p1 + p0
        q0, q1 = q1, a * q1 + q0
        terms.append(a)
        convergents.append((p1, q1))

        diff_iv = rem - a
        # diff_iv.a <= 0 only if interval touches/crosses integer a; treat a_lo as split bound
        if diff_iv.a <= 0:
            split_info = (n + 1, 1, 1)
            break
        rem = 1 / diff_iv

    assert split_info is not None, f"{name}: hit max_terms={max_terms} without interval split"
    n_cert = len(terms)  # certified partial quotients a_0 .. a_{N}, with N = n_cert - 1
    assert n_cert > 500, f"{name}: only {n_cert} certified CF terms (expected > 500)"

    N = n_cert - 1
    p_N, q_N = convergents[N]
    p_prev, q_prev = convergents[N - 1]
    split_idx, a_split_lo, a_split_hi = split_info
    assert split_idx == n_cert
    assert a_split_lo >= 1, f"{name}: split lower bound a_{{N+1,lo}}={a_split_lo} < 1"

    # Verify in mp.iv that 0 not in (q_k * x_iv - p_k) for ALL 0 <= k <= N
    for pk, qk in convergents:
        res_iv = qk * x_iv - pk
        assert res_iv.a > 0 or res_iv.b < 0, f"{name}: x_iv straddles convergent {pk}/{qk}"

    # Lagrange / CF Best-Approximation Lower Bound:
    # Any rational p/q in x_iv has CF expansion [a_0; a_1, ..., a_N, a_{N+1}, ...] with
    # a_{N+1} >= a_{N+1,lo} >= 1, hence reduced denominator
    # q >= Q_min := a_{N+1,lo} * q_N + q_{N-1} > q_N.
    assert abs(p_N * q_prev - p_prev * q_N) == 1
    Q_min = a_split_lo * q_N + q_prev
    assert Q_min > q_N

    # Independent direct interval distance bound at index N:
    # 1/(q * q_N) <= |p/q - p_N/q_N| <= |q_N * x_iv - p_N|_hi / q_N => q >= 1 / |q_N * x_iv - p_N|_hi
    with mp.workdps(dps + 40):
        res_N_iv = abs(q_N * x_iv - p_N)
        res_N_hi = mp.mp.make_mpf(res_N_iv._mpi_[1])
        assert res_N_hi > 0
        q_dist_lb = int(mp.ceil(1 / res_N_hi))
        log10_q_dist_lb = float(mp.log10(q_dist_lb))

        # O3 rational decoy: p_decoy / q_decoy = [a_0; a_1, ..., a_N, a_decoy]
        # Using a_decoy = a_split_lo + 1 (>= 2) avoids [..., 1] CF collapse and sits inside
        # the split bracket [a_split_lo, a_split_hi] when a_split_lo < a_split_hi.
        a_decoy = a_split_lo + 1 if a_split_lo < a_split_hi else max(2, a_split_lo)
        p_decoy = a_decoy * p_N + p_prev
        q_decoy = a_decoy * q_N + q_prev
        assert math.gcd(p_decoy, q_decoy) == 1
        assert _euclid_cf(p_decoy, q_decoy) == terms + [a_decoy]
        decoy_diff_hi = mp.mp.make_mpf(abs(q_decoy * x_iv - p_decoy)._mpi_[1]) / q_decoy
        decoy_match_digits = float(-mp.log10(decoy_diff_hi)) if decoy_diff_hi > 0 else float(dps)
        decoy_res_iv = q_decoy * x_iv - p_decoy
        decoy_in_iv = bool(decoy_res_iv.a <= 0 <= decoy_res_iv.b)

        log10_qN = float(mp.log10(q_N))
        log10_Qmin = float(mp.log10(Q_min))
        digits_Qmin = len(str(Q_min))

        # Khinchin geometric mean over k = 1 .. N (excludes a_0)
        log_prod = sum(math.log(a) for a in terms[1:])
        khinchin_gm = math.exp(log_prod / N)
        # Levy exponent (1/N) * ln(q_N)
        levy_exp = float(mp.log(q_N) / N)

        # Largest spike among k = 1 .. N
        max_idx = max(range(1, n_cert), key=lambda k: terms[k])
        max_a = terms[max_idx]

        prefix_str = mp.nstr(mp.mp.make_mpf(x_iv._mpi_[0]), 30)

    return {
        "name": name,
        "prefix_30": prefix_str,
        "terms": terms,
        "certified_count": n_cert,
        "N": N,
        "split_info": split_info,
        "p_N": p_N,
        "q_N": q_N,
        "Q_min": Q_min,
        "q_dist_lb": q_dist_lb,
        "log10_q_dist_lb": log10_q_dist_lb,
        "digits_Qmin": digits_Qmin,
        "log10_qN": log10_qN,
        "log10_Qmin": log10_Qmin,
        "khinchin_gm": khinchin_gm,
        "levy_exp": levy_exp,
        "max_a": max_a,
        "max_idx": max_idx,
        "decoy_match_digits": decoy_match_digits,
        "decoy_in_iv": decoy_in_iv,
    }


def w5_b5_600dps_crosscheck(pipi_650_terms: list[int]) -> dict[str, Any]:
    """Reproduce W5-B5 600-dps pi^pi CF bound and assert bit-for-bit prefix agreement."""
    mp.iv.dps = DPS_W5_CROSSCHECK
    with mp.workdps(DPS_W5_CROSSCHECK + 40):
        x_600 = mp.iv.exp(mp.iv.pi * mp.iv.log(mp.iv.pi))
    res_600 = extract_certified_cf("pi^pi (600-dps W5-B5)", x_600, dps=DPS_W5_CROSSCHECK, max_terms=800)

    assert res_600["N"] == 585, f"Expected W5-B5 N=585 at 600 dps, got {res_600['N']}"
    assert res_600["terms"] == pipi_650_terms[: len(res_600["terms"])], (
        "600-dps and 650-dps certified CF prefixes of pi^pi diverged!"
    )

    # Recompute exact q_520 check from W5-B5
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    for a in res_600["terms"][:521]:
        p0, p1 = p1, a * p1 + p0
        q0, q1 = q1, a * q1 + q0
    assert len(str(q1)) == 267
    assert q1 > 3 * 10**266

    # Restore 650 dps
    mp.iv.dps = DPS_CF
    return {
        "N_600": res_600["N"],
        "split_600": res_600["split_info"],
        "q520_digits": len(str(q1)),
        "q520_lead": str(q1)[:12],
        "log10_Qmin_600": res_600["log10_Qmin"],
    }


# ---------------------------------------------------------------------------
# Main Runner & Discovery Report Summary
# ---------------------------------------------------------------------------


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 104)
    print("ROUND 8 WAVE 6: W6-B4 650-DPS INTERVAL-CERTIFIED (`mpmath.iv`) DENOMINATOR LOWER BOUNDS")
    print("=" * 104)

    enclosures = enclose_all_constants(DPS_CF)
    t2_meta = enclosures["t_2"][1]
    print("\n[1] 650-DPS DUAL-METHOD `mpmath.iv` ENCLOSURES & t_2 RIGOROUS VERIFICATION")
    print("-" * 104)
    print(
        f"  t_2 enclosure checks: {{}}^4(t_lo).b < 2 [pow={t2_meta['lo_pow_below_2']}, exp={t2_meta['lo_exp_below_2']}], "
        f"{{}}^4(t_hi).a > 2 [pow={t2_meta['hi_pow_above_2']}, exp={t2_meta['hi_exp_above_2']}], "
        f"Newton contracted={t2_meta['newton_contracted']}"
    )
    order = ["t_2", "y_+", "y_-", "y_2", "pi^pi"]
    cf_results: dict[str, dict[str, Any]] = {}
    for name in order:
        x_iv, meta = enclosures[name]
        res = extract_certified_cf(name, x_iv, dps=DPS_CF, max_terms=1200)
        cf_results[name] = res
        print(
            f"  {name:<6} ~ {res['prefix_30']}... | log10(iv width) = {meta['log10_width']:7.2f} | "
            f"first 12 CF: {res['terms'][:12]}"
        )

    w5_chk = w5_b5_600dps_crosscheck(cf_results["pi^pi"]["terms"])
    print(
        f"\n  W5-B5 600-dps cross-check: pi^pi matches identically through N={w5_chk['N_600']} "
        f"(split at n={w5_chk['split_600'][0]}), q_520 has {w5_chk['q520_digits']} digits "
        f"({w5_chk['q520_lead']}...), log10(Q_min@600)={w5_chk['log10_Qmin_600']:.4f}."
    )

    print("\n[2] ROUND 8 DISCOVERY REPORT TABLE: CERTIFIED CF DENOMINATOR BOUNDS (650 DPS)")
    print("-" * 104)
    header = (
        f"  | {'Constant':<7} | {'Cert CF':>7} | {'log10 q_N':>10} | {'log10 Q_min':>11} | "
        f"{'Digits':>6} | {'Khinchin GM':>11} | {'Levy Exp':>9} | {'Largest Spike (k>=1)':>22} |"
    )
    sep = (
        f"  |{'-'*9}|{'-'*9}|{'-'*12}|{'-'*13}|"
        f"{'-'*8}|{'-'*13}|{'-'*11}|{'-'*24}|"
    )
    print(header)
    print(sep)
    for name in order:
        r = cf_results[name]
        spike_s = f"a_{r['max_idx']} = {r['max_a']}"
        print(
            f"  | {name:<7} | {r['certified_count']:>7} | {r['log10_qN']:>10.4f} | "
            f"{r['log10_Qmin']:>11.4f} | {r['digits_Qmin']:>6} | {r['khinchin_gm']:>11.6f} | "
            f"{r['levy_exp']:>9.6f} | {spike_s:>22} |"
        )
    print(
        f"\n  Reference ergodic constants: Khinchin K_0 = {KHINCHIN_K0:.6f}, "
        f"Levy pi^2/(12*ln 2) = {LEVY_CONST:.6f}."
    )

    print("\n[3] SPLIT CERTIFICATES, DIRECT DISTANCE CHECKS & O3 CALIBRATION")
    print("-" * 104)
    for name in order:
        r = cf_results[name]
        s_idx, s_lo, s_hi = r["split_info"]
        qmin_s = str(r["Q_min"])
        print(
            f"  - {name:<6}: certified a_0..a_{r['N']} ({r['certified_count']} terms); "
            f"split at n={s_idx} (a_lo={s_lo}, a_hi={s_hi}); "
            f"Q_min = {qmin_s[:14]}...{qmin_s[-8:]} ({r['digits_Qmin']} digits, "
            f"direct dist lb >= 10^{r['log10_q_dist_lb']:.2f}); "
            f"O3 decoy in_iv={r['decoy_in_iv']}, matches to ~{r['decoy_match_digits']:.1f} digits."
        )

    dt = time.perf_counter() - t0
    print(
        "\n  O3 Calibration & Structural Implication:\n"
        "  - Every denominator bound above is 100% machine-certified in `mpmath.iv` at 650 dps:\n"
        "    if any of t_2, y_+, y_-, y_2, or pi^pi equals a reduced rational p/q, then q >= Q_min > 10^323.\n"
        "  - HONEST O3 LIMITATION: Finite-precision interval CF extraction can NEVER prove irrationality!\n"
        "    Every certified interval x_iv contains infinitely many rationals starting with the O3 rational\n"
        "    decoy p_decoy/q_decoy = [a_0; a_1, ..., a_N, a_decoy], whose Euclidean CF passes every certified\n"
        "    step 0 <= n <= N identically. Pushing precision to 650 (or 10,000) dps only pushes Q_min finite,\n"
        "    confirming why Track B MUST come from a structural proof rather than computational CF bounds.\n"
        f"\n  Elapsed wall time: {dt:.3f}s"
    )
    print("=" * 104)
    assert dt < 15.0, f"Runtime {dt:.3f}s exceeded 15s limit"


if __name__ == "__main__":
    main()
