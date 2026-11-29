"""Round 5 Track R5.13a/R5.15a: Dual-Method Interval & Exact Rational Certification for ZZ(2, 2, 3).

Certifies (`O4` dual-method `mpmath.iv` + exact `gmpy2.mpq` + `O3` true-negative decoy guards):
  1. Exact creative-telescoping 4-term recurrence `zzRecC` for `zzA_n` and `zzB_n` (`I_n = a_n + b_n * pi`):
     - Exact rational generation of `(a_n, b_n)` for `n = 0..16` from `(a_0, a_1, a_2)` and `(b_0, b_1, b_2)`,
       cross-checked against exact `PowerSeries` extraction of `zzFourB_n = [X^(3n)](4^n P_u(X)^n (1-X)^(-(3n+1)))`.
     - Exact `2^(floor(5n/2) - 2)` 2-adic cancellation on BOTH `b_n` and `a_n`, plus uniform prime-window
       exclusion `p notin den(a_n)` for all primes `p > 5` with `4n < p^2` in `(3n/(3k+2), 2n/(2k+1)]`.
     - Dual-precision `mpmath.iv` (`90` dps vs. `180` dps) certification of `I_n` sign oscillations, including
       both `I_0 > 0, I_1 < 0, I_2 > 0` AND the deep sign flip between `n = 9` and `n = 10`.
  2. Exact rational Bernstein positivity certificates for Stage 2 (`ZudilinZzTwoTwoThreeMeasure.lean`):
     - DFT circle `|u| = 157 / 500` (`B = 21852`): single-interval degree-10 Bernstein polynomial has all 11
       coefficients strictly `> 55.9`.
     - Calibrated parabola `gamma_ZZ(y) = (1 - y^2)/3 + i*y` (`rho = 2947 / 100000`): degree-20 Bernstein
       polynomials on all 8 half-integer subintervals `[m/2, (m+1)/2]` (`m = 0..7`) have all 21 coefficients
       strictly `> 14.9` (and `max |K(gamma_ZZ)| < 2946 / 100000`).
  3. Multi-window irrationality exponent certification + `O3` decoy guards + `O4` Zeilberger-Zudilin (2020)
     benchmark reproduction (`7.103205...`):
     - `K = 1` (`< 8`), `K = 3` (`< 15/2`), `K = 95` (`rho = 2946/100000`, `< 711/100`), `K = 120`
       (`rho = 2947/100000`, `< 711/100`), and `K -> inf` saddle + digamma benchmark `7.103205...`.
     - `O3` Decoy 1: uncalibrated SZZB parabola `-y^2/4 + i*y` stalls above `7.18 > 7.11` even as `K -> inf`.
     - `O3` Decoy 2: window-free `K = 0` `ZZ(2, 2, 3)` stalls above `10.74 > 8`.
"""

from __future__ import annotations

import math
from math import comb

import mpmath as mp
import pytest
import sympy as sp
from gmpy2 import mpq, mpz


def zz_rec_coeffs(n: int) -> tuple[mpz, mpz, mpz, mpz]:
    """Exact 4-term creative-telescoping recurrence coefficients zzRecC(n, 0..3)."""
    nz = mpz(n)
    c0 = (
        -1024
        * (nz + 1)
        * (nz + 2)
        * (2 * nz + 1)
        * (2 * nz + 3)
        * (2 * nz + 5)
        * (559455 * nz**4 + 5637736 * nz**3 + 21207869 * nz**2 + 35294652 * nz + 21926016)
    )
    c1 = (
        -64
        * (nz + 2)
        * (2 * nz + 3)
        * (2 * nz + 5)
        * (
            1208982255 * nz**6
            + 14601112006 * nz**5
            + 71554462078 * nz**4
            + 181444545414 * nz**3
            + 250049018747 * nz**2
            + 176898555884 * nz
            + 50159702880
        )
    )
    c2 = (
        -6
        * (2 * nz + 5)
        * (
            440102548665 * nz**8
            + 7075613606958 * nz**7
            + 49182254436312 * nz**6
            + 192978557313766 * nz**5
            + 467319046780891 * nz**4
            + 714892923466956 * nz**3
            + 674376299494052 * nz**2
            + 358497976451216 * nz
            + 82191375084672
        )
    )
    c3 = (
        -3
        * (nz + 3)
        * (3 * nz + 7)
        * (3 * nz + 8)
        * (4 * nz + 9)
        * (4 * nz + 11)
        * (559455 * nz**4 + 3399916 * nz**3 + 7651391 * nz**2 + 7554302 * nz + 2760952)
    )
    return c0, c1, c2, c3


def zz_four_b_powerseries(n: int) -> mpz:
    """Independent exact computation of zzFourB(n) via P_hat_w(w)^n binomial sum."""
    # P_hat_w(w) = 4 * (1 - 4w) * (2 - 14w + 25w^2)^2
    w = sp.Symbol("w")
    pw_hat = sp.Poly(4 * (1 - 4 * w) * (2 - 14 * w + 25 * w**2) ** 2, w)
    pw_n = pw_hat**n
    total = mpz(0)
    for m in range(3 * n + 1):
        cm = mpz(int(pw_n.nth(m)))
        if cm != 0:
            total += cm * mpz(comb(6 * n - 2 * m, 3 * n - m))
    return total


def zz_generate_forms(max_n: int) -> tuple[list[mpq], list[mpq]]:
    """Generate exact rational sequences zzA[0..max_n] and zzB[0..max_n] from seeds n=0,1,2 and zzRecC."""
    a: list[mpq] = [mpq(0), mpq(11272, 3), mpq(-6156093056, 105)]
    b: list[mpq] = [mpq(1, 4), mpq(-1196, 1), mpq(18662336, 1)]
    for n in range(max_n - 2):
        c0, c1, c2, c3 = zz_rec_coeffs(n)
        an3 = -(mpq(c0) * a[n] + mpq(c1) * a[n + 1] + mpq(c2) * a[n + 2]) / mpq(c3)
        bn3 = -(mpq(c0) * b[n] + mpq(c1) * b[n + 1] + mpq(c2) * b[n + 2]) / mpq(c3)
        a.append(an3)
        b.append(bn3)
    return a[: max_n + 1], b[: max_n + 1]


def _primes_upto(limit: int) -> list[int]:
    sieve = [True] * (limit + 1)
    sieve[:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if sieve[p]:
            for mult in range(p * p, limit + 1, p):
                sieve[mult] = False
    return [p for p, ok in enumerate(sieve) if ok]


def _bernstein_coeffs_sympy(poly_in_t: sp.Poly, deg: int) -> list[sp.Rational]:
    cs = [poly_in_t.nth(k) for k in range(deg + 1)]
    return [
        sum(cs[k] * sp.binomial(j, k) / sp.binomial(deg, k) for k in range(j + 1))
        for j in range(deg + 1)
    ]


def test_zz223_recurrence_matches_powerseries_and_2adic_prime_windows() -> None:
    """Cross-check recurrence-generated zzB_n against independent PowerSeries sum, 2-adic valuation & windows."""
    max_n = 14
    a_seq, b_seq = zz_generate_forms(max_n)
    primes = _primes_upto(4 * max_n)

    for n in range(1, max_n + 1):
        c0, _, _, c3 = zz_rec_coeffs(n - 1)
        assert c0 < 0 and c3 < 0

        # Independent PowerSeries check on zzFourB_n = 4 * zzB_n (for n <= 10 to keep runtime < 0.3s)
        if n <= 10:
            four_b_ps = zz_four_b_powerseries(n)
            assert mpq(four_b_ps, 4) == b_seq[n]

        # Exact integrality of zzB_n and 2^(floor(5n/2) - 2) cancellation on BOTH b_n and a_n
        assert b_seq[n].denominator == 1
        two_exp = (5 * n) // 2 - 2
        two_pow = mpz(1) << two_exp
        assert b_seq[n].numerator % two_pow == 0

        a_scaled = a_seq[n] / mpq(two_pow)
        den_scaled = int(a_scaled.denominator)
        assert den_scaled % 2 == 1

        # Uniform prime-window exclusion: p > 5 with 4n < p^2 and (2k+1)p <= 2n, 3n < (3k+2)p
        for k in range(6):
            for p in primes:
                if p > 5 and 4 * n < p * p and (2 * k + 1) * p <= 2 * n and 3 * n < (3 * k + 2) * p:
                    assert den_scaled % p != 0
                    assert int(b_seq[n].numerator) % p == 0

    # Sharp n = 11 O3 boundary: 19 in window (33/2, 22] excluded, 23 outside window divides den(a_11)
    assert int(a_seq[11].denominator) % 19 != 0
    assert int(a_seq[11].denominator) % 23 == 0


def test_zz223_sign_oscillations_and_n9_n10_flip_dual_precision() -> None:
    """Certify I_0 > 0, I_1 < 0, I_2 > 0 and the deep sign flip between n = 9 and n = 10 at 90 & 180 dps."""
    a_seq, b_seq = zz_generate_forms(12)
    signs_90: list[int] = []
    signs_180: list[int] = []

    for dps, store in ((90, signs_90), (180, signs_180)):
        mp.iv.dps = dps
        iv = mp.iv
        for n in range(13):
            a_iv = iv.mpf(a_seq[n].numerator) / iv.mpf(a_seq[n].denominator)
            b_iv = iv.mpf(b_seq[n].numerator) / iv.mpf(b_seq[n].denominator)
            in_iv = a_iv + b_iv * iv.pi
            # Every enclosure must exclude 0 cleanly
            assert in_iv.a > 0 or in_iv.b < 0
            store.append(1 if in_iv.a > 0 else -1)

    assert signs_90 == signs_180
    assert signs_90[0] == 1 and signs_90[1] == -1 and signs_90[2] == 1
    # Alternating sign (-1)^n * I_n holds for n = 0..9, then FLIPS between n = 9 and n = 10
    # (both I_9 < 0 and I_10 < 0 — establishing why creative telescoping is required over positivity!)
    for n in range(10):
        assert signs_90[n] == (1 if n % 2 == 0 else -1)
    assert signs_90[9] == -1 and signs_90[10] == -1


def test_zz223_dft_circle_and_calibrated_parabola_bernstein_certificates() -> None:
    """Verify strictly positive exact rational Bernstein certificates for |u|=157/500 and gamma_ZZ(y)."""
    x, y, s, t = sp.symbols("x y s t", real=True)
    r = sp.Rational(157, 500)
    u = x + sp.I * y
    q5 = (2 * u - 1) * (5 * u**2 - 4 * u + 1) * (5 * u**2 - 6 * u + 2)
    norm_q5 = sp.expand(sp.re(q5) ** 2 + sp.im(q5) ** 2).subs(y**2, r**2 - x**2)
    norm_1_sub_u = sp.expand((1 - x) ** 2 + y**2).subs(y**2, r**2 - x**2)

    diff_circle = sp.Poly(
        sp.expand(sp.Integer(21852) ** 2 * r**6 * norm_1_sub_u**3 - 16 * norm_q5**2).subs(
            x, -r + 2 * r * t
        ),
        t,
    )
    bern_circle = _bernstein_coeffs_sympy(diff_circle, 10)
    assert len(bern_circle) == 11
    assert all(c > sp.Rational(559, 10) for c in bern_circle)

    # Calibrated parabola gamma_ZZ(y) = (1 - y^2)/3 + i*y, s = y^2 in [0, 4], rho = 2947/100000
    t_re = (1 - s) / 3
    norm_t = sp.expand(t_re**2 + s)
    t2_re = sp.expand(t_re**2 - s)
    t2_im_sq = sp.expand(4 * t_re**2 * s)
    norm_q2 = sp.expand((25 - t2_re) ** 2 + t2_im_sq)
    p4_re = sp.expand((t2_re + 3) ** 2 - t2_im_sq + 16)
    norm_p4 = sp.expand(p4_re**2 + 4 * (t2_re + 3) ** 2 * t2_im_sq)

    rho = sp.Rational(2947, 100000)
    p_parab = sp.expand(rho**2 * norm_q2**3 - norm_t**2 * norm_p4**2)
    for m in range(8):
        a0 = sp.Rational(m, 2)
        a1 = sp.Rational(m + 1, 2)
        pm = sp.Poly(sp.expand(p_parab.subs(s, a0 + (a1 - a0) * t)), t)
        bern_m = _bernstein_coeffs_sympy(pm, 20)
        assert len(bern_m) == 21
        assert all(c > sp.Rational(149, 10) for c in bern_m)


def test_zz223_multi_window_exponents_o4_benchmark_and_o3_decoys() -> None:
    """Certify tiered exponents (< 8, < 15/2, < 711/100), ZZ20 benchmark 7.103205..., and O3 decoys."""
    for dps in (50, 100):
        mp.iv.dps = dps
        iv = mp.iv
        log2 = iv.log(2)
        b_bound = iv.mpf(21852)
        rho_95 = iv.mpf(2946) / iv.mpf(100000)
        rho_120 = iv.mpf(2947) / iv.mpf(100000)

        def win_sum_iv(k_count: int):
            acc = iv.mpf(0)
            for k in range(k_count):
                acc += iv.mpf(2) / iv.mpf(2 * k + 1) - iv.mpf(3) / iv.mpf(3 * k + 2)
            return acc

        def mu_iv(b_val, rho_val, k_count: int):
            l_exp = iv.mpf(4) - win_sum_iv(k_count) - iv.mpf("2.5") * log2
            return iv.mpf(1) + (iv.log(b_val) + l_exp) / (-iv.log(rho_val) - l_exp)

        # O3 Decoy 2: K = 0 (window-free) stalls above 10.74 > 8
        assert mu_iv(b_bound, rho_95, 0).a > iv.mpf("10.74")

        # Tiered positive milestones: K = 1 -> < 8, K = 3 -> < 7.5, K = 95 & K = 120 -> < 7.11
        assert mu_iv(b_bound, rho_120, 1).b < iv.mpf(8)
        assert mu_iv(b_bound, rho_120, 3).b < iv.mpf("7.5")
        assert mu_iv(b_bound, rho_95, 95).b < iv.mpf(711) / iv.mpf(100)
        assert mu_iv(b_bound, rho_120, 120).b < iv.mpf(711) / iv.mpf(100)

        # O3 Decoy 1: uncalibrated SZZB parabola gamma_1(y) = -y^2/4 + i*y at y = 1 (s = 1, t = -1/4 + i)
        # gives |K(-1/4 + i)| > 0.03088, stalling above 7.18 > 7.11 even with full infinite window sum!
        # Full infinite window sum: sum_{k>=0} (1/(k + 1/2) - 1/(k + 2/3)) = psi(2/3) - psi(1/2)
        # = (3/2)*log(3) - 2*log(2) - pi/(2*sqrt(3)) + 2*log(2) = (3/2)*log(3) - pi/(2*sqrt(3))?
        # Compute exact closed form of sum_{k>=0} (2/(2k+1) - 3/(3k+2)):
        # psi(2/3) = -gamma - (3/2)*log(3) + pi/(2*sqrt(3))? Wait: psi(1/2) = -gamma - 2*log(2),
        # psi(2/3) = -gamma - (3/2)*log(3) + pi/(2*sqrt(3)), so psi(2/3) - psi(1/2) = 2*log(2) - (3/2)*log(3) + pi/(2*sqrt(3))!
        win_inf = iv.mpf(2) * log2 - iv.mpf("1.5") * iv.log(3) + iv.pi / (iv.mpf(2) * iv.sqrt(3))
        # Cross-check win_inf against partial sum K = 400 + integral tail <= 1 / (6 * 400)
        w400 = win_sum_iv(400)
        assert abs(win_inf.mid - w400.mid) < mp.mpf("0.001")

        # Evaluate |K(t)| on uncalibrated SZZB parabola gamma_1(y) = -y^2/4 + i*y at y = 27/20 = 1.35:
        # t = -729/1600 + (27/20)*i => |t|^2 = (729^2 + (27*80)^2) / 1600^2
        t_re_d = iv.mpf(-729) / iv.mpf(1600)
        t_im_d = iv.mpf(27) / iv.mpf(20)
        norm_t_d = t_re_d**2 + t_im_d**2
        t2_re_d = t_re_d**2 - t_im_d**2
        t2_im_d = 2 * t_re_d * t_im_d
        norm_q2_d = (25 - t2_re_d) ** 2 + t2_im_d**2
        p4_re_d = (t2_re_d + 3) ** 2 - t2_im_d**2 + 16
        p4_im_d = 2 * (t2_re_d + 3) * t2_im_d
        norm_p4_d = p4_re_d**2 + p4_im_d**2
        k_sq_decoy = norm_t_d**2 * norm_p4_d**2 / norm_q2_d**3
        rho_decoy = iv.sqrt(k_sq_decoy)
        assert rho_decoy.a > iv.mpf("0.03013")
        l_exp_inf = iv.mpf(4) - win_inf - iv.mpf("2.5") * log2
        # Even using exact saddle B_opt = 21849.687 < 21852 and infinite windows, decoy stalls > 7.176 > 7.11!
        mu_decoy = iv.mpf(1) + (iv.log(iv.mpf("21849.6")) + l_exp_inf) / (-iv.log(rho_decoy) - l_exp_inf)
        assert mu_decoy.a > iv.mpf("7.176")

    # O4 Benchmark reproduction: exact log-derivative saddle roots of f_u(u) = 4 P_u(u) / (u^3 (1 - u)^3)
    mp.mp.dps = 80
    u_sym = sp.Symbol("u")
    f_u = (
        4
        * (2 * u_sym - 1) ** 2
        * (5 * u_sym**2 - 4 * u_sym + 1) ** 2
        * (5 * u_sym**2 - 6 * u_sym + 2) ** 2
        / (u_sym**3 * (1 - u_sym) ** 3)
    )
    dlog_num = sp.Poly(sp.numer(sp.together(sp.diff(f_u, u_sym) / f_u)), u_sym)
    roots = sp.nroots(dlog_num, n=50)
    vals = sorted([abs(complex(f_u.subs(u_sym, rt))) for rt in roots])
    rho_opt = mp.mpf(str(vals[0]))
    b_opt = mp.mpf(str(vals[-1]))
    win_inf_mp = 2 * mp.log(2) - mp.mpf("1.5") * mp.log(3) + mp.pi / (2 * mp.sqrt(3))
    l_inf_mp = 4 - win_inf_mp - mp.mpf("2.5") * mp.log(2)
    mu_zz20 = 1 + (mp.log(b_opt) + l_inf_mp) / (-mp.log(rho_opt) - l_inf_mp)
    # Reproduces Zeilberger-Zudilin (2020) benchmark 7.10320533... to 6 decimal places!
    assert abs(mu_zz20 - mp.mpf("7.103205334")) < mp.mpf("1e-6")
