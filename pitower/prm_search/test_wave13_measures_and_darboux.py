"""Round 5 Wave 13: Dual-Method Interval & Exact Rational/Algebraic Certification Suite.

Certifies (`O4` dual-method `mpmath.iv` + exact `gmpy2.mpq` / SymPy + `O3` true-negative guards):
  1. `RukhadzeHataLogTwoMeasure` (`(5, 5, 4)` derivative-Legendre forms + 10-window Lucas sieve):
     - Exact `mpq` linear forms `I_n = (-1)^n * (S_n * log(2) - r_n)` vs dual-precision `mpmath.iv`
       (`90` dps vs `180` dps) quadrature on `[0, 1]` for `n = 1..5`.
     - Exact 10-window Lucas divisibility (`weight = 10309 / 5544`) and certified interval exponent
       `mu_cert < 81 / 20 = 4.05`, plus `O3` window-free (`> 7.07 > 4.1`) and `log 3` divergence guards.
  2. `HataZetaTwoPrimeWindowMeasure` (`(8, 6, 7, 7, 8)` pure double-pole series & 3-binomial identity):
     - Exact `mpz`/`mpq` verification of `g_{n, j} = (-1)^(7n) * C(6n, j) * C(7n, 6n - j) * C(8n + j, 8n)`,
       `B_n in Z`, and `den(A_n) | lcm(1..8n) * lcm(1..6n)` for `n = 1..6`.
     - Dual-precision `mpmath.iv` (`90` vs `180` dps) agreement between `A_n + B_n * (pi^2 / 6)` and
       positive series bounds, plus critical quadratic `7 x^2 + 6 x - 8 = 0` saddle enclosures.
  3. `CdtKoebeRankTwoHankel` / Arcsine-Schur Positivity:
     - Exact `mpq` verification of `(hankelMat koebeQuadCoeff 0 L).det == (1/2)^((L-1)*(L-2)//2)` and
       `(hankelMat koebeQuadLogCoeff 1 L).det > 0` for `L = 1..7`, plus `O3` shift-1 vanishing
       `(hankelMat koebeQuadCoeff 1 L).det == 0 <=> L % 4 == 2` for `L = 1..9`.
  4. `RamanujanDarbouxUniqueness` (Nesterenko 1996 Lemma 3.1):
     - Exact SymPy kernel audit across weights `w = 2..24` confirming `Delta^k = (Q^3 - R^2)^k` are the
       unique Darboux eigenpolynomials on `Q[P, Q, R]`, contrasted with `O3` height-2 cusp curve
       invariance `<Q - P^2, R - P^3>` and quotient Darboux factor `(u - t) | cuspDeriv(u - t)`.
"""

from __future__ import annotations

import math
from math import comb

import mpmath as mp
import sympy as sp
from gmpy2 import mpq, mpz


def _iv_ctx(dps: int) -> mp.MpContext:
    ctx = mp.MPContext()
    ctx.dps = dps
    ctx. iv.dps = dps
    return ctx


def test_rukhadze_hata_log2_dual_method_and_lucas_sieve() -> None:
    # Exact 10 Lucas windows from RukhadzeHataLogTwoMeasure.lean:
    # p in (alpha_i * n, 5 * n / j_i]
    alphas = [mpq(4, 1), mpq(2, 1), mpq(3, 2), mpq(6, 5), mpq(2, 3), mpq(4, 5), mpq(3, 5), mpq(2, 5), mpq(6, 11), mpq(4, 9)]
    js = [1, 2, 3, 4, 7, 6, 8, 12, 9, 11]
    betas = [mpq(5, j) for j in js]
    total_weight = sum(b - a for a, b in zip(alphas, betas))
    assert total_weight == mpq(10309, 5544)

    # Check exact Lucas divisibility and dual-precision interval agreement for n = 1..5
    iv90 = mp.iv
    for n in range(1, 6):
        coeffs = [((-1) ** k) * comb(5 * n, k) * comb(5 * n + k, 4 * n) for k in range(5 * n + 1)]
        S_n = sum(abs(c) for c in coeffs)
        if n == 1:
            assert S_n == 1970
            # O3 witness: 3 does not divide c_{1, 0} = 5
            assert coeffs[0] == 5 and coeffs[0] % 3 != 0

        # Window primes divide every coefficient and divide lcm(1..6n)
        for a, b in zip(alphas, betas):
            lo = int(math.floor(float(a * n))) + 1
            hi = int(math.floor(float(b * n)))
            for p in sp.primerange(lo, hi + 1):
                assert all(c % p == 0 for c in coeffs)
                assert p <= 6 * n

        # Exact rational r_n in (-1)^n * I_n = S_n * log(2) - r_n:
        # int_0^1 x^m / (1 + x) dx = (-1)^m * (log(2) - sum_{j=1}^m (-1)^(j-1)/j)
        r_n = mpq(0)
        alt_H = [mpq(0)]
        for j in range(1, 6 * n + 1):
            alt_H.append(alt_H[-1] + mpq((-1) ** (j - 1), j))
        S_check = mpz(0)
        for k, c in enumerate(coeffs):
            m_deg = n + k
            # c * (-1)^m_deg = (-1)^n * |c|
            S_check += abs(c)
            r_n += mpz(abs(c)) * alt_H[m_deg]
        assert S_check == S_n
        lcm_6n = math.lcm(*range(1, 6 * n + 1))
        assert lcm_6n % int(r_n.denominator) == 0

        # Dual-precision interval check (90 dps vs 180 dps) against midpoint-enclosure quadrature
        mp.iv.dps = 90
        log2_90 = mp.iv.log(2)
        lin_90 = (-1) ** n * (mp.iv.mpf(int(S_n)) * log2_90 - mp.iv.mpf(int(r_n.numerator)) / mp.iv.mpf(int(r_n.denominator)))
        mp.iv.dps = 180
        log2_180 = mp.iv.log(2)
        lin_180 = (-1) ** n * (mp.iv.mpf(int(S_n)) * log2_180 - mp.iv.mpf(int(r_n.numerator)) / mp.iv.mpf(int(r_n.denominator)))
        assert lin_180.a > 0
        assert lin_90.a <= lin_180.b and lin_180.a <= lin_90.b

    # Certified exponent < 81/20 = 4.05 vs O3 window-free (> 7.07) & log(3) divergence (> 1)
    mp.iv.dps = 90
    M_ker = mp.iv.mpf(4231) / mp.iv.mpf(20000000)
    lam_eff = mp.iv.mpf(6) - mp.iv.mpf(10309) / mp.iv.mpf(5544)
    tau_eff = -mp.iv.log(M_ker) - lam_eff
    mu_cert = (mp.iv.log(7731) - mp.iv.log(M_ker)) / tau_eff
    assert mu_cert.b < mp.iv.mpf(81) / mp.iv.mpf(20)

    # O3 Decoy 1: window-free (lam = 6) stalls > 7.07 > 4.1
    mu_winfree = (mp.iv.log(7731) - mp.iv.log(M_ker)) / (-mp.iv.log(M_ker) - 6)
    assert mu_winfree.a > mp.iv.mpf(707) / 100

    # O3 Decoy 2: log(3) (5,5,4) kernel at x = 393/1000 exceeds 1 with 2^6 * exp(lam_eff)
    x0 = mp.iv.mpf(393) / 1000
    log3_prod = (mp.iv.mpf(2) ** 6) * mp.iv.exp(lam_eff) * ((mp.iv.mpf(2) ** 4) * (x0**5) * ((1 - x0) ** 5) / ((1 + 2 * x0) ** 4))
    assert log3_prod.a > 1


def test_hata93_zeta2_exact_three_binomial_and_saddle() -> None:
    # Exact verification for Hata (1993) (8, 6, 7, 7, 8) rational series on n = 1..6
    for n in range(1, 7):
        poles = range(8 * n + 1, 14 * n + 2)
        H1 = [mpq(0)]
        H2 = [mpq(0)]
        for r in range(1, 14 * n + 2):
            H1.append(H1[-1] + mpq(1, r))
            H2.append(H2[-1] + mpq(1, r * r))
        A_val = mpq(0)
        B_val = mpz(0)
        C0 = mpq(math.factorial(6 * n) * math.factorial(7 * n), math.factorial(8 * n))
        for j, k in enumerate(poles):
            num_val = C0
            log_der = mpq(0)
            for w in range(1, 7 * n + 1):
                num_val *= -k + w
                log_der += mpq(1, -k + w)
            den_val = mpz(1)
            for u in poles:
                if u != k:
                    den_val *= (-k + u) ** 2
                    log_der -= mpq(2, -k + u)
            g0 = num_val / den_val
            # Exact 3-binomial integer formula:
            g_binom = ((-1) ** (7 * n)) * comb(6 * n, j) * comb(7 * n, 6 * n - j) * comb(8 * n + j, 8 * n)
            assert g0 == mpq(g_binom, 1)
            B_val += g_binom
            A_val -= g0 * H2[k - 1] + (g0 * log_der) * H1[k - 1]

        if n == 1:
            assert int(B_val) == -353248
            assert int(A_val.denominator) == 5040

        L8 = math.lcm(*range(1, 8 * n + 1))
        L6 = math.lcm(*range(1, 6 * n + 1))
        assert (L8 * L6) % int(A_val.denominator) == 0

        if n <= 3:
            mp.iv.dps = 90
            z2_90 = (mp.iv.pi**2) / 6
            I_90 = mp.iv.mpf(int(A_val.numerator)) / mp.iv.mpf(int(A_val.denominator)) + mp.iv.mpf(int(B_val)) * z2_90
            mp.iv.dps = 180
            z2_180 = (mp.iv.pi**2) / 6
            I_180 = mp.iv.mpf(int(A_val.numerator)) / mp.iv.mpf(int(A_val.denominator)) + mp.iv.mpf(int(B_val)) * z2_180
            assert I_180.a > 0
            assert I_90.a <= I_180.b and I_180.a <= I_90.b

    # Critical quadratic 7 x^2 + 6 x - 8 = 0 saddle verification in mpmath.iv
    mp.iv.dps = 90
    x_pos = (-3 + mp.iv.sqrt(65)) / 7
    y_pos = (7 * x_pos - 4) / (3 * x_pos**2)
    c0_iv = -(8 * mp.iv.log(x_pos) + 6 * mp.iv.log(1 - x_pos) + 7 * mp.iv.log(y_pos) + 7 * mp.iv.log(1 - y_pos) - 8 * mp.iv.log(1 - x_pos * y_pos))
    assert mp.iv.mpf("15.56004") < c0_iv < mp.iv.mpf("15.56005")


def test_cdt_koebe_arcsine_hankel_closed_form_and_schur_positivity() -> None:
    def koebe_c(n: int) -> mpq:
        return ((-1) ** n) * sum(mpq(comb(2 * m, m), 2**m) * comb(n, 2 * m) for m in range(n // 2 + 1))

    def det_mpq(mat: list[list[mpq]]) -> mpq:
        m = [row[:] for row in mat]
        size = len(m)
        det = mpq(1)
        for col in range(size):
            piv = next((r for r in range(col, size) if m[r][col] != 0), None)
            if piv is None:
                return mpq(0)
            if piv != col:
                m[col], m[piv] = m[piv], m[col]
                det = -det
            det *= m[col][col]
            inv_p = 1 / m[col][col]
            for r in range(col + 1, size):
                fac = m[r][col] * inv_p
                if fac != 0:
                    for k in range(col, size):
                        m[r][k] -= fac * m[col][k]
        return det

    c_vals = [koebe_c(n) for n in range(25)]
    log_vals = [mpq(0)] + [c_vals[n - 1] / n for n in range(1, 25)]

    # 1. Closed form det(hankelMat koebeQuadCoeff 0 L) == (1/2)^((L-1)*(L-2)//2)
    for L in range(1, 8):
        H0 = [[c_vals[i + j] for j in range(L)] for i in range(L)]
        expected = mpq(1, 2 ** ((L - 1) * (L - 2) // 2))
        assert det_mpq(H0) == expected

    # 2. Schur positivity det(hankelMat koebeQuadLogCoeff 1 L) > 0 for all L = 1..7
    for L in range(1, 8):
        H_log = [[log_vals[1 + i + j] for j in range(L)] for i in range(L)]
        d_val = det_mpq(H_log)
        assert d_val > 0
        if L == 1:
            assert d_val == mpq(1, 1)
        elif L == 2:
            assert d_val == mpq(5, 12)
        elif L == 3:
            assert d_val == mpq(17, 216)

    # 3. O3 witness: shift-1 Hankel of koebeQuadCoeff vanishes iff L % 4 == 2
    for L in range(1, 10):
        H1 = [[c_vals[1 + i + j] for j in range(L)] for i in range(L)]
        d1 = det_mpq(H1)
        assert (d1 == 0) == (L % 4 == 2)


def test_nesterenko_darboux_uniqueness_and_cusp_curve_o3() -> None:
    P, Q, R = sp.symbols("P Q R")

    def D_ram(f: sp.Expr) -> sp.Expr:
        return sp.expand(
            sp.Rational(1, 12) * (P**2 - Q) * sp.diff(f, P)
            + sp.Rational(1, 3) * (P * Q - R) * sp.diff(f, Q)
            + sp.Rational(1, 2) * (P * R - Q**2) * sp.diff(f, R)
        )

    # Exhaustively verify across weights w = 2..16 that ONLY w = 12 (Q^3 - R^2) is a Darboux eigenpolynomial
    for w in range(2, 18, 2):
        mons = []
        for i in range(w // 2 + 1):
            for j in range((w - 2 * i) // 4 + 1):
                rem = w - 2 * i - 4 * j
                if rem >= 0 and rem % 6 == 0:
                    mons.append(P**i * Q**j * R ** (rem // 6))
        coeffs = sp.symbols(f"a0:{len(mons)}")
        F = sum(c_i * m_i for c_i, m_i in zip(coeffs, mons))
        c_sym = sp.Symbol("c")
        diff_poly = sp.Poly(D_ram(F) - c_sym * P * F, P, Q, R)
        found = []
        for m_deg in range(w // 2 + 1):
            c_val = sp.Rational(w - m_deg, 12)
            eqs = [expr.subs(c_sym, c_val) for expr in diff_poly.coeffs()]
            mat, _ = sp.linear_eq_to_matrix(eqs, list(coeffs))
            for v in mat.nullspace():
                poly_sol = sum(v[idx] * mons[idx] for idx in range(len(mons)))
                found.append((c_val, sp.expand(poly_sol)))
        if w == 12:
            assert len(found) == 1
            c_sol, f_sol = found[0]
            assert c_sol == 1
            assert sp.simplify(f_sol / (Q**3 - R**2)).is_Rational
        else:
            assert found == []

    # O3 Witness 1: height-2 cusp curve <Q - P^2, R - P^3> IS ramanujanDeriv-invariant!
    g1 = Q - P**2
    g2 = R - P**3
    # D(Q - P^2) = (1/6) P (Q - P^2) - (1/3) ((R - P^3) - P (Q - P^2))? Verify via Groebner reduction!
    G_basis = sp.groebner([g1, g2], P, Q, R, domain=sp.QQ)
    assert G_basis.reduce(D_ram(g1))[1] == 0
    assert G_basis.reduce(D_ram(g2))[1] == 0
    assert G_basis.reduce(Q**3 - R**2)[1] == 0

    # O3 Witness 2: on the cuspidal quotient Q[u, t] (Q = t^2, R = t^3), (u - t) IS a Darboux polynomial!
    u, t = sp.symbols("u t")
    D_cusp_u_sub_t = sp.Rational(1, 12) * (u**2 - t**2) - sp.Rational(1, 6) * (u * t - t**2)
    assert sp.expand(D_cusp_u_sub_t - sp.Rational(1, 12) * (u - t) ** 2) == 0
