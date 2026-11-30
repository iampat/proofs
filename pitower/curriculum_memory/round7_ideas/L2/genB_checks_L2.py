"""Round 7 Generation B (Lens L2) audit and resurrection control script.

Run with:
  /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python \
    pitower/curriculum_memory/round7_ideas/L2/genB_checks_L2.py
"""
from fractions import Fraction
import math
import gmpy2
import mpmath as mp
from mpmath import (
    mpf, mpc, iv, pi, log, log10, exp, sqrt, floor, nint, fabs,
    besseli, zeta, gamma, cos, findroot,
)
import sympy as sp

mp.mp.dps = 120


def tet(x, h):
    y = mpf(1)
    for _ in range(h):
        y = x ** y
    return y


def dist_int(x):
    return fabs(x - nint(x))


def j_of_q(q, terms=3000):
    E4 = mpf(1)
    E6 = mpf(1)
    qn = mpf(1)
    tol = mpf(10) ** (-mp.mp.dps - 10)
    for n in range(1, terms):
        qn *= q
        if fabs(qn) < tol:
            break
        E4 += 240 * n**3 * qn / (1 - qn)
        E6 -= 504 * n**5 * qn / (1 - qn)
    return 1728 * E4**3 / (E4**3 - E6**2)


def T_2B_of_q(q, terms=3000):
    """Hauptmodul for Gamma_0(2): (eta(tau)/eta(2*tau))^24 + 24 = q^-1 + 276q - 2048q^2 + ..."""
    prod = mpf(1)
    qn = mpf(1)
    tol = mpf(10) ** (-mp.mp.dps - 10)
    for n in range(1, terms):
        qn *= q
        if fabs(qn) < tol:
            break
        prod *= (1 + qn)
    return (1 / q) / (prod ** 24) + 24


def poly_mul(a, b, N):
    res = [Fraction(0)] * N
    for i in range(min(len(a), N)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), N - i)):
            res[i + j] += ai * b[j]
    return res


def poly_inv(a, N):
    res = [Fraction(0)] * N
    res[0] = Fraction(1) / a[0]
    for k in range(1, N):
        s = Fraction(0)
        for j in range(1, min(len(a), k + 1)):
            s += a[j] * res[k - j]
        res[k] = -s / a[0]
    return res


def poly_exp(a, N):
    res = [Fraction(0)] * N
    res[0] = Fraction(1)
    for k in range(1, N):
        s = Fraction(0)
        for j in range(1, min(len(a), k + 1)):
            s += j * a[j] * res[k - j]
        res[k] = s / k
    return res


def poly_compose(f, g, N):
    res = [Fraction(0)] * N
    gpow = [Fraction(0)] * N
    gpow[0] = Fraction(1)
    for k in range(min(len(f), N)):
        fk = f[k]
        if fk != 0:
            for i in range(N):
                res[i] += fk * gpow[i]
        if k + 1 < min(len(f), N):
            gpow = poly_mul(gpow, g, N)
    return res


def poly_revert(f, N):
    g = [Fraction(0)] * N
    g[1] = Fraction(1)
    for deg in range(2, N):
        comp = poly_compose(f, g, deg + 1)
        g[deg] = -comp[deg]
    return g


def laurent_mul(a, b, max_deg):
    res = {}
    for d1, v1 in a.items():
        for d2, v2 in b.items():
            if d1 + d2 <= max_deg:
                res[d1 + d2] = res.get(d1 + d2, 0) + v1 * v2
    return {d: v for d, v in res.items() if v != 0}


def kloosterman(m, n, k):
    s = mpc(0)
    for h in range(1, k + 1):
        if math.gcd(h, k) == 1:
            h_inv = pow(h, -1, k)
            s += exp(2j * pi * (n * h - m * h_inv) / k)
    return s.real


def main():
    PP = pi ** pi
    T3 = tet(pi, 3)
    theta = T3 * log(pi)
    theta_b3 = tet(mpf(3), 3) * log(3)
    theta_t3pi = PP * log(pi)
    theta_t4e = tet(mp.e, 3)

    print("=== G1. AUDIT OF FABLE M4 BERNOULLI DENOMINATOR CLEARING ===")
    for m in [1, 2, 3, 5, 10, 18]:
        B2m = abs(sp.bernoulli(2 * m))
        r_m = sp.Rational(2 ** (2 * m - 1), sp.factorial(2 * m)) * B2m
        p_m, q_m = int(r_m.p), int(r_m.q)
        tail = zeta(2 * m) - 1
        cleared = mpf(q_m) * tail
        lower_bd = (pi / 2) ** (2 * m) / zeta(2 * m)
        assert cleared > lower_bd > 1
        print(
            f"  m={m:2d}: r_m={p_m}/{q_m} | q_m*(zeta(2m)-1)={mp.nstr(cleared, 7)} "
            f"> (pi/2)^(2m)/zeta(2m)={mp.nstr(lower_bd, 7)} > 1"
        )

    print("\n=== G2. SUB-CASE (i) D2': j(+/-1/X), T_2B(+1/X), QUINTIC 1/z(1/X), FABER F_k ===")
    N_MM = 14
    H = [Fraction(0)]
    for k in range(1, 5 * N_MM + 1):
        H.append(H[-1] + Fraction(1, k))
    a_c = [Fraction(math.factorial(5 * n), math.factorial(n) ** 5) for n in range(N_MM)]
    b_c = [Fraction(0)] + [a_c[n] * 5 * (H[5 * n] - H[n]) for n in range(1, N_MM)]
    ratio_c = poly_mul(b_c, poly_inv(a_c, N_MM), N_MM)
    q_of_z = [Fraction(0)] + poly_exp(ratio_c, N_MM)[: N_MM - 1]
    z_of_q = poly_revert(q_of_z, N_MM)
    q_over_z = poly_inv(z_of_q[1:], N_MM - 1)
    assert all(c.denominator == 1 for c in q_over_z)
    mm_coeffs = [c.numerator for c in q_over_z]
    print("  Dwork quintic 1/z(q) coeffs c_{-1..4}:", mm_coeffs[:6])

    def quintic_inv_z(q):
        val = 1 / q + mpf(mm_coeffs[1])
        qk = mpf(1)
        for k in range(2, len(mm_coeffs)):
            qk *= q
            val += mpf(mm_coeffs[k]) * qk
        return val

    for Xtest in [422025, 422026]:
        tail = quintic_inv_z(1 / mpf(Xtest)) - mpf(Xtest) - 770
        print(f"  Quintic tail at X={Xtest}: {mp.nstr(tail, 10)}")

    for Xtest in [200000, 300000]:
        jm = j_of_q(-1 / mpf(Xtest))
        rem_m = (744 - jm) - mpf(Xtest)
        print(f"  j(-1/X) at X={Xtest}: (744 - j(-1/X)) - X = {mp.nstr(rem_m, 10)}")

    for label, X in [
        ("b=2 (^4 2 = 65536)", mpf(65536)),
        ("t_2 (X=2)", mpf(2)),
        ("t_3 (X=3)", mpf(3)),
        ("t_10 (X=10)", mpf(10)),
        ("pi^pi", PP),
        ("^3 pi", T3),
    ]:
        jp = j_of_q(1 / X)
        jm = j_of_q(-1 / X)
        t2b = T_2B_of_q(1 / X)
        mm_str = "outside conv" if X < 2500 else mp.nstr(dist_int(quintic_inv_z(1 / X)), 8)
        print(
            f"  {label:19s}: dist(j(+1/X),Z)={mp.nstr(dist_int(jp), 8):12s} | "
            f"dist(j(-1/X),Z)={mp.nstr(dist_int(jm), 8):12s} | "
            f"dist(T2B(+1/X),Z)={mp.nstr(dist_int(t2b), 8):12s} | "
            f"dist(1/z(1/X),Z)={mm_str}"
        )

    # Exact Faber polynomials F_k(J) for J = j - 744
    N_J = 15
    E4_c = [Fraction(1)] + [Fraction(240 * sum(d**3 for d in sp.divisors(n))) for n in range(1, N_J)]
    E6_c = [Fraction(1)] + [Fraction(-504 * sum(d**5 for d in sp.divisors(n))) for n in range(1, N_J)]
    E4_3 = poly_mul(poly_mul(E4_c, E4_c, N_J), E4_c, N_J)
    E6_2 = poly_mul(E6_c, E6_c, N_J)
    Delta_c = [(E4_3[i] - E6_2[i]) / 1728 for i in range(1, N_J)]
    j_c = poly_mul(E4_3, poly_inv(Delta_c, N_J - 1), N_J - 1)
    assert all(c.denominator == 1 for c in j_c)
    c_j = [c.numerator for c in j_c]

    J_laur = {-1: 1}
    for n in range(1, len(c_j) - 1):
        J_laur[n] = c_j[n + 1]
    F_coeffs = {1: [1, 0]}
    F_laur = {1: dict(J_laur)}
    J_pow = dict(J_laur)
    for k in range(2, 8):
        J_pow = laurent_mul(J_pow, J_laur, 10)
        cur = dict(J_pow)
        poly = [0] * (k + 1)
        poly[0] = 1
        for m in range(k - 1, 0, -1):
            cm = cur.get(-m, 0)
            if cm != 0:
                fm = F_coeffs[m]
                offset = k - m
                for idx, val in enumerate(fm):
                    poly[offset + idx] -= cm * val
                for d, v in F_laur[m].items():
                    cur[d] = cur.get(d, 0) - cm * v
        c0 = cur.get(0, 0)
        poly[-1] -= c0
        cur[0] = 0
        F_coeffs[k] = poly
        F_laur[k] = {d: v for d, v in cur.items() if v != 0}

    print("  Faber F_k(J((^3 pi)^(-1/k))) checks:")
    for k in range(1, 8):
        q_k = T3 ** (-mpf(1) / k)
        J_val = j_of_q(q_k) - 744
        val = mpf(0)
        for coeff in F_coeffs[k]:
            val = val * J_val + mpf(coeff)
        c_k_1 = k * c_j[k + 1]
        assert F_laur[k][1] == c_k_1
        print(
            f"    k={k}: F_k - ^3 pi = {mp.nstr(val - T3, 9):14s} | "
            f"dist(F_k, Z) = {mp.nstr(dist_int(val), 8)}"
        )
    print(
        f"  Faber k_max = (theta/(4*pi))^(2/3): ^3 pi -> {mp.nstr((theta_t3pi/(4*pi))**(mpf(2)/3), 6)}, "
        f"^4 e -> {mp.nstr((theta_t4e/(4*pi))**(mpf(2)/3), 6)}, "
        f"^4 pi -> {mp.nstr((theta/(4*pi))**(mpf(2)/3), 8)}"
    )

    print("\n=== G3. SUB-CASE (ii) D3 BESSEL / RADEMACHER STRUCTURAL & DUAL-METHOD GAPS ===")
    for n_test, c_exact in [(1, 196884), (2, 21493760), (3, 864299970)]:
        partial = mpf(0)
        k_hit = None
        T1 = mpf(0)
        T2 = mpf(0)
        for k in range(1, 60):
            Ak = kloosterman(1, n_test, k)
            Tk = (2 * pi / sqrt(n_test)) * (Ak / k) * besseli(1, 4 * pi * sqrt(n_test) / k)
            if k == 1:
                T1 = Tk
            if k == 2:
                T2 = Tk
            partial += Tk
            if k_hit is None and fabs(partial - c_exact) < 1:
                k_hit = k
        print(
            f"  c({n_test})={c_exact}: T1={mp.nstr(T1, 10)}, T2={mp.nstr(T2, 8)}, "
            f"|c(n)-T1|={mp.nstr(fabs(c_exact - T1), 8)}, first K(|err|<1)={k_hit}"
        )

    for p in [2, 3, 5, 7]:
        vals = sorted(set(round(float(kloosterman(1, n, p)), 8) for n in range(p)))
        assert 0.0 not in vals
        print(f"  Kloosterman A_{p}(n) distinct values: {vals}")

    def log_T1_j(x):
        z = 4 * pi * sqrt(x)
        corr = 1 - mpf(3) / (8 * z) - mpf(15) / (128 * z**2) - mpf(105) / (1024 * z**3)
        return z - mpf(3) / 4 * log(x) - mpf(1) / 2 * log(2) + log(corr)

    for name, th in [("^4 pi", theta), ("^4 3", theta_b3), ("^4 e", theta_t4e), ("^3 pi", theta_t3pi)]:
        xj = findroot(lambda x: log_T1_j(x) - th, (th / (4 * pi)) ** 2)
        nj = int(nint(xj))
        gap = fabs(log_T1_j(mpf(nj)) - th)
        print(
            f"  j c(n) vs {name:6s}: x_j={mp.nstr(xj, 20):24s} | "
            f"dist(x_j,Z)={mp.nstr(dist_int(xj), 9):12s} | |log c(n_j)-theta|={mp.nstr(gap, 8)}"
        )

    for N_lev in [2, 3, 5, 7, 11, 13]:
        def log_T1_N(x, N=N_lev):
            z = 4 * pi * sqrt(x / N)
            corr = 1 - mpf(3) / (8 * z) - mpf(15) / (128 * z**2)
            return z - mpf(3) / 4 * log(x) - mpf(1) / 4 * log(N) - mpf(1) / 2 * log(2) + log(corr)
        xN = findroot(lambda x: log_T1_N(x) - theta, N_lev * (theta / (4 * pi)) ** 2)
        nN = int(nint(xN))
        gapN = fabs(log_T1_N(mpf(nN)) - theta)
        print(
            f"  Gamma_0({N_lev:2d})+ vs ^4 pi: dist(x_N,Z)={mp.nstr(dist_int(xN), 9):12s} | "
            f"|log c_N(n_N)-theta|={mp.nstr(gapN, 8)}"
        )

    # Dual-method certification: mpmath.iv (120 dps) vs gmpy2/MPFR (700 bits)
    iv.dps = 120
    iv_pi = iv.pi
    iv_T3 = iv_pi ** (iv_pi ** iv_pi)
    iv_theta = iv_T3 * iv.log(iv_pi)

    n_j_lo = 14903982371009690400381777944035443
    n_j_hi = n_j_lo + 1

    def iv_log_T1_j(n_int):
        x = iv.mpf(n_int)
        z = 4 * iv_pi * iv.sqrt(x)
        rem = iv.mpf([-2, 2]) / (z ** 2)
        corr = 1 - iv.mpf(3) / (8 * z) + rem
        return z - iv.mpf(3) / 4 * iv.log(x) - iv.mpf(1) / 2 * iv.log(2) + iv.log(corr)

    j_lo = iv_theta - iv_log_T1_j(n_j_lo)
    j_hi = iv_log_T1_j(n_j_hi) - iv_theta
    assert float(j_lo.a) > 2.9e-17 and float(j_hi.a) > 2.2e-17
    print(f"  IV j c(n) lo gap: {iv.nstr(j_lo, 16)}")
    print(f"  IV j c(n) hi gap: {iv.nstr(j_hi, 16)}")

    n_p_lo = 357695576904232581005431334314438904
    n_p_hi = n_p_lo + 1

    def iv_log_T1_p(n_int):
        u = iv.mpf(n_int) - iv.mpf(1) / 24
        c = iv_pi * iv.sqrt(iv.mpf(2) / 3)
        z = c * iv.sqrt(u)
        rem = iv.mpf([-2, 2]) / (z ** 2)
        pref = (c / (2 * u) - 1 / (2 * u * iv.sqrt(u))) / (2 * iv_pi * iv.sqrt(2)) * (1 + rem)
        return z + iv.log(pref)

    p_lo = iv_theta - iv_log_T1_p(n_p_lo)
    p_hi = iv_log_T1_p(n_p_hi) - iv_theta
    assert float(p_lo.a) > 1.8e-18 and float(p_hi.a) > 3.3e-19
    print(f"  IV p(n)   lo gap: {iv.nstr(p_lo, 16)}")
    print(f"  IV p(n)   hi gap: {iv.nstr(p_hi, 16)}")

    ctx = gmpy2.get_context().copy()
    ctx.precision = 700
    with gmpy2.context(ctx):
        g_pi = gmpy2.const_pi()
        g_T3 = g_pi ** (g_pi ** g_pi)
        g_theta = g_T3 * gmpy2.log(g_pi)

        def g_log_T1_j(n_int):
            x = gmpy2.mpfr(n_int)
            z = 4 * g_pi * gmpy2.sqrt(x)
            corr = 1 - gmpy2.mpfr(3) / (8 * z) - gmpy2.mpfr(15) / (128 * z**2)
            return z - gmpy2.mpfr(3) / 4 * gmpy2.log(x) - gmpy2.mpfr(1) / 2 * gmpy2.log(2) + gmpy2.log(corr)

        def g_log_T1_p(n_int):
            u = gmpy2.mpfr(n_int) - gmpy2.mpfr(1) / 24
            c = g_pi * gmpy2.sqrt(gmpy2.mpfr(2) / 3)
            z = c * gmpy2.sqrt(u)
            pref = (c / (2 * u) - 1 / (2 * u * gmpy2.sqrt(u))) / (2 * g_pi * gmpy2.sqrt(2))
            return z + gmpy2.log(pref)

        print(f"  MPFR 700b j gaps: lo={g_theta - g_log_T1_j(n_j_lo):.15e}, hi={g_log_T1_j(n_j_hi) - g_theta:.15e}")
        print(f"  MPFR 700b p gaps: lo={g_theta - g_log_T1_p(n_p_lo):.15e}, hi={g_log_T1_p(n_p_hi) - g_theta:.15e}")

    K_est = theta / (mpf("0.75") * log(mpf(n_j_lo)))
    print(f"  Rademacher truncation length K for |T_K| ~ 1 at scale ^4 pi: K ~ {mp.nstr(K_est, 8)}")

    print("\n=== G4. SUB-CASE (iii) D6: LEGENDRE NEGATIVE CONTROL & TREE BOREL RADIUS ===")
    x_s = sp.Symbol("x")
    for n in [1, 3, 5, 10, 15]:
        Pn = sp.diff(x_s**n * (1 - x_s) ** n, x_s, n) / sp.factorial(n)
        Q_poly, rem = sp.div(sp.Poly(sp.expand(Pn), x_s), sp.Poly(x_s + 1, x_s))
        rat_part = sp.integrate(Q_poly.as_expr(), (x_s, 0, 1))
        coeff_log2 = int(rem.as_expr())
        d_n = math.lcm(*range(1, n + 1))
        assert (d_n * rat_part).q == 1
        p_n = int((d_n * rat_part).p)
        q_n = d_n * coeff_log2
        err_t2 = fabs(p_n + q_n * log(2))
        err_b2 = fabs(16 * p_n + q_n * (16 * log(2)))
        print(
            f"  Legendre n={n:2d}: |d_n I_n| (t_2, log 2)={mp.nstr(err_t2, 7):13s} | "
            f"|16 d_n I_n| (b=2, log 65536)={mp.nstr(err_b2, 7):13s}"
        )

    M_TR = 31
    T_ser = [[Fraction(0)] * M_TR]
    T_ser[0][1] = Fraction(1)
    for _ in range(1, 5):
        T_ser.append([Fraction(0)] + poly_exp(T_ser[-1], M_TR - 1))
    for k in [1, 2, 3, 4]:
        tk_vals = [int(T_ser[k][m] * math.factorial(m)) for m in range(1, M_TR)]
        roots = [mp.nstr(mpf(tk_vals[m - 1]) ** (mpf(1) / m), 6) for m in [5, 10, 15, 20, 25, 30]]
        print(f"  Tree k={k}: t_{{k,1..6}}={tk_vals[:6]} | t_{{k,m}}^(1/m) at m=5..30: {roots}")

    print("\n=== G5. REPRODUCTION OF FABLE C1, C8 & RECOMBINATION R2 ===")
    print("  dist(^3 pi, Z/2) =", mp.nstr(fabs(2 * T3 - nint(2 * T3)) / 2, 10))
    print("  log10(^4(2*pi))  =", mp.nstr((2 * pi) ** ((2 * pi) ** (2 * pi)) * log10(2 * pi), 8))
    d2 = PP * (1 + log(pi))
    d3 = T3 * (d2 * log(pi) + PP / pi)
    dg = d3 * log(pi) + T3 / pi
    print(f"  R2: log2(g'(pi)) = {mp.nstr(log(dg) / log(2), 8)}, 1/(pi*g'(pi)) = {mp.nstr(1 / (pi * dg), 8)}")
    print("ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
