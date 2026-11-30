"""Verification checks for Round 7 Generation B audit and resurrection hunt on Lens L7.

Self-contained: uses mpmath and sympy from the pitower venv. Run with
    /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python \
        pitower/curriculum_memory/round7_ideas/L7/genB_checks_L7.py

Blocks:
  G1  Symbolic audit of Fable's C5 Jacobian and Kirby's strict Khovanskii form.
  G2  Symbolic and numerical audit of local Pfaffian shift invariance via tan(x/4),
      correcting the global-Pfaffian phrasing for sin(x) and checking disjoint base points.
  G3  Lock-1 placement of small- and large-transcendence-degree theorems:
      algebraic verification of no 2x2 product grid in D0 and numerical dominance checks
      for Families 1, 2, 3 and Diaz's theorem in the Lock-1 barrier model (K, E).
  G4  E-function and Mahler placement: exact tree coefficients t_{k,m} (k=1..4, m=1..35),
      super-exponential violation of Siegel's E-function growth bound, and tail divergence.
  G5  Contrapositive separation bounds: power-match polynomials pi^a - N^b, Baker forms
      b1 log N - b2 pi, super-root Lipschitz stability at height 3 and height 4,
      and the indirect Lemma 1 nuance on the positive control e^(pi sqrt 163).
"""

import math
import mpmath as mp
from mpmath import iv, mpf, log, exp, pi, e, sqrt, floor, ceil, tan, sin, cos, nstr, findroot
import sympy as sp


def g1_symbolic_khovanskii_jacobian():
    print("G1  Symbolic audit of Fable C5 Jacobian and strict Kirby Khovanskii form")
    x, l, a, b, N = sp.symbols("x l a b N", positive=True)
    # Exact derivative of ^4 x at a solution where e^l = x, e^(x l) = a, e^(a l) = b, e^(b l) = N:
    # d/dx(^4 x) = (N b / x) * (x a l^3 + x a l^2 + a l + 1)
    x_d4 = N * b * (x * a * l**3 + x * a * l**2 + a * l + 1)

    # Fable's composite system: x - e^l, a - e^(x l), b - e^(a l), e^(b l) - N
    J_fable = sp.Matrix([
        [1, -x, 0, 0],
        [-l * a, -x * a, 1, 0],
        [0, -a * b, -l * b, 1],
        [0, b * N, 0, l * N],
    ])
    det_fable = sp.expand(J_fable.det())
    assert sp.simplify(det_fable - x_d4) == 0, (det_fable, x_d4)

    # Strict Kirby Khovanskii form in pure exponent coordinates (z1, z2, z3, z4) = (l, x l, a l, b l):
    # g1 = z2 - z1 e^{z1}, g2 = z3 - z1 e^{z2}, g3 = z4 - z1 e^{z3}, g4 = e^{z4} - N
    # On a solution: e^{z1} = x, e^{z2} = a, e^{z3} = b, e^{z4} = N, z1 = l.
    J_kirby = sp.Matrix([
        [-x * (1 + l), 1, 0, 0],
        [-a, -l * a, 1, 0],
        [-b, 0, -l * b, 1],
        [0, 0, 0, N],
    ])
    det_kirby = sp.expand(J_kirby.det())
    assert sp.simplify(det_kirby + x_d4) == 0, (det_kirby, x_d4)
    print("    det(J_fable)  =", det_fable)
    print("    det(J_kirby)  =", det_kirby)
    print("    exact ratio det(J_fable) / (x d/dx ^4 x) = +1; det(J_kirby) / (x d/dx ^4 x) = -1")

    # Check nonzero at super-roots t_2, t_3, t_10, t_65536 = 2, and pi
    mp.mp.dps = 50
    for label, M in (("t_2", 2), ("t_3", 3), ("t_10", 10), ("t_65536=2", 65536)):
        x0 = findroot(lambda t: t ** (t ** t) * log(t) - log(M), mpf("1.5") if M < 100 else mpf("2.0"))
        l0 = log(x0)
        a0 = x0**x0
        b0 = x0**a0
        val = M * b0 * (x0 * a0 * l0**3 + x0 * a0 * l0**2 + a0 * l0 + 1)
        assert val > 0
        print("    %-10s x = %s  |det J_kirby| = %s" % (label, nstr(x0, 12), nstr(val, 10)))


def g2_pfaffian_shift_invariance():
    print("G2  Local Pfaffian shift invariance via w(x) = tan(x/4) on (-2pi, 2pi)")
    x, c = sp.symbols("x c", real=True)
    w = sp.tan((x - c) / 4)
    dw = sp.simplify(sp.diff(w, x) - sp.Rational(1, 4) * (1 + w**2))
    assert dw == 0, dw
    sin_ident = sp.simplify(4 * w * (1 - w**2) / (1 + w**2)**2 - sp.sin(x - c))
    assert sin_ident == 0, sin_ident
    print("    verified identically: w_c' = (1/4)(1 + w_c^2) and sin(x-c) = 4 w_c (1 - w_c^2)/(1 + w_c^2)^2")

    # Numerical check at height-3 floor super-root s_floor and height-4 super-roots
    mp.mp.dps = 60
    t3 = pi ** (pi ** pi)
    M3 = floor(t3)
    s_floor = findroot(lambda t: t**t * log(t) - log(M3), pi)
    c_shift = s_floor - pi
    w_at_s = tan((s_floor - c_shift) / 4)
    w_at_0 = tan((0 - c_shift) / 4)
    assert abs(w_at_s - 1) < mpf("1e-50")
    assert abs(w_at_0) > mpf("1e-22")
    print("    height-3 shift c = s_floor - pi =", nstr(c_shift, 8))
    print("    w_c(s_floor) - 1 =", nstr(w_at_s - 1, 6), "  w_c(0) =", nstr(w_at_0, 8), "(nonzero initial shift)")
    print("    unshifted initial values: w(0) = 0 (rational), w(1) = tan(1/4) =", nstr(tan(mpf("0.25")), 16), "(transcendental)")


def g3_lock1_small_and_large_trdeg():
    print("G3  Lock-1 placement of small- and large-transcendence-degree theorems")
    # 1. Verify numerically the Lock-1 inequalities for Family 3 and Diaz's theorem
    for d in range(1, 31):
        for ell in range(1, 31):
            M = max(d, ell)
            # Lock-1 lower bound for Family 3: >= M if M <= 4, >= M - 1 if M >= 5
            lock1_f3 = M if M <= 4 else M - 1
            # Upper bound of classical Family 3 formula: floor((d*ell + d + ell)/(d + ell))
            f3_floor = (d * ell + d + ell) // (d + ell)
            assert lock1_f3 >= f3_floor, (d, ell, lock1_f3, f3_floor)
            if M >= 2:
                # Strict real inequality for M >= 2: lock1_f3 >= 1 + d*ell/(d+ell)
                assert lock1_f3 * (d + ell) >= (d * ell + d + ell), (d, ell)
    print("    Family 3 Lock-1 dominance verified for all 1 <= d, l <= 30 (exact rational comparison)")

    for d in range(2, 60):
        lock1_diaz = (d - 1) if d <= 4 else (d - 2)
        diaz_bound = (d + 1) // 2
        assert lock1_diaz >= diaz_bound, (d, lock1_diaz, diaz_bound)
    print("    Diaz (1989) Lock-1 dominance verified for all 2 <= d <= 59")

    # 2. Verify the Kneser / transcendence-degree bound for Family 1 on F in (K, E)
    # Whenever d*ell > 4*(d + ell), confirm d + ell >= 17 and max(d, ell) >= 9.
    min_sum = 10**9
    min_max = 10**9
    for d in range(1, 60):
        for ell in range(1, 60):
            if d * ell > 4 * (d + ell):
                min_sum = min(min_sum, d + ell)
                min_max = min(min_max, max(d, ell))
                # Check Kneser branch for 1 <= a <= 5:
                for a in range(1, 6):
                    # If m <= a + 6 and h <= floor((a+6)/(a+1)), Kneser gives m >= d + ell - h
                    h_max = (a + 6) // (a + 1)
                    assert d + ell - h_max > a + 6, (d, ell, a, h_max)
    assert min_sum == 17 and min_max == 9
    print("    Family 1 Kneser contradiction verified for all d*l > 4(d+l) (min d+l =", min_sum, ", min max =", min_max, ")")

    # 3. Symbolic UFD audit of D0 = span_Q(i t1, t2, t1 t2, t3 t2, t4 t2)
    # Check that c * z in D0 for c = p + q*I in Q(i)* and nonzero z in D0 forces q = 0.
    t1, t2, t3, t4 = sp.symbols("t1 t2 t3 t4")
    a0, a1, a2, a3, a4, p, q = sp.symbols("a0 a1 a2 a3 a4 p q", real=True)
    z = sp.I * a0 * t1 + (a1 + a2 * t1 + a3 * t3 + a4 * t4) * t2
    cz = sp.expand((p + sp.I * q) * z)
    # Real part of t1-coeff must vanish, imaginary parts of t2, t1*t2, t3*t2, t4*t2 must vanish:
    poly_cz = sp.Poly(cz, t1, t2, t3, t4)
    c_t1 = poly_cz.coeff_monomial(t1)
    assert sp.re(c_t1) == -q * a0
    for mon, sym in ((t2, a1), (t1 * t2, a2), (t3 * t2, a3), (t4 * t2, a4)):
        assert sp.im(poly_cz.coeff_monomial(mon)) == q * sym
    print("    UFD associate check on D0 verified: Q(i)-associates inside D0 are Q-multiples")

    # Exhaustive check of small integer 2x2 matrices in D0: verify z*w = u*v forces rank-1 over Q
    # Build small basis elements of D0 and check no non-proportional pair produces a 2x2 grid
    rng_vecs = []
    for c0 in (-1, 0, 1):
        for c1 in (-1, 0, 1):
            for c2 in (-1, 0, 1):
                for c3 in (0, 1):
                    for c4 in (0, 1):
                        if (c0, c1, c2, c3, c4) != (0, 0, 0, 0, 0):
                            rng_vecs.append((c0, c1, c2, c3, c4))
    # Map each vector to a canonical normalized tuple of its polynomial evaluated at random primes
    # to test fast for z*w = u*v with non-proportional (z, u) and (z, v).
    # Choose algebraically independent-behaving evaluation points (mod large prime)
    P = 10**9 + 7
    # I mod P: 10^9+7 = 3 mod 4, so use Gaussian integers mod P.
    t_vals = (123457, 654321, 987653, 314159)

    def eval_vec(v):
        c0, c1, c2, c3, c4 = v
        re_part = ((c1 + c2 * t_vals[0] + c3 * t_vals[2] + c4 * t_vals[3]) * t_vals[1]) % P
        im_part = (c0 * t_vals[0]) % P
        return (re_part, im_part)

    def cmul(x, y):
        return ((x[0] * y[0] - x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)

    # Deduplicate up to Q-scaling
    prim = []
    seen = set()
    for v in rng_vecs:
        g = 0
        for x in v:
            g = math.gcd(g, abs(x))
        nv = tuple(x // g for x in v)
        for x in nv:
            if x != 0:
                if x < 0:
                    nv = tuple(-y for y in nv)
                break
        if nv not in seen:
            seen.add(nv)
            prim.append(nv)

    prod_map = {}
    hits = 0
    vals = [eval_vec(v) for v in prim]
    for i in range(len(prim)):
        for j in range(i, len(prim)):
            pr = cmul(vals[i], vals[j])
            if pr in prod_map:
                # Verify if exact polynomial equality z*w = u*v holds with distinct projective elements
                for (i0, j0) in prod_map[pr]:
                    if len({i0, j0, i, j}) >= 3:
                        # Check exact polynomial identity
                        def to_poly(v):
                            return sp.I * v[0] * t1 + (v[1] + v[2] * t1 + v[3] * t3 + v[4] * t4) * t2
                        if sp.expand(to_poly(prim[i0]) * to_poly(prim[j0]) - to_poly(prim[i]) * to_poly(prim[j])) == 0:
                            hits += 1
                prod_map[pr].append((i, j))
            else:
                prod_map[pr] = [(i, j)]
    assert hits == 0, f"Found unexpected 2x2 grid hit: {hits}"
    print("    exhaustive small-box check over", len(prim), "projective vectors in D0: 0 nontrivial 2x2 grids")


def g4_efunction_tree_growth():
    print("G4  E-function and Mahler placement: tree coefficients t_{k,m} (F7)")
    # T_0(s) = s, T_k(s) = s * exp(T_{k-1}(s)) = sum_{m>=1} t_{k,m} s^m / m!
    # Compute exact integer coefficients via truncated power series over Q
    M_MAX = 35
    s = sp.Symbol("s")
    T = [s]
    for k in range(1, 5):
        prev = T[-1]
        # Compute exp(prev) truncated to degree M_MAX - 1 using exact recurrence:
        # E'(s) = prev'(s) * E(s), E(0) = 1
        # Coeffs of prev: p[m] for s^m (p[0] = 0)
        poly_prev = sp.Poly(prev, s)
        p = [sp.Rational(poly_prev.coeff_monomial(s**m)) for m in range(M_MAX)]
        E = [sp.Rational(0)] * M_MAX
        E[0] = sp.Rational(1)
        for n in range(1, M_MAX):
            # n * E[n] = sum_{j=1}^n j * p[j] * E[n-j]
            acc = sp.Rational(0)
            for j in range(1, n + 1):
                acc += j * p[j] * E[n - j]
            E[n] = acc / n
        # T_k(s) = s * E(s), so coeff of s^m is E[m-1]
        Tk_expr = sum(E[m - 1] * s**m for m in range(1, M_MAX + 1))
        T.append(Tk_expr)

    # Extract integer exponential generating coefficients t_{k,m} = m! * [s^m] T_k(s)
    t_coeffs = {}
    for k in range(1, 5):
        poly_k = sp.Poly(T[k], s)
        arr = []
        for m in range(1, M_MAX + 1):
            val = poly_k.coeff_monomial(s**m) * sp.factorial(m)
            assert val.is_integer and val > 0, (k, m, val)
            arr.append(int(val))
        t_coeffs[k] = arr

    # Check OEIS prefixes (A052512 for k=2, A052513 for k=3, A052514 for k=4)
    # and m=20 cross-check against phase0_controls_benchmark.md
    assert t_coeffs[1][:7] == [1, 2, 3, 4, 5, 6, 7]
    assert t_coeffs[2][:7] == [1, 2, 9, 40, 205, 1176, 7399]
    assert t_coeffs[3][:7] == [1, 2, 9, 64, 505, 4536, 46249]
    assert t_coeffs[4][:7] == [1, 2, 9, 64, 625, 7056, 89929]
    assert t_coeffs[2][19] == 44176839081266360
    assert t_coeffs[3][19] == 711157579030313374520
    assert t_coeffs[4][19] == 41820796906597753742720
    print("    OEIS prefixes and m=20 Phase 0 values matched for T_1..T_4")

    # Check Siegel E-function growth violation:
    # Siegel requires log|a_m| / m = O(1) (modern) and log|a_m| / (m log m) -> 0 (classical).
    # For k >= 2, log(t_{k,m}) / (m log m) stays > 0.60 (dipping briefly near m ~ e^e before rising toward 1),
    # while log(t_{k,m}) / m grows monotonically and exceeds 2.2 by m = 35.
    for k in (1, 2, 3, 4):
        ratios_mlogm = [(m, math.log(t_coeffs[k][m - 1]) / (m * math.log(m))) for m in (10, 20, 30, 35)]
        ratios_m = [(m, math.log(t_coeffs[k][m - 1]) / m) for m in (10, 20, 30, 35)]
        print("    T_%d: log(t_{k,m})/(m log m) -> %s" %
              (k, ", ".join("%d:%.4f" % x for x in ratios_mlogm)))
        print("    T_%d: log(t_{k,m})/m         -> %s" %
              (k, ", ".join("%d:%.4f" % x for x in ratios_m)))
        if k == 1:
            assert ratios_mlogm[-1][1] < 0.03
        else:
            assert all(r > 0.60 for _, r in ratios_mlogm)
            assert ratios_m[0][1] < ratios_m[1][1] < ratios_m[2][1] < ratios_m[3][1]
            assert ratios_m[-1][1] > 2.2

    # Check growth of m! * (m-th term at s = log pi): equals t_{4,m} * (log pi)^(m-1) -> diverges super-exponentially
    mp.mp.dps = 50
    lp = log(pi)
    term35 = mpf(t_coeffs[4][34]) * lp**34
    print("    T_4 at s = log pi: 35! * (term 35) = t_{4,35} * (log pi)^34 ~", nstr(term35, 8), "(diverges)")
    assert term35 > mpf("1e35")


def cf_convergents(x, count=15):
    """Return list of (a_k, b_k) continued-fraction convergents of mpf x."""
    convs = []
    rem = x
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for _ in range(count):
        a = int(floor(rem))
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        convs.append((p, q))
        frac = rem - a
        if frac == 0:
            break
        rem = 1 / frac
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    return convs


def g5_contrapositive_separation_bounds():
    print("G5  Contrapositive separation bounds audit (D1..D5 and A5/A6 controls)")
    mp.mp.dps = 120

    # G5a: Power-match polynomial P(pi) = pi^a - N^b from convergents a/b of ^3 pi
    t2 = pi ** pi
    t3 = pi ** t2
    logN_approx = t3 * log(pi)
    convs_t3 = cf_convergents(t3, count=10)
    print("    G5a: power-match P(pi) = pi^a - N^b from convergents a/b of ^3 pi")
    for idx, (a, b) in enumerate(convs_t3[:6]):
        # log10 |pi^a - N^b| under ^4 pi = N:
        # |pi^a - pi^(b * t3)| = pi^a * |1 - pi^(b*t3 - a)|
        delta = abs(a - b * t3)
        # Since delta * log(pi) is small for idx >= 1, log10 |P(pi)| ~ a*log10(pi) + log10(delta*log(pi))
        if delta * log(pi) < mpf("0.1"):
            log10_P = a * log(pi, 10) + log(delta * log(pi), 10)
        else:
            log10_P = max(a, b * t3) * log(pi, 10) + log(abs(1 - exp(-delta * log(pi))), 10)
        # Mahler-type transcendence measure lower bound scale: log10(bound) ~ -c * a^2 * log(a) (c ~ 1)
        log10_mahler_scale = -(mpf(a) ** 2) * log(mpf(a), 10)
        print("      k=%d  b=%-6d  |a - b*^3pi|=%-10s  log10|P(pi)| ~ +%-14s  (measure scale: %s)" %
              (idx, b, nstr(delta, 4), nstr(log10_P, 8), nstr(log10_mahler_scale, 6)))
        # P(pi) is exponentially HUGE (positive log10 > 10^17), opposite sign to any smallness bound
        assert log10_P > mpf("1e17")

    # Positive control G5a at height 3: P(pi) = pi^a - M^b where M = floor(^3 pi) and a/b approximates ^2 pi
    M3 = int(floor(t3))
    convs_t2 = cf_convergents(t2, count=6)
    a2, b2 = convs_t2[3]
    val_ctrl3 = abs(pi**a2 - mpf(M3) ** b2)
    assert val_ctrl3 > mpf("1e18")
    print("    G5a positive control (^3 pi, k=3, a=%d, b=%d): |pi^a - floor(^3 pi)^b| ~ %s (large)" %
          (a2, b2, nstr(val_ctrl3, 6)))

    # Positive control G5a at ^4 e: P(e) = e^a - N_e^b using convergents a/b of ^3 e
    t3_e = exp(exp(e))
    convs_t3e = cf_convergents(t3_e, count=6)
    ae, be = convs_t3e[2]
    delta_e = abs(ae - be * t3_e)
    log10_Pe = ae / log(10) + log(delta_e, 10)
    assert log10_Pe > mpf("1e6")
    print("    G5a positive control (^4 e, k=2, a=%d, b=%d): log10|e^a - (^4 e)^b| ~ +%s (large)" %
          (ae, be, nstr(log10_Pe, 8)))

    # Negative controls G5a at base 2 and base 3: exact integer exponents give P(base) = 0
    assert 2**16 - 65536 == 0
    # Base 3: ^3 3 = 3^27 = 7625597484987, so ^4 3 = 3^(^3 3) satisfies X^(^3 3) - (^4 3) = 0 at X = 3
    assert 3**27 == 7625597484987
    print("    G5a negative controls (base 2, base 3): 2^16 - 65536 = 0 and 3^(^3 3) - ^4 3 = 0 identically")

    # G5b: Baker linear form Lambda = b1 * log N - b2 * pi (D2)
    ratio_logN_pi = logN_approx / pi
    convs_baker = cf_convergents(ratio_logN_pi, count=8)
    print("    G5b: Baker form Lambda = b1 * log N - b2 * pi (where log N = ^3 pi * log pi)")
    for idx, (b2, b1) in enumerate(convs_baker[:5]):
        lam = abs(b1 * logN_approx - b2 * pi)
        # Conservative Matveev lower bound scale: exp(-1e6 * log(N) * log(max(b1, 2)))
        log10_matveev = -mpf("1e6") * logN_approx * log(max(b1, 2)) / log(10)
        print("      k=%d  b1=%-6d  |Lambda| = %-10s  Matveev log10(bound) < %s" %
              (idx, b1, nstr(lam, 5), nstr(log10_matveev, 6)))
        assert log(lam, 10) > log10_matveev + mpf("1e20")

    # G5c: Super-root Lipschitz stability at height 3 (exact) and height 4 (order of magnitude)
    s_floor = findroot(lambda t: t**t * log(t) - log(M3), pi)
    gap3 = abs(s_floor - pi)
    # Test representative low-height function in D3/D5: F(x) = x^2 - 10 (value ~ -0.1304) and e^x - 23 (value ~ 0.1407)
    for name, fn in (("x^2 - 10", lambda t: t**2 - 10), ("e^x - 23", lambda t: exp(t) - 23)):
        diff_val = abs(fn(pi) - fn(s_floor))
        base_val = abs(fn(pi))
        assert diff_val < mpf("1e-18") * base_val
        print("    G5c height-3 Lipschitz (%-8s): |F(pi)-F(s_floor)| = %s  <<  |F(pi)| = %s" %
              (name, nstr(diff_val, 5), nstr(base_val, 6)))

    # G5d: Indirect Lemma 1 nuance on e^(pi sqrt 163) via modular j-invariant companion
    # j((1 + i sqrt 163)/2) = -640320^3, where q = -exp(-pi sqrt 163) and j(q) = 1/q + 744 + 196884 q + ...
    # Certify |S| < 1 for S = (1/q + 744 + 196884 q) + 640320^3 (an integer by CM theory, so |S|<1 certifies S=0)
    # versus direct interval certification of exp(pi sqrt 163) not in Z.
    mp.mp.prec = 600
    A_int = 640320**3 + 744

    def first_prec_direct():
        for p in range(8, 200):
            iv.prec = p
            y = iv.exp(iv.pi * iv.sqrt(iv.mpf(163)))
            if ceil(mpf(y.a)) > mpf(y.b):
                return p
        return None

    def first_prec_companion():
        # Truncated j-series tail bound: |sum_{n>=2} c_n q^n| < 1e-20 for |q| < 4e-18
        tail_rad = iv.mpf(["-1e-20", "1e-20"])
        for p in range(8, 200):
            iv.prec = p
            q = -iv.exp(-iv.pi * iv.sqrt(iv.mpf(163)))
            S = (1 / q + iv.mpf(744) + iv.mpf(196884) * q + tail_rad) + iv.mpf(640320**3)
            # If interval for S is strictly inside (-1, 1), then since S in Z (CM theory), S = 0.
            if mpf(S.a) > -1 and mpf(S.b) < 1:
                return p
        return None

    p_dir = first_prec_direct()
    p_comp = first_prec_companion()
    print("    G5d positive control e^(pi sqrt 163):")
    print("      direct numeric certificate for e^(pi sqrt 163) not in Z:", p_dir, "bits")
    print("      integer-companion certificate |j(tau) + 640320^3| < 1  :", p_comp, "bits")
    assert p_dir == 105 and p_comp is not None and p_comp < p_dir - 30


if __name__ == "__main__":
    g1_symbolic_khovanskii_jacobian()
    g2_pfaffian_shift_invariance()
    g3_lock1_small_and_large_trdeg()
    g4_efunction_tree_growth()
    g5_contrapositive_separation_bounds()
    print("all Generation B L7 assertions passed")
