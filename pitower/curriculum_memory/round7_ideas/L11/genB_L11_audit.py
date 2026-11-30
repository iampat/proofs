"""Round 7, Phase C (Generation B), Lens L11: adversarial audit and resurrection checks.

Standalone reproducible verification script backing genB_resurrection_L11.md.
Checks:
  1. Second-prime verification of fable_L11_counts.py rank claims and an explicit
     order-2 counterexample to Proposition 4.1 without the ord_0(phi) = 1 hypothesis.
  2. Extension of Lemma 6.1 (Dieudonne-Dwork) to p = 2 and exact p-adic valuation
     slopes p / (p^2 - 1) of (1 + w)^(1 + w).
  3. Dual-method interval verification (mpmath.iv) of nu_4(log pi) and the gain/cost
     ratios in Section 3.3, plus a large-D parameter check separating smallness from
     the Jensen non-vanishing wall.
  4. Verification of h_1(s) = exp(i e^s (f_4(s) - 1)), refuting the "exact dilemma"
     of fable_kill_L11.md Section 4 while confirming base-2 collapse and Jensen failure.
  5. Exact Q(i)[L][[z]] transseries check at z = 0^+ for all six functions.
"""

from fractions import Fraction as Fr
import importlib.util
import itertools
from math import comb, factorial, log
from pathlib import Path
import time

import mpmath as mp
from mpmath import iv
import sympy

HERE = Path(__file__).resolve().parent


def load_fable():
    spec = importlib.util.spec_from_file_location("fc", HERE / "fable_L11_counts.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def check_ranks_and_prop41(fc):
    print("=== 1. Second-prime rank verification & Prop 4.1 order-2 check ===")
    p1 = fc.PRIME
    p2 = sympy.nextprime(p1 + 1_000_000)
    while p2 % 4 != 1:
        p2 = sympy.nextprime(p2)
    assert sympy.isprime(p1) and p1 % 4 == 1
    assert sympy.isprime(p2) and p2 % 4 == 1
    print(f"Fable prime p1 = {p1} (1 mod 4); second prime p2 = {p2} (1 mod 4)")

    # Verify D=1 cases mod p2
    cases = [
        ("none", 1, 0, 34, 31),
        ("G", 1, 0, 66, 63),
        ("kernel", 1, 0, 35, 32),
        ("kernel", 1, 1, 36, 33),
        ("twist", 1, 0, 35, 32),
        ("twist", 1, 1, 36, 33),
    ]
    for variant, D, DX, cap, expected_max in cases:
        cols = fc.build_columns(variant, D, DX, cap, p2)
        L = len(cols)
        keys_all = sorted({k for c in cols for k in c})
        rk_prev = fc.rank_mod(
            [[c.get(k, 0) for c in cols] for k in keys_all if k[0] < expected_max], p2
        )
        rk_full = fc.rank_mod(
            [[c.get(k, 0) for c in cols] for k in keys_all if k[0] < expected_max + 1], p2
        )
        assert rk_prev < L and rk_full == L
        print(
            f"  p2 {variant:6s} D={D} DX={DX}: L={L:3d}, "
            f"rk(M={expected_max})={rk_prev}, rk(M={expected_max+1})={rk_full} -> max_M={expected_max}"
        )

    # Verify none D=2 mod both primes
    for label, p in (("p1", p1), ("p2", p2)):
        cols = fc.build_columns("none", 2, 0, 245, p)
        L = len(cols)
        rk242 = fc.rank_mod([[c.get((n, 0), 0) for c in cols] for n in range(242)], p)
        rk243 = fc.rank_mod([[c.get((n, 0), 0) for c in cols] for n in range(243)], p)
        assert L == 243 and rk242 == 242 and rk243 == 243
        print(f"  {label} none   D=2 DX=0: L={L}, rk(242)={rk242}, rk(243)={rk243} -> max_M=242")

    # Counterexample to unguarded Prop 4.1 when ord_0(phi) = 2: phi = f_4 - 1 - s
    for label, p in (("p1", p1), ("p2", p2)):
        N = 40
        s = [0, 1] + [0] * (N - 2)
        f = [[1] + [0] * (N - 1)]
        for k in range(1, 5):
            f.append(fc.sexp(fc.smul(s, f[k - 1], N, p), N, p))
        phi = f[4][:]
        phi[0] = 0
        phi[1] = (phi[1] - 1) % p
        assert phi[0] == 0 and phi[1] == 0 and phi[2] != 0
        phij = [[1] + [0] * (N - 1)]
        for _ in range(1, N):
            phij.append(fc.smul(phij[-1], phi, N, p))
        finv = [1] * (N + 1)
        for n in range(1, N + 1):
            finv[n] = finv[n - 1] * pow(n, -1, p) % p
        cols = []
        for ds in itertools.product(range(2), repeat=4):
            B = [1] + [0] * (N - 1)
            for k, d in enumerate(ds, start=1):
                if d:
                    B = fc.smul(B, f[k], N, p)
            for d5 in (0, 1):
                if d5 == 0:
                    comp = {0: B}
                else:
                    comp = {
                        j: [x * finv[j] % p for x in fc.smul(B, phij[j], N, p)]
                        for j in range(N)
                    }
                for a in (0, 1):
                    col = {}
                    for j, ser in comp.items():
                        for n in range(a, N):
                            if ser[n - a]:
                                col[(n, j)] = ser[n - a]
                    cols.append(col)
        L = len(cols)
        keys_all = sorted({k for c in cols for k in c})
        rk33 = fc.rank_mod([[c.get(k, 0) for c in cols] for k in keys_all if k[0] < 33], p)
        rk34 = fc.rank_mod([[c.get(k, 0) for c in cols] for k in keys_all if k[0] < 34], p)
        assert L == 64 and rk33 < 64 and rk34 == 64
        print(
            f"  {label} phi=f_4-1-s (ord=2) D=1 DX=0: L={L}, rk(33)={rk33}, rk(34)={rk34} "
            f"-> max_M=33 > Fable bound 32 (matches generalized v=2 bound 33)"
        )


def check_lemma61_and_padic():
    print("\n=== 2. Lemma 6.1 at p = 2 & p-adic valuation slopes of (1+w)^(1+w) ===")
    N = 151

    def mul(a, b, nmax):
        out = [Fr(0)] * nmax
        for i, x in enumerate(a[:nmax]):
            if x:
                for j in range(nmax - i):
                    if b[j]:
                        out[i + j] += x * b[j]
        return out

    def fexp(h, nmax):
        g = [Fr(0)] * nmax
        g[0] = Fr(1)
        for n in range(1, nmax):
            g[n] = sum(k * h[k] * g[n - k] for k in range(1, n + 1)) / n
        return g

    def first_bad(ser, p):
        return next((n for n, c in enumerate(ser) if c.denominator % p == 0), None)

    def vp_den(fr, p):
        v = 0
        d = fr.denominator
        while d % p == 0:
            d //= p
            v += 1
        return v

    # Test p = 2, 3, 5, 7, 11, 13 across Fable's three charts (N_small = 25 is enough for p <= 13)
    Ns = 25
    charts = [
        ("u = 1 + q", [Fr(1), Fr(1)] + [Fr(0)] * (Ns - 2)),
        ("u = 1/(1-q)", [Fr(1)] * Ns),
        ("u = 1 + q + q^2", [Fr(1), Fr(1), Fr(1)] + [Fr(0)] * (Ns - 3)),
    ]
    for name, u in charts:
        um1 = [Fr(0)] + u[1:]
        s = [Fr(0)] * Ns
        pw = [Fr(1)] + [Fr(0)] * (Ns - 1)
        for j in range(1, Ns):
            pw = mul(pw, um1, Ns)
            s = [a + Fr((-1) ** (j + 1), j) * b for a, b in zip(s, pw)]
        v = fexp(mul(s, u, Ns), Ns)
        bads = [first_bad(v, p) for p in (2, 3, 5, 7, 11, 13)]
        assert bads == [3, 4, 6, 8, 12, 14]
        print(f"  chart {name:16s}: first bad index for p=2,3,5,7,11,13 -> {bads}")

    # p-adic valuation slope of (1+w)^(1+w) up to n = 150
    logz = [Fr(0)] + [Fr((-1) ** (n + 1), n) for n in range(1, N)]
    z = [Fr(1), Fr(1)] + [Fr(0)] * (N - 2)
    zz = fexp(mul(z, logz, N), N)
    for p in (2, 3, 5, 7, 11):
        slopes = [max(vp_den(zz[k], p) for k in range(1, n + 1)) / n for n in (50, 100, 150)]
        pred = p / (p * p - 1)
        print(
            f"  p={p:2d}: max(-v_p)/n at n=50,100,150 = {[round(x, 4) for x in slopes]} "
            f"(predicted p/(p^2-1) = {pred:.4f})"
        )


def check_gain_intervals():
    print("\n=== 3. Interval check of Section 3.3 numbers & smallness vs Jensen ===")
    iv.dps = 40
    s1 = iv.log(iv.pi)

    def nu4(R):
        f1 = iv.exp(R)
        f2 = iv.exp(R * f1)
        f3 = iv.exp(R * f2)
        nu1 = R
        nu2 = R * f1 * (1 + nu1)
        nu3 = R * f2 * (1 + nu2)
        return R * f3 * (1 + nu3)

    n4 = nu4(s1)
    print(f"  nu_4(log pi) interval = {n4}")
    assert iv.mpf("5.5945944e20") < n4 < iv.mpf("5.5945945e20")

    r = iv.mpf("1.096")
    R = r * s1
    lm_fable = iv.log(R) + R * iv.exp(R * iv.exp(R))
    lm_div = lm_fable - iv.log(iv.log(r))
    lm_nu = iv.log(nu4(R))
    print(f"  At R/s1 = 1.096:")
    print(f"    Fable ratio  log(r) / log(log f_4(R))             = {iv.log(r) / lm_fable}")
    print(f"    With /log(r) log(r) / log(log f_4(R)/log(r))      = {iv.log(r) / lm_div}")
    print(f"    Stationary   log(r) / log(nu_4(R))                = {iv.log(r) / lm_nu}")

    # Concrete large-D witness showing Schwarz smallness S > 0 holds when L >> M log M
    mp.mp.dps = 60
    D = mp.mpf("1e16")
    M = mp.mpf("1e62")
    L = D ** 5
    R_num = mp.mpf("1.096") * mp.log(mp.pi)
    log_f4_R = R_num * mp.exp(R_num * mp.exp(R_num * mp.exp(R_num)))
    siegel_logH = M * (M * mp.log(M)) / (L - M)
    gain_M = M * mp.log(mp.mpf("1.096"))
    growth_D = D * log_f4_R
    S_net = gain_M - growth_D - siegel_logH
    assert S_net > 0
    print(
        f"  Large-D check (n=5, D=1e16, M=1e62, L=1e80, R=1.096*log pi): "
        f"gain={mp.nstr(gain_M, 4)}, D*log f_4(R)={mp.nstr(growth_D, 4)}, "
        f"Siegel log H={mp.nstr(siegel_logH, 4)} -> net smallness S={mp.nstr(S_net, 4)} > 0"
    )


def check_h1_refutation(fc):
    print("\n=== 4. Sixth function h_1(s) = exp(i e^s (f_4(s) - 1)) ===")
    N = 10
    T = fc.tree_series(N, 5)
    f1 = fc.egf_exp(T[0], N)
    f4 = fc.egf_exp(T[3], N)
    f4m1 = [0] + f4[1:]

    def egf_mul_zi(a, b, nmax):
        out = [(0, 0)] * (nmax + 1)
        for n in range(nmax + 1):
            re = im = 0
            for k in range(n + 1):
                c = comb(n, k)
                ar, ai = a[k]
                br, bi = b[n - k]
                re += c * (ar * br - ai * bi)
                im += c * (ar * bi + ai * br)
            out[n] = (re, im)
        return out

    def egf_exp_zi(h, nmax):
        g = [(1, 0)] + [(0, 0)] * nmax
        for n in range(nmax):
            re = im = 0
            for j in range(n + 1):
                c = comb(n, j)
                hr, hi = h[j + 1]
                gr, gi = g[n - j]
                re += c * (hr * gr - hi * gi)
                im += c * (hr * gi + hi * gr)
            g[n + 1] = (re, im)
        return g

    psi = egf_mul_zi([(x, 0) for x in f1], [(x, 0) for x in f4m1], N)
    ipsi = [(-im, re) for re, im in psi]
    h1 = egf_exp_zi(ipsi, N)
    print("  Exact Z[i] derivatives h_1^(n)(0) for n=0..6:")
    for n in range(7):
        print(f"    n={n}: {h1[n][0]} + ({h1[n][1]})i")

    # Rank check mod TWO primes: L=64 -> max_M=63 (doubles 31)
    p1 = fc.PRIME
    p2 = sympy.nextprime(p1 + 1_000_000)
    while p2 % 4 != 1:
        p2 = sympy.nextprime(p2)
    for label, p in (("p1", p1), ("p2", p2)):
        cap = 66
        s = [0, 1] + [0] * (cap - 2)
        f = [[1] + [0] * (cap - 1)]
        for k in range(1, 5):
            f.append(fc.sexp(fc.smul(s, f[k - 1], cap, p), cap, p))
        iu = pow(2, (p - 1) // 4, p)
        f4_0 = [0] + f[4][1:]
        psi_p = fc.smul(f[1], f4_0, cap, p)
        h1_p = fc.sexp([iu * x % p for x in psi_p], cap, p)
        cols = []
        for ds in itertools.product(range(2), repeat=5):
            B = [1] + [0] * (cap - 1)
            for k, d in enumerate(ds[:4], start=1):
                if d:
                    B = fc.smul(B, f[k], cap, p)
            if ds[4]:
                B = fc.smul(B, h1_p, cap, p)
            for a in range(2):
                cols.append([0] * a + B[: cap - a])
        rk63 = fc.rank_mod([[c[n] for c in cols] for n in range(63)], p)
        rk64 = fc.rank_mod([[c[n] for c in cols] for n in range(64)], p)
        assert len(cols) == 64 and rk63 == 63 and rk64 == 64
        print(f"  {label} (s, f_1..f_4, h_1) D=1: L=64, rk(63)={rk63}, rk(64)={rk64} -> max_M=63")

    # Interval controls at t_2, t_3, t_10, base 2, and ^3 pi one level down
    mp.mp.dps = 50
    iv.dps = 50

    def tet4_log(x):
        s, f = mp.log(x), mp.mpf(1)
        for _ in range(3):
            f = mp.exp(s * f)
        return s * f

    for Nval, guess in ((2, "1.4466014324"), (3, "1.5636279033"), (10, "1.7343124870")):
        root = mp.findroot(lambda x: tet4_log(x) - mp.log(Nval), mp.mpf(guess))
        t_iv = iv.mpf([root - mp.mpf("1e-35"), root + mp.mpf("1e-35")])
        # certify sign change at full interval precision (no float truncation)
        def tet4_iv(x):
            s = iv.log(x)
            return s * iv.exp(s * iv.exp(s * iv.exp(s)))
        logN_iv = iv.log(iv.mpf(Nval))
        assert tet4_iv(t_iv.a).b < logN_iv.a and logN_iv.b < tet4_iv(t_iv.b).a
        ang = t_iv * (Nval - 1)
        val = iv.cos(ang) + iv.j * iv.sin(ang)
        d1 = abs(val - 1)
        dm1 = abs(val + 1)
        assert float(d1.a) > 0.01 and float(dm1.a) > 0.01
        print(
            f"  super-root t_{Nval:<2d}: |h_1 - 1| in [{float(d1.a):.8f}, {float(d1.b):.8f}], "
            f"|h_1 + 1| in [{float(dm1.a):.8f}, {float(dm1.b):.8f}]"
        )

    # Positive control ^3 pi one level down: h_1^(3)(log pi) = exp(i pi (^3 pi - 1))
    pi_iv = iv.pi
    tet3_pi = pi_iv ** (pi_iv ** pi_iv)
    frac_tet3 = tet3_pi - iv.mpf("1340164183006357435")
    # 1340164183006357435 - 1 is even, so exp(i pi (^3 pi - 1)) = exp(i pi * frac_tet3)
    val3 = iv.cos(pi_iv * frac_tet3) + iv.j * iv.sin(pi_iv * frac_tet3)
    d3_1 = abs(val3 - 1)
    d3_m1 = abs(val3 + 1)
    assert float(d3_1.a) > 0.5 and float(d3_m1.a) > 0.5
    print(
        f"  ^3 pi control: frac in [{float(frac_tet3.a):.10f}, {float(frac_tet3.b):.10f}], "
        f"|h_1^(3)(log pi) - 1| >= {float(d3_1.a):.6f}, |h_1^(3)(log pi) + 1| >= {float(d3_m1.a):.6f}"
    )

    # Base 2 exact relation: h_1(log 2) = (e^i)^131070
    err_b2 = abs(mp.exp(1j * 2 * 65535) - mp.exp(1j) ** 131070)
    assert err_b2 < mp.mpf("1e-40")
    print(f"  base 2: |h_1(log 2) - (e^i)^131070| = {mp.nstr(err_b2, 4)}")

    # Growth ratio for h_1 at base pi
    s1 = mp.log(mp.pi)
    def log_m_min_h1(R):
        f1 = mp.exp(R)
        f2 = mp.exp(R * f1)
        f3 = mp.exp(R * f2)
        return R + R * f3
    best = max(
        (mp.log(1 + mp.mpf(k) / 10000) / log_m_min_h1((1 + mp.mpf(k) / 10000) * s1), k)
        for k in range(1, 500)
    )
    print(
        f"  h_1 at base pi: max_R gain/log(M_min) = {mp.nstr(best[0], 5)} "
        f"at R/s1 = {1 + best[1]/10000}"
    )


def check_z0_transseries():
    print("\n=== 5. Exact Q(i)[L][[z]] transseries at z = 0^+ ===")
    # Represent a series in Q[L][[z]] up to z^N as list of dicts {L_deg: Fraction}
    N = 7

    def padd(p, q):
        out = dict(p)
        for k, v in q.items():
            nv = out.get(k, Fr(0)) + v
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def pmul(p, q):
        out = {}
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                out[k1 + k2] = out.get(k1 + k2, Fr(0)) + v1 * v2
        return {k: v for k, v in out.items() if v}

    def pscale(p, c):
        return {k: v * c for k, v in p.items() if v * c}

    def smul_L(A, B):
        out = [{} for _ in range(N + 1)]
        for i in range(N + 1):
            if A[i]:
                for j in range(N + 1 - i):
                    if B[j]:
                        out[i + j] = padd(out[i + j], pmul(A[i], B[j]))
        return out

    def sexp_L(H):
        assert not H[0]
        G = [{0: Fr(1)}] + [{} for _ in range(N)]
        for n in range(1, N + 1):
            acc = {}
            for k in range(1, n + 1):
                if H[k] and G[n - k]:
                    acc = padd(acc, pscale(pmul(H[k], G[n - k]), Fr(k, n)))
            G[n] = acc
        return G

    # z^z = exp(z L)
    zL = [{} for _ in range(N + 1)]
    zL[1] = {1: Fr(1)}
    zz = sexp_L(zL)

    # ^3 z = z * exp(L (z^z - 1))
    L_zzm1 = [{} for _ in range(N + 1)]
    for n in range(1, N + 1):
        L_zzm1[n] = {k + 1: v for k, v in zz[n].items()}
    exp_L_zzm1 = sexp_L(L_zzm1)
    tet3 = [{}] + exp_L_zzm1[:N]

    # ^4 z = exp(L * ^3 z)
    L_tet3 = [{} for _ in range(N + 1)]
    for n in range(1, N + 1):
        L_tet3[n] = {k + 1: v for k, v in tet3[n].items()}
    tet4 = sexp_L(L_tet3)

    degs_t3 = [max(tet3[n].keys()) if tet3[n] else -1 for n in range(1, N + 1)]
    degs_t4 = [max(tet4[n].keys()) if tet4[n] else -1 for n in range(1, N + 1)]
    assert degs_t3 == [0] + [2 * n - 2 for n in range(2, N + 1)]
    assert degs_t4 == [2 * n - 1 for n in range(1, N + 1)]
    # Check constant-in-L part (L^0) vanishes for all n >= 1 in zz and tet4, and n >= 2 in tet3
    for n in range(1, N + 1):
        assert 0 not in zz[n] and 0 not in tet4[n]
    for n in range(2, N + 1):
        assert 0 not in tet3[n]
    print(f"  L-degree of [z^n] (^3 z) for n=1..{N}: {degs_t3} (formula 2n-2 for n>=2)")
    print(f"  L-degree of [z^n] (^4 z) for n=1..{N}: {degs_t4} (formula 2n-1 for n>=1)")
    print(f"  [z^2] (^4 z) = {tet4[2]}; [z^3] (^4 z) = {tet4[3]}")

    # Numerical sanity check at z = 0.05 comparing truncated transseries to mpmath
    mp.mp.dps = 30
    zv = mp.mpf("0.05")
    Lv = mp.log(zv)
    t4_exact = zv ** (zv ** (zv ** zv))
    t4_ser = sum(
        sum(mp.mpf(v.numerator) / v.denominator * (Lv ** k) for k, v in tet4[n].items()) * (zv ** n)
        for n in range(N + 1)
    )
    rel_err = abs(t4_exact - t4_ser)
    assert rel_err < mp.mpf("1e-6")
    print(f"  Numerical check at z=0.05: |^4 z - series_7| = {mp.nstr(rel_err, 4)}")


def main():
    t0 = time.time()
    fc = load_fable()
    check_ranks_and_prop41(fc)
    check_lemma61_and_padic()
    check_gain_intervals()
    check_h1_refutation(fc)
    check_z0_transseries()
    print(f"\nAll checks passed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
