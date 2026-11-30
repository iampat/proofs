"""Round 7, Lens L11 (Claude Fable 5.2): exact counts behind fable_kill_L11.md.

Architecture audited: an auxiliary polynomial F(s) = P(s, f_1, ..., f_4 [, sixth function]) with
f_k(s) = ^k(e^s), vanishing to order M at the arithmetic point s = 0 and evaluated at s_1 = log(base).

Subcommands (python fable_L11_counts.py <cmd> ...):
  entries                 size of the integers n! [s^n] f_k(s) against n!            (kill, section 3.1)
  gain                    central indices and Schwarz gain against log M             (section 3.3)
  lll DEGS M              shortest auxiliary polynomial (exact kernel + LLL) and its
                          value at bases 2, 3, pi, e, the super-root t_10 and s = 0.1                  (section 3.4)
                          DEGS = D_0,D_1,...,D_h  (degrees in s, f_1, ..., f_h)
  rank VARIANT D DX CAP   largest vanishing order at s = 0, exact rank mod a prime    (section 4)
                          VARIANT in {none, G, kernel, twist}
  charts                  denominators in the z-chart at z = 1 and in two other charts (section 6.1)
  halfplane               growth of T_4 on rays of the left half-plane               (section 6.3)
  lattice                 base 2: tower values on j log 2 + 2 pi i k                  (section 5)

Only mpmath and sympy are needed. Everything is exact except the evaluations in `lll`, `gain`
and `halfplane`, which use mpmath at 400, 40 and 30 digits.
"""
import itertools
import sys
import time
from fractions import Fraction as Fr
from math import comb, exp, factorial, lcm, lgamma, log

import mpmath as mp

# ----------------------------------------------------------------------------- exact EGF arithmetic
# A series sum a_n s^n / n! is stored as the integer list [a_0, a_1, ...].


def egf_exp(h, n_max):
    g = [1] + [0] * n_max
    for n in range(n_max):
        g[n + 1] = sum(comb(n, j) * h[j + 1] * g[n - j] for j in range(n + 1))
    return g


def times_s(f, n_max):
    return [0] + [n * f[n - 1] for n in range(1, n_max + 1)]


def tree_series(n_max, height):
    """T_0, ..., T_{height-1} with T_k = s * ^k(e^s); f_k = exp(T_{k-1})."""
    T = [[0, 1] + [0] * (n_max - 1)]
    for k in range(1, height):
        T.append(times_s(egf_exp(T[k - 1], n_max), n_max))
    return T


def cmd_entries():
    N = 160
    T = tree_series(N, 5)
    f = {k: egf_exp(T[k - 1], N) for k in range(1, 5)}
    assert T[2][10] == 2936080 and T[3][10] == 90466480 and T[4][10] == 354648160  # Phase 0 table
    print("a_{k,n} = n! [s^n] ^k(e^s);  r_n = (n!/a_{k,n})^(1/n)")
    print("   n  k  log a/(n log n)  log a/log n!    r_n")
    for n in (20, 40, 80, 160):
        for k in (1, 2, 3, 4):
            la, lf = log(f[k][n]), lgamma(n + 1)
            print(f"{n:4d}  {k}     {la / (n * log(n)):.4f}        {la / lf:.4f}    {exp((lf - la) / n):.4f}")
    for k in (2, 3, 4):
        above = [n for n in range(1, N + 1) if f[k][n] > factorial(n)]
        below = [n for n in range(1, N + 1) if f[k][n] <= factorial(n)]
        print(f"k={k}: a_(k,n) > n! for {len(above)} of the n in 1..{N}; "
              f"exceptions n = {below if len(below) <= 12 else str(below[:12]) + ' ...'}")


# ----------------------------------------------------------------------------- gain against cost


def cmd_gain():
    mp.mp.dps = 40

    def data(s):
        f = [mp.mpf(1)]
        for _ in range(4):
            f.append(mp.exp(s * f[-1]))
        nu = [mp.mpf(0)]                      # nu_k = s d/ds log f_k = s f_{k-1} (1 + nu_{k-1})
        for k in range(1, 5):
            nu.append(s * f[k - 1] * (1 + nu[k - 1]))
        return f, nu

    print("central index (position of the largest Taylor term of f_k at radius s_1)")
    for name, s in (("log 2", mp.log(2)), ("log 3", mp.log(3)), ("1", mp.mpf(1)), ("log pi", mp.log(mp.pi))):
        f, nu = data(s)
        print(f"  s_1 = {name:6s}: f_2 {mp.nstr(nu[2], 6)}, f_3 {mp.nstr(nu[3], 6)}, f_4 {mp.nstr(nu[4], 6)};"
              f"  log10 f_4(s_1) = {mp.nstr(s * f[3] / mp.log(10), 8)}")

    def log_m_min(R):                         # log of M_min(R) = log f_4(R) = R * ^3(e^R)
        return mp.log(R) + R * mp.exp(R * mp.exp(R))

    s1 = mp.log(mp.pi)
    print("\nbase pi: a radius R is usable only when M >= M_min(R) = log f_4(R)")
    print("  R/s_1   gain per order   log10 M_min     gain / log M_min")
    for ratio in ("1.05", "1.096", "1.2", "1.5", "2", "2.718281828"):
        r = mp.mpf(ratio)
        lm = log_m_min(r * s1)
        print(f"  {ratio:11s} {mp.nstr(mp.log(r), 5):>8s}   {mp.nstr(lm / mp.log(10), 6):>12s}     {mp.nstr(mp.log(r) / lm, 4)}")
    for name, s in (("log pi", mp.log(mp.pi)), ("log 3", mp.log(3)), ("1", mp.mpf(1)), ("log 2", mp.log(2))):
        best = max(((mp.log(1 + mp.mpf(k) / 1000) / log_m_min((1 + mp.mpf(k) / 1000) * s), k) for k in range(1, 3000)))
        print(f"  s_1 = {name:6s}: max over R of gain / log M_min = {mp.nstr(best[0], 4)} at R/s_1 = {1 + best[1] / 1000}")


# ----------------------------------------------------------------------------- kernel lattice + LLL


def monomial_egf(a, ds, T, n_max):
    h = [0] * (n_max + 1)
    for k, d in enumerate(ds):
        if d:
            for n in range(n_max + 1):
                h[n] += d * T[k][n]
    g = egf_exp(h, n_max)
    out = [0] * (n_max + 1)
    for n in range(a, n_max + 1):
        out[n] = (factorial(n) // factorial(n - a)) * g[n - a]
    return out


def system(degs, M):
    """Rows n < M: the integers n! [s^n] of every monomial s^a f_1^{d_1} ... f_h^{d_h}."""
    T = tree_series(M, len(degs) - 1)
    monos = list(itertools.product(*[range(D + 1) for D in degs]))
    cols = [monomial_egf(m[0], m[1:], T, M) for m in monos]
    return monos, [[cols[j][n] for j in range(len(monos))] for n in range(M)]


def kernel_short(A, L):
    from sympy import QQ, ZZ
    from sympy.polys.matrices import DomainMatrix
    M = len(A)
    big = max(abs(x) for row in A for x in row)
    W = 1 << (big.bit_length() // 2 + 64 + 4 * L)
    rows = [[1 if i == j else 0 for i in range(L)] + [W * A[n][j] for n in range(M)] for j in range(L)]
    red = DomainMatrix(rows, (L, L + M), ZZ).lll(delta=QQ(3, 4)).to_list()
    return [[int(x) for x in r[:L]] for r in red if all(x == 0 for x in r[L:])]


def cmd_lll(degs, M):
    t0 = time.time()
    monos, A = system(degs, M)
    L, h = len(monos), len(degs) - 1
    ker = kernel_short(A, L)
    assert len(ker) == L - M, "kernel rank differs from L - M"
    ker.sort(key=lambda v: max(abs(x) for x in v))
    P = ker[0]
    H = max(abs(x) for x in P)
    _, A2 = system(degs, M + 12)
    order = next((n for n in range(M + 12) if sum(A2[n][j] * P[j] for j in range(L)) != 0), None)
    big = max(abs(x) for r in A for x in r)
    print(f"degs={degs} L={L} M={M} order_at_0={order} log H={log(H):.2f} "
          f"log max entry={log(big):.1f} Siegel bound M b/(L-M)={M * log(big) / (L - M):.1f} time={time.time() - t0:.0f}s")
    mp.mp.dps = 400
    def tet4_log(x):                       # log(^4 x) for real x > 1
        s, f = mp.log(x), mp.mpf(1)
        for _ in range(3):
            f = mp.exp(s * f)
        return s * f
    t10 = mp.findroot(lambda x: tet4_log(x) - mp.log(10), mp.mpf("1.7343124870"))   # super-root: ^4 t = 10
    assert abs(t10 - mp.mpf("1.7343124870")) < mp.mpf(10) ** -9                     # Phase 0 value
    for name, s1 in (("base 2", mp.log(2)), ("base 3", mp.log(3)), ("base pi", mp.log(mp.pi)),
                     ("base e", mp.mpf(1)), ("t_10", mp.log(t10)), ("s=0.1", mp.mpf("0.1"))):
        v, f = [s1], mp.mpf(1)
        for _ in range(h):
            f = mp.exp(s1 * f)
            v.append(f)
        val, top = mp.mpf(0), mp.mpf(0)
        for coef, m in zip(P, monos):
            term = mp.mpf(coef)
            for x, e in zip(v, m):
                term *= x ** e
            val += term
            top = max(top, abs(term))
        S = -mp.log(abs(val))
        print(f"   {name:8s} log|F(s_1)| = {mp.nstr(-S, 8):>13s}   log max|term| = {mp.nstr(mp.log(top), 8):>13s}"
              f"   S/log H = {mp.nstr(S / log(H), 5)}")


# ----------------------------------------------------------------------------- exact rank counts

PRIME = 2305843009213693973          # prime, congruent to 1 mod 4


def smul(a, b, N, p):
    out = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                if b[j]:
                    out[i + j] = (out[i + j] + x * b[j]) % p
    return out


def sexp(h, N, p):
    g = [0] * N
    g[0] = 1
    for n in range(1, N):
        g[n] = sum(k * h[k] * g[n - k] for k in range(1, n + 1)) % p * pow(n, -1, p) % p
    return g


def rank_mod(rows, p):
    rows = [r[:] for r in rows]
    rk = 0
    for c in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                fct = rows[i][c]
                rows[i] = [(x - fct * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows):
            break
    return rk


def build_columns(variant, D, DX, N, p):
    """One column per unknown coefficient; keys (n, j) = coefficient of s^n X^j of the auxiliary function.
    none  : five functions s, f_1..f_4
    G     : sixth function exp(i (e^s - 1)), jets in Z[i]
    kernel: sixth function exp(X (f_4 - 1)), X formal (X = 2 pi i)
    twist : sixth function exp(X s),          X formal (X = i pi / log pi)"""
    s = [0, 1] + [0] * (N - 2)
    f = [[1] + [0] * (N - 1)]
    for k in range(1, 5):
        f.append(sexp(smul(s, f[k - 1], N, p), N, p))
    finv = [1] * (N + 1)
    for n in range(1, N + 1):
        finv[n] = finv[n - 1] * pow(n, -1, p) % p

    def power(base, d):
        out = [1] + [0] * (N - 1)
        for _ in range(d):
            out = smul(out, base, N, p)
        return out

    if variant == "G":
        iu = pow(2, (p - 1) // 4, p)
        assert iu * iu % p == p - 1
        es1 = f[1][:]
        es1[0] = 0
        six = sexp([iu * x % p for x in es1], N, p)
    if variant == "kernel":
        phi = f[4][:]
        phi[0] = 0
        phij = [[1] + [0] * (N - 1)]
        for _ in range(1, N):
            phij.append(smul(phij[-1], phi, N, p))
    cols = []
    for ds in itertools.product(range(D + 1), repeat=4):
        B = [1] + [0] * (N - 1)
        for k, d in enumerate(ds, start=1):
            B = smul(B, power(f[k], d), N, p)
        for d5 in (range(D + 1) if variant != "none" else [0]):
            if d5 == 0:
                comp = {0: B}
            elif variant == "G":
                comp = {0: smul(B, power(six, d5), N, p)}
            elif variant == "kernel":
                comp = {j: [x * pow(d5, j, p) % p * finv[j] % p for x in smul(B, phij[j], N, p)] for j in range(N)}
            else:
                comp = {j: [x * pow(d5, j, p) % p * finv[j] % p for x in [0] * j + B[:N - j]] for j in range(N)}
            for a in range(D + 1):
                for e in range(DX + 1):
                    col = {}
                    for j, ser in comp.items():
                        for n in range(a, N):
                            if ser[n - a]:
                                col[(n, j + e)] = ser[n - a]
                    cols.append(col)
    return cols


def cmd_rank(variant, D, DX, cap):
    cols = build_columns(variant, D, DX, cap, PRIME)
    L, best = len(cols), None
    keys_all = sorted({k for c in cols for k in c})
    for M in range(1, cap + 1):
        keys = [k for k in keys_all if k[0] < M]
        rk = rank_mod([[c.get(k, 0) for c in cols] for k in keys], PRIME)
        if rk >= L:
            print(f"variant={variant} D={D} DX={DX}: unknowns L={L}; largest M with a nonzero solution = {best}; "
                  f"at M={M}: scalar conditions={len(keys)}, rank={rk}")
            return
        best = M
    print(f"variant={variant} D={D} DX={DX}: unknowns L={L}; a nonzero solution still exists at the cap M={cap}")


# ----------------------------------------------------------------------------- charts and half-plane


def cmd_charts():
    N = 61

    def mul(a, b):
        out = [Fr(0)] * N
        for i, x in enumerate(a):
            if x:
                for j in range(N - i):
                    if b[j]:
                        out[i + j] += x * b[j]
        return out

    def fexp(h):
        g = [Fr(0)] * N
        g[0] = Fr(1)
        for n in range(1, N):
            g[n] = sum(k * h[k] * g[n - k] for k in range(1, n + 1)) / n
        return g

    def first_bad(ser, p):
        return next((n for n, c in enumerate(ser) if c.denominator % p == 0), None)

    logz = [Fr(0)] + [Fr((-1) ** (n + 1), n) for n in range(1, N)]
    z = [Fr(1), Fr(1)] + [Fr(0)] * (N - 2)
    zz = fexp(mul(z, logz))
    z3 = fexp(mul(logz, zz))
    z4 = fexp(mul(logz, z3))
    print("z-chart at z = 1 (w = z - 1):  z^z =", " + ".join(f"({c}) w^{n}" for n, c in enumerate(zz[:8])))
    for name, ser in (("z^z", zz), ("^3 z", z3), ("^4 z", z4)):
        row = []
        for n in (20, 40, 60):
            den = 1
            for c in ser[:n + 1]:
                den = lcm(den, c.denominator)
            row.append(f"n={n}: {log(den) / (n * log(n)):.3f}")
        print(f"  {name:5s} log lcm(denominators up to n)/(n log n): {'; '.join(row)};"
              f"  first index with 3, 5, 7 in a denominator: {[first_bad(ser, p) for p in (3, 5, 7)]}")
    for name, u in (("u = 1 + q", [Fr(1), Fr(1)] + [Fr(0)] * (N - 2)), ("u = 1/(1-q)", [Fr(1)] * N),
                    ("u = 1 + q + q^2", [Fr(1)] * 3 + [Fr(0)] * (N - 3))):
        um1 = u[:]
        um1[0] = Fr(0)
        s, pw = [Fr(0)] * N, [Fr(1)] + [Fr(0)] * (N - 1)
        for j in range(1, N):
            pw = mul(pw, um1)
            s = [a + Fr((-1) ** (j + 1), j) * b for a, b in zip(s, pw)]
        v = fexp(mul(s, u))
        print(f"  chart with e^s = {name}: first index where exp(s e^s) has p in a denominator, "
              f"p = 3, 5, 7, 11, 13: {[first_bad(v, p) for p in (3, 5, 7, 11, 13)]}")


def cmd_lattice():
    """Base 2 true negative: on j log 2 + 2 pi i k the tower functions are integers and the kernel function is 1."""
    mp.mp.dps = 260                                       # f_3 reaches 2^512 at j = 2
    for j, k in ((1, 1), (2, -3), (1, 5)):
        s = j * mp.log(2) + 2j * mp.pi * k
        f = [mp.mpc(1)]
        for _ in range(3):
            f.append(mp.exp(s * f[-1]))
        want = [2 ** j, 2 ** (j * 2 ** j), mp.mpf(2) ** (j * 2 ** (j * 2 ** j))]
        errs = [abs(f[i + 1] / want[i] - 1) for i in range(3)]
        ker = abs(mp.exp(2j * mp.pi * f[3]) - 1)          # kernel function one level down, exp(2 pi i f_3)
        print(f"  s = {j} log 2 + 2 pi i ({k}): relative distance of f_1, f_2, f_3 from 2^j, 2^(j 2^j), 2^(j 2^(j 2^j)): "
              f"{[mp.nstr(e, 2) for e in errs]};  |exp(2 pi i f_3) - 1| = {mp.nstr(ker, 2)}")
    R = 2 * mp.pi
    print("  smallest order M at which a disc reaching the next arithmetic point 2 pi i is usable: "
          f"log10 log10 M_min(2 pi) = {mp.nstr(mp.log10((mp.log(R) + R * mp.exp(R * mp.exp(R))) / mp.log(10)), 6)}")


def cmd_halfplane():
    mp.mp.dps = 30

    def log_abs_t4(s):
        f = mp.mpc(1)
        for _ in range(4):
            w = s * f
            if abs(w.real) > 1e6:
                return mp.inf if w.real > 0 else -mp.inf
            f = mp.exp(w)
        return mp.log(abs(s * f)) if f != 0 else -mp.inf

    print("sup over 0 < rho <= 200 of log(|T_4(s)| / |s|) on the ray s = -rho e^{i phi}")
    for deg in (0, 30, 60, 75, 85):
        phi = mp.radians(deg)
        m = max(log_abs_t4(-mp.mpf(k) / 4 * mp.exp(1j * phi)) - mp.log(mp.mpf(k) / 4) for k in range(1, 801))
        print(f"  phi = {deg:2d} degrees: {mp.nstr(m, 6)}")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "entries":
        cmd_entries()
    elif cmd == "gain":
        cmd_gain()
    elif cmd == "lll":
        cmd_lll(tuple(int(x) for x in sys.argv[2].split(",")), int(sys.argv[3]))
    elif cmd == "rank":
        cmd_rank(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
    elif cmd == "charts":
        cmd_charts()
    elif cmd == "halfplane":
        cmd_halfplane()
    elif cmd == "lattice":
        cmd_lattice()
    else:
        print(__doc__)
