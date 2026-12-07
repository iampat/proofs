"""Round 9 Move 1, order `breaker`, Tasks 3.1 and 3.3.

3.1  Bases 2 and 3, exact integer arithmetic: H holds and explicit polynomial relations among
     (b, log b, b^b, ^3 b).
3.3  Height-3 scale model: the integer part and fractional part of ^3 pi = pi^(pi^pi), and
     pi - s where s < pi is the real number with ^3 s = floor(^3 pi). Two methods:
     A. mpmath.iv; B. gmpy2 (MPFR) with directed rounding.
"""
import gmpy2
import mpmath
from mpmath import mp, iv

out = []


def ep(x):
    a, b = x._mpi_
    return mp.make_mpf(a), mp.make_mpf(b)


def say(s):
    out.append(s)
    print(s, flush=True)


# ---------------- 3.1 bases 2 and 3 (exact) ----------------
say("Task 3.1 (exact integers)")
for b in (2, 3):
    t2 = b ** b
    t3 = b ** t2
    say(f"  b={b}: b^b={t2}, ^3b=b^(b^b)={t3}")
    if b == 2:
        t4 = b ** t3
        say(f"  ^4 2 = 2^{t3} = {t4}; equals 65536: {t4 == 65536}")
        # relations among (X1, X2, X3, X4) = (b, log b, b^b, ^3 b)
        rels = {"X1 - 2": 2 - 2, "X3 - 4": t2 - 4, "X4 - 16": t3 - 16,
                "X3 - X1^2": t2 - b ** 2, "X4 - X3^2": t3 - t2 ** 2}
    else:
        say(f"  ^4 3 = 3^{t3}: an integer, since the exponent {t3} is a positive integer "
            f"(3^27 = 7625597484987: {t3 == 7625597484987})")
        rels = {"X1 - 3": 3 - 3, "X3 - 27": t2 - 27, "X3 - X1^3": t2 - b ** 3,
                "X4 - 7625597484987": t3 - 7625597484987, "X4 - X3^9": t3 - t2 ** 9}
    for k, v in rels.items():
        say(f"    {k} = {v}")

# ---------------- 3.3 height-3 scale model ----------------
PREC = 400  # bits
say(f"\nTask 3.3 (PREC={PREC} bits; mpmath {mpmath.__version__}, gmpy2 {gmpy2.version()}, {gmpy2.mpfr_version()})")

# Method A: mpmath.iv
iv.prec = PREC
mp.prec = PREC + 64  # so that floor() and subtraction on endpoints below are exact
PI = iv.pi
L = iv.log(PI)
V = iv.exp(PI * L)
U = iv.exp(V * L)
say(f"  A (iv):   ^3 pi in [{iv.nstr(U, 40)}]")
Ua, Ub = ep(U)
say(f"            endpoints: {mpmath.nstr(Ua, 45)} .. {mpmath.nstr(Ub, 45)}")

# Method B: MPFR, RoundDown chain from lower pi, RoundUp chain from upper pi
def tower3(rnd):
    with gmpy2.local_context(gmpy2.context(precision=PREC, round=rnd)):
        p = gmpy2.const_pi()
        l = gmpy2.log(p)
        v = gmpy2.exp(p * l)
        u = gmpy2.exp(v * l)
    return p, u

pd, ud = tower3(gmpy2.RoundDown)
pu, uu = tower3(gmpy2.RoundUp)
say(f"  B (mpfr): ^3 pi in [{ud:.45g}, {uu:.45g}]")

M_A = int(mpmath.floor(Ua)), int(mpmath.floor(Ub))
with gmpy2.local_context(gmpy2.context(precision=PREC, round=gmpy2.RoundDown)):
    M_B = int(gmpy2.floor(ud)), int(gmpy2.floor(uu))
say(f"  floor: A {M_A}, B {M_B}; expected 1340164183006357435")
M = M_A[0]
assert M_A[0] == M_A[1] == M_B[0] == M_B[1] == 1340164183006357435
with gmpy2.local_context(gmpy2.context(precision=PREC, round=gmpy2.RoundDown)):
    fd = ud - M
with gmpy2.local_context(gmpy2.context(precision=PREC, round=gmpy2.RoundUp)):
    fu = uu - M
say(f"  fractional part: A [{mpmath.nstr(Ua - M, 15)}, {mpmath.nstr(Ub - M, 15)}], B [{fd:.15g}, {fu:.15g}]")

# s: ^3 s = M, s just below pi. Locate by Newton (non-certified), then certify by sign tests.
mp.prec = PREC + 64
g = lambda x: mp.exp(mp.exp(x * mp.log(x)) * mp.log(x)) - M
s_approx = mp.findroot(g, mp.pi - mp.mpf("2e-21"))
scale = PREC - 40
m = int(mp.floor(s_approx * mp.mpf(2) ** scale))
lo_me, hi_me = (m - 1, -scale), (m + 1, -scale)
exact = lambda me: mp.make_mpf(mpmath.libmp.from_man_exp(*me))

# A: iv sign test of ^3 x - M at lo and hi
def t3_iv(x):
    l = iv.log(x)
    return iv.exp(iv.exp(x * l) * l)

okA = ep(t3_iv(iv.mpf(exact(lo_me))) - M)[1] < 0 and ep(t3_iv(iv.mpf(exact(hi_me))) - M)[0] > 0
dA = iv.pi - iv.mpf([exact(lo_me), exact(hi_me)])

# B: MPFR sign test (RoundUp chain at lo gives an upper bound of ^3 lo; RoundDown at hi a lower bound)
def t3_mpfr(me, rnd):
    with gmpy2.local_context(gmpy2.context(precision=PREC, round=rnd)):
        x = gmpy2.mul_2exp(gmpy2.mpfr(me[0]), me[1])
        l = gmpy2.log(x)
        return gmpy2.exp(gmpy2.exp(x * l) * l), x

up_lo, xlo = t3_mpfr(lo_me, gmpy2.RoundUp)
dn_hi, xhi = t3_mpfr(hi_me, gmpy2.RoundDown)
okB = (up_lo < M) and (dn_hi > M)
with gmpy2.local_context(gmpy2.context(precision=PREC, round=gmpy2.RoundDown)):
    dB_lo = pd - xhi
with gmpy2.local_context(gmpy2.context(precision=PREC, round=gmpy2.RoundUp)):
    dB_hi = pu - xlo
say(f"  s: sign tests (root of ^3 x = M inside [lo, hi]): A {okA}, B {okB}")
dAa, dAb = ep(dA)
say(f"  pi - s: A [{mpmath.nstr(dAa, 12)}, {mpmath.nstr(dAb, 12)}]; B [{dB_lo:.12g}, {dB_hi:.12g}]")

with open("height3_and_bases.txt", "w") as fh:
    fh.write("\n".join(out) + "\n")
