"""Round 7, Generation B, Lens L12 (wild card): checks behind genB_resurrection_L12.md.

Run:  /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python genB_checks_L12.py

Part A reruns the numerical table of kill_L12.md Section 4 (that memo committed no script).
Part B holds the screens used on the Generation B candidates.

Everything here is floating point (mpmath, 120 digits) or exact rational arithmetic.
It illustrates and falsifies. It certifies nothing.
"""

from fractions import Fraction
from math import factorial

import mpmath as mp

mp.mp.dps = 120
PI = mp.pi
LAM = mp.log(PI)


def tower(x, h):
    """Height-h power tower of x (principal branch)."""
    v = mp.mpf(1)
    for _ in range(h):
        v = mp.power(x, v)
    return v


def super_root(n, h, lo, hi):
    """Real t in (lo, hi) with tower(t, h) = n, by bisection on the logarithm."""
    target = mp.log(n)

    def f(t):
        return tower(t, h - 1) * mp.log(t) - target

    lo, hi = mp.mpf(lo), mp.mpf(hi)
    assert f(lo) < 0 < f(hi)
    for _ in range(600):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# --------------------------------------------------------------------------
# Part A. Rerun of kill_L12.md Section 4
# --------------------------------------------------------------------------

section("A1. Escaping-ray threshold against small super-roots (kill_L12 row 1)")
t2 = super_root(2, 4, 1.2, 1.9)
t3 = super_root(3, 4, 1.2, 1.9)
t10 = super_root(10, 4, 1.2, 1.9)
t65536 = super_root(65536, 4, 1.9, 2.1)
e1e = mp.e ** (1 / mp.e)
print("e^(1/e)   =", mp.nstr(e1e, 12))
print("t_2       =", mp.nstr(t2, 12), "   t_2 - e^(1/e) =", mp.nstr(t2 - e1e, 6))
print("t_3       =", mp.nstr(t3, 12))
print("t_10      =", mp.nstr(t10, 12))
print("t_65536   =", mp.nstr(t65536, 12))

section("A2. The pair (F_alpha, G_N) and the height-3 control (kill_L12 row 2)")


def F(alpha, s):
    return mp.exp(1j * alpha * mp.exp(s)) + 1


for n, t in ((2, t2), (3, t3), (10, t10), (65536, t65536)):
    s0 = mp.log(t)
    a = PI / t
    print(
        f"N={n:6d}  |F_alphaN(s0)|={mp.nstr(abs(F(a, s0)), 3)}"
        f"  |G_N(s0)|={mp.nstr(abs(tower(t, 4) - n), 3)}"
        f"  |F_1(s0)|={mp.nstr(abs(F(1, s0)), 5)}"
    )
tet3 = tower(PI, 3)
N3 = int(mp.floor(tet3))
tN3 = super_root(N3, 3, 3.0, 3.2)
aN3 = PI / tN3
print("floor(tet3 pi) =", N3, "  frac =", mp.nstr(tet3 - N3, 12))
print("pi - t_N3      =", mp.nstr(PI - tN3, 6))
print("alpha_N3 - 1   =", mp.nstr(aN3 - 1, 6))
print("|F_alphaN3(log t_N3)| =", mp.nstr(abs(F(aN3, mp.log(tN3))), 3))

section("A2'. F_alpha is a translate of F_1 (audit finding)")
worst = mp.mpf(0)
for s, a in ((0.3 + 0.7j, 1.37), (-1.1 + 2.0j, 0.61), (1.0 - 0.4j, 2.5), (0.2, aN3)):
    worst = max(worst, abs(F(a, s) - F(1, s + mp.log(a))))
print("max |F_alpha(s) - F_1(s + log alpha)| over the samples:", mp.nstr(worst, 3))
print("shift at N3: log(alpha_N3) =", mp.nstr(mp.log(aN3), 6))

section("A3. Theta cancellation (kill_L12 row 3)")


def theta3(y):
    return 1 + 2 * mp.nsum(lambda k: mp.exp(-PI * k * k * y), [1, mp.inf])


def theta_side(x, h):
    y = tower(x, h - 1) * mp.log(x) / x
    return theta3(y)


def series_side(x, h):
    v = tower(x, h)
    return 1 + 2 * mp.nsum(lambda k: v ** (-(k * k)), [1, mp.inf])


print("height 3, x = pi   : diff =", mp.nstr(theta_side(PI, 3) - series_side(PI, 3), 3))
print("height 3, x = t_N3 : diff =", mp.nstr(theta_side(tN3, 3) - series_side(tN3, 3), 3))
print("height 4, x = 2    : diff =", mp.nstr(theta_side(2, 4) - series_side(2, 4), 3))
y = mp.mpf("0.731")
print(
    "modular dual at y=0.731:",
    mp.nstr(theta3(y) - theta3(1 / y) / mp.sqrt(y), 3),
)

section("A4. Complex root spacing 2 pi / g'(log x), g(s) = s * tet3(e^s) (kill_L12 row 4)")


def gprime(x):
    s = mp.log(x)
    return mp.diff(lambda u: u * tower(mp.exp(u), 3), s)


for name, x in (("2", mp.mpf(2)), ("e", mp.e), ("3", mp.mpf(3)), ("pi", PI)):
    old = mp.mp.dps
    mp.mp.dps = 60
    print(f"x = {name:2s}: 2 pi / g' = {mp.nstr(2 * mp.pi / gprime(x), 5)}")
    mp.mp.dps = old
print("log10(tet4 e)  =", mp.nstr(tower(mp.e, 3) / mp.log(10), 12))
print("log10(tet4 pi) =", mp.nstr(tet3 * LAM / mp.log(10), 8))

section("A5. Carlson controls f_b(z) = sin(pi b^z) (kill_L12 row 5)")
print("sinh(pi) =", mp.nstr(mp.sinh(PI), 8))
for b in (2, 3):
    sup_axis = max(abs(mp.sin(PI * mp.power(b, 1j * yy / 10))) for yy in range(-400, 401))
    at_int = max(abs(mp.sin(PI * mp.power(b, k))) for k in range(6))
    print(f"b={b}: max |f(iy)| on a grid = {mp.nstr(sup_axis, 8)}   max |f(k)|, k<=5 = {mp.nstr(at_int, 3)}")
print("log|f_2(5 + 0.5i)| =", mp.nstr(mp.log(abs(mp.sin(PI * mp.power(2, 5 + 0.5j)))), 6))

section("A6. Tree coefficients t_{k,m} (kill_L12 row 6), exact arithmetic")
M = 61


def series_exp(a):
    """exp of a power series a (a[0] = 0), as a list of Fractions of length M."""
    e = [Fraction(0)] * M
    e[0] = Fraction(1)
    for n in range(1, M):
        e[n] = sum(k * a[k] * e[n - k] for k in range(1, n + 1)) / n
    return e


def T(k):
    """Ordinary coefficients of T_k(s) = s * tet_k(e^s); t_{k,m} = m! * coeff."""
    cur = [Fraction(0)] * M
    cur[1] = Fraction(1)  # T_0 = s
    for _ in range(k):
        ex = series_exp(cur)
        cur = [Fraction(0)] + ex[: M - 1]
    return cur


T2, T4 = T(2), T(4)
t4 = [int(T4[m] * factorial(m)) for m in range(M)]
print("t_{4,1..6}      =", t4[1:7], "  6^5 - 6! =", 6**5 - factorial(6))
print("t_{2,10}/10!    =", float(T2[10]), "   t_{2,25}/25! =", float(T2[25]))
print("t_{4,25}/25!    =", float(T4[25]))

# --------------------------------------------------------------------------
# Part B. Screens for the Generation B candidates
# --------------------------------------------------------------------------

section("B1. Two members of exp(lambda z) tied by exp(lambda_1) = lambda_2/(2i) (door of L4 Section 7)")
print("conditions: (a) exp(lambda_2) = 1   (b) tie: base = pi   (c) exp(lambda_2 * tet_h(base)) = 1")
lam2 = 2j * PI
rows = (
    ("2", mp.mpf(2), 4),
    ("3 (h=3)", mp.mpf(3), 3),
    ("t_2", t2, 4),
    ("t_10", t10, 4),
    ("t_N3 (h=3)", tN3, 3),
    ("pi (h=3)", PI, 3),
)
for name, b, h in rows:
    a_def = abs(mp.exp(lam2) - 1)
    b_def = abs(b - PI)
    c_def = abs(mp.exp(lam2 * tower(b, h)) - 1)
    print(f"{name:11s} (a) {mp.nstr(a_def, 2):>9s}   (b) {mp.nstr(b_def, 4):>12s}   (c) {mp.nstr(c_def, 4):>10s}")

section("B2. Integer-valued quantity containing pi^s at non-rational s (door of L8 Section 5)")
rho = tower(PI, 2)  # pi^pi
theta_N3 = mp.log(N3) / LAM  # twin exponent: pi^theta = N3 exactly
print("pi^pi                       =", mp.nstr(rho, 25))
print("twin theta = log N3 / log pi =", mp.nstr(theta_N3, 25))
print("pi^pi - theta               =", mp.nstr(rho - theta_N3, 6))
ball = lambda s: PI**s / mp.gamma(s + 1)  # volume of the unit ball in dimension 2s
print("V_{2 pi^pi} * Gamma(pi^pi+1) =", mp.nstr(ball(rho) * mp.gamma(rho + 1), 25), "(= tet3 pi, not an integer)")
print("V_{2 theta} * Gamma(theta+1) =", mp.nstr(ball(theta_N3) * mp.gamma(theta_N3 + 1), 25), "(= N3, an integer, with the true pi)")
print("r_d(1) = 2d at d = 2 pi^pi   =", mp.nstr(4 * rho, 12), "  (number of lattice vectors of norm 1, continued in d)")
print("r_d(1) = 2d at d = 2 tet3 pi : frac =", mp.nstr(4 * tet3 - mp.floor(4 * tet3), 8))

section("B3. Separation bound on a forced-small constant (doors of L7 Section 8 and L3 Section 9)")
# Under H, pi = N^(1/sigma), sigma = tet3 pi. For integers a, b >= 1 the algebraic number
# N^(b/a) has degree <= a and logarithmic height <= b log N, and
#   |pi - N^(b/a)| ~ pi * log(pi) * |a - b*sigma| / a.
# A transcendence measure |pi - alpha| > exp(-C d (log H + d log d)(1 + log d)) is violated only if
#   |a - b*sigma| < exp(-E),  E >= C * a * (b log N + a log a) * (1 + log a).
sigma = tet3
logN = sigma * LAM
print(f"{'b':>8s} {'a ~ b sigma':>14s} {'E with C = 1 (nats)':>22s} {'E with C = 2^40':>18s}")
for b in (1, 10, 10**6):
    a = b * sigma
    E1 = a * (b * logN + a * mp.log(a)) * (1 + mp.log(a))
    print(f"{b:8d} {mp.nstr(a, 6):>14s} {mp.nstr(E1, 5):>22s} {mp.nstr(E1 * 2**40, 5):>18s}")
print("precision that direct evaluation of tet4 pi needs: about", mp.nstr(logN, 6), "nats")
# Independent of the form of the measure: by the box principle every real number has algebraic
# approximations of degree <= d and height <= H of quality about H^(-d/2), so no lower bound stated
# for all such numbers can have an exponent below about (d/2) log H.
print("floor for any general measure, (d/2) log H at b = 1:", mp.nstr(sigma / 2 * logN, 5), "nats")


def partial_quotients(dps, count):
    mp.mp.dps = dps
    x = tower(mp.pi, 3)
    out = []
    for _ in range(count):
        a0 = int(mp.floor(x))
        out.append(a0)
        x = 1 / (x - a0)
    mp.mp.dps = 120
    return out


pq = partial_quotients(1300, 1000)
pq_second = partial_quotients(1700, 1000)
print("partial quotients 0..999 agree at 1300 and 1700 digits:", pq == pq_second)
big = sorted(((q, i) for i, q in enumerate(pq[1:], start=1)), reverse=True)[:5]
print("continued fraction of tet3 pi, partial quotients 1..999: five largest (value, index) =", big)
print("first twelve:", pq[1:13])

section("B4. Nesterenko's theorem at a tower nome (recombination of L2 D2' with L10 class 2)")
tau = 1j * LAM / 2
q = mp.exp(2j * PI * tau)
print("tau = i log(pi)/2 :  q = exp(2 pi i tau) =", mp.nstr(q.real, 20), "   pi^(-pi) =", mp.nstr(PI ** (-PI), 20))


def eis(qq):
    P = 1 - 24 * mp.nsum(lambda n: n * qq**n / (1 - qq**n), [1, mp.inf])
    Q = 1 + 240 * mp.nsum(lambda n: n**3 * qq**n / (1 - qq**n), [1, mp.inf])
    R = 1 - 504 * mp.nsum(lambda n: n**5 * qq**n / (1 - qq**n), [1, mp.inf])
    return P, Q, R


for name, qq in (("q = pi^(-pi)", PI ** (-PI)), ("q = 1/36 (decoy x^x = 36)", mp.mpf(1) / 36), ("q = 1/37", mp.mpf(1) / 37)):
    P, Q, R = eis(qq)
    print(f"{name:26s} P={mp.nstr(P, 15)}  Q={mp.nstr(Q, 15)}  R={mp.nstr(R, 15)}")

section("B5. Integer coefficients at the arithmetic point and rationality criteria")
print("p-adic valuation of t_{4,m}/m! (negative means p in the denominator):")
for p in (2, 3, 5, 7):
    vals = []
    for m in (10, 20, 30, 40, 50, 60):
        c = T4[m]
        v = 0
        num, den = c.numerator, c.denominator
        while num % p == 0:
            num //= p
            v += 1
        while den % p == 0:
            den //= p
            v -= 1
        vals.append(v)
    print(f"  p={p}: m=10..60 step 10 ->", vals)
print("the series at s = 0 is the same for every base; the base enters only at the evaluation point")

section("B6. Return sets {n : tet_n(b) in Z} (dynamical Mordell-Lang shape)")
for name, b in (("2", mp.mpf(2)), ("t_2", t2), ("t_10", t10), ("t_N3", tN3), ("pi", PI)):
    hits = []
    for n in range(0, 5):
        v = tower(b, n)
        if v < mp.mpf(10) ** 60 and abs(v - mp.nint(v)) < mp.mpf(10) ** (-40):
            hits.append(n)
    print(f"base {name:5s}: heights 0..4 with an integer value (values below 10^60 only): {hits}")
