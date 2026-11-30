"""Round 7, Lens L3 (integer-valued functions): fast numerical checks for fable_kill_L3.md.

Author: Claude Fable 5.2. Self-contained (mpmath only). Runs in a few seconds.

Run:  <venv>/bin/python pitower/curriculum_memory/round7_ideas/L3/fable_checks_L3.py

Every number printed here is computed in this file. Numbers that the kill memo
quotes from ROUND7_CRUX_BRIEF.md are marked "quoted" in the memo and are not
recomputed here unless stated.
"""

from fractions import Fraction
from math import comb, isqrt

from mpmath import iv, mp, mpf

mp.dps = 90
PI = mp.pi
LAM = mp.log(PI)  # exponential type of z -> pi^z


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# --------------------------------------------------------------------------
section("C1. Exponential type of pi^z against the classical thresholds")
phi = (3 + mp.sqrt(5)) / 2
rows = [
    ("type of pi^z = log(pi)", LAM),
    ("Polya threshold on N (extremal 2^z): log 2", mp.log(2)),
    ("Polya threshold on Z: log((3+sqrt5)/2)", mp.log(phi)),
    ("Pisot structure range on N: 0.8", mpf("0.8")),
    ("type of 3^z = log 3 (integer valued on N)", mp.log(3)),
    ("type of 4^z = log 4 (integer valued on N)", mp.log(4)),
    ("Gramain constant pi/(2e) (order 2, lattice Z[i])", PI / (2 * mp.e)),
    ("imaginary generator pi/log(pi)", PI / LAM),
    ("period of pi^z: 2*pi/log(pi)", 2 * PI / LAM),
]
for name, val in rows:
    print(f"  {name:52s} {mp.nstr(val, 12)}")
assert mp.log(3) < LAM < mp.log(4)
assert LAM > mp.log(phi) > mp.log(2)

# --------------------------------------------------------------------------
section("C2. Height-3 transplant: the twin theta_M of pi^pi (interval arithmetic)")
iv.dps = 90
ipi = iv.pi
ilam = iv.log(ipi)
ipipi = iv.exp(ipi * ilam)  # pi^pi
itet3 = iv.exp(ipipi * ilam)  # 3-tower of pi


def endpoints(x):
    """Exact lower and upper endpoints of an interval as mpf (no rounding)."""
    a, b = x._mpi_
    return mp.make_mpf(a), mp.make_mpf(b)


lo, hi = endpoints(itet3)
M = int(mp.floor(lo))
assert int(mp.floor(hi)) == M
frac_lo, frac_hi = lo - M, hi - M
print(f"  floor(3-tower of pi) = {M}")
print(f"  fractional part in [{mp.nstr(frac_lo, 22)}, {mp.nstr(frac_hi, 22)}]")
assert M == 1340164183006357435
for cand in (M, M + 1):
    itheta = iv.log(iv.mpf(cand)) / ilam  # theta_cand = log(cand)/log(pi)
    gap = ipipi - itheta
    g_lo, g_hi = endpoints(gap)
    print(f"  pi^pi - theta_{cand} in [{mp.nstr(g_lo, 18)}, {mp.nstr(g_hi, 18)}]")
    assert g_lo > 0 or g_hi < 0  # certified non-zero
    # pi^z really maps N + theta*N into Z[pi]: pi^(a + b*theta) = pi^a * cand^b
    for a, b in ((0, 1), (3, 2), (7, 5)):
        lhs = iv.exp((a + b * itheta) * ilam)
        rhs = ipi**a * iv.mpf(cand) ** b
        r_lo, r_hi = endpoints((lhs - rhs) / rhs)
        assert max(abs(r_lo), abs(r_hi)) < mpf(10) ** (-60)
print("  twin identity pi^(a+b*theta) = pi^a * M^b checked to 60 digits")

# --------------------------------------------------------------------------
section("C3. Height 4: size of the twin gap |3-tower(pi) - theta_N| for the nearest N")
mp.dps = 90
tet3 = mp.exp(mp.exp(PI * LAM) * LAM)
log10_N = tet3 * mp.log10(PI)  # log10 of the 4-tower of pi
print(f"  3-tower(pi)                 = {mp.nstr(tet3, 40)}")
print(f"  log10(4-tower(pi))          = {mp.nstr(log10_N, 40)}")
print(f"  decimal digits of 4-tower   = {int(mp.floor(log10_N)) + 1}")
# |tau - theta_N| = |log(4tower/N)|/log(pi) <= (1/2) / (N-1/2) / log(pi)
log10_gap_bound = -log10_N - mp.log10(2 * LAM) + mpf("1e-30")
print(f"  log10 of the bound on |tau - theta_N| = {mp.nstr(log10_gap_bound, 30)}")
print(f"  density crossing: n(R) ~ R^2/(2 tau) exceeds R only for R > 2 tau = {mp.nstr(2 * tet3, 12)}")

# --------------------------------------------------------------------------
section("C4. Base e at height 4: size of the twin gap |3-tower(e) - log M|")
tet3e = mp.exp(mp.exp(mp.e))
log10_tet4e = tet3e * mp.log10(mp.e)
print(f"  3-tower(e)                  = {mp.nstr(tet3e, 30)}")
print(f"  log10(4-tower(e))           = {mp.nstr(log10_tet4e, 20)}")
print(f"  decimal digits of 4-tower(e) = {int(mp.floor(log10_tet4e)) + 1}")
print("  twin gap |3-tower(e) - log M| = dist(4-tower(e), Z)/4-tower(e) up to 1+o(1);")
print(f"  with the quoted distance 0.2212 this is 10^({mp.nstr(mp.log10(mpf('0.2212')) - log10_tet4e, 12)})")

# --------------------------------------------------------------------------
section("C5. Negative controls: bases 2 and 3 and small super-roots t_N")
print("  base 2: 3-tower = 16, so N + 16 N = N (rank 1); 2^z is Polya's extremal function")
print("  base 3: 3-tower = 3^27 =", 3**27, "so N + 3^27 N = N (rank 1)")
assert 2 ** (2**2) == 16 and 2**16 == 65536


def tower3_log(t):
    """(3-tower of t) * log t = log of the 4-tower of t."""
    lt = mp.log(t)
    return mp.exp(mp.exp(t * lt) * lt) * lt


for N in (2, 3, 10, 65536):
    t = mp.findroot(lambda x: tower3_log(x) - mp.log(N), (mpf("1.2"), mpf("2.5")), solver="anderson", tol=mpf(10) ** (-70))
    lt = mp.log(t)
    y = mp.exp(mp.exp(t * lt) * lt)  # 3-tower of t
    # t^z maps N + y*N into Z[t]: t^(a + b*y) = t^a * N^b
    worst = mpf(0)
    for a, b in ((0, 1), (2, 3), (5, 4)):
        lhs = mp.exp((a + b * y) * lt)
        rhs = t**a * mpf(N) ** b
        worst = max(worst, abs(lhs / rhs - 1))
    print(f"  t_{N:<6d} = {mp.nstr(t, 12):16s} type log t = {mp.nstr(lt, 8):12s} 3-tower = {mp.nstr(y, 10):14s} max rel. err {mp.nstr(worst, 3)}")
    assert worst < mpf(10) ** (-60)

# --------------------------------------------------------------------------
section("C6. Decoy with values in Z: 2^z on the rank-2 semigroup N + log2(3) N")
th = mp.log(3) / mp.log(2)
for R in (50, 200, 800):
    count = sum(int(mp.floor((R - a) / th)) + 1 for a in range(0, R + 1))
    print(f"  R = {R:4d}: points of N + log2(3) N in [0, R] = {count:7d};  R^2/(2 log2 3) = {mp.nstr(R * R / (2 * th), 8)}")
for a, b in ((0, 1), (4, 3), (10, 7)):
    v = mp.exp((a + b * th) * mp.log(2))
    assert abs(v - 2**a * 3**b) < mpf(10) ** (-60) * v
print("  2^(a + b log2 3) = 2^a 3^b checked; type log 2, values in Z, quadratic density")
print("  more: 2^z is an integer at every point of log2(N>=1); that set has 2^R points in [0, R]")

# --------------------------------------------------------------------------
section("C7. Values in Z[pi] on N at small type (support only)")
for label, alpha in (("pi - 2", PI - 2), ("23 - 7 pi", 23 - 7 * PI), ("356 - 113 pi", 356 - 113 * PI)):
    print(f"  ({label})^z maps N into Z[pi]; type |log({label})| = {mp.nstr(abs(mp.log(alpha)), 8)}")

# A function outside the exponential-polynomial class:
#   f(z) = sum_{n >= 0} s_n u^n binom(z, n),  u = pi - 3,  s_n = 1 iff n is a perfect square.
u = PI - 3


def is_square(n):
    r = isqrt(n)
    return r * r == n


def f_series(z, nmax=400):
    total = mp.mpc(0)
    term = mp.mpc(1)  # binom(z, 0)
    for n in range(0, nmax + 1):
        if n > 0:
            term = term * (z - (n - 1)) / n
        if is_square(n):
            total += u**n * term
    return total


def f_exact_poly(m):
    """Integer coefficient list (in powers of pi) of f(m) = sum_{n<=m} s_n (pi-3)^n binom(m,n)."""
    coeffs = [0] * (m + 1)
    for n in range(0, m + 1):
        if not is_square(n):
            continue
        for k in range(0, n + 1):
            coeffs[k] += comb(m, n) * comb(n, k) * (-3) ** (n - k)
    return coeffs


for m in (0, 1, 4, 9, 16, 25):
    cs = f_exact_poly(m)
    val = sum(mpf(c) * PI**k for k, c in enumerate(cs))
    assert abs(val - f_series(mpf(m))) < mpf(10) ** (-50) * max(1, abs(val))
    print(f"  f({m:2d}) is a Z-polynomial in pi of degree {max(k for k, c in enumerate(cs) if c != 0):2d}, max |coeff| = {max(abs(c) for c in cs)}")
bound = -mp.log(1 - u)
for R in (20, 40, 80):
    mx = max(abs(f_series(R * mp.expj(2 * PI * Fraction(j, 360)))) for j in range(360))
    print(f"  max_|z|={R:3d} log|f|/R = {mp.nstr(mp.log(mx) / R, 8)}   (proved bound -log(1-u) = {mp.nstr(bound, 8)} < log 2)")
    assert mp.log(mx) / R < bound

# --------------------------------------------------------------------------
section("C8. Values in Z itself: N^w on the half lattice N + (i pi/log N) Z (toy N = 10)")
Ntoy = 10
om = mp.mpc(0, PI / mp.log(Ntoy))
for m_, n_ in ((0, 1), (2, 3), (3, -5), (-1, 0), (-2, 1)):
    v = mp.exp((m_ + n_ * om) * mp.log(Ntoy))
    print(f"  m = {m_:2d}, n = {n_:2d}:  N^w = {mp.nstr(v.real, 12)}  (imag part {mp.nstr(abs(v.imag), 3)})")
print("  N^w = (-1)^n N^m: an integer for m >= 0, not an integer for m < 0")

# --------------------------------------------------------------------------
section("C9. One exponential on a rank-r group: gain exponent 4r/(3r+1) against the need")
for r in (1, 2, 3, 4, 5, 10, 100):
    print(f"  r = {r:3d}: kappa = 4r/(3r+1) = {float(Fraction(4 * r, 3 * r + 1)):.4f}   (need > 2 at best, > 5 for transcendence degree 4)")
# Calibration in a number field (need > 1): rank 1 gives nothing, rank 2 is Gelfond-Schneider.
assert Fraction(4 * 1, 3 * 1 + 1) == 1 and Fraction(4 * 2, 3 * 2 + 1) == Fraction(8, 7) > 1
print("  calibration, number-field case (need > 1): kappa(1) = 1 (no theorem), kappa(2) = 8/7 (Gelfond-Schneider)")
print()
print("ALL CHECKS PASSED")
