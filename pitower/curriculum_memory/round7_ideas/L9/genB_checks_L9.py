"""Checks for the Generation B audit of Lens L9 (neighbour morphing), Round 7.

Self-contained: mpmath and the standard library only. Run with
    pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L9/genB_checks_L9.py

Nothing here is a certificate for the target. Each block replays a number quoted in
neighbour_table.md or kill_L9.md, or certifies one row that the audit proposes to add.

  C1  replay of the real and complex enclosures quoted in Sections 2, 3 and 6 of the table
  C2  replay of the size figures (log2, log10) quoted for the open rows
  C3  row B5a: the box for base i, and the multiplier at the fixed point
  C4  row B11b: the mean-value bound near base 3
  C5  rows B8a and H8b: the two rational exclusions, by brute force on small cases
  C6  rows F3b and F3c: 3-adic towers modulo 3^8
  C7  row F2c: the Carlitz logarithm at the Carlitz period (degree count only)
  C8  proposed rows: the five ways to bracket four copies of pi
  C9  proposed rows: the third and fourth super-roots of 2
  C10 row H7: the identity behind the triple statement

Enclosures are computed in mpmath.iv at two precisions. A value is reported only when the
two enclosures overlap and each lies strictly between two consecutive integers.
"""

import math
from fractions import Fraction

from mpmath import iv, mp, mpf, mpc, findroot, floor, log, exp, pi, sqrt, nstr

FAILS = []


def check(label, ok, detail=""):
    print(("  ok    " if ok else "  FAIL  ") + label + (("  " + detail) if detail else ""))
    if not ok:
        FAILS.append(label)


def enclose(fn, dps_list=(60, 120)):
    """Return (floor, lower fraction, upper fraction) from interval enclosures at each precision.

    fn receives the iv context already set to the precision and returns an iv.mpf.
    """
    out = []
    for dps in dps_list:
        iv.dps = dps
        x = fn()
        mp.dps = dps
        a, b = mpf(x.a), mpf(x.b)
        fl = floor(a)
        assert floor(b) == fl and a > fl and b < fl + 1, "enclosure meets an integer"
        out.append((int(fl), a - fl, b - fl))
    f0 = out[0][0]
    assert all(o[0] == f0 for o in out)
    lo = max(o[1] for o in out)
    hi = min(o[2] for o in out)
    assert lo <= hi
    return f0, lo, hi


def ivtet(b, k):
    y = iv.mpf(1)
    for _ in range(k):
        y = iv.exp(y * iv.log(b))
    return y


def c1_enclosures():
    print("C1  enclosures quoted in the table (interval arithmetic, two precisions)")
    rows = [
        ("B3a  tet4(sqrt 2)", lambda: ivtet(iv.sqrt(2), 4), 1, "0.84091"),
        ("B4   tet4(sqrt 3)", lambda: ivtet(iv.sqrt(3), 4), 9, "0.756614467"),
        ("B9a  tet2(e^pi)", lambda: iv.exp(iv.pi * iv.exp(iv.pi)),
         37377808933471469773428455719465, "0.614765"),
        ("B10a tet2(pi^2)", lambda: iv.exp(2 * iv.pi ** 2 * iv.log(iv.pi)), 6506465676, "0.3148559"),
        ("H2a  pi^pi", lambda: ivtet(iv.pi, 2), 36, "0.4621596"),
        ("H3a  tet3(pi)", lambda: ivtet(iv.pi, 3), 1340164183006357435, "0.2974491296"),
        ("P3   pi^e", lambda: iv.exp(iv.e * iv.log(iv.pi)), 22, "0.4591577"),
        ("P4   e^e", lambda: iv.exp(iv.e), 15, "0.1542622"),
        ("P4   e^(e^e)", lambda: iv.exp(iv.exp(iv.e)), 3814279, "0.10476"),
        ("P5   2^pi", lambda: iv.exp(iv.pi * iv.log(2)), 8, "0.8249778"),
        ("P7   2^(2^sqrt 2)", lambda: iv.exp(iv.exp(iv.sqrt(2) * iv.log(2)) * iv.log(2)), 6, "0.34290679"),
        ("P8   e^(pi^2)", lambda: iv.exp(iv.pi ** 2), 19333, "0.689074"),
        ("P9   pi^(pi^3)", lambda: iv.exp(iv.pi ** 3 * iv.log(iv.pi)), 2598761979625197, "0.52144628"),
    ]
    for label, fn, fl_claim, frac_claim in rows:
        fl, lo, hi = enclose(fn)
        mp.dps = 30
        got = nstr(lo, len(frac_claim) + 1, strip_zeros=False)
        ok = (fl == fl_claim) and got.startswith(frac_claim[: len(frac_claim) - 1])
        check(f"{label}: floor {fl}, fraction {nstr(lo, 12)}", ok)
    # B11a: Liouville's constant in (0, 1). The tail beyond 10^-120 does not move 5 digits.
    iv.dps = 60
    L0 = sum(iv.mpf(10) ** (-math.factorial(k)) for k in range(1, 6))
    L0 = iv.mpf([mpf(L0.a), mpf(L0.b) + mpf(10) ** (-700)])
    y = ivtet(L0, 4)
    check(f"B11a tet4(L0) in (0,1): {nstr(mpf(y.a), 6)}", 0 < y.a and y.b < 1 and abs(mpf(y.a) - mpf("0.67655")) < 1e-5)
    # H8b: fixed point of x -> (4/3)^x
    mp.dps = 40
    a = findroot(lambda x: (mpf(4) / 3) ** x - x, 1.5)
    check(f"H8b  fixed point of (4/3)^x: {nstr(a, 8)}", abs(a - mpf("1.57168")) < 1e-5)
    # P2: 640320^3 + 744 - exp(pi sqrt 163)
    iv.dps = 80
    gap = iv.mpf(640320) ** 3 + 744 - iv.exp(iv.pi * iv.sqrt(163))
    mp.dps = 20
    check(f"P2   640320^3 + 744 - e^(pi sqrt 163) = {nstr(mpf(gap.a), 6)}",
          gap.a > 0 and gap.b < 1 and abs(mpf(gap.a) - mpf("7.4993e-13")) < mpf("1e-16"))


def c2_sizes():
    print("C2  size figures for the open rows (mp at 60 digits; magnitudes, not certificates)")
    mp.dps = 60
    lg2 = lambda x: log(x) / log(2)
    lg10 = lambda x: log(x) / log(10)

    def tet(b, k):
        y = mpf(1)
        for _ in range(k):
            y = b ** y
        return y

    r = mpf(22) / 7
    t3 = tet(r, 3)
    check(f"B8b  log2 tet4(22/7) = {nstr(t3 * lg2(r), 6)}, log10 = {nstr(t3 * lg10(r), 6)}",
          abs(t3 * lg2(r) / mpf("2.5166e18") - 1) < 1e-4 and abs(t3 * lg10(r) / mpf("7.5756e17") - 1) < 1e-4)
    b = exp(pi)
    t2 = b ** b
    check(f"B9   log10 tet3(e^pi) = {nstr(t2 * lg10(b), 5)}", abs(t2 * lg10(b) / mpf("5.10e31") - 1) < 2e-3)
    b = pi ** 2
    t2 = b ** b
    l2 = t2 * lg2(b)
    l10 = t2 * lg10(b)
    check(f"B10  log2 tet3(pi^2) = {nstr(l2, 5)}, log10 tet3(pi^2) = {nstr(l10, 4)}",
          abs(l2 / mpf("2.149e10") - 1) < 1e-3 and abs(l10 / mpf("6.47e9") - 1) < 1e-3)
    b = 3 + sum(mpf(10) ** (-math.factorial(k)) for k in range(1, 5))
    t3 = tet(b, 3)
    check(f"B11c log10 tet4(3 + L0) = {nstr(t3 * lg10(b), 5)}, log2 = {nstr(t3 * lg2(b), 5)}",
          abs(t3 * lg10(b) / mpf("3.058e16") - 1) < 1e-3 and abs(t3 * lg2(b) / mpf("1.016e17") - 1) < 1e-3)
    t3 = tet(pi, 3)
    p_pi = t3 * lg2(pi)
    check(f"H4   log2 tet4(pi) = {nstr(p_pi, 8)}", abs(p_pi / mpf("2.213275961e18") - 1) < 1e-8)
    check(f"B7   bit ratio pi / e = {nstr(p_pi / mpf(5502842), 5)}", abs(p_pi / mpf(5502842) / mpf("4.022e11") - 1) < 1e-3)
    check(f"B4   log2 tet4(sqrt 3) = {nstr(lg2(tet(sqrt(3), 4)), 4)}", abs(lg2(tet(sqrt(3), 4)) - mpf("3.29")) < 0.01)


def c3_base_i():
    print("C3  row B5a: orbit of base i and the multiplier at the fixed point")
    mp.dps = 40
    f = lambda z: exp(mpc(0, 1) * pi / 2 * z)
    z = mpc(0, 1)
    orbit = [z]
    for _ in range(60):
        z = f(z)
        orbit.append(z)
    inside = all(0 < w.real < 1 and 0 < w.imag < 1 for w in orbit[2:])  # tet_n(i), n >= 3
    check("tet_n(i) lies in the open unit box for 3 <= n <= 61", inside)
    check(f"tet_2(i) = e^(-pi/2) = {nstr(orbit[1].real, 8)} is real, so it is on the edge of the box",
          abs(orbit[1].imag) < mpf(10) ** (-30) and 0 < orbit[1].real < 1)
    w = findroot(lambda t: f(t) - t, mpc("0.44", "0.36"))
    mult = abs(mpc(0, 1) * pi / 2 * w)
    check(f"|f'(w)| at the fixed point = {nstr(mult, 6)}", abs(mult - mpf("0.8915")) < 1e-3)


def c4_mvt():
    print("C4  row B11b: the mean-value bound near base 3")
    mp.dps = 40
    f16 = math.factorial(16)
    check(f"16! = {f16} = {f16:.4e}", abs(f16 / 2.092e13 - 1) < 1e-3)
    x = mpf("3.0001")
    x2 = x ** x
    x3 = x ** x2
    # g = tet3(x) log x, f = exp(g), f' = f g'
    gp = x3 * (x2 * log(x) * ((1 + log(x)) * log(x) + 1 / x) + 1 / x)
    log10_fp = (x3 * log(x) + log(gp)) / log(10)
    check(f"log10 of d/dx tet4 at 3.0001 = {nstr(log10_fp, 8)} < 3.665e12", log10_fp < mpf("3.665e12"))
    check("gap bound: 3.665e12 - 2.092e13 < -1.7e13", mpf("3.665e12") + log(2) / log(10) - f16 < mpf("-1.7e13"))
    t43 = mpf(3) ** 27 * log(3) / log(10)
    check(f"log10 tet4(3) = {nstr(t43, 8)} (trap radius about 10^-3.64e12)", abs(t43 / mpf("3.638e12") - 1) < 1e-3)


def is_perfect_power(n, k):
    if n < 0:
        return False
    r = round(n ** (1.0 / k))
    return any((r + d) >= 0 and (r + d) ** k == n for d in (-1, 0, 1))


def c5_rational_exclusions():
    print("C5  rows B8a and H8b: brute force on small cases")
    bad = []
    for b in range(2, 13):
        for a in range(1, 80):
            if math.gcd(a, b) != 1:
                continue
            # (a/b)^(a/b) rational  iff  a^a and b^a are both perfect b-th powers
            if is_perfect_power(a ** a, b) and is_perfect_power(b ** a, b):
                bad.append((a, b))
    check("r^r is irrational for every reduced a/b with 2 <= b <= 12, a < 80", not bad, str(bad))
    # H8b: (4/3)^(a/b) = a/b has no rational solution: 4^a b^b = 3^a a^b
    sols = [(a, b) for b in range(1, 40) for a in range(1, 200)
            if math.gcd(a, b) == 1 and 4 ** a * b ** b == 3 ** a * a ** b]
    check("4^a b^b = 3^a a^b has no solution with b < 40, a < 200", not sols, str(sols))


def padic_tower_mod(r, height, p=3, M=8, extra=12):
    """Tower of the given height over r in 1 + p Z_p, modulo p^M, with exp_p and log_p.

    Works with exact rationals and truncates the two series where their terms are
    divisible by p^(M + extra); the result is reduced modulo p^M at the end.
    """
    K = M + extra
    mod = p ** K

    def red(x):  # reduce a p-adic unit-denominator rational modulo p^K
        return Fraction(x.numerator * pow(x.denominator, -1, mod) % mod)

    def log_p(x):
        t = x - 1
        # v_p(t) >= 1, so the n-th term has valuation at least n - log_p(n)
        s = Fraction(0)
        for n in range(1, 6 * K):
            s += (-1) ** (n + 1) * t ** n / n
        return s

    def exp_p(z):
        s = Fraction(0)
        term = Fraction(1)
        n = 0
        while n < 6 * K:
            s += term
            n += 1
            term = term * z / n
        return s

    lam = log_p(Fraction(r))
    y = Fraction(1)
    for _ in range(height):
        y = exp_p(red_frac(y, p, K) * lam)
    return int(red(y)) % (p ** M)


def red_frac(x, p, K):
    mod = p ** K
    return Fraction(x.numerator % mod * pow(x.denominator, -1, mod) % mod)


def c6_three_adic():
    print("C6  rows F3b and F3c: 3-adic towers modulo 3^8 (exact rational series)")
    M = 3 ** 8
    # control: an integer base, where the tower is an ordinary integer
    direct = pow(4, pow(4, 256, 2 * 3 ** 7), M)
    check(f"4^(4^256) mod 3^8 = {direct} (Euler reduction of the exponent)", direct == 121)
    got4 = padic_tower_mod(Fraction(4), 4)
    check(f"3-adic tet4(4) mod 3^8 = {got4} agrees with the integer", got4 == direct)
    got3 = padic_tower_mod(Fraction(4), 3)
    check(f"3-adic tet3(4) mod 3^8 = {got3} agrees with 4^256", got3 == pow(4, 256, M))
    a = padic_tower_mod(Fraction(22, 7), 4)
    b = padic_tower_mod(Fraction(5, 2), 4)
    check(f"3-adic tet4(22/7) mod 3^8 = {a} (table: 2716)", a == 2716)
    check(f"3-adic tet4(5/2) mod 3^8 = {b} (table: 3697)", b == 3697)
    # F3b: the 3-adic tet2(22/7) is the root of x^7 = (22/7)^22 that is 1 mod 3
    t2 = padic_tower_mod(Fraction(22, 7), 2)
    rhs = pow(22, 22, M) * pow(pow(7, 22, M), -1, M) % M
    check("3-adic tet2(22/7) solves x^7 = (22/7)^22 modulo 3^8 and is 1 mod 3",
          pow(t2, 7, M) == rhs and t2 % 3 == 1)


def c7_carlitz():
    print("C7  row F2c: degrees of the terms of log_C(z) = sum z^(q^i) / L_i at deg z = q/(q-1)")
    for q in (2, 3, 4, 5, 7):
        d = Fraction(q, q - 1)  # degree of the Carlitz period
        degs = []
        for i in range(0, 8):
            deg_L = Fraction(q ** (i + 1) - q, q - 1)  # deg L_i = q + q^2 + ... + q^i
            degs.append(q ** i * d - deg_L)
        check(f"q = {q}: every term has degree {degs[0]} (no decay, the series diverges)",
              all(x == d for x in degs))


def c8_bracketings():
    print("C8  proposed rows: the five ways to bracket pi^pi^pi^pi")
    P = lambda: iv.pi
    L = lambda: iv.log(iv.pi)
    rows = [
        ("((pi^pi)^pi)^pi = pi^(pi^3)", lambda: iv.exp(P() ** 3 * L()), (60, 120)),
        ("(pi^pi)^(pi^pi) = (pi^(pi^pi))^pi = pi^(pi^(pi+1))",
         lambda: iv.exp(iv.exp((P() + 1) * L()) * L()), (120, 240)),
        ("pi^((pi^pi)^pi) = pi^(pi^(pi^2))",
         lambda: iv.exp(iv.exp(P() ** 2 * L()) * L()), (40300, 40700)),
    ]
    for label, fn, dps in rows:
        fl, lo, hi = enclose(fn, dps)
        mp.dps = 30
        digits = int(floor(log(mpf(fl)) / log(10))) + 1
        check(f"{label}: {digits} digits before the point, fraction in [{nstr(lo, 12)}, {nstr(hi, 12)}]",
              lo > mpf("0.001") and hi < mpf("0.999"))
    print("        the fifth bracketing is tet4(pi), the target")


def c9_superroots_of_two():
    print("C9  proposed rows: third and fourth super-roots of 2")
    mp.dps = 50

    def tet(x, k):
        y = mpf(1)
        for _ in range(k):
            y = x ** y
        return y

    s2 = findroot(lambda x: tet(x, 3) - 2, mpf("1.47"))
    t2 = findroot(lambda x: tet(x, 4) - 2, mpf("1.44"))
    check(f"third super-root of 2  = {nstr(s2, 22)}", str(s2).startswith("1.476684337357869947089"))
    check(f"fourth super-root of 2 = {nstr(t2, 22)}", str(t2).startswith("1.44660143242986417459"))
    check(f"tet4(3/2) = {nstr(tet(mpf(3) / 2, 4), 8)} < 3, so on (1, 3/2] the only integer value is 2",
          2 < tet(mpf(3) / 2, 4) < 3)


def c10_h7_identity():
    print("C10 row H7: (tet_{n+1} b)^(tet_{n+1} b / tet_n b) = tet_{n+2} b")
    mp.dps = 40

    def tet(x, k):
        y = mpf(1)
        for _ in range(k):
            y = x ** y
        return y

    ok = True
    for b in (mpf("1.3"), mpf("1.7"), pi / 2):
        for n in (1, 2):
            lhs = tet(b, n + 1) ** (tet(b, n + 1) / tet(b, n))
            ok = ok and abs(lhs / tet(b, n + 2) - 1) < mpf(10) ** (-30)
    check("identity holds at b = 1.3, 1.7, pi/2 and n = 1, 2", ok)


if __name__ == "__main__":
    c1_enclosures()
    c2_sizes()
    c3_base_i()
    c4_mvt()
    c5_rational_exclusions()
    c6_three_adic()
    c7_carlitz()
    c8_bracketings()
    c9_superroots_of_two()
    c10_h7_identity()
    print()
    print("all checks passed" if not FAILS else f"FAILED: {FAILS}")
    raise SystemExit(1 if FAILS else 0)
