"""Round 7, Generation B, Lens L6 (expansions): checks behind genB_resurrection_L6.md.

Run:  /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python genB_checks_L6.py

Part A reruns the numbers of kill_L6.md (that memo committed no script).
Part B tests the prefix claims of kill_L6.md Section 3.2, one expansion family at a time.
Part C holds the checks used on the Generation B resurrection attempts.

Everything here is floating point (mpmath, 150 digits unless stated) or exact rational
arithmetic (fractions.Fraction, Python integers). It illustrates and falsifies.
It certifies nothing.
"""

import random
from fractions import Fraction
from math import ceil, floor, log2

import mpmath as mp

mp.mp.dps = 150
PI = +mp.pi
E = +mp.e
LN2 = mp.log(2)
RNG = random.Random(20261130)


def show(x, digits=30):
    return mp.nstr(x, digits, strip_zeros=False)


def tower(x, h):
    v = mp.mpf(1)
    for _ in range(h):
        v = mp.power(x, v)
    return v


def super_root(target, h, lo, hi):
    """Real t in (lo, hi) with tower(t, h) = target (bisection on the logarithm)."""
    lt = mp.log(target)

    def g(t):
        return tower(t, h - 1) * mp.log(t) - lt

    lo, hi = mp.mpf(lo), mp.mpf(hi)
    assert g(lo) < 0 < g(hi)
    for _ in range(int(mp.mp.prec) + 20):
        mid = (lo + hi) / 2
        if g(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ---------------------------------------------------------------- expansions (mpmath)
def bits_after_point(x, count):
    """First `count` fractional binary digits of a positive mpf (truncation)."""
    y = x - mp.floor(x)
    out = []
    for _ in range(count):
        y *= 2
        d = int(mp.floor(y))
        out.append(d)
        y -= d
    return out


def rcf_mp(x, count):
    out = []
    for _ in range(count):
        a = int(mp.floor(x))
        out.append(a)
        fr = x - a
        if fr == 0:
            break
        x = 1 / fr
    return out


def beta_digits_mp(x, beta, count):
    """Greedy digits d_0, d_1, ... of x in base beta, starting at the units place."""
    out = []
    r = mp.mpf(x)
    for _ in range(count):
        d = int(mp.floor(r))
        out.append(d)
        r = (r - d) * beta
    return out


def parry_digits_mp(beta, count):
    """d_beta(1): digits of the expansion of 1 (quasi-greedy issues do not arise here)."""
    out = []
    r = mp.mpf(1)
    for _ in range(count):
        r = r * beta
        d = int(mp.floor(r))
        out.append(d)
        r -= d
    return out


# ---------------------------------------------------------------- expansions (exact)
def rcf_frac(x):
    out = []
    while True:
        a = x.numerator // x.denominator
        out.append(a)
        fr = x - a
        if fr == 0:
            return out
        x = 1 / fr


def engel_frac(x, max_terms):
    """Engel digits of x in (0, 1]: x = sum 1/(a_1...a_k); terms returned too."""
    digs, terms = [], []
    u, prod = x, 1
    for _ in range(max_terms):
        if u == 0:
            break
        a = -((-u.denominator) // u.numerator)  # ceil(1/u)
        digs.append(a)
        prod *= a
        terms.append(Fraction(1, prod))
        u = a * u - 1
    return digs, terms


def sylvester_frac(x, max_terms):
    digs, terms = [], []
    r = x
    for _ in range(max_terms):
        if r == 0:
            break
        a = -((-r.denominator) // r.numerator)
        digs.append(a)
        terms.append(Fraction(1, a))
        r -= Fraction(1, a)
    return digs, terms


def lueroth_frac(x, max_terms):
    """Lueroth digits of x in (0, 1]: x in (1/a, 1/(a-1)], T x = a(a-1)x - (a-1)."""
    digs, terms = [], []
    u, scale = x, 1
    for _ in range(max_terms):
        if u == 0:
            break
        a = u.denominator // u.numerator + 1
        if Fraction(1, a - 1) < u:  # exact boundary guard
            a -= 1
        digs.append(a)
        terms.append(Fraction(1, scale * a))
        scale *= a * (a - 1)
        u = a * (a - 1) * u - (a - 1)
    return digs, terms


def pierce_frac(x, max_terms):
    """Pierce digits of x in (0, 1]: x = 1/a_1 - 1/(a_1 a_2) + ...; products returned."""
    digs, prods = [], []
    u, prod = x, 1
    for _ in range(max_terms):
        if u == 0:
            break
        a = u.denominator // u.numerator  # floor(1/u)
        digs.append(a)
        prod *= a
        prods.append(prod)
        u = 1 - a * u
    return digs, prods


def factorial_digits_frac(x, kmax):
    """Cantor digits c_2..c_kmax of x in [0,1): x = sum c_k / k!, 0 <= c_k < k."""
    out = []
    r = x
    for k in range(2, kmax + 1):
        r *= k
        c = r.numerator // r.denominator
        out.append(c)
        r -= c
    return out


def shared_prefix(a, b):
    k = 0
    while k < len(a) and k < len(b) and a[k] == b[k]:
        k += 1
    return k


def header(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# ============================================================================ Part A
def part_a():
    header("PART A. Rerun of the numbers in kill_L6.md")
    res = {}

    # A1. Form F5
    t3 = tower(PI, 3)
    x = t3 * mp.log(PI) / LN2
    n = int(mp.floor(x))
    f = x - n
    two_f = mp.power(2, f)
    print("A1  n = floor(tet3(pi) log2 pi)      =", n)
    print("    kill / brief value                = 2213275961092431622 ->", n == 2213275961092431622)
    print("    f                                 =", show(f, 20))
    print("    2^f                               =", show(two_f, 20), "(kill: 1.8433)")
    print("    2^f binary                        = 1." + "".join(map(str, bits_after_point(two_f, 40))))
    res["n"] = n

    # A2. base-pi data of Section 2.4
    M = int(mp.floor(t3))
    theta = t3 - M
    rho = mp.power(PI, theta)
    dig = beta_digits_mp(rho, PI, 51)
    s = str(dig[0]) + "." + "".join(map(str, dig[1:]))
    kill_s = "1.10220202010122010210220021101103001130011222220111"
    print("A2  M = floor(tet3(pi))               =", M, "->", M == 1340164183006357435)
    print("    theta                             =", show(theta, 21), "(kill: 0.29744912964013141509)")
    print("    pi^theta                          =", show(rho, 21), "(kill: 1.40564870534514210711)")
    print("    base-pi digits of pi^theta        =", s)
    print("    equals the kill's string          ->", s == kill_s)
    res["M"] = M

    # A3. derivative scales
    lp = mp.log(PI)
    t2 = mp.power(PI, PI)
    gprime = t3 * (t2 * lp * ((1 + lp) * lp + 1 / PI) + 1 / PI)
    log2_g = mp.log(gprime) / LN2
    log2_f = x + log2_g
    log10_f = log2_f * LN2 / mp.log(10)
    print("A3  log2 g'(pi)                       =", show(log2_g, 15), "(kill: 67.0761; benchmark 67.0760921015624)")
    print("    log2 f'(pi)                       =", show(log2_f, 24), "(kill: ...689.96)")
    print("    log10 f'(pi)                      =", show(log10_f, 24), "(kill: ...524.15)")
    L10 = log10_f
    res["L10"] = L10

    # A4. shared-digit bounds quoted in Proposition 2
    for mu, name in ((42, "Mahler 42"), (mp.mpf("7.103205334137"), "ZZ 7.1032"), (2, "mu = 2")):
        print("A4  L10 / mu  (%-10s)             = %s" % (name, show(L10 / mu, 6)))
    levy = PI ** 2 / (12 * LN2)
    print("    Levy constant pi^2/(12 ln 2)      =", show(levy, 8), "(kill: 1.18657)")
    print("    RCF terms to q_k ~ 10^(L10/2)     =", show(L10 / 2 * mp.log(10) / levy, 6), "(kill: 6.46e17)")
    print("    log_pi f'(pi)                     =", show(L10 * mp.log(10) / lp, 6), "(kill: 1.340e18)")
    nn = mp.mpf(n)
    print("    Engel: sqrt(2 n ln 2)             =", show(mp.sqrt(2 * nn * LN2), 6), "(kill: 1.75e9)")
    print("    Sylvester: log2 n                 =", show(mp.log(nn) / LN2, 6), "(kill: 61)")
    K = mp.findroot(lambda k: mp.loggamma(k + 1) - nn * LN2, mp.mpf("4e16"))
    print("    factorial: K with K! = 2^n        =", show(K, 6), "(kill: 4.12e16)")

    # A5. controls of Section 3.3
    t33 = 3 ** 27
    x3 = t33 * mp.log(3) / LN2
    n3 = int(mp.floor(x3))
    f3 = x3 - n3
    b3 = "1." + "".join(map(str, bits_after_point(mp.power(2, f3), 20)))
    print("A5  3^27                              =", t33, "->", t33 == 7625597484987)
    print("    n(3)                              =", n3, "->", n3 == 12086286059297)
    print("    f(3)                              =", show(f3, 12), "(kill: 0.954751076460)")
    print("    2^f(3) binary                     =", b3, "->", b3 == "1.11110000001100001101")
    for N, lo, hi in ((3, 1.3, 1.9), (10, 1.3, 1.9)):
        tN = super_root(N, 4, lo, hi)
        th = tower(tN, 3)
        print("    t_%-2d = %s, frac(tet3) = %s" % (N, show(tN, 11), show(th - mp.floor(th), 6)))
    ee = mp.power(E, E)
    print("    RCF(e^e)                          =", rcf_mp(ee, 6), "(kill: [15; 6, 2, 13, 1, 3])")
    eng = []
    u = ee - 15
    for _ in range(4):
        a = int(mp.ceil(1 / u))
        eng.append(a)
        u = a * u - 1
    print("    Engel(e^e - 15)                   =", eng, "(kill: [7, 13, 27, 45])")
    print("    floor(tet3(e)/ln 2)               =", int(mp.floor(tower(E, 3) / LN2)), "(kill: 5502841)")
    frac4e = mp.mpf("0.2212029997921176538924919342159917956853")  # certified in phase0_controls_benchmark.md
    print("    bits of {tet4(e)} (benchmark)     = 0." + "".join(map(str, bits_after_point(frac4e, 8))),
          "-> first nonzero at position 3")
    return res


def height3(res):
    header("PART A (continued). The height-3 pair of kill_L6.md Section 3.3")
    t3 = tower(PI, 3)
    M0 = int(mp.floor(t3))
    s = super_root(M0, 3, 3.0, PI)
    print("A6  pi - s_{M0}                       =", show(PI - s, 6), "(kill: 2.1948e-21)")
    n3 = int(mp.floor(mp.log(t3) / LN2))
    print("    n_3 = floor(log2 tet3(pi))        =", n3, "(kill: 60)")
    X = t3 / mp.mpf(2) ** n3
    Y = mp.mpf(M0) / mp.mpf(2) ** n3
    bx, by = bits_after_point(X, 80), bits_after_point(Y, 80)
    first = shared_prefix(bx, by) + 1
    print("    first differing fractional bit    =", first, "(kill: 62; bits 1 to 60 agree ->", first > 60, ")")
    ra, rb = rcf_mp(PI, 40), rcf_mp(s, 40)
    print("    RCF(pi) vs RCF(s): shared terms   =", shared_prefix(ra, rb), "counting a_0 (kill: 19)")
    Xf = Fraction(M0, 2 ** n3)
    rx = rcf_mp(X, 60)
    ry = rcf_frac(Xf)
    sh = shared_prefix(rx, ry)
    print("    RCF(2^f3) vs RCF(M0/2^60): shared =", sh, "counting a_0 (kill: 17)")
    q0, q1 = 1, rx[1]
    qs = [q0, q1]
    for a in rx[2:]:
        qs.append(a * qs[-1] + qs[-2])
    kmax = max(k for k in range(len(qs) - 2) if qs[k + 2] <= 2 ** (n3 // 2 - 1))
    print("    largest k with q_{k+2} <= 2^29    =", kmax, "(kill: 13); guaranteed shared terms a_0..a_k =", kmax + 1)
    # Engel and Sylvester of the fractional parts
    xfrac = Fraction(int(mp.floor((X - 1) * mp.mpf(2) ** 400)), 2 ** 400)  # 400-bit stand-in for 2^f3 - 1
    yfrac = Xf - 1
    ex, tx = engel_frac(xfrac, 40)
    ey, _ = engel_frac(yfrac, 40)
    she = shared_prefix(ex, ey)
    sx, stx = sylvester_frac(xfrac, 9)
    sy, _ = sylvester_frac(yfrac, 9)
    shs = shared_prefix(sx, sy)
    print("    Engel shared digits               =", she, "(kill: 9)")
    kk = max(k for k in range(len(tx)) if tx[k] >= Fraction(1, 2 ** n3))  # term index k+1 >= 2^-n
    print("      lemma B3 guarantees             =", kk, "digits (terms up to index", kk + 1, "are >= 2^-60)")
    print("    Sylvester shared digits           =", shs, "(kill: 5)")
    kk = max(k for k in range(len(stx)) if stx[k] >= Fraction(1, 2 ** n3))
    print("      lemma B3 guarantees             =", kk, "digits")
    ex2, _ = engel_frac(Fraction(int(mp.floor((PI - 3) * mp.mpf(2) ** 400)), 2 ** 400), 40)
    ey2, _ = engel_frac(Fraction(int(mp.floor((s - 3) * mp.mpf(2) ** 400)), 2 ** 400), 40)
    sx2, _ = sylvester_frac(Fraction(int(mp.floor((PI - 3) * mp.mpf(2) ** 400)), 2 ** 400), 7)
    sy2, _ = sylvester_frac(Fraction(int(mp.floor((s - 3) * mp.mpf(2) ** 400)), 2 ** 400), 7)
    print("    for comparison, pi - 3 vs s - 3: Engel shared =", shared_prefix(ex2, ey2),
          ", Sylvester shared =", shared_prefix(sx2, sy2))
    da, db = parry_digits_mp(PI, 70), parry_digits_mp(s, 70)
    print("    d_beta(1), beta = pi vs s: shared =", shared_prefix(da, db), "(kill: 40)")
    res.update(M0=M0, s=s, t3=t3, n3=n3)

    # second sentence of Proposition 2 item 4, transplanted to height 3
    t2 = mp.power(PI, PI)
    m2 = int(mp.floor(t2))
    s2 = mp.power(s, s)
    assert int(mp.floor(s2)) == m2
    d_pi = beta_digits_mp(t3 / PI ** m2, PI, m2 + 6)
    d_s = beta_digits_mp(mp.mpf(M0) / s ** m2, s, m2 + 6)
    agree = shared_prefix(d_pi, d_s)
    print("A7  floor(pi^pi)                      =", m2)
    print("    base-pi digits of tet3(pi)/pi^36  =", "".join(map(str, d_pi[: m2 + 1])), "|", "".join(map(str, d_pi[m2 + 1:])))
    print("    base-s  digits of M0/s^36         =", "".join(map(str, d_s[: m2 + 1])), "|", "".join(map(str, d_s[m2 + 1:])))
    print("    (the bar marks the units place, position 36)")
    print("    first position that differs       =", agree, "-> agreement through the units place:", agree > m2)
    # remainders just before the units digit is taken
    r_pi = t3 - sum(d * PI ** (m2 - j) for j, d in enumerate(d_pi[:m2]))
    r_s = mp.mpf(M0) - sum(d * s ** (m2 - j) for j, d in enumerate(d_s[:m2]))
    print("    remainder before the units digit: base pi %s, base s %s, difference %s"
          % (show(r_pi, 12), show(r_s, 12), show(r_pi - r_s, 8)))
    print("    {tet3(pi)}                        =", show(t3 - M0, 8))

    # the same comparison at other bases of height 3: is agreement through the units place an identity?
    early, total, example = 0, 0, None
    offsets = {}
    early_same, offsets_same = 0, {}
    for j in range(1, 61):
        xb = 3 + mp.mpf(j) / 200
        tv = tower(xb, 3)
        m0 = int(mp.floor(tv))
        if tv == m0:
            continue
        sb = mp.findroot(lambda t: mp.power(t, t) * mp.log(t) - mp.log(m0), xb)
        mm = int(mp.floor(mp.power(xb, xb)))
        if not (0 < xb - sb < mp.mpf(10) ** -8) or int(mp.floor(mp.power(sb, sb))) != mm:
            continue
        dx = beta_digits_mp(tv / xb ** mm, xb, mm + 4)
        ds = beta_digits_mp(mp.mpf(m0) / sb ** mm, sb, mm + 4)
        pos = shared_prefix(dx, ds)
        # same base x for both numbers: tet3(x) against its integer part
        dsame = beta_digits_mp(mp.mpf(m0) / xb ** mm, xb, mm + 4)
        pos_same = shared_prefix(dx, dsame)
        offsets_same[pos_same - mm] = offsets_same.get(pos_same - mm, 0) + 1
        early_same += pos_same <= mm
        total += 1
        offsets[pos - mm] = offsets.get(pos - mm, 0) + 1
        if pos <= mm:
            early += 1
            if example is None:
                example = (j, mm, pos, "".join(map(str, dx[: mm + 1])), "".join(map(str, ds[: mm + 1])))
    print("A8  bases x = 3 + j/200, j = 1..60, height 3, digits of tet3(x)/x^m in base x against")
    print("    digits of floor(tet3(x))/s^m in base s (s the super-root just below x, m = floor(x^x)):")
    print("    pairs compared =", total, "; first difference at or before the units place in", early, "of them")
    print("    histogram of (first differing position) - m:", dict(sorted(offsets.items())))
    print("    same base x for both (tet3(x) against floor(tet3(x))): first difference at or before the units place in",
          early_same, "of them; histogram:", dict(sorted(offsets_same.items())))
    if example:
        j, mm, pos, a, b = example
        print("    example x = 3 + %d/200, m = %d, first difference at position %d:" % (j, mm, pos))
        print("      base x:", a)
        print("      base s:", b)


# ============================================================================ Part B
def part_b(res):
    header("PART B. Tests of the prefix claims (exact rational arithmetic)")

    # B1. Proposition 1 is a floor identity
    bad = 0
    for _ in range(2000):
        b = RNG.choice([2, 3, 10, 16])
        n = RNG.randint(5, 60)
        u = Fraction(RNG.getrandbits(400) | 1, 2 ** 398 + RNG.getrandbits(300))
        v = Fraction((u * b ** n).numerator // (u * b ** n).denominator, b ** n)
        du = [(int(u * b ** k) - b * int(u * b ** (k - 1))) for k in range(1, n + 1)]
        dv = [(int(v * b ** k) - b * int(v * b ** (k - 1))) for k in range(1, n + 1)]
        bad += du != dv
    print("B1  Proposition 1 (truncation keeps the first n digits): failures =", bad, "of 2000")
    M0 = res["M0"]
    lo, hi = bin(M0)[2:], bin(M0 + 1)[2:]
    diff = sum(1 for a, b in zip(lo, hi) if a != b)
    print("    upper neighbour: M0 and M0 + 1 differ in", diff, "low bits (1 + trailing ones of M0)")

    # B2. Proposition 2 item 3 for rational x (finite continued fraction)
    bad = tight = total = 0
    for _ in range(3000):
        n = RNG.randint(40, 160)
        x = 1 + Fraction(RNG.getrandbits(600), 2 ** 600 + RNG.getrandbits(599) * 2 + 1)
        y = Fraction((x * 2 ** n).numerator // (x * 2 ** n).denominator, 2 ** n)
        if y == x:
            continue
        cx, cy = rcf_frac(x), rcf_frac(y)
        q = [1, cx[1]]
        for a in cx[2:]:
            q.append(a * q[-1] + q[-2])
        ks = [k for k in range(len(q) - 2) if 4 * q[k + 2] ** 2 <= 2 ** n]
        if not ks:
            continue
        k = max(ks)
        total += 1
        sh = shared_prefix(cx, cy)
        bad += sh < k + 1
        tight += sh - (k + 1)
    print("B2  RCF: a_0..a_k shared whenever 4 q_{k+2}^2 <= 2^n, x rational: failures =", bad, "of", total,
          "; mean surplus of shared terms = %.2f" % (tight / total))

    # B3. positive series: first k digits shared whenever term k+1 of x is >= 2^-n
    for name, fn in (("Engel", engel_frac), ("Sylvester", sylvester_frac), ("Lueroth", lueroth_frac)):
        bad = total = early = 0
        slack = []
        for _ in range(3000):
            n = RNG.randint(40, 200)
            x = Fraction(RNG.getrandbits(900) | 1, 2 ** 900)
            y = Fraction((x * 2 ** n).numerator // (x * 2 ** n).denominator, 2 ** n)
            if y == 0 or y == x:
                continue
            dx, tx = fn(x, 60 if name != "Sylvester" else 11)
            dy, _ = fn(y, 60 if name != "Sylvester" else 11)
            ks = [k for k in range(len(tx)) if tx[k] >= Fraction(1, 2 ** n)]
            if not ks:
                continue
            k = max(ks)  # tx[k] is term k+1 (0-based index k)
            total += 1
            sh = shared_prefix(dx, dy)
            bad += sh < k
            slack.append(sh - k)
        print("B3  %-9s first k digits shared when term k+1 >= 2^-n: failures = %d of %d; "
              "shared minus guaranteed: min %d, max %d" % (name, bad, total, min(slack), max(slack)))

    bad = total = 0
    for _ in range(3000):
        n = RNG.randint(40, 200)
        x = Fraction(RNG.getrandbits(900) | 1, 2 ** 900)
        y = Fraction((x * 2 ** n).numerator // (x * 2 ** n).denominator, 2 ** n)
        if y == 0 or y == x:
            continue
        dx, px = pierce_frac(x, 60)
        dy, _ = pierce_frac(y, 60)
        ks = [k for k in range(1, len(px) - 1) if 2 * px[k + 1] <= 2 ** n]  # px[k+1] = P_{k+2}
        if not ks:
            continue
        k = max(ks)
        total += 1
        bad += shared_prefix(dx, dy) < k
    print("B3  Pierce    first k digits shared when 2 P_{k+2} <= 2^n:      failures = %d of %d" % (bad, total))

    # B3'. the factorial series has no such rule: an explicit early disagreement
    n = 100
    x = Fraction(1, 3) + Fraction(1, 2 ** 130)  # factorial digits: c_2 = 0, c_3 = 2, then zeros to k! ~ 2^130
    y = Fraction((x * 2 ** n).numerator // (x * 2 ** n).denominator, 2 ** n)
    fx, fy = factorial_digits_frac(x, 12), factorial_digits_frac(y, 12)
    print("B3' factorial series, x = 1/3 + 2^-130, y = x truncated to 100 bits:")
    print("    digits of x (k = 2..12) =", fx)
    print("    digits of y (k = 2..12) =", fy, "-> they differ at k = 3 although 3! is far below 2^100")
    ex, _ = engel_frac(x, 3)
    ey, _ = engel_frac(y, 3)
    print("    Engel digits of the same pair: x", ex[:2], " y", ey[:2],
          "(first digit differs; consistent with B3 because the second term of x is below 2^-100)")

    # B4. beta-expansions of 1: range guaranteed by a transcendence measure
    L = res["L10"] * mp.log(10)

    def lhs(k):
        k = mp.mpf(k)
        return mp.mpf(2) ** 40 * k * (mp.log(16) + k * mp.log(k)) * (1 + mp.log(k))

    def rhs(k):
        k = mp.mpf(k)
        return L - mp.log(k) - k * mp.log(4)

    k = 2
    while lhs(k) < rhs(k):
        k += 1
    print("B4  smallest k where exp(-2^40 k (log 16 + k log k)(1 + log k)) <= k 4^k |pi - t| can hold: k =", k)
    print("    so Waldschmidt 1978, Corollary 3.2 guarantees agreement of d_pi(1) and d_t(1) only for positions below", k)
    c = mp.mpf(2) ** 40 * res["M"] * (1 + mp.log(res["M"]))
    print("B4' exponent of b in the bound for |N pi^-M - a/b| from the same corollary: about", show(c, 3))


# ============================================================================ Part C
def ostrowski_digits(alpha, gamma, levels):
    """Digits b_1, b_2, ... with gamma = sum b_{k+1} (q_k alpha - p_k), alpha in (0,1), gamma in [-alpha, 1-alpha)."""
    a = rcf_mp(alpha, levels + 2)  # a[0] = 0
    p_prev, q_prev = 1, 0  # p_{-1}, q_{-1}
    p, q = 0, 1  # p_0, q_0
    out = []
    g = gamma
    for k in range(levels):
        Dk = q * alpha - p
        a_next = a[k + 1]
        p_next, q_next = a_next * p + p_prev, a_next * q + q_prev
        Dnext = q_next * alpha - p_next
        t = g / Dk
        eps = abs(Dnext / Dk)
        b = 0 if t < eps else int(mp.ceil(t - eps))
        out.append((b, a_next, q))
        g -= b * Dk
        p_prev, q_prev, p, q = p, q, p_next, q_next
    return out, g


def part_c(res):
    header("PART C. Checks used on the resurrection attempts")
    M0, s, t3 = res["M0"], res["s"], res["t3"]

    # C1. Ostrowski form of the height-3 relation
    old = mp.mp.dps
    mp.mp.dps = 120
    alpha = mp.log(PI) / LN2 - 1  # fractional part of log2 pi
    t2 = mp.power(PI, PI)
    m2 = int(mp.floor(t2))
    th2 = t2 - m2

    def reduce(g):
        g = g - mp.floor(g)
        return g - 1 if g >= 1 - alpha else g

    g_exact = reduce(m2 * alpha)  # the point 36*alpha mod 1
    g_decoy = reduce(mp.log(M0) / LN2 - th2 * (alpha + 1))  # equals 36*alpha mod 1 iff tet3(pi) = M0
    d1, r1 = ostrowski_digits(alpha, g_exact, 60)
    d2, r2 = ostrowski_digits(alpha, g_decoy, 60)
    val = sum(b * q for b, _, q in d1)
    nz1 = [i for i, (b, _, _) in enumerate(d1) if b]
    nz2 = [i for i, (b, _, _) in enumerate(d2) if b]
    print("C1  alpha = {log2 pi}                 =", show(alpha, 20))
    print("    Ostrowski digits of 36*alpha mod 1: nonzero levels", nz1, "; sum b_{k+1} q_k =", val)
    print("    Ostrowski digits of log2(M0) - {pi^pi} log2(pi) mod 1: nonzero levels", nz2[:12])
    k0 = shared_prefix([b for b, _, _ in d1], [b for b, _, _ in d2])
    print("    the two digit strings agree on levels 0 ..", k0 - 1, "; q at the first difference = %s" % show(mp.mpf(d2[k0][2]), 4))
    print("    |log2(M0/tet3(pi))|               =", show(abs(mp.log(M0 / t3) / LN2), 4))
    mp.mp.dps = old

    # C2. integer relations
    print("C2  pslq(log 2, log 65536)            =", mp.pslq([mp.log(2), mp.log(65536)], maxcoeff=10 ** 6, maxsteps=10 ** 4))
    print("    pslq(log pi, log M0, 1)           =", mp.pslq([mp.log(PI), mp.log(M0), 1], maxcoeff=10 ** 6, maxsteps=10 ** 4))
    print("    pslq(log s,  log M0, 1)           =", mp.pslq([mp.log(s), mp.log(M0), 1], maxcoeff=10 ** 6, maxsteps=10 ** 4))

    # C3. the height-2 test neighbour: bases s with s^s a dyadic rational, near e
    ee = mp.power(E, E)
    print("C3  decoys for 'the binary expansion of e^e does not terminate':")
    for k in (8, 16, 32, 64, 128):
        p = int(mp.floor(ee * 2 ** k)) | 1
        target = mp.mpf(p) / 2 ** k
        sk = mp.findroot(lambda z: z * mp.log(z) - mp.log(target), E)
        print("    k = %3d: s^s = p/2^k with p odd, |e - s| = %s" % (k, show(abs(E - sk), 4)))


if __name__ == "__main__":
    r = part_a()
    height3(r)
    part_b(r)
    part_c(r)
    print()
    print("done")
