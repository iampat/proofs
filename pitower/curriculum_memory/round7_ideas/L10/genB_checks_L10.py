"""Checks for the Generation B audit of Lens L10 (hypothesis mining), Round 7.

Self-contained: mpmath and sympy only. Run with
    pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L10/genB_checks_L10.py

Nothing here is a certificate for the target. Each block replays a number quoted in
kill_L10.md, or tests one Generation B candidate on cases where the truth is known.

  B1  replay of the quantitative baseline of kill_L10.md (Section 1 and Proposition 2)
  B2  three slips in the catalog of kill_L10.md (rows 2.1, 4.1, 8.1)
  B3  the two decoy leaves: dilation (kill_L10.md, II.c) and translation (this audit)
  B4  real exact characterisations of pi are not moved by the anisotropic exponential
  B5  contrapositive separation through Z[pi]: the binomial family X^p - N^q
  B6  what analysis does say about N: sparse families that the top digits exclude
"""

import sympy as sp
from mpmath import (mp, mpf, iv, log, exp, pi, e, floor, nstr, findroot, gamma, sqrt,
                    diff, fabs, pslq)


def tet(x, k):
    y = mpf(1)
    for _ in range(k):
        y = x ** y
    return y


def cf(x, n):
    out = []
    for _ in range(n):
        a = floor(x)
        out.append(int(a))
        x = x - a
        if x == 0:
            break
        x = 1 / x
    return out


def convergents(a):
    p0, q0, p1, q1 = 1, 0, a[0], 1
    out = [(p1, q1)]
    for ak in a[1:]:
        p0, q0, p1, q1 = p1, q1, ak * p1 + p0, ak * q1 + q0
        out.append((p1, q1))
    return out


def b1_baseline():
    print("B1  baseline of kill_L10.md")
    mp.dps = 120
    s = log(pi)
    x2 = pi ** pi
    x3 = pi ** x2
    logN = x3 * s
    Q = lambda u: 1 + u * exp(u) ** exp(u) * (1 + u * exp(u) * (1 + u))
    h = lambda u: u * tet(exp(u), 3)
    hp = x3 * Q(s)
    gp = hp / pi
    print("    3pi                 =", nstr(x3, 31))
    print("    log N               =", nstr(logN, 11), "  log10 N =", nstr(logN / log(10), 22))
    print("    Q(log pi)           =", nstr(Q(s), 7), "  h'(log pi) =", nstr(hp, 6),
          "  numeric derivative =", nstr(diff(h, s), 6))
    print("    g'(pi)              =", nstr(gp, 6), "  log2 =", nstr(log(gp, 2), 6),
          "  1/(2g') =", nstr(1 / (2 * gp), 4))
    print("    log10 f'(pi)        =", nstr((logN + log(gp)) / log(10), 21))
    print("    log10 1/(2 N g')    =", nstr(-(logN + log(2 * gp)) / log(10), 21))
    us = findroot(Q, -1.3)
    print("    u*, v*, w*          =", nstr(us, 7), nstr(h(us), 7), nstr(exp(h(us)), 7))
    hmin = min(tet(exp(u), 3) * Q(u) for u in (us + (s - us) * mpf(k) / 2000 for k in range(1, 2001)))
    print("    min h' on a 2000-point grid of (u*, log pi] =", nstr(hmin, 3), "(positive)")
    print("    h'(log pi)/(v0 - v*) =", nstr(hp / (logN - h(us)), 7))
    print("    continued fraction of 3pi:", cf(x3, 10))
    assert int(floor(x3)) == 1340164183006357435
    assert abs(Q(s) - mpf("364.6763")) < mpf("1e-3")
    assert abs(log(gp, 2) - mpf("67.0761")) < mpf("1e-4")
    assert hmin > 0
    assert cf(x3, 8)[1:] == [3, 2, 1, 3, 4, 1, 1]
    # symbolic chain rule h' = 3(e^u) * Q(u)
    u = sp.symbols("u")
    y1 = sp.exp(u); y2 = sp.exp(u * y1); y3 = sp.exp(u * y2)
    assert sp.simplify(sp.diff(u * y3, u) - y3 * (1 + u * y2 * (1 + u * y1 * (1 + u)))) == 0
    print("    symbolic: d/du [u * 3(e^u)] = 3(e^u) * Q(u)   ok")


def b2_slips():
    print("B2  slips in the catalog of kill_L10.md")
    mp.dps = 120
    s = log(pi)
    x3 = pi ** (pi ** pi)
    logN = x3 * s
    p0 = floor(x3)
    alpha0 = exp(logN / p0)          # N^(1/p0), through logarithms; H is used only as a label
    la = log(fabs(pi - alpha0))
    print("    row 2.1: log|pi - alpha_0| =", nstr(la, 6), "; -2 log D =", nstr(-2 * log(p0), 6),
          "; -3 log D =", nstr(-3 * log(p0), 6), "; -D (log D)^2 =", nstr(-p0 * log(p0) ** 2, 4))
    print("             so |pi - alpha_0| is far above D^-3, not below it")
    assert la > -2 * log(p0)
    for n in (2, 3, 5, 8):
        lhs = mpf(1)
        for k in range(1, n):
            lhs *= gamma(mpf(k) / n)
        as_written = 2 ** (mpf(n - 1) / 2) * (2 * pi * n) ** (-mpf(1) / 2) * sqrt(pi ** n)
        corrected = 2 ** (mpf(n - 1) / 2) * (pi * n) ** (-mpf(1) / 2) * sqrt(pi ** n)
        assert fabs(lhs - corrected) < mpf("1e-100") and fabs(lhs / as_written - sqrt(2)) < mpf("1e-100")
    print("    row 4.1: prod Gamma(k/N) = 2^((N-1)/2) (pi N)^(-1/2) sqrt(pi^N); the row has (2 pi N)^(-1/2),"
          " off by sqrt 2 (N = 2, 3, 5, 8)")
    L = log(pi) + 2j * pi
    W1 = exp(exp(exp(pi * L) * L) * L)
    print("    row 8.1: W_1(pi) - 1 =", nstr(W1 - 1, 5), " (the row drops the real part)")
    L2 = log(mpf(2)) + 2j * pi
    print("             W_1(2) - 65536 =", nstr(fabs(exp(exp(exp(2 * L2) * L2) * L2) - 65536), 3))


def b3_decoy_leaves():
    print("B3  decoy leaves of the differential system")
    u, b, c = sp.symbols("u b c")
    y1 = sp.exp(u)
    w_b = sp.exp(sp.I * b * y1)       # dilation, kill_L10.md II.c
    w_c = sp.exp(sp.I * (y1 - c))     # translation, this audit
    assert sp.simplify(sp.diff(w_b, u) - sp.I * b * y1 * w_b) == 0
    assert sp.simplify(sp.diff(w_c, u) - sp.I * y1 * w_c) == 0
    print("    dilation    w_b = exp(i b e^u):     D w = i b y1 w   (coefficient ring Z[i][b])")
    print("    translation w_c = exp(i (e^u - c)): D w = i   y1 w   (coefficient ring Z[i], the system of b = 1)")
    Y1, W = sp.symbols("Y1 W")
    for name, coeff in (("translation", sp.I), ("dilation   ", sp.I * b)):
        ex, jets = W, []
        for _ in range(4):
            ex = sp.expand(sp.diff(ex, Y1) * Y1 + sp.diff(ex, W) * coeff * Y1 * W)
            jets.append(sp.factor(ex.subs(W, -1)))
        print("    %s jets of w at a point with w = -1: %s" % (name, jets))
    mp.dps = 80
    t10 = findroot(lambda x: tet(x, 3) * log(x) - log(10), 1.73)
    bb, cc = pi / t10, t10 - pi
    print("    at t_10 = %s: |e^(i t)+1| = %s, dilation %s, translation %s" % (
        nstr(t10, 12), nstr(fabs(exp(1j * t10) + 1), 5),
        nstr(fabs(exp(1j * bb * t10) + 1), 2), nstr(fabs(exp(1j * (t10 - cc)) + 1), 2)))
    M = floor(pi ** (pi ** pi))
    for MM in (M, M + 1):
        sM = findroot(lambda x: x ** x * log(x) - log(MM), pi)
        print("    height-3 scale model, 3s = %d: s - pi = %s, b - 1 = %s" % (
            int(MM), nstr(sM - pi, 6), nstr(pi / sM - 1, 6)))
    return


def b4_real_characterisations():
    print("B4  real exact characterisations of pi against a kernel constant t")
    mp.dps = 80
    M = floor(pi ** (pi ** pi))
    sM = findroot(lambda x: x ** x * log(x) - log(M), pi)
    print("    Gamma(1/2)^2 - pi =", nstr(gamma(mpf(1) / 2) ** 2 - pi, 3),
          "; Gamma(1/2)^2 - s =", nstr(gamma(mpf(1) / 2) ** 2 - sM, 6),
          " (s the height-3 super-root below pi)")
    print("    E_b agrees with exp on the reals, so Gamma(1/2)^2 is pi in (C, E_b), while its kernel constant is s")


def b5_binomials():
    print("B5  contrapositive through Z[pi]: P_k = X^p_k - N^q_k, p_k/q_k convergents of theta")
    mp.dps = 2500
    s = log(pi)
    theta = pi ** (pi ** pi)
    logN = theta * s
    K = 2000
    a = cf(theta, K + 2)
    conv = convergents(a)
    print("    theta = 3pi: largest of the first %d partial quotients after a_0: %d" % (K, max(a[1:K + 1])))
    print("    log q_%d = %s ; log N = %s" % (K, nstr(log(mpf(conv[K][1])), 6), nstr(logN, 6)))
    # |P_k(pi)| = N^q |pi^(p - q theta) - 1|, exact under H; it is below 1 only if q_{k+1} > about N^q_k
    worst = None
    for k in range(0, K):
        p, q = conv[k]
        d = fabs(p - q * theta)
        logP = q * logN + log(fabs(exp(d * s) - 1))
        if worst is None or logP < worst[1]:
            worst = (k, logP)
        if k < 4:
            print("    k=%d  p/q = %d/%d  |p - q theta| = %s  log|P_k(pi)| under H = %s" % (
                k, p, q, nstr(d, 5), nstr(logP, 8)))
    print("    smallest log|P_k(pi)| under H over k < %d: k = %d, %s  (needs to be negative; it never is)" % (
        K, worst[0], nstr(worst[1], 8)))
    assert worst[1] > 0
    # control: base 2, theta = 16 exactly, P = X^16 - 65536 vanishes at 2
    print("    base 2: theta = 3(2) = 16, P = X^16 - 65536, P(2) =", 2 ** 16 - 65536)
    # decoy t_10: theta_t = 3(t_10); P(t) = 10^q (t^(p - q theta_t) - 1)
    mp.dps = 60
    t10 = findroot(lambda x: tet(x, 3) * log(x) - log(10), 1.73)
    th = tet(t10, 3)
    at = cf(th, 8)
    print("    decoy t_10: 3(t_10) =", nstr(th, 12), " cf", at)
    for (p, q) in convergents(at)[:6]:
        val = mpf(10) ** q * (t10 ** (p - q * th) - 1)
        print("        p/q = %d/%d   P(t_10) = %s" % (p, q, nstr(val, 6)))
    # positive controls: the same family one height down (3pi against pi^pi), and at base e
    mp.dps = 400
    th2 = pi ** pi
    M3 = floor(pi ** th2)
    a2 = cf(th2, 300)
    print("    3pi (truth known, not an integer): theta = pi^pi, cf", a2[:8], " largest of 300:", max(a2[1:]))
    for (p, q) in convergents(a2)[:5]:
        val = pi ** p - mpf(M3) ** q
        print("        p/q = %d/%d   log10|pi^p - M^q| = %s" % (p, q, nstr(log(fabs(val)) / log(10), 6)))
    the = e ** (e ** e)
    ae = cf(the, 300)
    print("    4e (truth known, not an integer): theta = 3e =", nstr(the, 14), " cf", ae[:8],
          " largest of 300:", max(ae[1:]))


def _power_bases(v, mmax):
    """Integers m in [2, mmax] for which the enclosure of v/log(m) contains an integer."""
    hits, best = [], None
    for m in range(2, mmax + 1):
        y = v / iv.log(m)
        lo, hi = mpf(y.a), mpf(y.b)
        if floor(lo) != floor(hi) or lo == floor(lo):
            hits.append(m)
            continue
        d = min(lo - floor(lo), floor(hi) + 1 - hi)
        if best is None or d < best[1]:
            best = (m, d)
    return hits, best


def b6_sparse_families():
    print("B6  sparse families excluded by the top digits")
    iv.prec = 400
    mp.prec = 400
    ipi = iv.pi
    tower_log = lambda x: iv.exp(iv.exp(x * iv.log(x)) * iv.log(x)) * iv.log(x)   # 3x * log x = log 4x
    hits, best = _power_bases(tower_log(ipi), 1000)
    print("    base pi: bases m <= 1000 with 4pi = m^k not excluded:", hits)
    print("             closest call: m = %d, distance of 3pi*log(pi)/log(m) to an integer >= %s" % (
        best[0], nstr(best[1], 4)))
    assert hits == []
    # controls: the same test must not exclude the true perfect-power representations
    hits2, _ = _power_bases(tower_log(iv.mpf(2)), 1000)
    hits3, _ = _power_bases(tower_log(iv.mpf(3)), 1000)
    print("    base 2 : not excluded:", hits2, " (65536 = 2^16 = 4^8 = 16^4 = 256^2)")
    print("    base 3 : not excluded:", hits3, " (3^(3^27) = 27^(3^26))")
    assert hits2 == [2, 4, 16, 256] and hits3 == [3, 27]
    hits10, _ = _power_bases(iv.log(10), 1000)          # at the super-root t_10 the input is log 10
    print("    t_10   : not excluded:", hits10)
    assert hits10 == [10]
    hitse, beste = _power_bases(tower_log(iv.e), 1000)
    print("    base e : not excluded:", hitse, " closest call m = %d, distance >= %s" % (beste[0], nstr(beste[1], 4)))
    mp.dps = 320
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    logs = [log(mpf(p)) for p in primes]
    planted = 1234567890123456789 * logs[0] + 987654321098765432 * logs[3] + 31415926535897932 * logs[9]
    rel0 = pslq([planted] + logs, maxcoeff=10 ** 20, maxsteps=10 ** 6)
    print("    PSLQ control, planted relation recovered:", rel0)
    assert rel0 is not None and abs(rel0[0]) == 1
    vv = pi ** (pi ** pi) * log(pi)
    rel = pslq([vv] + logs, maxcoeff=10 ** 20, maxsteps=10 ** 6)
    print("    PSLQ on (3pi*log pi, log 2, ..., log 29), coefficients up to 1e20:", rel,
          " (evidence only: 4pi is not 29-smooth)")
    assert rel is None


if __name__ == "__main__":
    b1_baseline()
    b2_slips()
    b3_decoy_leaves()
    b4_real_characterisations()
    b5_binomials()
    b6_sparse_families()
    print("all assertions passed")
