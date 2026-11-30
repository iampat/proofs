"""Controls for the written kill of Lens L7 (zero recognition), Round 7.

Self-contained: mpmath only. Run with
    pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L7/fable_checks_L7.py

Nothing here is a certificate for the target. Each block tests one claim made in
fable_kill_L7.md on a case where the truth is known.

  C1  size of the instance: bits and digits of the integer N that would have to be named
  C2  the numeric branch at height 3: the precision at which an enclosure of pi first
      certifies that the third tower is not an integer, against the gap to the nearest
      height-3 super-root, and the mirrored test at that super-root
  C3  solved neighbours: precision at which the numeric certificate exists
  C4  exponent bookkeeping: integer relations among the exponents of each tower
  C5  every super-root is a non-singular zero of an integer exponential system
"""

from mpmath import mp, iv, mpf, pslq, findroot, log, exp, pi, e, sqrt, floor, ceil, expj, nstr


def encloses_integer(lo, hi):
    """True if the closed interval [lo, hi] contains an integer."""
    return ceil(lo) <= hi


def first_precision(build, start=8, stop=400):
    """Smallest binary precision at which the interval value contains no integer."""
    assert mp.prec >= stop, "mp precision must exceed the interval precision being tested"
    for p in range(start, stop):
        iv.prec = p
        y = build()
        if not encloses_integer(mpf(y.a), mpf(y.b)):
            return p
    return None


def tower_iv(base, height):
    y = base
    for _ in range(height - 1):
        y = iv.exp(iv.log(base) * y)
    return y


def c1_instance_size():
    print("C1  instance size")
    mp.dps = 80
    t3 = pi ** (pi ** pi)
    bits = ceil(t3 * log(pi, 2))
    digits = floor(t3 * log(pi, 10)) + 1
    print("    ceil(3pi * log2 pi)        =", int(bits))
    print("    digits before the point    =", int(digits))
    print("    brief records              = 2213275961092431623 bits; 666262452970848504 digits")
    assert int(bits) == 2213275961092431623
    assert int(digits) == 666262452970848504


def c2_numeric_branch_height3():
    print("C2  numeric branch at height 3 (scaled copy of the height-4 situation)")
    mp.dps = 80
    t2 = pi ** pi
    t3 = pi ** t2
    lo, hi = floor(t3), floor(t3) + 1
    frac = t3 - lo
    print("    3pi integer part           =", int(lo))
    print("    3pi fractional part        =", nstr(frac, 20))
    # derivative of x^(x^x) at pi
    d2 = t2 * (log(pi) + 1)
    d3 = t3 * (d2 * log(pi) + t2 / pi)
    print("    log2 d/dx(3x) at pi        =", nstr(log(d3, 2), 8))
    roots = {}
    for name, M in (("floor", lo), ("ceil", hi)):
        s = findroot(lambda x: x ** x * log(x) - log(M), pi)
        roots[name] = s
        gap = abs(s - pi)
        print("    super-root for %-5s        : |s - pi| = %s  (-log2 = %s)"
              % (name, nstr(gap, 6), nstr(-log(gap, 2), 6)))
        print("       mirrored test |e^{is}+1| = %s" % nstr(abs(expj(s) + 1), 6))
    mp.prec = 600
    p_cert = first_precision(lambda: tower_iv(iv.pi, 3))
    print("    first precision at which the enclosure of 3pi holds no integer:", p_cert, "bits")
    # Necessary condition: while the enclosure of pi still contains a height-3 super-root,
    # no inclusion-isotone evaluation can exclude every integer. Find where that stops.
    p_excl = None
    for p in range(8, 200):
        iv.prec = p
        a, b = mpf(iv.pi.a), mpf(iv.pi.b)
        inside = any(a <= s <= b for s in roots.values())
        if inside:
            y = tower_iv(iv.pi, 3)
            assert encloses_integer(mpf(y.a), mpf(y.b)), p
        elif p_excl is None:
            p_excl = p
    print("    first precision at which the enclosure of pi holds no super-root :", p_excl, "bits")
    print("    (the difference is interval overestimation in the evaluation, not a gap in the claim)")
    assert p_excl <= p_cert
    return p_cert


def c3_solved_neighbours():
    print("C3  solved neighbours: first precision with a numeric certificate")
    rows = [
        ("e^pi", lambda: iv.exp(iv.pi)),
        ("2^sqrt2", lambda: iv.exp(iv.log(iv.mpf(2)) * iv.sqrt(iv.mpf(2)))),
        ("e^(pi sqrt163)", lambda: iv.exp(iv.pi * iv.sqrt(iv.mpf(163)))),
        ("3(22/7)", lambda: tower_iv(iv.mpf(22) / iv.mpf(7), 3)),
        ("3pi", lambda: tower_iv(iv.pi, 3)),
        ("3e", lambda: tower_iv(iv.e, 3)),
    ]
    mp.prec = 600  # endpoints are converted to mp floats; keep that conversion exact
    for name, build in rows:
        p = first_precision(build)
        iv.prec = p + 60
        y = build()
        v = mpf(y.a)
        print("    %-15s %4d bits   value ~ %s" % (name, p, nstr(v, 32)))
    # negative controls: exact integers never get a numeric non-zero certificate
    for name, base, height in (("3(2)=16", 2, 3), ("4(2)=65536", 2, 4), ("3(3)=3^27", 3, 3)):
        p = first_precision(lambda: tower_iv(iv.mpf(base), height), stop=300)
        print("    %-15s %s" % (name, "no certificate up to 300 bits (as it must be)" if p is None else "ERROR"))
        assert p is None


def c4_exponent_bookkeeping():
    print("C4  exponent bookkeeping (integer relations among tower exponents)")
    mp.dps = 200
    L2, L3 = log(2), log(3)
    print("    base 2 :", pslq([L2, 2 * L2, 4 * L2, 16 * L2], maxcoeff=10 ** 6, maxsteps=10 ** 5),
          " (dependent: the tower collapses to integer arithmetic)")
    print("    base 3 :", pslq([L3, 3 * L3, 27 * L3], maxcoeff=10 ** 6, maxsteps=10 ** 5),
          " (dependent)")
    t = [mpf(1), +pi, pi ** pi, pi ** (pi ** pi)]
    for k in (2, 3, 4):
        r = pslq(t[:k], maxcoeff=10 ** 12, maxsteps=10 ** 6)
        print("    base pi, {1, pi, .., %dpi}  relation with |coeff| <= 1e12: %s" % (k - 1, r))
        assert r is None
    te = [mpf(1), +e, e ** e, e ** (e ** e)]
    for k in (2, 3, 4):
        r = pslq(te[:k], maxcoeff=10 ** 12, maxsteps=10 ** 6)
        print("    base e,  {1, e, .., %de}   relation with |coeff| <= 1e12: %s" % (k - 1, r))
        assert r is None
    r = pslq([mpf(1), log(pi)], maxcoeff=10 ** 40, maxsteps=10 ** 6)
    print("    {1, log pi} relation with |coeff| <= 1e40:", r,
          " (irrationality of log pi is open; this is evidence only)")
    print("    count under the hypothesis 4pi = N: five exponents, transcendence degree at most 4")


def c5_super_root_is_exponentially_algebraic():
    """The system  x = e^l, a = e^(x l), b = e^(a l), e^(b l) = N  in the unknowns
    (x, l, a, b) has Jacobian determinant  x * d/dx(4x), which is non-zero for x > 1.
    So every super-root is a non-singular zero of an exponential-polynomial system over Z,
    the same kind of definition that pi has through e^(i pi) + 1 = 0."""
    print("C5  super-roots are non-singular zeros of an integer exponential system")
    from mpmath import matrix, det, diff
    mp.dps = 40
    for x0 in (mpf("1.2"), mpf("1.5"), mpf("1.7343124870")):
        l0 = log(x0)
        a0 = exp(x0 * l0)
        b0 = exp(a0 * l0)
        top = exp(b0 * l0)
        J = matrix([
            [1, -exp(l0), 0, 0],
            [-l0 * exp(x0 * l0), -x0 * exp(x0 * l0), 1, 0],
            [0, -a0 * exp(a0 * l0), -l0 * exp(a0 * l0), 1],
            [0, b0 * top, 0, l0 * top],
        ])
        d = det(J)
        deriv = diff(lambda x: x ** (x ** (x ** x)), x0)
        ratio = d / (x0 * deriv)
        print("    x = %-13s det J = %s   det J / (x * d/dx 4x) = %s"
              % (nstr(x0, 11), nstr(d, 12), nstr(ratio, 12)))
        assert abs(abs(ratio) - 1) < mpf(10) ** (-20)
        assert d != 0


if __name__ == "__main__":
    c1_instance_size()
    c2_numeric_branch_height3()
    c3_solved_neighbours()
    c4_exponent_bookkeeping()
    c5_super_root_is_exponentially_algebraic()
    print("all assertions passed")
