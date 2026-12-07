"""Round 9 Move 1, order `breaker`, Task 3.2.

For N in {2, 3, 10}: enclose the super-root t_N (the real t > 1 with ^4 t = N) and the
tuple (t, log t, t^t, ^3 t) by two independent methods:
  A. mpmath.iv interval arithmetic;
  B. gmpy2 (MPFR) with directed rounding (all RoundDown for lower bounds, all RoundUp for upper).
Then run mpmath.pslq on the 35 monomials of total degree <= 3 in the four values, with a norm
bound that covers every integer vector with entries up to 1e10.

Usage: python -I superroots_pslq.py DIGITS   (600 for the main run, 1200 for the re-check)
"""
import sys
import io
import time
import itertools
import contextlib

import gmpy2
import mpmath
from mpmath import mp, iv

DIGITS = int(sys.argv[1]) if len(sys.argv) > 1 else 600
GUARD_BITS = 128
PREC = int(DIGITS * 3.3219280948873626) + GUARD_BITS  # working precision in bits
NS = [2, 3, 10]


def F_approx(t, N):
    """^3 t * log t - log N, at mp precision (non-certified, for locating the root)."""
    L = mp.log(t)
    t2 = mp.exp(t * L)
    t3 = mp.exp(t2 * L)
    return t3 * L - mp.log(N)


def locate(N):
    mp.prec = PREC + 64
    t = mp.findroot(lambda x: F_approx(x, N), mp.mpf(1.5))
    return t


def exact_dyadic_mpf(man, exp):
    return mp.make_mpf(mpmath.libmp.from_man_exp(man, exp))


def endpoints(t):
    """Exact dyadic lo < t < hi with hi - lo = 2^(1 - (PREC - 40))."""
    mp.prec = PREC + 64
    scale = PREC - 40
    m = int(mp.floor(t * mp.mpf(2) ** scale))
    return (m - 1, -scale), (m + 1, -scale)  # (mantissa, exponent) pairs


# ---------- Method A: mpmath.iv ----------
def method_iv(N, lo_me, hi_me):
    iv.prec = PREC
    lo = iv.mpf(exact_dyadic_mpf(*lo_me))  # exact (mpf with enough bits)
    hi = iv.mpf(exact_dyadic_mpf(*hi_me))
    logN = iv.log(iv.mpf(N))

    def G(x):
        L = iv.log(x)
        t2 = iv.exp(x * L)
        t3 = iv.exp(t2 * L)
        return L, t2, t3, t3 * L - logN

    Flo = G(lo)[3]
    Fhi = G(hi)[3]
    sign_ok = (ep(Flo)[1] < 0) and (ep(Fhi)[0] > 0)
    X = iv.mpf([exact_dyadic_mpf(*lo_me), exact_dyadic_mpf(*hi_me)])
    L, t2, t3, _ = G(X)
    return sign_ok, [X, L, t2, t3]


# ---------- Method B: gmpy2 / MPFR with directed rounding ----------
def method_mpfr(N, lo_me, hi_me):
    def chain(x_me, rnd, rnd_opp):
        ctx = gmpy2.context(precision=PREC, round=rnd)
        with gmpy2.local_context(ctx):
            x = gmpy2.mul_2exp(gmpy2.mpfr(x_me[0]), x_me[1])  # exact: mantissa fits in PREC bits
            L = gmpy2.log(x)
            t2 = gmpy2.exp(x * L)
            t3 = gmpy2.exp(t2 * L)
            g = t3 * L
        ctx2 = gmpy2.context(precision=PREC, round=rnd_opp)
        with gmpy2.local_context(ctx2):
            logN = gmpy2.log(gmpy2.mpfr(N))
        with gmpy2.local_context(ctx):
            Fval = g - logN
        return x, L, t2, t3, Fval

    # every map used is increasing on t > 1 with positive operands, so a RoundDown chain at lo gives
    # lower bounds and a RoundUp chain at hi gives upper bounds; for the sign test at lo we need an
    # upper bound of F(lo), so run the RoundUp chain at lo (and log N rounded down), and conversely.
    up_lo = chain(lo_me, gmpy2.RoundUp, gmpy2.RoundDown)
    dn_hi = chain(hi_me, gmpy2.RoundDown, gmpy2.RoundUp)
    sign_ok = (up_lo[4] < 0) and (dn_hi[4] > 0)
    dn_lo = chain(lo_me, gmpy2.RoundDown, gmpy2.RoundUp)
    up_hi = chain(hi_me, gmpy2.RoundUp, gmpy2.RoundDown)
    lows = dn_lo[:4]
    highs = up_hi[:4]
    return sign_ok, list(zip(lows, highs))


def ep(x):
    """Exact endpoints of an mpmath.iv interval as mpf values."""
    a, b = x._mpi_
    return mp.make_mpf(a), mp.make_mpf(b)


def mpfr_to_mpf(x):
    man, exp = x.as_mantissa_exp()
    return exact_dyadic_mpf(int(man), int(exp))


def main():
    out = []
    say = lambda s: (out.append(s), print(s, flush=True))
    say(f"DIGITS={DIGITS} PREC={PREC} bits; mpmath {mpmath.__version__}, gmpy2 {gmpy2.version()}, {gmpy2.mpfr_version()}")
    names = ["t", "log t", "t^t", "^3 t"]
    for N in NS:
        t0 = time.time()
        t = locate(N)
        lo_me, hi_me = endpoints(t)
        okA, encA = method_iv(N, lo_me, hi_me)
        okB, encB = method_mpfr(N, lo_me, hi_me)
        say(f"\nN={N}: t_N ~ {mp.nstr(t, 25)}")
        say(f"  sign test (root inside [lo,hi]): iv {okA}, mpfr {okB}")
        mp.prec = PREC + 64
        mids = []
        for k in range(4):
            a_lo, a_hi = ep(encA[k])
            b_lo, b_hi = mpfr_to_mpf(encB[k][0]), mpfr_to_mpf(encB[k][1])
            lo = max(a_lo, b_lo)
            hi = min(a_hi, b_hi)
            overlap = lo <= hi
            width = hi - lo
            relw = width / abs(lo)
            contain = (a_lo <= b_lo) and (b_hi <= a_hi)
            say(f"  {names[k]:6s}: ~{mp.nstr((lo+hi)/2, 20)}  overlap={overlap}  iv-contains-mpfr={contain}  "
                f"log10(rel width of intersection)={mp.nstr(mp.log10(relw), 6)}")
            mids.append((lo + hi) / 2)
        # PSLQ on the 35 monomials of degree <= 3
        mp.dps = DIGITS
        vals = [mp.mpf(m) for m in mids]
        monos = []
        labels = []
        for e in itertools.product(range(4), repeat=4):
            if sum(e) <= 3:
                v = mp.mpf(1)
                for vi, ei in zip(vals, e):
                    v *= vi ** ei
                monos.append(v)
                labels.append(e)
        assert len(monos) == 35
        maxcoeff = 6 * 10**10  # >= sqrt(35) * 1e10: covers every vector with entries up to 1e10
        buf = io.StringIO()
        t1 = time.time()
        with contextlib.redirect_stdout(buf):
            rel = mp.pslq(monos, maxcoeff=maxcoeff, maxsteps=10**6, tol=mp.mpf(10) ** (-(DIGITS - 40)), verbose=True)
        log = buf.getvalue().strip().splitlines()
        say(f"  PSLQ (35 monomials, maxcoeff {maxcoeff}, tol 1e-{DIGITS - 40}): result {rel}; "
            f"{time.time() - t1:.1f} s; last log lines: {log[-2:] if log else log}")
        if rel is not None:
            say("  RELATION FOUND: " + " + ".join(f"{c}*m{l}" for c, l in zip(rel, labels) if c))
            resid = mp.fsum(c * m for c, m in zip(rel, monos))
            say(f"  residual at {DIGITS} digits: {mp.nstr(resid, 5)}")
        say(f"  N={N} done in {time.time() - t0:.1f} s")
    with open(f"superroots_pslq_{DIGITS}.txt", "w") as fh:
        fh.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
