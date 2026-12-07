"""Round 9 Move 2 breaker, Task 5: properties of N derived from H, by two methods.

theta_b = ({}^3 b) * log b, so that {}^4 b = exp(theta_b).
Method A: mpmath.iv interval arithmetic.
Method B: gmpy2 (MPFR) with directed rounding; every map in the chain
b -> log b -> b^b -> {}^3 b -> theta is increasing in b on b > 1 with positive
operands, so a RoundDown chain from a lower bound of b gives a lower bound of
theta, and a RoundUp chain from an upper bound gives an upper bound.
For base pi the input is pi itself (MPFR const_pi with directed rounding,
mpmath iv.pi). For bases 2 and 3 the input is exact.

Outputs, per base:
  - an enclosure of theta, and of log10 N = theta / log 10 (digit count and
    leading digits of N = {}^4 b under H);
  - for m = 2..1000: whether the enclosure of theta / log m contains an integer
    (N = m^k needs k = theta / log m to be an integer), and the least distance
    from an integer over the m whose enclosure contains none.
"""
import sys

import gmpy2
from gmpy2 import mpfr
import mpmath
from mpmath import iv, mp

PREC = 600  # bits
MMAX = 1000


def raw_to_mpfr(t):
    """Exact conversion of an mpmath raw mpf tuple (sign, man, exp, bc) to mpfr."""
    sign, man, exp, bc = t
    with gmpy2.context(gmpy2.get_context(), precision=max(int(bc), 1) + 64):
        v = gmpy2.mul_2exp(mpfr(int(man)), int(exp))
        return -v if sign else v


def theta_iv(base):
    iv.prec = PREC
    b = iv.pi if base == "pi" else iv.mpf(base)
    lb = iv.log(b)
    t2 = iv.exp(b * lb)
    t3 = iv.exp(t2 * lb)
    return t3 * lb


def theta_mpfr(base, rnd):
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=rnd):
        b = gmpy2.const_pi() if base == "pi" else mpfr(base)
        lb = gmpy2.log(b)
        t2 = gmpy2.exp(b * lb)
        t3 = gmpy2.exp(t2 * lb)
        return t3 * lb


def div_log_mpfr(lo, hi, m):
    """Enclosure of [lo, hi] / log m with directed rounding (all positive)."""
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundUp):
        logm_hi = gmpy2.log(mpfr(m))
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundDown):
        logm_lo = gmpy2.log(mpfr(m))
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundDown):
        q_lo = lo / logm_hi
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundUp):
        q_hi = hi / logm_lo
    return q_lo, q_hi


def contains_integer(lo, hi):
    return gmpy2.floor(lo) != gmpy2.floor(hi) or gmpy2.is_integer(lo) or gmpy2.is_integer(hi)


def dist_to_int(lo, hi):
    """Lower bound on the distance from [lo, hi] to the nearest integer (no integer inside)."""
    f = gmpy2.floor(lo)
    return min(lo - f, f + 1 - hi)


def run(base):
    out = []
    a = theta_iv(base)
    b_lo = theta_mpfr(base, gmpy2.RoundDown)
    b_hi = theta_mpfr(base, gmpy2.RoundUp)
    mp.prec = PREC
    a_lo_f = raw_to_mpfr(a._mpi_[0])
    a_hi_f = raw_to_mpfr(a._mpi_[1])
    out.append(f"base {base}")
    out.append(f"  theta (iv)   lo = {a_lo_f:.50g}")
    out.append(f"  theta (iv)   hi = {a_hi_f:.50g}")
    out.append(f"  theta (mpfr) lo = {b_lo:.50g}")
    out.append(f"  theta (mpfr) hi = {b_hi:.50g}")
    overlap = max(a_lo_f, b_lo) <= min(a_hi_f, b_hi)
    out.append(f"  enclosures overlap: {overlap}; widths iv {float(a_hi_f - a_lo_f):.3e}, mpfr {float(b_hi - b_lo):.3e}")
    lo = max(a_lo_f, b_lo)
    hi = min(a_hi_f, b_hi)
    # digits of N under H
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundUp):
        l10_hi = gmpy2.log(mpfr(10))
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundDown):
        l10_lo = gmpy2.log(mpfr(10))
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundDown):
        d_lo = lo / l10_hi
    with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundUp):
        d_hi = hi / l10_lo
    if gmpy2.floor(d_lo) == gmpy2.floor(d_hi):
        D = int(gmpy2.floor(d_lo))
        with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundDown):
            lead_lo = gmpy2.exp10(d_lo - D + 24)
        with gmpy2.context(gmpy2.get_context(), precision=PREC, round=gmpy2.RoundUp):
            lead_hi = gmpy2.exp10(d_hi - D + 24)
        out.append(f"  N would have {D + 1} decimal digits; leading 25 digits in [{int(gmpy2.floor(lead_lo))}, {int(gmpy2.floor(lead_hi))}]  (method B)")
        # method A for the digit step: mpmath.iv on the iv enclosure of theta
        iv.prec = PREC
        dl = a / iv.log(iv.mpf(10))
        dl_lo = raw_to_mpfr(dl._mpi_[0])
        dl_hi = raw_to_mpfr(dl._mpi_[1])
        if gmpy2.floor(dl_lo) == gmpy2.floor(dl_hi):
            D_a = int(gmpy2.floor(dl_lo))
            lead_a = iv.mpf(10) ** (dl - D_a + 24)
            la_lo = int(gmpy2.floor(raw_to_mpfr(lead_a._mpi_[0])))
            la_hi = int(gmpy2.floor(raw_to_mpfr(lead_a._mpi_[1])))
            out.append(f"  N would have {D_a + 1} decimal digits; leading 25 digits in [{la_lo}, {la_hi}]  (method A)")
            agree = (D_a == D) and (la_lo == int(gmpy2.floor(lead_lo))) and (la_hi == int(gmpy2.floor(lead_hi)))
            out.append(f"  digit step: methods A and B agree: {agree}")
        else:
            out.append("  digit count not decided by method A at this precision")
    else:
        out.append("  digit count not decided at this precision")
    # perfect powers m^k, m <= MMAX
    hits, mind, argmin = [], None, None
    for m in range(2, MMAX + 1):
        q_lo, q_hi = div_log_mpfr(lo, hi, m)
        # method A for the same quotient, as a cross-check
        qa = a / iv.log(iv.mpf(m))
        qa_contains = contains_integer(raw_to_mpfr(qa._mpi_[0]), raw_to_mpfr(qa._mpi_[1]))
        qb_contains = contains_integer(q_lo, q_hi)
        if qa_contains or qb_contains:
            hits.append((m, bool(qa_contains), bool(qb_contains), f"{q_lo:.6g}"))
        else:
            d = dist_to_int(q_lo, q_hi)
            if mind is None or d < mind:
                mind, argmin = d, m
    out.append(f"  m <= {MMAX} whose quotient enclosure contains an integer (m, iv, mpfr, quotient): {hits}")
    out.append(f"  over the other m: least distance from an integer >= {float(mind):.4e} (at m = {argmin})")
    return out


if __name__ == "__main__":
    # floors and integer subtractions run in the ambient context: keep it wide
    # enough that they are exact for numbers of size up to 2^64 at PREC bits.
    gmpy2.get_context().precision = PREC + 128
    lines = [f"mpmath {mpmath.__version__}, gmpy2 {gmpy2.version()}, MPFR {gmpy2.mpfr_version()}, precision {PREC} bits"]
    for base in ("pi", 2, 3):
        lines += run(base)
    print("\n".join(lines))
