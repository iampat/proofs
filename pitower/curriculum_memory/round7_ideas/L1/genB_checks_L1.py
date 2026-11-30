"""Round 7, Generation B, lens L1: checks behind `genB_resurrection_L1.md`.

Run with the project interpreter:

    /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python genB_checks_L1.py            # parts A, B, C, E
    ... genB_checks_L1.py --e-repro      # part D1: rerun the tower-of-e numbers of kill_L1.md
    ... genB_checks_L1.py --e-window     # part D2: window construction of the theorem on the tower of e
    ... genB_checks_L1.py --e-variant    # part D3: integer-step variant on the tower of e (slow)

Parts A, B and E use round-to-nearest or exact rational arithmetic: they illustrate and
falsify, they certify nothing.  Parts C and D certify each super-root by a sign change
computed with MPFR directed rounding (one library, no second implementation).
"""

from __future__ import annotations

import argparse
import math
import random
import time
from fractions import Fraction

import gmpy2
from gmpy2 import mpfr, mpz


# --------------------------------------------------------------------------------------
# Tower of height 4 and its derivatives
# --------------------------------------------------------------------------------------

def chain(y, prec, rnd=gmpy2.RoundToNearest, deriv=False):
    """Fourth tower of y at precision `prec`, every step rounded in direction `rnd`.

    For y > 1 every intermediate quantity is positive and every step is increasing, so
    RoundDown gives a lower bound of the tower and RoundUp an upper bound.
    With deriv=True (round to nearest only) also returns the first derivative.
    """
    with gmpy2.context(gmpy2.get_context(), precision=prec, round=rnd):
        y = mpfr(y)
        ln = gmpy2.log(y)
        t2 = gmpy2.exp(y * ln)
        t3 = gmpy2.exp(t2 * ln)
        f = gmpy2.exp(t3 * ln)
        if not deriv:
            return f
        inner = t2 * ln * ((1 + ln) * ln + 1 / y) + 1 / y
        return f, f * (t3 * inner)


def chain2(y, prec):
    """Tower, first and second derivative (round to nearest)."""
    with gmpy2.context(gmpy2.get_context(), precision=prec):
        y = mpfr(y)
        ln = gmpy2.log(y)
        t2 = gmpy2.exp(y * ln)
        t3 = gmpy2.exp(t2 * ln)
        f = gmpy2.exp(t3 * ln)
        inner = t2 * ln * ((1 + ln) * ln + 1 / y) + 1 / y
        gp = t3 * inner
        t2p = t2 * (ln + 1)
        t3p = t3 * (t2p * ln + t2 / y)
        innerp = (t2p * ln * ((1 + ln) * ln + 1 / y) + (t2 / y) * ((1 + ln) * ln + 1 / y)
                  + t2 * ln * ((1 + 2 * ln) / y - 1 / y**2) - 1 / y**2)
        gpp = t3p * inner + t3 * innerp
        return f, f * gp, f * (gp * gp + gpp)


def low_params(b, prec=4000):
    """n = floor(log2 f), m = floor(log2 f'), f' 2^-m, c2 = log2 f'' - m, log2 g'."""
    with gmpy2.context(gmpy2.get_context(), precision=prec):
        b = mpfr(b)
        ln = gmpy2.log(b)
        t2 = gmpy2.exp(b * ln)
        t3 = gmpy2.exp(t2 * ln)
        x = t3 * ln / gmpy2.const_log2()
        n = int(gmpy2.floor(x))
        inner = t2 * ln * ((1 + ln) * ln + 1 / b) + 1 / b
        gp = t3 * inner
        t2p = t2 * (ln + 1)
        t3p = t3 * (t2p * ln + t2 / b)
        innerp = (t2p * ln * ((1 + ln) * ln + 1 / b) + (t2 / b) * ((1 + ln) * ln + 1 / b)
                  + t2 * ln * ((1 + 2 * ln) / b - 1 / b**2) - 1 / b**2)
        gpp = t3p * inner + t3 * innerp
        lf1 = x + gmpy2.log2(gp)
        m = int(gmpy2.floor(lf1))
        mant = float(gmpy2.exp2(lf1 - m))
        c2 = float(x + gmpy2.log2(gp * gp + gpp) - m)
        return dict(n=n, m=m, mant=mant, c2=c2, c1=float(gmpy2.log2(gp)),
                    frac=float(x - n), r=float((x - n) * gmpy2.const_log2()),
                    jlin=int(gmpy2.floor((x + gmpy2.log2(gp * gp + gpp)) / 2)), x=x)


def dyadic(Y, T, prec):
    """The exact dyadic Y / 2^T (exact when prec >= bit length of Y)."""
    with gmpy2.context(gmpy2.get_context(), precision=prec):
        return mpfr(Y) / (mpz(1) << T)


# --------------------------------------------------------------------------------------
# Part A: constants of kill_L1.md Sections 1, 2, 3.2 and 4
# --------------------------------------------------------------------------------------

def part_a():
    print("== Part A: constants of kill_L1.md (700-bit, round to nearest)")
    gmpy2.get_context().precision = 700
    rows = {}
    for name, b in [("e", gmpy2.exp(mpfr(1))), ("pi", gmpy2.const_pi()), ("2", mpfr(2)), ("3", mpfr(3))]:
        p = low_params(b, 700)
        rows[name] = p
        print(f" base {name}: n={p['n']} (bit length {p['n'].bit_length()})  frac={p['frac']:.12f}  r={p['r']:.10f}  "
              f"log2 g'={p['c1']:.9f}  m={p['m']}  f'2^-m={p['mant']:.12f}  log2 f''-m={p['c2']:.4f}  j_lin={p['jlin']}")
    pi_p = rows["pi"]
    print(" kill_L1.md states j_lin(pi) = 1106637980546282878 ; recomputed:", pi_p["jlin"],
          " equal:", pi_p["jlin"] == 1106637980546282878)
    print(" kill_L1.md calls n_pi a 62-bit integer ; bit length:", pi_p["n"].bit_length())
    ln2 = gmpy2.const_log2()

    def trunc_deg(p):
        x = p["x"]
        rr = (x - gmpy2.floor(x)) * ln2
        lo, hi = 1, 10**20
        while hi - lo > 1:
            mid = (lo + hi) // 2
            v = mid * gmpy2.log2(rr) - gmpy2.lgamma(mpfr(mid) + 1)[0] / ln2
            if v < -(p["n"] + 128):
                hi = mid
            else:
                lo = mid
        return hi

    def v3_fact(M):
        s, q = 0, 3
        while q <= M:
            s += M // q
            q *= 3
        return s

    for name in ("e", "pi"):
        M = trunc_deg(rows[name])
        print(f" Taylor degree with r^M/M! < 2^-(n+128), base {name}: M={M}  n/M={rows[name]['n']/M:.2f}  "
              f"bits of 3^v3(M!)={v3_fact(M) * math.log2(3):.4e}")
    gp100 = 2.0 ** (pi_p["c1"] - 100)
    print(f" theorem constants at pi: g'(pi) 2^-100 = {gp100:.4e} ; f' 2^-m on D_100 within "
          f"[{pi_p['mant'] * (1 - gp100):.12f}, {pi_p['mant'] * (1 + gp100):.12f}] ; log2 f'' - m = {pi_p['c2']:.5f}")
    print(f" window sizes covered: m/3 = {pi_p['m'] / 3:.4e} ; 2m/5 = {2 * pi_p['m'] / 5:.4e} ; m/2 = {pi_p['m'] / 2:.4e}")
    return rows


# --------------------------------------------------------------------------------------
# Part B: block streaming for the quadratic and cubic Taylor terms
# --------------------------------------------------------------------------------------

def blocks_of(r, B, G, W):
    X = int(gmpy2.floor(r * (mpz(1) << ((B + G) * W))))
    R = [0] * (B + G + 1)
    for i in range(B + G, 0, -1):
        R[i] = X & ((1 << W) - 1)
        X >>= W
    return R


def exact_frac(R, B, G, W, power, denom):
    X = 0
    for i in range(1, B + G + 1):
        X = (X << W) | R[i]
    r = Fraction(X, 1 << ((B + G) * W))
    y = (1 << (B * W)) * r**power / denom
    return y - (y.numerator // y.denominator)


def stream_m2(R, B, G, W):
    """{2^(n-1) r^2} from the anti-diagonals i+j in {B, B+1, B+2}."""
    acc, mults, N = Fraction(0), 0, B + G
    for s in (B, B + 1, B + 2):
        for i in range(1, N + 1):
            j = s - i
            if 1 <= j <= N:
                if s == B:
                    acc += Fraction((R[i] & 1) * (R[j] & 1), 2)
                else:
                    acc += Fraction(R[i] * R[j], 1 << ((s - B) * W + 1))
                    mults += 1
    return acc - (acc.numerator // acc.denominator), mults


def stream_m3(R, B, G, W, cutoff=3):
    """{2^n r^3 / 6} = ((floor(Y) mod 3) + {Y}) / 3 with Y = 2^(n-1) r^3.

    Lower part: anti-diagonals s = i+j+k in [B, B+cutoff], of the order of B^2 triples each.
    Upper part (s <= B-1): an integer; only its residue mod 3 matters.  Over F_3,
    (sum R_i x^i)^3 = sum R_i x^(3i), so that residue is a sum of about B/3 terms.
    """
    N = B + G
    low, triples = Fraction(0), 0
    for s in range(B, B + cutoff + 1):
        c = 0
        for i in range(1, N + 1):
            for j in range(1, N + 1):
                k = s - i - j
                if 1 <= k <= N:
                    c += R[i] * R[j] * R[k]
                    triples += 1
        low += Fraction(c, 1 << ((s - B) * W + 1))
    fl = low.numerator // low.denominator
    upper = sum((R[i] % 3) * pow(2, (B - 3 * i) * W - 1, 3) for i in range(1, N + 1) if 3 * i <= B - 1)
    terms = sum(1 for i in range(1, N + 1) if 3 * i <= B - 1)
    return (Fraction((upper + fl) % 3) + (low - fl)) / 3, triples, terms


def brute_upper_mod3(R, B, G, W):
    N, total, count = B + G, 0, 0
    for i in range(1, N + 1):
        for j in range(1, N + 1):
            for k in range(1, N + 1):
                s = i + j + k
                if s <= B - 1:
                    total += R[i] * R[j] * R[k] * pow(2, (B - s) * W - 1, 3)
                    count += 1
    return total % 3, count


def part_b():
    print("== Part B: block streaming of 2^(n-1) r^2 and 2^n r^3 / 6 (exact rationals)")
    gmpy2.get_context().precision = 9000
    pi = gmpy2.const_pi()
    ln = gmpy2.log(pi)
    x = gmpy2.exp(gmpy2.exp(pi * ln) * ln) * ln / gmpy2.const_log2()
    r_pi = (x - gmpy2.floor(x)) * gmpy2.const_log2()
    circ = lambda d: min(d, 1 - d)
    for B, W in [(64, 64), (32, 64)]:
        G = 4
        R = blocks_of(r_pi, B, G, W)
        e2 = exact_frac(R, B, G, W, 2, 2)
        s2, mults = stream_m2(R, B, G, W)
        print(f" B={B} W={W} square: exact {float(e2):.15f} stream {float(s2):.15f} "
              f"diff {float(circ(abs(e2 - s2))):.2e} word products {mults} of {B * B}")
        e3 = exact_frac(R, B, G, W, 3, 6)
        s3, triples, terms = stream_m3(R, B, G, W)
        ub, cnt = brute_upper_mod3(R, B, G, W)
        uf = sum((R[i] % 3) * pow(2, (B - 3 * i) * W - 1, 3) for i in range(1, B + G + 1) if 3 * i <= B - 1) % 3
        print(f"            cube/6: exact {float(e3):.15f} stream {float(s3):.15f} diff {float(circ(abs(e3 - s3))):.2e} "
              f"anti-diagonal triples {triples}; upper residue mod 3 by brute force over {cnt} triples = {ub}, "
              f"by the {terms}-term Frobenius sum = {uf}")
    random.seed(7)
    ok = True
    for _ in range(200):
        B, W, G = random.choice([9, 12, 16, 21]), random.choice([8, 9, 16]), 3
        R = [0] + [random.getrandbits(W) for _ in range(B + G)]
        e3 = exact_frac(R, B, G, W, 3, 6)
        s3, _, _ = stream_m3(R, B, G, W, cutoff=6)
        ub, _ = brute_upper_mod3(R, B, G, W)
        uf = sum((R[i] % 3) * pow(2, (B - 3 * i) * W - 1, 3) for i in range(1, B + G + 1) if 3 * i <= B - 1) % 3
        ok = ok and ub == uf and circ(abs(e3 - s3)) < 1e-6
    print(" 200 random block vectors (odd and even W): Frobenius residue equals brute force and stream equals exact:", ok)
    print(" counts at B=64: C(64,2) =", math.comb(64, 2), " C(64,3) =", math.comb(64, 3))


# --------------------------------------------------------------------------------------
# Parts C and D: super-roots that agree with the base on a prefix and on a window
# --------------------------------------------------------------------------------------

def _certify(Yk, T, n, B, Xb, p0, wmask):
    pc = max(n + B + 300, T + 64)
    lo, hi = dyadic(Yk, T, pc), dyadic(Yk + 1, T, pc)
    f_lo_up = chain(lo, pc, gmpy2.RoundUp)
    f_hi_dn = chain(hi, pc, gmpy2.RoundDown)
    with gmpy2.context(gmpy2.get_context(), precision=pc):
        N = mpz(gmpy2.ceil(f_lo_up))
        certified = bool(f_lo_up <= N) and bool(N < f_hi_dn)
    diff = Yk ^ Xb
    return dict(certified=certified,
                agree_prefix=bool((Yk >> (T - p0)) == (Xb >> (T - p0))),
                agree_window=bool((Yk & wmask) == (Xb & wmask)),
                first_diff=(T - diff.bit_length() + 1) if diff else None)


def window_decoy(b_at, label, p0, A, B, variant="odd-step"):
    """Find and certify a real x with fourth tower an integer, agreeing with the base on
    fractional bits 1..p0 and on [m-A', m+B'] (A' >= A, B' >= B).

    variant "odd-step": the construction in the proof of the theorem in kill_L1.md
        (step of the progression congruent to an odd multiple of 2^-(B'+2)).
    variant "integer-step": start where the step is an integer plus a remainder below
        the second difference, and let the second difference carry the fractional part
        once round the circle.
    """
    t0 = time.time()
    p = low_params(b_at(4000))
    n, m, mant, c2 = p["n"], p["m"], p["mant"], p["c2"]
    if variant == "odd-step":
        Ap = A
        Bp = max(B, max(0, math.ceil(p0 - A - c2) + 2))
        hyp = (2 * Ap + 3 * Bp <= m - c2 - 12) and (Ap + Bp <= m - p0 - 4)
    else:
        Ap = max(A, math.ceil(p0 - c2) + 2)
        Bp = B
        hyp = Ap + Bp <= m / 2 - c2 / 2 - 3.6 + math.log2(mant)   # for pi: A + B <= m/2 - 37
    T = m + Bp
    pfull = max(2 * m - 2 * Ap + 400, n + Bp + 400, T + 64)
    with gmpy2.context(gmpy2.get_context(), precision=T + 200):
        Xb = mpz(gmpy2.floor(b_at(T + 200) * (mpz(1) << T)))
    wmask = (mpz(1) << (Ap + Bp + 1)) - 1
    Y0 = ((Xb >> (T - p0)) << (T - p0)) | (Xb & wmask)
    Hs = Ap + Bp + 1
    nfree = m - Ap - 1 - p0
    with gmpy2.context(gmpy2.get_context(), precision=pfull):
        h = mpfr(1) / (mpz(1) << (m - Ap - 1))

        def D(y):
            f1, d1 = chain(y, pfull, deriv=True)
            f2, d2 = chain(y + h, pfull, deriv=True)
            return f2 - f1, d2 - d1, f1

        y0 = dyadic(Y0, T, pfull)
        y = y0 + mpfr(1) / (mpz(1) << (p0 + 2))
        dl, dd, _ = D(y)
        kappa = gmpy2.exp2(mpfr(2 * Ap + 2 + c2 + 0.2 - m))
        if variant == "odd-step":
            q = mpz(gmpy2.floor(dl * (mpz(1) << (Bp + 2))))
            if q % 2 == 0:
                q += 1
            vstar = mpfr(q) / (mpz(1) << (Bp + 2))
        else:
            vstar = mpfr(mpz(gmpy2.rint(dl)))
        for _ in range(80):
            F = dl - vstar
            if abs(F) < kappa / 64:
                break
            y = y - F / dd
            dl, dd, _ = D(y)
        if variant == "odd-step":
            a = mpz(gmpy2.rint((y - y0) * (mpz(1) << (m - Ap - 1))))
            ya = dyadic(Y0 + (a << Hs), T, pfull)
            dl0, _, f0 = D(ya)
            step_ok = bool(abs(dl0 - vstar) < kappa)
            phi0 = f0 - gmpy2.floor(f0)
            K = mpz(1) << (Bp + 2)
            j = mpz(gmpy2.rint((1 - mpfr(0.75) / (mpz(1) << Bp) - phi0) * K)) % K
            k = (j * gmpy2.invert(q % K, K)) % K
        else:
            a = mpz(gmpy2.ceil((y - y0) * (mpz(1) << (m - Ap - 1))))
            for _ in range(4):
                ya = dyadic(Y0 + (a << Hs), T, pfull)
                dl0, _, f0 = D(ya)
                eps0 = dl0 - vstar
                if eps0 < 0:
                    a += 1
                else:
                    break
            _, _, fpp = chain2(ya + h, pfull)
            kap = fpp * h * h
            step_ok = bool(eps0 >= 0) and bool(eps0 <= 2 * kap)
            ell = gmpy2.exp2(mpfr(math.log2(mant) - 0.001 - Bp))
            d = 1 - ell / 2 - (f0 - gmpy2.floor(f0))
            d = d - gmpy2.floor(d)
            bq = eps0 - kap / 2
            k = mpz(gmpy2.rint((-bq + gmpy2.sqrt(bq * bq + 2 * kap * d)) / kap))
    Yk = Y0 + ((a + k) << Hs)
    out = _certify(Yk, T, n, Bp, Xb, p0, wmask)
    out.update(label=label, variant=variant, m=m, p0=p0, A=A, B=B, Ap=Ap, Bp=Bp, hypothesis=bool(hyp),
               step_ok=step_ok, no_carry=bool(a + k < (mpz(1) << nfree)), free_bits=nfree,
               seconds=time.time() - t0)
    out["good"] = out["certified"] and out["agree_prefix"] and out["agree_window"] and out["no_carry"]
    return out


def show(r):
    print(f" [{r['label']}, {r['variant']}] m={r['m']} prefix={r['p0']} window=[m-{r['Ap']}, m+{r['Bp']}] "
          f"({r['Ap'] + r['Bp'] + 1} bits) free bits={r['free_bits']} hypothesis={r['hypothesis']} "
          f"certified={r['certified']} prefix ok={r['agree_prefix']} window ok={r['agree_window']} "
          f"first differing bit={r['first_diff']} {r['seconds']:.1f}s")


def rational_base(num, den):
    def at(prec):
        with gmpy2.context(gmpy2.get_context(), precision=prec):
            return mpfr(num) / den
    return at


def base_e(prec):
    with gmpy2.context(gmpy2.get_context(), precision=prec):
        return gmpy2.exp(mpfr(1))


def part_c():
    print("== Part C: window constructions on the fourth towers of 13/5 and 53/20 (certified by directed rounding)")
    b = rational_base(13, 5)
    m = low_params(b(4000))["m"]
    runs = []
    for A, B in [(0, 0), (20000, 20000), (26000, 26000), (60000, 3000), (0, 43000)]:
        runs.append(window_decoy(b, "13/5", 100, A, B, "odd-step"))
        show(runs[-1])
    random.seed(11)
    for _ in range(8):
        A = random.randrange(0, 60000)
        B = random.randrange(0, max(1, (m - 60 - 2 * A) // 3))
        runs.append(window_decoy(b, "13/5", random.choice([40, 100, 300]), A, B, "odd-step"))
    runs.append(window_decoy(rational_base(53, 20), "53/20", 100, 110000, 110000, "odd-step"))
    show(runs[-1])
    inside = [r for r in runs if r["hypothesis"]]
    print(f" odd-step runs inside the hypothesis: {sum(r['good'] for r in inside)} of {len(inside)} certified with full agreement")
    print(" odd-step construction outside its hypothesis (it is expected to fail; a root may still exist):")
    for A, B in [(30000, 30000), (0, 60000)]:
        show(window_decoy(b, "13/5", 100, A, B, "odd-step"))
    runs2 = []
    for A, B in [(0, 50000), (0, 60000), (0, 65200), (30000, 35000), (50000, 15000)]:
        runs2.append(window_decoy(b, "13/5", 100, A, B, "integer-step"))
        show(runs2[-1])
    random.seed(5)
    for _ in range(10):
        A = random.randrange(0, 65000)
        B = random.randrange(0, max(1, 65250 - max(A, 80)))
        runs2.append(window_decoy(b, "13/5", random.choice([30, 100, 200]), A, B, "integer-step"))
    inside2 = [r for r in runs2 if r["hypothesis"]]
    print(f" integer-step runs inside the hypothesis: {sum(r['good'] for r in inside2)} of {len(inside2)} certified with full agreement")
    print(" integer-step construction outside its hypothesis:")
    show(window_decoy(b, "13/5", 100, 0, 66000, "integer-step"))


def part_d_repro():
    print("== Part D1: the tower-of-e numbers of kill_L1.md Sections 1.2 and 2")
    P = 5_503_100
    t0 = time.time()
    gmpy2.get_context().precision = P
    e = gmpy2.exp(mpfr(1))
    f_e, fp_e = chain(e, P, deriv=True)
    N_e = mpz(gmpy2.floor(f_e))
    frac_e = f_e - N_e
    m = int(gmpy2.floor(gmpy2.log2(fp_e)))
    print(f" m_e={m}  fractional part {float(frac_e):.15f}")

    def centred(x):
        x = x - gmpy2.floor(x)
        return x - 1 if x > 0.5 else x

    for j in (100, 1_000_000, 2_751_447, 4_000_000, 5_502_868, 5_502_888):
        fj = chain(e + mpfr(1) / (mpz(1) << j), P)
        fr = fj - gmpy2.floor(fj)
        print(f" flip bit {j}: fraction {float(fr):.12f} change {float(centred(fr - frac_e)):+.12f} "
              f"linear prediction {float(centred(fp_e / (mpz(1) << j))):+.12f}")
    t_approx = e - frac_e / fp_e
    print(f" nearest super-root: -log2|e - t| = {float(-gmpy2.log2(e - t_approx)):.4f}")
    T = m + 60
    c = mpz(gmpy2.floor(t_approx * (mpz(1) << T)))
    lo, hi = dyadic(c - 1, T, P), dyadic(c + 2, T, P)
    ok = bool(chain(lo, P, gmpy2.RoundUp) < N_e) and bool(N_e < chain(hi, P, gmpy2.RoundDown))
    Xe = mpz(gmpy2.floor(e * (mpz(1) << T)))
    first = T - (Xe ^ (c - 1)).bit_length() + 1
    print(f" bracket of width 3*2^-(m+60) certified: {ok}; first bit where e and the root differ: {first}")
    A = Bw = 10
    Tw, gap = m + Bw, 15
    Xw = mpz(gmpy2.floor(e * (mpz(1) << Tw)))
    pre_end = m - A - 1 - gap
    wmask = (mpz(1) << (A + Bw + 1)) - 1
    G_e = int((Xw >> (A + Bw + 1)) & ((1 << gap) - 1))
    Y0 = ((Xw >> (Tw - pre_end)) << (Tw - pre_end)) | (Xw & wmask)
    f0, fp0 = chain(dyadic(Y0, Tw, P), P, deriv=True)
    delta, ell = fp0 / (mpz(1) << (m - A - 1)), fp0 / (mpz(1) << (m + Bw))
    hits = []
    for a in range(1 << gap):
        v = f0 + a * delta
        if v - gmpy2.floor(v) > 1 - ell * mpfr(0.98):
            hits.append((a, int(mpz(gmpy2.ceil(v)) - N_e)))
    print(f" window [m-10, m+10], prefix 1..{pre_end}, {gap} free bits: {len(hits)} of {1 << gap} cells predicted to hold a root")
    print(f" the 15 free bits of e read as an integer: {G_e}; kill_L1.md reports a = 15118 and offset 46667837")
    a = G_e + 15118
    Ya = Y0 + (mpz(a) << (A + Bw + 1))
    lo, hi = dyadic(Ya, Tw, P), dyadic(Ya + 1, Tw, P)
    M = N_e + 46_667_837
    cert = bool(chain(lo, P, gmpy2.RoundUp) <= M) and bool(M < chain(hi, P, gmpy2.RoundDown))
    print(f" cell {a} = {G_e} + 15118 (no carry: {a < (1 << gap)}); in the predicted list: {(a, 46_667_837) in hits}; "
          f"certified to hold the root with integer N_e + 46667837: {cert}; "
          f"first differing bit {Tw - (Ya ^ Xw).bit_length() + 1}  [{time.time() - t0:.0f}s]")


def part_e():
    print("== Part E: figures for the resurrection hunt")
    gmpy2.get_context().precision = 400

    def egf_tower(height, mmax):
        T = [Fraction(0)] * (mmax + 1)
        T[1] = Fraction(1)
        for _ in range(height):
            E = [Fraction(0)] * (mmax + 1)
            E[0] = Fraction(1)
            for mm in range(1, mmax + 1):
                E[mm] = sum(j * T[j] * E[mm - j] for j in range(1, mm + 1) if T[j]) / mm
            T = [Fraction(0)] + E[:mmax]
        return T

    e = gmpy2.exp(mpfr(1))
    tet2, tet3 = gmpy2.exp(e), gmpy2.exp(gmpy2.exp(e))
    mmax = 260
    T3 = egf_tower(3, mmax)
    part = sum(T3)
    print(f" tree series at s=1, height 3: sum to m={mmax} = {float(part):.6f}; third tower of e = {float(tet3):.6f}; "
          f"largest term at m={max(range(1, mmax + 1), key=lambda i: T3[i])}")
    peak4 = 1 + float(tet3) * (1 + float(tet2) * (1 + 2 * float(e)))
    print(f" height 4: index of the largest term about {peak4:.4e}; log2 of that factorial about "
          f"{peak4 * math.log2(peak4 / math.e):.3e} bits, against n_e = 5.50e6 bits")
    n = 2.213275961e18
    for S, name in [(8e9, "1 GB"), (8e12, "1 TB"), (8e15, "1 PB"), (8e18, "1 EB")]:
        print(f" if time x space = n^2 for one product: space {name} gives {n * n / S:.2e} bit operations ({n / S:.1e} times n)")
    print(f" reading 2.2e18 bits once, 64 bits per step at 1e9 steps per second: {n / 64 / 1e9 / 3.156e7:.1f} core-years")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--e-repro", action="store_true")
    ap.add_argument("--e-window", action="store_true")
    ap.add_argument("--e-variant", action="store_true")
    ap.add_argument("--skip-fast", action="store_true")
    args = ap.parse_args()
    if not args.skip_fast:
        part_a()
        part_b()
        part_c()
        part_e()
    if args.e_repro:
        part_d_repro()
    if args.e_window:
        print("== Part D2: odd-step construction on the tower of e, prefix 100, A = B = 1,100,000")
        show(window_decoy(base_e, "e", 100, 1_100_000, 1_100_000, "odd-step"))
    if args.e_variant:
        print("== Part D3: integer-step construction on the tower of e, prefix 100, A = 0, B = 2,740,000")
        show(window_decoy(base_e, "e", 100, 0, 2_740_000, "integer-step"))


if __name__ == "__main__":
    main()
