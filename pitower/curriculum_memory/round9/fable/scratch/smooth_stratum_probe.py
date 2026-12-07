"""Seat fable, Move 1: quick feasibility probe (not a certified computation).
Question: can a lattice bound show theta = tet3(pi)*log(pi) is not sum e_p log p
for primes p <= B with 0 <= e_p <= theta/log p?  One method, plain mpmath rounding.
Controls: base 2 (theta = 16 log 2) and base 3 (theta = 3^27 log 3) must NOT be excluded."""
import sys, time
from fractions import Fraction
from mpmath import mp, mpf, log, exp, pi, nint, floor
from sympy import primerange
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

def run(theta_fn, B, label):
    ps = list(primerange(2, B + 1)); k = len(ps)
    D = 22 * k + 50
    mp.dps = D + 60
    theta = theta_fn()
    C = mpf(10) ** D
    a = [int(nint(C * log(p))) for p in ps]
    t = int(nint(C * theta))
    X = [int(floor(theta / log(p))) + 1 for p in ps]
    rows = []
    for i in range(k - 1):
        r = [0] * k; r[i] = 1; r[k - 1] = a[i]; rows.append(r)
    rows.append([0] * (k - 1) + [a[k - 1]])
    t0 = time.time()
    red = DomainMatrix(rows, (k, k), ZZ).lll().to_Matrix().tolist()
    red = [[int(x) for x in r] for r in red]
    # exact Gram-Schmidt
    bs = []
    for r in red:
        v = [Fraction(x) for x in r]
        for w in bs:
            mu = sum(Fraction(x) * y for x, y in zip(r, w)) / sum(y * y for y in w)
            v = [x - mu * y for x, y in zip(v, w)]
        bs.append(v)
    # coefficient of target y=(0,..,0,t) along b*_k : s_k = <y,b*_k>/<b*_k,b*_k>
    y = [0] * (k - 1) + [t]
    nk = sum(c * c for c in bs[-1])
    sk = sum(Fraction(yy) * c for yy, c in zip(y, bs[-1])) / nk
    frac = abs(sk - round(sk))
    d2 = frac * frac * nk            # lower bound for dist(y, lattice)^2
    S = sum(x * x for x in X[:-1])
    T = Fraction(1 + sum(X), 2) + 1
    ok = d2 > S + T * T
    mp.dps = 30
    print(f"[{label}] B={B} k={k} D={D} lll_s={time.time()-t0:.1f} "
          f"log10(d2)={float(mp.log10(mpf(d2.numerator)/mpf(d2.denominator))) if d2>0 else float('-inf'):.2f} "
          f"log10(S+T^2)={float(mp.log10(mpf(S)+mpf(T.numerator)/mpf(T.denominator)*mpf(T.numerator)/mpf(T.denominator))):.2f} "
          f"excluded={ok}")
    if ok:
        low = (mp.sqrt(mpf(d2.numerator)/mpf(d2.denominator) - S) - mpf(T.numerator)/mpf(T.denominator)) / (mpf(10) ** D)
        print(f"    lower bound for |theta - sum e_p log p| over the box: about 10^{float(mp.log10(low)):.1f}")
    return ok

B = int(sys.argv[1]) if len(sys.argv) > 1 else 29
tet = lambda: exp(exp(pi * log(pi)) * log(pi)) * log(pi)
run(tet, B, "base pi")
run(lambda: 16 * log(2), B, "control base 2")
run(lambda: mpf(3) ** 27 * log(3), B, "control base 3")
