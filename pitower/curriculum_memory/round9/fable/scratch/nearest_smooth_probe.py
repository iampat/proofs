"""Seat fable, Move 1: find ONE 100-smooth integer N whose log is very close to
theta = tet3(pi)*log(pi).  Probe only (one method, plain mpmath); it gives an upper
bound for the distance from pi to the nearest 100-smooth super-root, not the minimum."""
import sys, time
from mpmath import mp, mpf, log, exp, pi, nint, log10
from sympy import primerange, ZZ
from sympy.polys.matrices import DomainMatrix

B = 100
Dp = int(sys.argv[1]) if len(sys.argv) > 1 else 385
ps = list(primerange(2, B + 1)); k = len(ps)
mp.dps = Dp + 120
ell = log(pi); v = exp(pi * ell); u = exp(v * ell); theta = u * ell
gprime = u * (v * (ell + 1) * ell + v / pi) * ell + u / pi   # d/dx [tet3(x) log x] at pi
e0 = [int(nint(theta / (k * log(p)))) for p in ps]
r = theta - sum(e * log(p) for e, p in zip(e0, ps))
C = mpf(10) ** Dp
a = [int(nint(C * log(p))) for p in ps]
t = int(nint(C * r))
M = 10 ** 15
rows = []
for i in range(k):
    row = [0] * (k + 2); row[i] = 1; row[k] = a[i]; rows.append(row)
rows.append([0] * k + [t, M])
t0 = time.time()
red = DomainMatrix(rows, (k + 1, k + 2), ZZ).lll().to_Matrix().tolist()
best = None
for row in red:
    row = [int(x) for x in row]
    if abs(row[-1]) != M:
        continue
    s = 1 if row[-1] == M else -1
    delta = [-s * c for c in row[:k]]
    e = [x + d for x, d in zip(e0, delta)]
    if min(e) < 0:
        continue
    lam = sum(ei * log(p) for ei, p in zip(e, ps)) - theta
    if best is None or abs(lam) < abs(best[1]):
        best = (e, lam)
mp_out = mp.dps; 
if best is None:
    print(f"D'={Dp}: no candidate with non-negative exponents in the reduced basis")
else:
    e, lam = best
    print(f"D'={Dp} lll_s={time.time()-t0:.1f} min_exp={min(e)} max_exp={max(e)}")
    print(f"log10|theta_N - theta| = {float(log10(abs(lam))):.1f}")
    print(f"log2 g'(pi) = {float(mp.log(gprime, 2)):.4f}")
    print(f"log10|t_N - pi| approx = {float(log10(abs(lam) / gprime)):.1f}")
    print("exponents of 2,3,5,7:", e[:4])
