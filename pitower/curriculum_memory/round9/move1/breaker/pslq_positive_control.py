"""Positive control for the PSLQ search of superroots_pslq.py.

Same setting (35 monomials of degree <= 3, 600 digits, same maxcoeff and tol), but the fourth value
is replaced by a number that satisfies a planted relation with coefficients near 1e9:
    c4 * X4' = c1 * t + c2 * (log t) * t^t + c3 * (log t)^2 * t + c5.
PSLQ must find a relation (the planted one or an equivalent). Not certified; it tests sensitivity.
"""
import io
import itertools
import contextlib
import random
import time

from mpmath import mp

DIGITS = 600
mp.dps = DIGITS + 40
N = 10
F = lambda x: mp.exp(mp.exp(x * mp.log(x)) * mp.log(x)) * mp.log(x) - mp.log(N)
t = mp.findroot(F, mp.mpf(1.7))
L = mp.log(t)
T2 = mp.exp(t * L)
rng = random.Random(20261207)
c1, c2, c3, c4, c5 = (rng.randrange(10**8, 10**9) for _ in range(5))
X4 = (c1 * t + c2 * L * T2 + c3 * L**2 * t + c5) / c4
mp.dps = DIGITS
vals = [t, L, T2, X4]
monos, labels = [], []
for e in itertools.product(range(4), repeat=4):
    if sum(e) <= 3:
        v = mp.mpf(1)
        for vi, ei in zip(vals, e):
            v *= vi ** ei
        monos.append(v)
        labels.append(e)
buf = io.StringIO()
t0 = time.time()
with contextlib.redirect_stdout(buf):
    rel = mp.pslq(monos, maxcoeff=6 * 10**10, maxsteps=10**6, tol=mp.mpf(10) ** (-(DIGITS - 40)), verbose=True)
lines = buf.getvalue().strip().splitlines()
res = [f"planted: c1={c1} c2={c2} c3={c3} c4={c4} c5={c5}",
       f"result: {rel}", f"time {time.time() - t0:.1f} s; last log: {lines[-1:]}"]
if rel is not None:
    res.append("nonzero terms: " + ", ".join(f"{c}*{l}" for c, l in zip(rel, labels) if c))
    res.append(f"residual: {mp.nstr(mp.fsum(c * m for c, m in zip(rel, monos)), 5)}")
print("\n".join(res))
with open("pslq_positive_control.txt", "w") as fh:
    fh.write("\n".join(res) + "\n")
