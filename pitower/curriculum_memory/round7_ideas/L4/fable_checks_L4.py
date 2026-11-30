"""Numerical checks for fable_kill_L4.md (Round 7, Lens L4: iteration theory).

Run:  pitower/.venv/bin/python pitower/curriculum_memory/round7_ideas/L4/fable_checks_L4.py

Everything here is mpmath floating point at the stated working precision. Nothing is
interval-certified, and no proof in fable_kill_L4.md depends on these numbers: they
illustrate the statements and guard the formulas against slips. The script reads no
other project file. Exit status is non-zero if any assertion fails.

Notation: lam = log b, E_b(z) = exp(lam z), p_n = ^n b (p_{-1} = 0, p_0 = 1),
z_+ = fixed point of E_b in the upper half-plane, mu = lam z_+ its multiplier.
"""
import random
import time

from mpmath import (ceil, e, exp, fabs, floor, lambertw, log, log10, mp, mpc, mpf,
                    nstr, pi, pslq)

T0 = time.time()
mp.dps = 60


def T3(lam):
    """lam * ^3(e^lam); ^4 b = N  <=>  T3(log b) = log N."""
    return lam * exp(lam * exp(lam * exp(lam)))


def superroot4(logN, lo, hi):
    """The real t in (lo, hi) with ^3 t * log t = logN, by bisection on a sign change."""
    g = lambda t: T3(log(t)) - logN
    assert g(lo) < 0 < g(hi)
    for _ in range(220):
        mid = (lo + hi) / 2
        if g(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def tower(b, n):
    """[p_{-1}, p_0, ..., p_n]."""
    out = [mpf(0), mpf(1)]
    for _ in range(n):
        out.append(b ** out[-1])
    return out


def fixed_point(b):
    lam = log(b)
    zp = [z for z in (-lambertw(-lam, k) / lam for k in (-1, 0)) if z.imag > 0][0]
    assert fabs(b ** zp - zp) < mpf(10) ** (-(mp.dps - 10))
    return lam, zp, lam * zp


# ---------------------------------------------------------------- 1. decoys
t2 = superroot4(log(2), mpf('1.2'), mpf('1.9'))
t3 = superroot4(log(3), mpf('1.2'), mpf('1.9'))
t10 = superroot4(log(10), mpf('1.2'), mpf('1.9'))
# A decoy in (3, 4), computed here: N = 10^(10^15), i.e. ^3 t * log10 t = 10^15.
tN = superroot4(mpf(10) ** 15 * log(10), mpf(3), mpf(4))
print('1. decoys (real fourth super-roots)')
print('   e^(1/e) =', nstr(exp(1 / e), 12))
for name, t, N in (('t_2', t2, 2), ('t_3', t3, 3), ('t_10', t10, 10)):
    v = tower(t, 4)[-1]
    assert fabs(v - N) < mpf(10) ** (-40)
    print('   %-5s = %s   ^4 t = %s' % (name, nstr(t, 12), nstr(v, 12)))
assert fabs(T3(log(tN)) / log(10) - mpf(10) ** 15) < mpf(10) ** (-30)
print('   t_N   = %s   (N = 10^(10^15); ^3 t log10 t - 10^15 = %s)'
      % (nstr(tN, 25), nstr(T3(log(tN)) / log(10) - mpf(10) ** 15, 3)))

BASES = [('2', mpf(2)), ('3', mpf(3)), ('e', +e), ('pi', +pi),
         ('t_2', t2), ('t_3', t3), ('t_10', t10), ('t_N', tN)]

# ------------------------------------------- 2. uniform data across the ray
print('2. fixed point, multiplier, period constant, and the coincidence e^{ib} = -1')
print('   base |  lambda      | |mu|       | tau*lambda/(2i) | |e^{ib}+1|')
for name, b in BASES:
    lam, zp, mu = fixed_point(b)
    tau = 2j * pi / lam
    assert abs(mu) > 1                                   # Fact 1.3
    assert fabs(tau * lam / 2j - pi) < mpf(10) ** (-50)  # Fact 3.1: same constant at every base
    co = abs(exp(1j * b) + 1)
    assert (co < mpf(10) ** (-50)) == (name == 'pi')     # the coincidence holds only at pi
    print('   %-4s | %s | %s | %s | %s'
          % (name, nstr(lam, 12), nstr(abs(mu), 10), nstr((tau * lam / 2j).real, 15), nstr(co, 6)))

# ------------------------------------------------ 3. Proposition A (conjugacy)
def h(x, b, bp):
    """Fundamental-domain conjugacy of Proposition A: h o E_b = E_bp o h on R."""
    lam, lamp = log(b), log(bp)
    if x < 0:
        return x * lam / lamp
    n = 0
    while x >= 1:
        x = log(x) / lam
        n += 1
    for _ in range(n):
        x = bp ** x
    return x


print('3. Proposition A: conjugacy to base 2 on the orbit of 1')
for name, b in (('pi', +pi), ('e', +e), ('t_10', t10), ('t_N', tN)):
    P = tower(b, 3)
    img = [h(p, b, mpf(2)) for p in P]
    target = [0, 1, 2, 4, 16]
    assert all(fabs(u - v) < mpf(10) ** (-45) for u, v in zip(img, target))
    print('   h_{%s->2}: (^0b, ^1b, ^2b, ^3b) -> (%s), so ^4b -> 2^16 = 65536'
          % (name, ', '.join(nstr(u, 6) for u in img[1:])))
random.seed(1)
worst = mpf(0)
for _ in range(2000):
    x = mpf(random.uniform(-6, 2.6))
    lhs, rhs = h((+pi) ** x, +pi, mpf(2)), mpf(2) ** h(x, +pi, mpf(2))
    worst = max(worst, fabs(lhs - rhs) / max(1, fabs(rhs)))
assert worst < mpf(10) ** (-50)
print('   max relative defect of h(pi^x) = 2^h(x) at 2000 random x in [-6, 2.6]:', nstr(worst, 3))

# ------------------------------------------ 4. positive control ^3 pi (A6)
x3 = tower(+pi, 3)[-1]
assert int(floor(x3)) == 1340164183006357435
print('4. ^3 pi: integer part %d, fractional part %s; h_{pi->2}(^3 pi) = 16'
      % (int(floor(x3)), nstr(x3 - floor(x3), 20)))

# ------------------------------- 5. Fact 3.2: the orbit of -1 misses the tower
print('5. Fact 3.2: p_{m-2} < E^m(-1) < p_{m-1} for m = 1, 2, 3')
for name, b in BASES:
    P = tower(b, 3)
    y = mpf(-1)
    for m in range(1, 4):
        y = b ** y
        assert P[m - 1] < y < P[m]
print('   holds at every base in the table; at pi the orbit of -1 is',
      ', '.join(nstr(v, 8) for v in (1 / pi, pi ** (1 / pi), pi ** (pi ** (1 / pi)))))

# --------------------- 6. Fact 3.3: trace identity sum_k z_k^-2 = 1 - 2 log b
print('6. Fact 3.3: sum over all fixed points of z_k^-2 against 1 - 2 log b')
mp.dps = 30
for name, b in (('2', mpf(2)), ('pi', +pi), ('t_N', tN)):
    lam = log(b)

    def partial(K):
        s = mpc(0)
        for k in range(-K - 1, K + 1):      # conjugate pairs (k, -k-1)
            s += lam ** 2 / lambertw(-lam, k) ** 2
        return s

    s1, s2 = partial(400), partial(800)
    rich = 2 * s2 - s1                      # the tail is ~ c/K: one Richardson step
    assert fabs(rich.real - (1 - 2 * lam)) < mpf(10) ** (-6) and fabs(rich.imag) < mpf(10) ** (-20)
    print('   b = %-4s K=400: %s  K=800: %s  extrapolated: %s  1-2log b: %s'
          % (name, nstr(s1.real, 9), nstr(s2.real, 9), nstr(rich.real, 9), nstr(1 - 2 * lam, 9)))
mp.dps = 60

# ---------- 7. entire interpolation F(s) = P_b(w0 mu^s) through z_+ (Section 2)
def koenigs(b, digits=30):
    """w0 = lim mu^k (y_k - z_+) along 1 <- 2 pi i/lam <- principal logs -> z_+,
    and P(w) = lim E^k(z_+ + w mu^-k).  Caller restores mp.dps."""
    lam0, zp0, mu0 = fixed_point(b)
    k = int(ceil((digits + 6) * log(10) / log(abs(mu0))))
    mp.dps = int(2 * (digits + 6) + 40)     # y_k - z_+ loses about `digits` digits
    lam, zp, mu = fixed_point(b)
    y = 2j * pi / lam
    for _ in range(k - 1):
        y = log(y) / lam
    w0 = mu ** k * (y - zp)

    def P(w):
        z = zp + w / mu ** k
        for _ in range(k):
            z = exp(lam * z)
        return z

    return lam, mu, w0, P, k


print('7. entire interpolation of the tower through the repelling fixed point')
keep = None
for name, b in (('2', mpf(2)), ('3', mpf(3)), ('e', +e), ('pi', +pi), ('t_10', t10), ('t_N', tN)):
    lam, mu, w0, P, k = koenigs(b, digits=55 if name == 'pi' else 30)
    tw = tower(b, 3)[1:]
    err = max(abs(P(w0 * mu ** n) - tw[n]) / tw[n] for n in range(4))
    back = abs(P(w0 / mu) - 2j * pi / lam)
    assert err < mpf(10) ** (-25) and back < mpf(10) ** (-25)
    line = '   b = %-4s w0 = %s  max rel |F(n) - ^n b| (n<=3) = %s  |F(-1) - 2 pi i/lam| = %s' % (
        name, nstr(w0, 10), nstr(err, 2), nstr(back, 2))
    if name == '2':
        v4 = P(w0 * mu ** 4)
        assert abs(v4 - 65536) < mpf(10) ** (-20)
        line += '  F(4) = %s' % nstr(v4.real, 12)
    if name == 't_10':
        v4 = P(w0 * mu ** 4)
        assert abs(v4 - 10) < mpf(10) ** (-25)
        line += '  F(4) = %s' % nstr(v4.real, 12)
    if name == 'pi':
        keep = (mpc(mu), mpc(w0))
    print(line)
    mp.dps = 60

# ------------------------- 8. sensitivity and super-root spacing near pi
lam, zp, mu = fixed_point(+pi)
dmu = exp(mu) / (pi * (1 - mu))             # from lam = mu e^{-mu}
hh = mpf(10) ** (-25)
num = (fixed_point(pi + hh)[2] - fixed_point(pi - hh)[2]) / (2 * hh)
assert abs(dmu - num) < mpf(10) ** (-20)
mp.dps = 80
b, L = +pi, log(pi)
x2 = b ** b
x3 = b ** x2
d2 = x2 * (L + 1)                           # (x^x)'
d3 = x3 * (d2 * L + x2 / b)                 # (^3 x)'
g1 = d3 * L + x3 / b                        # (^3 x log x)'
log10_f1 = x3 * L / log(10) + log10(g1)     # log10 of (^4 x)' at pi
print('8. sensitivity at pi')
print('   |d mu/d b| =', nstr(abs(dmu), 8), '  log2 g\'(pi) =', nstr(log(g1) / log(2), 8),
      '  log10 (^4 x)\'(pi) =', nstr(log10_f1, 24))
print('   spacing of integer-hitting bases near pi: height 2 ~ %s, height 3 ~ %s, height 4 ~ 10^-%s'
      % (nstr(1 / d2, 4), nstr(1 / d3, 4), nstr(log10_f1, 21)))
mp.dps = 60

# ---- 9. integer-relation search at pi.  A null result here is NOT evidence and
# ---- is not used in the argument; it is recorded only as a 60-second falsification try.
mu, w0 = keep
vec = [mpf(1), +pi, log(pi), pi * log(pi), mu.real, mu.imag, abs(mu) ** 2, w0.real, w0.imag]
rel = pslq(vec, maxcoeff=10 ** 4, maxsteps=10 ** 5)
print('9. PSLQ on [1, pi, log pi, pi log pi, Re mu, Im mu, |mu|^2, Re w0, Im w0],',
      '60 digits (inputs good to about 55), |coeff| <= 10^4:', rel)

print('all assertions passed; elapsed %.2f s' % (time.time() - T0))
