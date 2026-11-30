# Lens L2 notes: check script and output

- **Belongs to:** `fable_kill_L2.md` (Round 7, Lens L2, Claude Fable 5.2).
- **Date:** 2026-11-29.
- **Evidence class:** numerical checks in `mpmath`, single method, not certified. They support a written kill and are not deliverables in their own right.
- **How to run:** save the script below as a file and run it with the project interpreter (`python -I <file>`). It uses `mpmath` only and takes about one second.

## What each check is for

| Check | Used in the kill for |
|---|---|
| C1 | D4: the exponents $\pi$, $\pi^\pi$, ${}^3\pi$ are not in $\tfrac12\mathbb{Z}$; distances of the towers to $\mathbb{Z}$ |
| C2 | D2 and D2′: the CM case is recovered; $j$ at nome $1/X$ is not an integer at the controls; the bound at $X = 2\times10^5$ |
| C3 | D2: no low-height algebraic relation for $\beta = {}^3\pi\log\pi/\pi$ |
| C4 | Section 6: no low-height relation among $\pi$, $\log\pi$, $\pi^\pi$, ${}^3\pi$ |
| C5 | D4: the functional equation of $\zeta$ singles out $\pi$; the Bernoulli companion of $\pi^{2m}$ |
| C6 | Section 6: Hermite's identity at base 2 lands in $\mathbb{Z}[1/\log 2]$ |
| C7 | Super-roots $t_2$, $t_3$, $t_{10}$ recomputed |
| C8 | Section 7: the tower at the zeros $k\pi$ of $\sin$ |

## Script

```python
"""Lens L2 controls. Run: python -I fable_l2_checks.py  (mpmath only, about 1 s)."""
from mpmath import (mp, mpf, mpc, pi, log, log10, exp, sqrt, floor, nint, fabs,
                    zeta, gamma, cos, bernoulli, factorial, findroot, pslq, quad)

def tet(x, h):
    y = mpf(1)
    for _ in range(h):
        y = x ** y
    return y

def dist_int(x):
    return fabs(x - nint(x))

def j_of_q(q, terms=5000):
    """j = 1728 E4^3 / (E4^3 - E6^2) from the Lambert series of E4, E6."""
    E4 = mpf(1); E6 = mpf(1); qn = mpf(1)
    for n in range(1, terms):
        qn *= q
        if fabs(qn) < mpf(10) ** (-mp.dps - 10):
            break
        E4 += 240 * n**3 * qn / (1 - qn)
        E6 -= 504 * n**5 * qn / (1 - qn)
    return 1728 * E4**3 / (E4**3 - E6**2)

mp.dps = 120
print("C1 towers of pi, heights 1 to 3")
for h in (1, 2, 3):
    v = tet(pi, h)
    print(f"  h={h} floor={int(floor(v))} frac={mp.nstr(v - floor(v), 22)}"
          f" dist(Z)={mp.nstr(dist_int(v), 8)} dist(Z/2)={mp.nstr(dist_int(2 * v) / 2, 8)}")
PP = pi ** pi; T3 = tet(pi, 3)

print("C2 modular companion j at nome q = 1/X")
jc = j_of_q(-exp(-pi * sqrt(163)))
print("  CM check: j((1+sqrt(-163))/2) + 640320^3 =", mp.nstr(jc + mpf(640320) ** 3, 3))
print("  e^(pi sqrt 163) - (640320^3 + 744) =", mp.nstr(exp(pi * sqrt(163)) - mpf(640320) ** 3 - 744, 10))
for name, X in [("X=2  (base t_2)", mpf(2)), ("X=3  (base t_3)", mpf(3)), ("X=10 (base t_10)", mpf(10)),
                ("X=65536 (base 2)", mpf(65536)), ("X=200000", mpf(200000)),
                ("X=pi^pi", PP), ("X=^3 pi", T3)]:
    jj = j_of_q(1 / X)
    print(f"  {name}: j - X - 744 = {mp.nstr(jj - X - 744, 12)}  dist(j, Z) = {mp.nstr(dist_int(jj), 10)}")

print("C3 beta = (^3 pi) log(pi) / pi: integer polynomial relation of low height?")
mp.dps = 200
T3 = tet(pi, 3)
beta = T3 * log(pi) / pi
print("  beta =", mp.nstr(beta, 36))
for deg in (1, 2, 3, 4):
    print(f"  PSLQ degree <= {deg}, |coeff| <= 1e12:",
          pslq([beta ** k for k in range(deg + 1)], maxcoeff=10**12, maxsteps=200000))
def cf(x, n):
    out = []
    for _ in range(n):
        a = floor(x); out.append(int(a)); x -= a
        if x == 0:
            break
        x = 1 / x
    return out
print("  max partial quotient of beta^2 among the first 60:", max(cf(beta ** 2, 61)[1:]))

print("C4 relation of degree <= 2 among pi, log pi, pi^pi, ^3 pi?")
mp.dps = 400
T3 = tet(pi, 3); PP = pi ** pi
g = [pi, log(pi), PP, T3]
mons = [mpf(1)] + g + [g[i] * g[k] for i in range(4) for k in range(i, 4)]
print("  PSLQ on the 15 monomials, |coeff| <= 1e6:", pslq(mons, maxcoeff=10**6, maxsteps=400000))

print("C5 functional equation (2x)^s zeta(1-s) = 2 cos(pi s/2) Gamma(s) zeta(s) at s = pi^pi")
mp.dps = 60
PP = pi ** pi
def fe(x, s):
    return fabs((2 * x) ** s * zeta(1 - s) / (2 * cos(pi * s / 2) * gamma(s) * zeta(s)) - 1)
print("  relative residual at x = pi          :", mp.nstr(fe(pi, PP), 3))
print("  relative residual at x = pi(1+1e-30) :", mp.nstr(fe(pi * (1 + mpf(10) ** -30), PP), 3))
for m in (2, 18):
    r = mpf(2) ** (2 * m - 1) * fabs(bernoulli(2 * m)) / factorial(2 * m)
    print(f"  m={m}: pi^(2m) r_m - 1 = {mp.nstr(pi ** (2 * m) * r - 1, 10)}, zeta(2m) - 1 = {mp.nstr(zeta(2 * m) - 1, 10)}")

print("C6 Hermite identity at base 2: int_0^16 x^2 (16-x)^2 2^x dx in Z[1/log 2]")
c = log(2)
lhs = quad(lambda x: x**2 * (16 - x)**2 * mpf(2) ** x, [0, 4, 8, 12, 16])
rhs = 65536 * (512 / c**3 - 192 / c**4 + 24 / c**5) - (512 / c**3 + 192 / c**4 + 24 / c**5)
print("  relative difference:", mp.nstr(fabs(lhs / rhs - 1), 3))

print("C7 super-roots (cube tower times log equals log N)")
mp.dps = 50
for N, guess in [(2, 1.45), (3, 1.56), (10, 1.73)]:
    t = findroot(lambda x: tet(x, 3) * log(x) - log(N), guess)
    print(f"  t_{N} = {mp.nstr(t, 18)}  ^3 t = {mp.nstr(tet(t, 3), 10)}  ^4 t = {mp.nstr(tet(t, 4), 12)}"
          f"  |e^(it)+1| = {mp.nstr(abs(exp(mpc(0, 1) * t) + 1), 6)}")

print("C8 size of the tower at the zeros k*pi of sin")
for k in (1, 2, 3):
    print(f"  k={k}: log10(^4(k pi)) = {mp.nstr(tet(k * pi, 3) * log10(k * pi), 6)}")
```

## Output (2026-11-29)

```text
C1 towers of pi, heights 1 to 3
  h=1 floor=3 frac=0.1415926535897932384626 dist(Z)=0.14159265 dist(Z/2)=0.14159265
  h=2 floor=36 frac=0.4621596072079117709908 dist(Z)=0.46215961 dist(Z/2)=0.037840393
  h=3 floor=1340164183006357435 frac=0.2974491296401314150994 dist(Z)=0.29744913 dist(Z/2)=0.20255087
C2 modular companion j at nome q = 1/X
  CM check: j((1+sqrt(-163))/2) + 640320^3 = -1.6e-89
  e^(pi sqrt 163) - (640320^3 + 744) = -7.499274028e-13
  X=2  (base t_2): j - X - 744 = 5.43725897009e+24  dist(j, Z) = 0.04329655896
  X=3  (base t_3): j - X - 744 = 4.03912431082e+15  dist(j, Z) = 0.3950992476
  X=10 (base t_10): j - X - 744 = 27931302.243  dist(j, Z) = 0.2429912284
  X=65536 (base 2): j - X - 744 = 3.00921890346  dist(j, Z) = 0.009218903465
  X=200000: j - X - 744 = 0.98495745205  dist(j, Z) = 0.01504254795
  X=pi^pi: j - X - 744 = 58513.9500244  dist(j, Z) = 0.4121840224
  X=^3 pi: j - X - 744 = 1.46910358071e-13  dist(j, Z) = 0.2974491296
C3 beta = (^3 pi) log(pi) / pi: integer polynomial relation of low height?
  beta = 488327469979065408.66044789490214948
  PSLQ degree <= 1, |coeff| <= 1e12: None
  PSLQ degree <= 2, |coeff| <= 1e12: None
  PSLQ degree <= 3, |coeff| <= 1e12: None
  PSLQ degree <= 4, |coeff| <= 1e12: None
  max partial quotient of beta^2 among the first 60: 118
C4 relation of degree <= 2 among pi, log pi, pi^pi, ^3 pi?
  PSLQ on the 15 monomials, |coeff| <= 1e6: None
C5 functional equation (2x)^s zeta(1-s) = 2 cos(pi s/2) Gamma(s) zeta(s) at s = pi^pi
  relative residual at x = pi          : 3.27e-60
  relative residual at x = pi(1+1e-30) : 3.65e-29
  m=2: pi^(2m) r_m - 1 = 0.08232323371, zeta(2m) - 1 = 0.08232323371
  m=18: pi^(2m) r_m - 1 = 1.455192189e-11, zeta(2m) - 1 = 1.455192189e-11
C6 Hermite identity at base 2: int_0^16 x^2 (16-x)^2 2^x dx in Z[1/log 2]
  relative difference: 7.78e-62
C7 super-roots (cube tower times log equals log N)
  t_2 = 1.44660143242986417  ^3 t = 1.877343798  ^4 t = 2.0  |e^(it)+1| = 1.49925
  t_3 = 1.56362790328484055  ^3 t = 2.457697776  ^4 t = 3.0  |e^(it)+1| = 1.41927
  t_10 = 1.73431248697339863  ^3 t = 4.18187211  ^4 t = 10.0  |e^(it)+1| = 1.294
C8 size of the tower at the zeros k*pi of sin
  k=1: log10(^4(k pi)) = 6.66262e+17
  k=2: log10(^4(k pi)) = 1.51476e+82644
  k=3: log10(^4(k pi)) = 2.03352e+1482411863
```

## Reading the output

- C2, line "X=^3 pi": $j - X - 744 = 1.47\times10^{-13}$, so $j$ at nome $1/{}^3\pi$ has the fractional part of ${}^3\pi$ up to that amount and is not an integer.
- C2, line "X=200000": the tail $\sum_{n\ge1}c_nX^{-n}$ equals $0.98496$. The coefficients $c_n$ are positive, so the tail decreases in $X$ and stays in $(0, 1)$ for $X \ge 2\times10^5$.
- C3 and C4 exclude only relations of small height. They are sanity checks of statements that follow from Schanuel's conjecture, not evidence for the target.
- C5: the residual $3.65\times10^{-29}$ at the perturbed base is $\pi^\pi\times10^{-30}$, as expected from the factor $(2x)^s$.
- C8: $\log_{10}{}^4(2\pi) \approx 1.5\times10^{82644}$, against $6.66\times10^{17}$ for ${}^4\pi$.
