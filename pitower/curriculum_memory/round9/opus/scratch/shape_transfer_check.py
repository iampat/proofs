"""60-second falsification check for memo Part A.3 (seat opus, Round 9 Move 1).

Checks, at the far super-roots t_2, t_3, t_10 (fourth super-roots in (1, 2)):
  1. certified bracket of t_N: tet4(lo) < N < tet4(hi) with mpmath.iv;
  2. the closed shape: t^(3t) = N holds on the bracket (so z -> t^z maps
     M' = Z + Z t + Z 2t + Z 3t into Q(t, 2t, 3t)^x exactly, by algebra);
  3. the coupling fails: |exp(i t) + 1| = 2 |cos(t/2)| is bounded away from 0;
  4. E_alpha with alpha = pi / t_N: its half-period is t_N and its own tower of
     the half-period equals N (E_alpha(y * L_alpha(x)) = x^y);
  5. PSLQ on (1, t, 2t, 3t) at 60 digits (not certified): any small relation?
Method A: mpmath.iv interval arithmetic. Method B: mpmath mpf at 80 digits.
"""
import mpmath
from mpmath import iv, mp, mpf

mp.dps = 80
iv.dps = 60


def tet(x, h, lib):
    y = lib.mpf(1)
    for _ in range(h):
        y = x ** y
    return y


def super_root(N, h=4):
    f = lambda x: tet(x, h, mpmath) - N
    return mpmath.findroot(f, (mpf("1.01"), mpf("1.99")), solver="anderson")


for N in (2, 3, 10):
    t = super_root(N)
    w = mpf(10) ** -50
    lo, hi = iv.mpf(t - w), iv.mpf(t + w)
    # Method A: certified sign change of tet4 - N at the bracket ends.
    a_lo = tet(lo, 4, iv) - N
    a_hi = tet(hi, 4, iv) - N
    bracket_ok = (a_lo.b < 0) and (a_hi.a > 0)
    # Closed shape on the whole bracket: t^(3t) encloses N.
    T = iv.mpf([t - w, t + w])
    tet3 = tet(T, 3, iv)
    top = T ** tet3
    shape_ok = (top.a <= N <= top.b)
    # Coupling: |exp(iT) + 1| = 2|cos(T/2)|, certified lower bound.
    c = 2 * abs(iv.cos(T / 2))
    coupling_gap = c.a
    # Method B: E_alpha tower of its half-period, at 80 digits.
    alpha = mp.pi / t
    half_period = mp.pi / alpha          # kernel of E_alpha is 2 i (pi/alpha) Z
    L = lambda x: mpmath.log(x) / alpha  # E_alpha-logarithm
    Ea = lambda z: mpmath.exp(alpha * z)
    y = mpf(1)
    for _ in range(4):
        y = Ea(y * L(half_period))
    ealpha_err = abs(y - N)
    # PSLQ, not certified.
    mp.dps = 60
    rel = mpmath.pslq([mpf(1), t, tet(t, 2, mpmath), tet(t, 3, mpmath)],
                      maxcoeff=10**5, maxsteps=10**5)
    mp.dps = 80
    print(f"N={N}: t_N={mpmath.nstr(t, 15)} bracket_certified={bracket_ok} "
          f"closed_shape_on_bracket={shape_ok} |e^(it)+1|>={mpmath.nstr(coupling_gap, 6)} "
          f"E_alpha_tower_err={mpmath.nstr(ealpha_err, 3)} pslq_relation={rel}")

print("base 2: tet4(2) =", int(tet(mpf(2), 4, mpmath)), "(closed shape M = Z, K = Q)")
