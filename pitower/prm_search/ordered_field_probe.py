"""Ordered exponential-field barrier probe (Round 4, R4.1c exploration).

Author: opus-ordered-barrier (Claude Opus), 2026-11-29.
Companion note: curriculum_memory/ORDERED_EXP_BARRIER_STUDY.md (all proofs live there;
this module only corroborates the finite / computable parts, exactly or in interval
arithmetic).  Runs in well under 5 s.

Sections
--------
Q1  Pure real tower configuration at a real fourth super-root t_N:
      * free-configuration predimension of span(l, w1 l, w2 l, w3 l) is exactly 0, and
        every subspace has delta >= 0 (exact rational Jacobian ranks; generic rank >=
        rank at a point, Fact 2.3 of EXPONENTIAL_FIELD_BARRIER.md);
      * adding the fifth point i*pi gives delta = -1 (Round 3, Theorem 1(a));
      * size of the super-root lattice near pi: how fine a rational enclosure of pi must
        be before order + real exp can separate pi from every t_N.
Q2  Archimedean collapse of integer parts on bounded intervals (toy Hahn-type ring with
    an explicit integer part, plus the standard tower bounds 4^^3 < 4^^pi < 4^^4).
Q3  Checks behind the ordered involutive construction / collapse dichotomy:
      * T_trig forces the trigonometric scale b = 1 (collapse direction);
      * decoupled model exp(Re z + i b Im z) has pi_E = t (no T_trig);
      * AM-GM cut consistency for the free ordered steps (real Taylor bound kept);
      * second-derivative identity analysis behind "dim_Q span(1,t,t^t,t^t^t) >= 3";
      * injectivity of the linearised exactness map on V_rel (implicit function step);
      * monomial-on-plane lemma (functional independence on the manifold S).
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction

import mpmath
import sympy as sp

# ---------------------------------------------------------------------------------------
# Q1. Free real tower configuration: exact Jacobian-rank predimension certificate
# ---------------------------------------------------------------------------------------


def _rank(rows):
    return sp.Matrix(rows).rank() if rows else 0


def _real_rows(q, pt, N=None):
    """Gradient rows (w.r.t. l, w1, w2, w3) of y(q) and log E(y(q)) for the real points.

    y_j = w_{j-1} * l (w_0 = 1), E(y_j) = w_j (w_4 = N, a constant), so
      d y(q)       = (sum_j q_j w_{j-1}, q2 l, q3 l, q4 l)
      d log E(y(q)) = (0, q1/w1, q2/w2, q3/w3).
    """
    l, w1, w2, w3 = pt
    q1, q2, q3, q4 = q
    dy = [q1 + q2 * w1 + q3 * w2 + q4 * w3, q2 * l, q3 * l, q4 * l]
    de = [0, Fraction(q1) / w1, Fraction(q2) / w2, Fraction(q3) / w3]
    return [dy, de]


def _echelon_bases(n, k, bound):
    """Reduced row-echelon bases of k-dim subspaces of Q^n with free entries in [-bound, bound]."""
    for pivots in itertools.combinations(range(n), k):
        free = [(r, c) for r in range(k) for c in range(n) if c > pivots[r] and c not in pivots]
        for vals in itertools.product(range(-bound, bound + 1), repeat=len(free)):
            M = [[0] * n for _ in range(k)]
            for r, p in enumerate(pivots):
                M[r][p] = 1
            for (r, c), v in zip(free, vals):
                M[r][c] = v
            yield M


def real_config_predimension(bound=2, seed=20261129):
    """Return (td_upper, rank_full, n_subspaces, min_slack) for span(y1..y4).

    td(D_R u E(D_R)) <= 4 always (all ten elements lie in Q(l, w1, w2, w3)); the rank of the
    full 8x4 Jacobian at a random rational point is a lower bound for the generic rank, so
    rank 4 certifies td = 4 in the free configuration, i.e. delta(D_R) = 4 - 4 = 0.
    For every subspace W (echelon entries <= bound) we certify rank >= dim W, i.e. delta >= 0.
    """
    rnd = random.Random(seed)
    pt = tuple(Fraction(rnd.randint(2, 97), rnd.randint(2, 89)) for _ in range(4))
    full = []
    for j in range(4):
        e = [0, 0, 0, 0]
        e[j] = 1
        full += _real_rows(e, pt)
    rank_full = _rank(full)
    count, min_slack = 0, None
    for k in range(1, 5):
        for basis in _echelon_bases(4, k, bound):
            rows = []
            for q in basis:
                rows += _real_rows(q, pt)
            slack = min(_rank(rows), 4) - k
            min_slack = slack if min_slack is None else min(min_slack, slack)
            count += 1
    return 4, rank_full, count, min_slack


def five_point_upper_bound():
    """With y0 = i*w1 added: all ten elements y_j, E(y_j) lie in Q(i, l, w1, w2, w3) (td <= 4)
    while dim = 5, so delta(D_0) <= -1 in EVERY E-field (Round 3 Remark 2.4); Theorem 1(a)
    gives equality in the free configuration."""
    return 4 - 5


# ---------------------------------------------------------------------------------------
# Q1. The super-root lattice near pi (log-log scale; 4^^t itself has ~6.7e17 digits)
# ---------------------------------------------------------------------------------------


def tower_logs(t, dps=40):
    """Return (log 2^^t, log 3^^t, log 4^^t, d/dt log 4^^t) for real t > 1 (mpmath)."""
    with mpmath.workdps(dps):
        t = mpmath.mpf(t)
        lt = mpmath.log(t)
        t2 = mpmath.power(t, t)
        t3 = mpmath.power(t, t2)
        L2, L3, L4 = t * lt, t2 * lt, t3 * lt
        d2 = t2 * (lt + 1)  # d/dt t^t
        d3 = t3 * (d2 * lt + t2 / t)  # d/dt t^(t^t)
        dL4 = d3 * lt + t3 / t  # d/dt (3^^t * log t) = d/dt log 4^^t
        return L2, L3, L4, dL4


def super_root_lattice_at_pi(dps=40):
    """Quantities governing how many real super-roots t_N crowd around pi.

    Returns a dict with
      log10_tet4     = log10(4^^pi)                (number of decimal digits of 4^^pi),
      log10_spacing  = log10 of the gap t_{N+1} - t_N near pi  (~ 1 / (d/dt 4^^t)),
      bits_needed    = log2 of 1/spacing           (bits of pi needed to isolate pi from
                                                    all super-roots; cf. Round 3 Track V),
      track_v_pstar  = ceil(3^^pi * log2(pi))      (Round 3 brute-force bit budget).
    """
    with mpmath.workdps(dps):
        _, L3, L4, dL4 = tower_logs(mpmath.pi, dps)
        log10_tet4 = L4 / mpmath.log(10)
        # d/dt 4^^t = 4^^t * dL4  =>  log10(spacing) = -(log10 4^^t + log10 dL4)
        log10_spacing = -(log10_tet4 + mpmath.log10(dL4))
        bits_needed = -log10_spacing * mpmath.log(10) / mpmath.log(2)
        t3 = mpmath.exp(L3)
        pstar = mpmath.ceil(t3 * mpmath.log(mpmath.pi) / mpmath.log(2))
        return {
            "log10_tet4": log10_tet4,
            "log10_spacing": log10_spacing,
            "bits_needed": bits_needed,
            "track_v_pstar": pstar,
        }


def loglog_tet4_interval(a, b):
    """Certified enclosure (mpmath.iv) of log log 4^^t = t^t log t + log log t on [a, b].

    The function is increasing on [3, 4], so the image of [a, b] is [F(a), F(b)]; we return
    iv enclosures of F(a) and F(b).
    """
    iv = mpmath.iv
    iv.dps = 30

    def F(x):
        x = iv.mpf(x)
        lx = iv.log(x)
        return iv.exp(x * lx) * lx + iv.log(lx)

    return F(a), F(b)


def integers_in_tet4_image_log10(a, b, dps=40):
    """log10 of (4^^b - 4^^a), a lower bound proxy for #{N : t_N in (a, b)} (for b > a >= 3).

    Since 4^^b / 4^^a is astronomically large whenever b - a is not astronomically small, the
    count is ~ 4^^b.  Used to show that no feasible rational enclosure separates pi from the
    super-roots."""
    with mpmath.workdps(dps):
        La = tower_logs(a, dps)[2]
        Lb = tower_logs(b, dps)[2]
        # log(4^^b - 4^^a) = Lb + log(1 - exp(La - Lb))
        diff = Lb + mpmath.log(-mpmath.expm1(La - Lb))
        return diff / mpmath.log(10)


# ---------------------------------------------------------------------------------------
# Q2. Integer parts collapse on bounded intervals
# ---------------------------------------------------------------------------------------


class Hahn:
    """Finite-support series sum a_g eps^g (g, a_g rational), eps > 0 infinitesimal.

    An ordered ring (the leading = smallest-exponent coefficient decides the sign).  Its
    canonical integer part is Z_R = {P + n : P has support in g < 0, n in Z}; IP(x) is the
    unique z in Z_R with z <= x < z + 1.  Toy model for the Mourgues-Ressayre integer part
    of R((t^G)).
    """

    def __init__(self, terms=None):
        self.t = {Fraction(g): Fraction(a) for g, a in (terms or {}).items() if a != 0}

    def __add__(self, o):
        out = dict(self.t)
        for g, a in o.t.items():
            out[g] = out.get(g, 0) + a
        return Hahn(out)

    def __neg__(self):
        return Hahn({g: -a for g, a in self.t.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        out = {}
        for g, a in self.t.items():
            for h, b in o.t.items():
                out[g + h] = out.get(g + h, 0) + a * b
        return Hahn(out)

    def sign(self):
        if not self.t:
            return 0
        return 1 if self.t[min(self.t)] > 0 else -1

    def __lt__(self, o):
        return (o - self).sign() > 0

    def __le__(self, o):
        return (o - self).sign() >= 0

    def __eq__(self, o):
        return (self - o).sign() == 0

    @staticmethod
    def const(n):
        return Hahn({0: n})

    def in_ZR(self):
        return all(g < 0 or (g == 0 and a.denominator == 1) for g, a in self.t.items())

    def integer_part(self):
        P = {g: a for g, a in self.t.items() if g < 0}
        a0 = self.t.get(Fraction(0), Fraction(0))
        tail = Hahn({g: a for g, a in self.t.items() if g > 0})
        n = a0.numerator // a0.denominator  # floor(a0)
        if a0.denominator == 1 and tail.sign() < 0:
            n -= 1
        P[Fraction(0)] = Fraction(n)
        return Hahn(P)

    def is_finite(self):
        """|x| < M for some standard M  <=>  no negative exponent in the support."""
        return all(g >= 0 for g in self.t)


def bounded_integer_part_is_standard(z: Hahn, M: int) -> bool:
    """If z in Z_R and -M <= z <= M then z is a standard integer (Q2 theorem, toy model)."""
    if not (z.in_ZR() and Hahn.const(-M) <= z <= Hahn.const(M)):
        return True  # vacuous
    return set(z.t) <= {Fraction(0)}


def tower_bounds_log10():
    """Standard integer bounds for 4^^x, 3 < x < 4: 4^^3 = 3^(3^27), 4^^4 = 4^(4^256).

    Uses only E(n L(a)) = a^n (homomorphism) and monotonicity; returns log10 of the bounds and
    of 4^^pi to show 4^^3 < 4^^pi < 4^^4."""
    with mpmath.workdps(30):
        lo = (mpmath.mpf(3) ** 27) * mpmath.log10(3)
        hi = (mpmath.mpf(4) ** 256) * mpmath.log10(4)
        mid = tower_logs(mpmath.pi)[2] / mpmath.log(10)
        return lo, mid, hi


# ---------------------------------------------------------------------------------------
# Q3. Checks behind the dichotomy theorem
# ---------------------------------------------------------------------------------------


def t_trig_violation(b, xs=None):
    """Return an x in (0, 1] with |e^{ibx} - 1 - ix| > x^2, or None.

    The axiom (T_trig): |E(ix) - 1 - ix| <= x^2 for real |x| <= 1.  On the residue field the
    trigonometric character is x -> e^{ibx}; T_trig forces b = 1 (collapse direction)."""
    xs = xs or [mpmath.mpf(2) ** (-k) for k in range(1, 60)]
    for x in xs:
        if abs(mpmath.expj(b * x) - 1 - 1j * x) > x * x:
            return x
    return None


def decoupled_exp(b):
    """E_b(z) = exp(Re z + i b Im z): an E-field structure on C with E_b(R) = R_{>0} increasing,
    real Taylor bound E_b(x) >= 1 + x, kernel 2 i (pi/b) Z, so pi_{E_b} = pi / b."""

    def E(z):
        z = mpmath.mpc(z)
        return mpmath.exp(z.real + 1j * b * z.imag)

    return E


def height2_superroot(N, lo=1.5, hi=10):
    """Real t with t^t = N."""
    return mpmath.findroot(lambda t: t * mpmath.log(t) - mpmath.log(N), (lo, hi), solver="anderson")


def _mp(x):
    if isinstance(x, Fraction):
        return mpmath.mpf(x.numerator) / x.denominator
    return mpmath.mpf(x)


def amgm_cut_ok(d, dp, p, q, a):
    """Consistency of the free real exponential step under the strict real Taylor bound.

    Lower bound for t = E(a) from (d, q): ((1+d+qa)/E(d))^(1/q); upper bound from (d', p):
    (E(d')/(1+d'-pa))^(1/p).  The step is possible iff every lower bound < every upper bound,
    i.e. (1+d+qa)^p (1+d'-pa)^q < E(p d + q d'), which is the weighted AM-GM inequality
    combined with E(m) >= 1 + m.  Checked here with E = exp."""
    d, dp, p, q, a = map(_mp, (d, dp, p, q, a))
    u, v = 1 + d + q * a, 1 + dp - p * a
    if u <= 0 or v <= 0:
        return True
    # compare logarithms to avoid overflow: p log u + q log v <= p d + q d'
    return p * mpmath.log(u) + q * mpmath.log(v) <= p * d + q * dp + mpmath.mpf(10) ** -20


def amgm_log_cut_ok(d, dp, p, q, b):
    """Same for the free real logarithm step s = L(b): need
    q(1 + d' - E(d') b^-p) <= p(E(d) b^q - 1 - d)."""
    d, dp, p, q, b = map(_mp, (d, dp, p, q, b))
    lhs = q * (1 + dp - mpmath.exp(dp) * b ** (-p))
    rhs = p * (mpmath.exp(d) * b ** q - 1 - d)
    return lhs <= rhs + mpmath.mpf(10) ** -20 * (1 + abs(rhs))


def second_derivative_identity_solutions():
    """Solve f'' == 0 identically for f = t^a (a + b t)^b (exponents a, b rational).

    Needed for: if span_Q(1, t, t^t, t^{t^t}) had dimension 2 with t transcendental, then
    t^t = a + b t and t^{t^t} = t^a (a+bt)^b = c + d t identically.  Returns the polynomial
    whose coefficients must vanish and the solution set in (a, b)."""
    a, b, t = sp.symbols("a b t")
    # f'/f = a/t + b^2/(a+bt);  f''/f = (f'/f)' + (f'/f)^2, so
    # f''/f * t^2 (a+bt)^2 = -a(a+bt)^2 - b^3 t^2 + (a(a+bt) + b^2 t)^2
    P = sp.expand(-a * (a + b * t) ** 2 - b ** 3 * t ** 2 + (a * (a + b * t) + b ** 2 * t) ** 2)
    coeffs = sp.Poly(P, t).all_coeffs()
    sols = sp.solve(coeffs, [a, b], dict=True)
    # cross-check the formula against direct differentiation
    f = t ** a * (a + b * t) ** b
    direct = sp.simplify(sp.diff(f, t, 2) / f * t ** 2 * (a + b * t) ** 2 - P)
    return P, sols, direct


def vrel_linearisation_kernel():
    """Kernel of q -> (q1/W1 - L q2, q2/W2 - L q3, q3/W3 - L q4) and its pairing with (1,W1,W2,W3).

    The pairing is a sum of positive terms, so the kernel meets V_rel = (1,W1,W2,W3)^perp only
    in 0: the exactness equations nu|V_rel = 0 have full rank at the base point."""
    L, W1, W2, W3, q4 = sp.symbols("Lambda W1 W2 W3 q4", positive=True)
    q3 = L * W3 * q4
    q2 = L * W2 * q3
    q1 = L * W1 * q2
    u = [sp.simplify(q1 / W1 - L * q2), sp.simplify(q2 / W2 - L * q3), sp.simplify(q3 / W3 - L * q4)]
    pairing = sp.expand(q1 + q2 * W1 + q3 * W2 + q4 * W3)
    return u, pairing


def monomial_constant_on_plane(q, trials=3, seed=7):
    """Is w1^q1 w2^q2 w3^q3 constant on the plane {q2 w1 + q3 w2 + q4 w3 = -q1}?

    Tested by comparing the gradient of the monomial (up to the monomial factor) with the plane
    normal at random rational points of the plane.  Returns True only if parallel at all of
    them (the lemma in the study note says: never, for q != 0)."""
    rnd = random.Random(seed)
    q1, q2, q3, q4 = [Fraction(x) for x in q]
    n = (q2, q3, q4)
    if n == (0, 0, 0):
        return q1 == 0 and (q1, q2, q3) == (0, 0, 0)
    nz = [i for i in range(3) if n[i] != 0]
    if len(nz) == 1 and q1 == 0:
        # the plane is a coordinate plane {w_k = 0}: outside the domain w_j > 0
        return None
    for _ in range(trials):
        # random point on the plane
        while True:
            w = [Fraction(rnd.randint(1, 50), rnd.randint(1, 50)) for _ in range(3)]
            k = next(i for i in range(3) if n[i] != 0)
            rest = sum(n[i] * w[i] for i in range(3) if i != k)
            w[k] = (-q1 - rest) / n[k]
            if all(x != 0 for x in w):
                break
        g = (q1 / w[0], q2 / w[1], q3 / w[2])
        cross = (g[1] * n[2] - g[2] * n[1], g[2] * n[0] - g[0] * n[2], g[0] * n[1] - g[1] * n[0])
        if any(c != 0 for c in cross):
            return False
    return True


# ---------------------------------------------------------------------------------------


def main():
    td, rk, cnt, slack = real_config_predimension()
    print(f"[Q1] real 4-point config: td <= {td}, generic td >= {rk}  =>  delta(D_R) = {rk - 4}; "
          f"{cnt} subspaces, min(rank - dim) = {slack} (all delta >= 0)")
    print(f"[Q1] with y0 = i*pi: delta(D_0) <= {five_point_upper_bound()} in every E-field")
    s = super_root_lattice_at_pi()
    print(f"[Q1] log10(4^^pi) = {mpmath.nstr(s['log10_tet4'], 12)}, log10 gap(t_N) = "
          f"{mpmath.nstr(s['log10_spacing'], 12)}, bits to isolate pi = {mpmath.nstr(s['bits_needed'], 8)}"
          f" (Track V p* = {mpmath.nstr(s['track_v_pstar'], 8)})")
    print(f"[Q1] log10 #super-roots in (3.14159, 3.14160) ~ "
          f"{mpmath.nstr(integers_in_tet4_image_log10(mpmath.mpf('3.14159'), mpmath.mpf('3.14160')), 10)}")
    lo, mid, hi = tower_bounds_log10()
    print(f"[Q2] log10: 4^^3 = {mpmath.nstr(lo, 8)} < 4^^pi = {mpmath.nstr(mid, 8)} < 4^^4 = {mpmath.nstr(hi, 8)}")
    P, sols, direct = second_derivative_identity_solutions()
    print(f"[Q3] f''=0 identity solutions (a,b): {sols}; formula check {direct}")
    print(f"[Q3] T_trig violated for b = pi/3.5 at x = {t_trig_violation(mpmath.pi / 3.5)}; b = 1: {t_trig_violation(1)}")


if __name__ == "__main__":
    main()
