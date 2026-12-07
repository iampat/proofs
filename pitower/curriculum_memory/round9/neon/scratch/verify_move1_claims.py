"""Consolidated scratch verification script for Round 9, Move 1 (seat: neon).

Verifies numerical and symbolic claims in pitower/curriculum_memory/round9/neon/move1_strategy.md
using two independent methods per check where applicable.

Checks:
  A. Explicit Roy (2001) order-1 bivariate Hermite-Pade polynomials P_{D0, D1}(X0, X1)
     vanishing at (0, 1) to order M = (D0+1)*(D1+1) - 1, evaluated at:
       - true pi: (i*pi, -1)
       - far super-roots t_2, t_3, t_10: (i*t_N, -1)
       - height-3 nearest super-root t_{N_3} (|pi - t_{N_3}| ~ 2.19e-21): demonstrating
         the finite-n crossover (Trap 1 / Stop-List #14)
       - rescaled exponential E_{(pi/t_2)}(z) = exp((pi/t_2)*z)
  B. Exact rational LP + dual Farkas certificates for finite-order polynomial-exponent maps
     Phi_2 (e^pi calibration), Phi_4 (isotropic), collapsed n=2 (l0=4, l1=1), and n=3.
  C. Lemma 2 (W_N proper subspaces with delta = 0 and pi/t containment) via BOTH
     exact SymPy rational Jacobian rank and two-prime modular rank, plus N = 65536 control.
  D. Relative predimension classification on V_4 across R2, M1, M2, M2', t_N, and base 2,
     plus M2 defect = -2 and algebraic-log subspace check, and non-coordinate R2 delta=0 scan.
  E. Inverse super-root series inv_t2(1+v)-1 and inv_t4(1+v)-1 denominators by TWO independent
     exact Fraction methods (power-composition reversion vs Newton iteration).
"""

from __future__ import annotations

import math
import random
from fractions import Fraction

import mpmath as mp
import sympy as sp


# ---------------------------------------------------------------------------
# Check A: Explicit order-1 bivariate polynomials P_{D0, D1}(X0, X1)
# ---------------------------------------------------------------------------
def build_bivariate_hermite_pade_exact(d0: int, d1: int) -> list[list[int]]:
    """Find nonzero integer coeffs a[i][j] (0<=i<=d0, 0<=j<=d1) so that
    F(z) = sum_{i,j} a[i][j] * z^i * exp(j*z) has F^{(m)}(0) = 0 for 0 <= m < M,
    where M = (d0+1)*(d1+1) - 1.
    Exact computation via SymPy nullspace over Q, cleared to primitive integers.
    """
    cols = (d0 + 1) * (d1 + 1)
    M = cols - 1
    rows = []
    for m in range(M):
        row = []
        for i in range(d0 + 1):
            for j in range(d1 + 1):
                if m < i:
                    row.append(sp.Integer(0))
                else:
                    # d^m/dz^m [z^i e^{j z}]|_{z=0} = m! / (m-i)! * j^{m-i}
                    ff = sp.factorial(m) // sp.factorial(m - i)
                    jp = sp.Integer(1) if (m - i == 0 and j == 0) else sp.Integer(j) ** (m - i)
                    row.append(ff * jp)
        rows.append(row)
    mat = sp.Matrix(rows)
    ns = mat.nullspace()
    assert len(ns) >= 1, f"Empty nullspace for ({d0}, {d1})"
    vec = ns[0]
    lcm_den = sp.Integer(1)
    for x in vec:
        lcm_den = sp.lcm(lcm_den, sp.denom(x))
    ints = [int(x * lcm_den) for x in vec]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    ints = [v // g for v in ints]
    grid = [[0] * (d1 + 1) for _ in range(d0 + 1)]
    idx = 0
    for i in range(d0 + 1):
        for j in range(d1 + 1):
            grid[i][j] = ints[idx]
            idx += 1
    return grid


def eval_poly_iv(grid: list[list[int]], x0: mp.iv.mpc, x1: mp.iv.mpc) -> mp.iv.mpc:
    d0 = len(grid) - 1
    d1 = len(grid[0]) - 1
    total = mp.iv.mpc(0)
    p0 = mp.iv.mpc(1)
    for i in range(d0 + 1):
        row_sum = mp.iv.mpc(0)
        p1 = mp.iv.mpc(1)
        for j in range(d1 + 1):
            c = grid[i][j]
            if c != 0:
                row_sum += c * p1
            p1 *= x1
        total += row_sum * p0
        p0 *= x0
    return total


def eval_d1_poly_iv(grid: list[list[int]], x0: mp.iv.mpc, x1: mp.iv.mpc) -> mp.iv.mpc:
    """Evaluate D P = dP/dX0 + X1 dP/dX1."""
    d0 = len(grid) - 1
    d1 = len(grid[0]) - 1
    total = mp.iv.mpc(0)
    for i in range(d0 + 1):
        for j in range(d1 + 1):
            c = grid[i][j]
            if c == 0:
                continue
            if i >= 1:
                total += (c * i) * (x0 ** (i - 1)) * (x1 ** j)
            if j >= 1:
                total += (c * j) * (x0 ** i) * (x1 ** j)
    return total


def find_super_root_iv(height: int, N_int: int, lo: str, hi: str) -> mp.iv.mpf:
    """Bisection giving a certified mpmath.iv enclosure of the unique real x > 1 with ^height x = N_int."""
    def tet_minus_log(x: mp.mpf) -> mp.mpf:
        lx = mp.log(x)
        cur = mp.mpf(1)
        for _ in range(height - 1):
            cur = mp.exp(cur * lx)
        return cur * lx - mp.log(N_int)

    a, b = mp.mpf(lo), mp.mpf(hi)
    assert tet_minus_log(a) < 0 < tet_minus_log(b)
    for _ in range(300):
        mid = (a + b) / 2
        if mid == a or mid == b:
            break
        if tet_minus_log(mid) < 0:
            a = mid
        else:
            b = mid
    # Verify outward interval sign change
    def tet_minus_log_iv(xv: mp.iv.mpf) -> mp.iv.mpf:
        lx = mp.iv.log(xv)
        cur = mp.iv.mpf(1)
        for _ in range(height - 1):
            cur = mp.iv.exp(cur * lx)
        return cur * lx - mp.iv.log(N_int)

    eps = mp.mpf(10) ** (-mp.mp.dps + 15)
    a_out = a - eps
    b_out = b + eps
    assert tet_minus_log_iv(mp.iv.mpf(a_out)).b < 0
    assert tet_minus_log_iv(mp.iv.mpf(b_out)).a > 0
    return mp.iv.mpf([a_out, b_out])


def run_check_a() -> None:
    print("=== CHECK A: Roy (2001) Bivariate Hermite-Pade P_{D0, D1}(X0, X1) ===")
    mp.mp.dps = 90
    mp.iv.dps = 90
    t2 = find_super_root_iv(4, 2, "1.44", "1.45")
    t3 = find_super_root_iv(4, 3, "1.56", "1.57")
    t10 = find_super_root_iv(4, 10, "1.73", "1.74")
    N3 = 1340164183006357435
    tN3 = find_super_root_iv(3, N3, "3.1415926535897932384", "3.1415926535897932385")
    pi_iv = mp.iv.pi
    gap_N3 = pi_iv - tN3
    print(f"Certified t_2  ~ {mp.nstr(t2.mid, 12)}")
    print(f"Certified t_3  ~ {mp.nstr(t3.mid, 12)}")
    print(f"Certified t_10 ~ {mp.nstr(t10.mid, 12)}")
    print(f"Certified pi - t_{{N3}} in [{mp.nstr(gap_N3.a, 8)}, {mp.nstr(gap_N3.b, 8)}]")

    alpha2 = pi_iv / t2
    l2_scaled = mp.iv.log(t2) / alpha2  # E_{(alpha2)}(l2_scaled) = t2

    print("d0 d1  M   log10(H)  log10|P(i*pi,-1)|  log10|P(i*tN3,-1)|  log10|P(i*t2,-1)|  log10|P(l2,t2) [E_a2]|  log10|DP(i*pi,-1)|")
    for d0, d1 in [(4, 2), (8, 2), (12, 2), (16, 2), (20, 2)]:
        grid = build_bivariate_hermite_pade_exact(d0, d1)
        # Verify exact vanishing at (0, 1) independently via Python Fraction
        M = (d0 + 1) * (d1 + 1) - 1
        for m in range(M):
            s = 0
            for i in range(min(m, d0) + 1):
                ff = math.factorial(m) // math.factorial(m - i)
                for j in range(d1 + 1):
                    jp = 1 if (m - i == 0 and j == 0) else j ** (m - i)
                    s += grid[i][j] * ff * jp
            assert s == 0
        H = max(abs(c) for row in grid for c in row)
        vp = abs(eval_poly_iv(grid, 1j * pi_iv, mp.iv.mpc(-1)))
        vn3 = abs(eval_poly_iv(grid, 1j * tN3, mp.iv.mpc(-1)))
        vt2 = abs(eval_poly_iv(grid, 1j * t2, mp.iv.mpc(-1)))
        vt3 = abs(eval_poly_iv(grid, 1j * t3, mp.iv.mpc(-1)))
        vt10 = abs(eval_poly_iv(grid, 1j * t10, mp.iv.mpc(-1)))
        vea = abs(eval_poly_iv(grid, mp.iv.mpc(l2_scaled), mp.iv.mpc(t2)))
        vdp = abs(eval_d1_poly_iv(grid, 1j * pi_iv, mp.iv.mpc(-1)))
        # Ensure all interval widths stay tight
        for lbl, val in [("pi", vp), ("tN3", vn3), ("t2", vt2), ("t3", vt3), ("t10", vt10), ("Ea2", vea), ("DP", vdp)]:
            assert val.a > 0, f"Interval hit 0 for {lbl} at ({d0},{d1})"
        print(
            f"{d0:2d} {d1:2d} {M:2d}   {math.log10(H):8.3f}"
            f"   {float(mp.log10(vp.mid)):16.3f}"
            f"   {float(mp.log10(vn3.mid)):17.3f}"
            f"   {float(mp.log10(vt2.mid)):11.3f}/{float(mp.log10(vt3.mid)):.2f}/{float(mp.log10(vt10.mid)):.2f}"
            f"   {float(mp.log10(vea.mid)):14.3f}"
            f"   {float(mp.log10(vdp.mid)):14.3f}"
        )


# ---------------------------------------------------------------------------
# Check B: Exact rational Farkas certificates for polynomial-exponent maps
# ---------------------------------------------------------------------------
def verify_farkas_upper_bound(
    name: str,
    A: list[list[Fraction]],
    b: list[Fraction],
    c: list[Fraction],
    x_primal: list[Fraction],
    y_dual: list[Fraction],
    expected: Fraction,
) -> None:
    """Verify max c^T x s.t. A x <= b equals expected via BOTH:
    1. Primal feasibility (A x <= b) and c^T x == expected.
    2. Dual feasibility (y >= 0, A^T y == c) and b^T y == expected.
    """
    m = len(A)
    n = len(c)
    assert len(x_primal) == n and len(b) == m and len(y_dual) == m
    for i in range(m):
        lhs = sum(A[i][j] * x_primal[j] for j in range(n))
        assert lhs <= b[i], f"{name}: primal constraint {i} failed: {lhs} > {b[i]}"
    p_val = sum(c[j] * x_primal[j] for j in range(n))
    assert p_val == expected, f"{name}: primal obj {p_val} != {expected}"
    for i in range(m):
        assert y_dual[i] >= 0, f"{name}: dual y[{i}] < 0"
    for j in range(n):
        lhs = sum(A[i][j] * y_dual[i] for i in range(m))
        assert lhs == c[j], f"{name}: dual equality col {j} failed: {lhs} != {c[j]}"
    d_val = sum(b[i] * y_dual[i] for i in range(m))
    assert d_val == expected, f"{name}: dual obj {d_val} != {expected}"
    print(f"  [CERTIFIED] {name}: exact optimum = {expected} ({float(expected):.6f}), dual = {d_val}")


def run_check_b() -> None:
    print("\n=== CHECK B: Exact Rational Primal + Dual Farkas LP Certificates ===")
    F = Fraction
    # 1. Phi_2 (e^pi calibration): vars (da, d1, d2, t, s), max t + s
    #    -2 da - 2 d1 - d2 + 2 t + 2 s <= 0
    #    da <= 1, d1 + s <= 1, d2 + 2s <= 1, t <= 1, s <= 1/2
    A1 = [
        [F(-2), F(-2), F(-1), F(2), F(2)],
        [F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0), F(1)],
        [F(0), F(0), F(1), F(0), F(2)],
        [F(0), F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(0), F(1)],
    ]
    b1 = [F(0), F(1), F(1), F(1), F(1), F(1, 2)]
    c1 = [F(0), F(0), F(0), F(1), F(1)]
    x1 = [F(1), F(1, 2), F(0), F(1), F(1, 2)]
    y1 = [F(0), F(0), F(0), F(0), F(1), F(1)]
    verify_farkas_upper_bound("Phi_2 (e^pi, p=2)", A1, b1, c1, x1, y1, F(3, 2))

    # 2. Phi_4 (isotropic on [1, S]^4): vars (da, d1, d2, t, s), max t + s
    #    -4 da - 2 d1 - 3 d2 + 4 t + 4 s <= 0
    #    da <= 1, d1 + s <= 1, d2 + 2s <= 1, t <= 1, s <= 1/2
    A2 = [
        [F(-4), F(-2), F(-3), F(4), F(4)],
        [F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0), F(1)],
        [F(0), F(0), F(1), F(0), F(2)],
        [F(0), F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(0), F(1)],
    ]
    b2 = [F(0), F(1), F(1), F(1), F(1), F(1, 2)]
    c2 = [F(0), F(0), F(0), F(1), F(1)]
    x2 = [F(1), F(7, 12), F(1, 6), F(1), F(5, 12)]
    # Dual weights: y0*(4t+4s - 4da - 2d1 - 3d2) + 4*y0*da + 2*y0*(d1+s) + 3*y0*(d2+2s) + y4*t
    # = (4*y0 + y4)*t + (12*y0)*s => y0 = 1/12, y4 = 2/3, obj = (4+2+3)/12 + 2/3 = 9/12 + 8/12 = 17/12!
    y2 = [F(1, 12), F(1, 3), F(1, 6), F(1, 4), F(2, 3), F(0)]
    verify_farkas_upper_bound("Phi_4 isotropic ([1,S]^4, p=2)", A2, b2, c2, x2, y2, F(17, 12))

    # 3. Collapsed n=2 (l0=4, l1=1, q1=z1, q2=z0*z1): vars (da0, da1, d1, d2, t, s0, s1, m)
    #    max m s.t.
    #    -da0 - da1 - d1 - d2 + 2t + 4 s0 + s1 <= 0
    #    da0 <= 1, da1 <= 1, d1 + s1 <= 1, d2 + s0 + s1 <= 1, t <= 1
    #    m - t - 4 s0 <= 0, m - t - s1 <= 0
    A3 = [
        [F(-1), F(-1), F(-1), F(-1), F(2), F(4), F(1), F(0)],
        [F(1), F(0), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(1), F(0), F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1), F(0), F(1), F(1), F(0)],
        [F(0), F(0), F(0), F(0), F(1), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(-1), F(-4), F(0), F(1)],
        [F(0), F(0), F(0), F(0), F(-1), F(0), F(-1), F(1)],
    ]
    b3 = [F(0), F(1), F(1), F(1), F(1), F(1), F(0), F(0)]
    c3 = [F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(1)]
    x3 = [F(1), F(1), F(9, 17), F(7, 17), F(1), F(2, 17), F(8, 17), F(25, 17)]
    # Dual: y6 + y7 = 1, 5*y0 = 4*y6, 3*y0 = y7 => (5/4 + 3)*y0 = 1 => y0 = 4/17, y6 = 5/17, y7 = 12/17
    # t coeff: 2*y0 + y5 - y6 - y7 = 0 => y5 = 1 - 8/17 = 9/17
    # obj: 4*y0 + y5 = 16/17 + 9/17 = 25/17!
    y3 = [F(4, 17), F(4, 17), F(4, 17), F(4, 17), F(4, 17), F(9, 17), F(5, 17), F(12, 17)]
    verify_farkas_upper_bound("Collapsed n=2 (l0=4, l1=1, full T)", A3, b3, c3, x3, y3, F(25, 17))

    # 4. Universal degree-p box ceiling (ANY n >= 1, ANY m >= 1):
    #    t <= 1, p * s <= 1 => t + s <= 1 + 1/p
    for p in (2, 3, 4):
        Ap = [[F(1), F(0)], [F(0), F(p)]]
        bp = [F(1), F(1)]
        cp = [F(1), F(1)]
        xp = [F(1), F(1, p)]
        yp = [F(1), F(1, p)]
        verify_farkas_upper_bound(f"Universal box bound (deg p={p})", Ap, bp, cp, xp, yp, F(p + 1, p))


# ---------------------------------------------------------------------------
# Check C: Lemma 2 (W_N subspaces) — exact SymPy + two-prime modular rank
# ---------------------------------------------------------------------------
def mod_rank(mat_int: list[list[int]], p: int) -> int:
    rows = [[v % p for v in r] for r in mat_int]
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(v * inv) % p for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n)]
        r += 1
    return r


def jacobian_ranks_dual(exprs: list[sp.Expr], syms: list[sp.Symbol]) -> int:
    """Compute Jacobian rank by BOTH exact rational SymPy rank AND two-prime modular rank."""
    if not exprs:
        return 0
    subs = {s: sp.Integer(v) for s, v in zip(syms, [7, 13, 23, 41, 67, 101])}
    J = sp.Matrix([[sp.diff(e, s).subs(subs) for s in syms] for e in exprs])
    # Split real and imag (treating I as algebraic: replace I with root of -1 mod p where p=1 mod 4)
    r_exact = J.rank()
    # Two primes p == 1 mod 4
    for p in (1000000009, 1000000033):
        # find sqrt(-1) mod p
        i_mod = pow(5, (p - 1) // 4, p)
        if (i_mod * i_mod + 1) % p != 0:
            for g in range(2, 50):
                cand = pow(g, (p - 1) // 4, p)
                if (cand * cand + 1) % p == 0:
                    i_mod = cand
                    break
        assert (i_mod * i_mod + 1) % p == 0
        mat_p = []
        for row_i in range(J.rows):
            row_p = []
            for col_j in range(J.cols):
                val = sp.together(J[row_i, col_j])
                re, im = sp.expand(val).as_real_imag()
                def frac_mod(fr: sp.Expr) -> int:
                    num, den = sp.fraction(sp.together(fr))
                    return (int(num) % p) * pow(int(den) % p, p - 2, p) % p
                row_p.append((frac_mod(re) + i_mod * frac_mod(im)) % p)
            mat_p.append(row_p)
        rp = mod_rank(mat_p, p)
        assert rp == r_exact, f"Rank mismatch: exact={r_exact}, mod {p}={rp}"
    return r_exact


def run_check_c() -> None:
    print("\n=== CHECK C: Lemma 2 (W_N proper subspaces, dual exact + two-prime rank) ===")
    pi, t, l, w2, w3 = sp.symbols("pi t l w2 w3", real=True)
    N = sp.Integer(5)
    xs = [sp.I * pi, l, t * l, w2 * l, w3 * l]
    ys = [sp.Integer(-1), t, w2, w3, N]
    syms = [pi, t, l, w2, w3]
    names = ["i*pi", "l", "t*l", "w2*l", "w3*l"]

    delta0_proper = []
    for mask in range(32):
        idxs = [i for i in range(5) if (mask >> i) & 1]
        d = len(idxs)
        exprs = [xs[i] for i in idxs] + [ys[i] for i in idxs]
        td = jacobian_ranks_dual(exprs, syms)
        if td == d:
            td_a = jacobian_ranks_dual(exprs + [pi / t], syms)
            has_alpha = td_a == td
            lbl = "{" + ",".join(names[i] for i in idxs) + "}"
            print(f"  delta=0 coord subspace {lbl:26s} dim={d} trdeg={td} has(pi/t)={has_alpha}")
            if d < 5:
                assert not has_alpha
                delta0_proper.append(lbl)
    assert len(delta0_proper) == 5

    # Non-coordinate random scan including forced i*pi + u vectors
    rng = random.Random(20261207)
    checked = 0
    for trial in range(1000):
        k = rng.randint(1, 4)
        rows = []
        for r_i in range(k):
            row = [rng.randint(-3, 3) for _ in range(5)]
            if trial % 2 == 0 and r_i == 0:
                row[0] = 1  # force i*pi + u
            rows.append(row)
        M = sp.Matrix(rows)
        if M.rank() < k:
            continue
        checked += 1
        vx = [sum(M[r, c] * xs[c] for c in range(5)) for r in range(k)]
        # Use logarithmic derivatives of ys via log_deriv equivalence: d(prod y^m) ~ sum m * dy/y
        vy = [sp.prod(ys[c] ** M[r, c] for c in range(5)) for r in range(k)]
        td = jacobian_ranks_dual(vx + vy, syms)
        if td == k:
            td_a = jacobian_ranks_dual(vx + vy + [pi / t], syms)
            assert td_a > td, f"Counterexample found: {rows}"
    print(f"  [CERTIFIED] 31 proper coordinate + {checked} non-coordinate proper subspaces checked: 0 hits containing pi/t with delta=0.")

    # Negative control N = 65536 (t = 2)
    t_ctrl = sp.Integer(2)
    td_ctrl = jacobian_ranks_dual([sp.I * pi, sp.Integer(-1)], [pi])
    td_ctrl_a = jacobian_ranks_dual([sp.I * pi, sp.Integer(-1), pi / t_ctrl], [pi])
    assert td_ctrl == 1 and td_ctrl_a == 1
    print("  [CONTROL PASS] At N = 65536 (t = 2), 1D subspace {i*pi} has delta = 0 AND contains pi/t = pi/2.")


# ---------------------------------------------------------------------------
# Check D: Relative predimensions on V_4 (R2, M1, M2, M2', tN, base2) + M2 defect
# ---------------------------------------------------------------------------
def exact_q_dim(exprs: list[sp.Expr], syms: list[sp.Symbol]) -> int:
    if not exprs:
        return 0
    rats = [sp.together(e) for e in exprs]
    lcm_d = sp.Integer(1)
    for r in rats:
        lcm_d = sp.lcm(lcm_d, sp.denom(r))
    polys = [sp.expand(r * lcm_d) for r in rats]
    monoms: dict[tuple[int, tuple[int, ...]], int] = {}
    rows_d = []
    for p in polys:
        pre, pim = p.as_real_imag()
        rd: dict[int, sp.Expr] = {}
        for tag, part in [(0, sp.Poly(pre, *syms)), (1, sp.Poly(pim, *syms))]:
            for mon, coeff in part.terms():
                key = (tag, mon)
                if key not in monoms:
                    monoms[key] = len(monoms)
                rd[monoms[key]] = coeff
        rows_d.append(rd)
    M = sp.zeros(len(rows_d), len(monoms))
    for i, rd in enumerate(rows_d):
        for j, c in rd.items():
            M[i, j] = c
    return M.rank()


def run_check_d() -> None:
    print("\n=== CHECK D: V_4 Subspaces across R2, M1, M2, M2', tN, base2 ===")
    l, pi, w2, w3, w4, z0 = sp.symbols("l pi w2 w3 w4 z0", real=True)
    N = sp.Integer(5)
    models = {
        "R2": ([sp.I * pi, l, pi * l, w2 * l, w3 * l], [-1, pi, w2, w3, w4], [l, pi, w2, w3, w4]),
        "M1": ([sp.I * pi, l, pi * l, w2 * l, w3 * l], [-1, pi, w2, w3, N], [l, pi, w2, w3]),
        "M2": (
            [sp.I * (N / w2 - w2), l, (N / w2 - w2) * l, w2 * l, (N / w2) * l],
            [-1, N / w2 - w2, w2, N / w2, N],
            [l, w2],
        ),
        "M2p": (
            [sp.I * (N / (1 + w2)), l, (N / (1 + w2)) * l, w2 * l, (1 + w2) * l],
            [-1, N / (1 + w2), w2, 1 + w2, N],
            [l, w2],
        ),
        "tN": ([sp.I * pi, l, pi * l, w2 * l, w3 * l], [z0, pi, w2, w3, N], [z0, l, pi, w2, w3]),
        "base2": ([sp.I * pi, l, 2 * l, 4 * l, 16 * l], [-1, 2, 4, 16, 65536], [pi, l]),
    }
    deltas = {m: {} for m in models}
    for mask in range(32):
        idxs = [i for i in range(5) if (mask >> i) & 1]
        for m, (xs, ys, syms) in models.items():
            sub_x = [sp.sympify(xs[i]) for i in idxs]
            sub_y = [sp.sympify(ys[i]) for i in idxs]
            d = exact_q_dim(sub_x, syms)
            td = jacobian_ranks_dual(sub_x + sub_y, syms)
            deltas[m][mask] = (d, td, td - d)

    print("  V3 (mask=15):", {m: deltas[m][15] for m in models})
    print("  V4 (mask=31):", {m: deltas[m][31] for m in models})
    assert deltas["M1"][31] == (5, 4, -1) and deltas["M1"][15] == (4, 4, 0)
    assert deltas["M2"][31] == (4, 2, -2) and deltas["M2"][15] == (4, 2, -2)
    assert deltas["M2p"][31] == (4, 2, -2) and deltas["M2p"][15] == (4, 2, -2)

    # Check delta(V_k / V_j) == delta(tilde_V_k / tilde_V_j) for 1 <= j < k <= 4
    pref = {1: 0b00011, 2: 0b00111, 3: 0b01111, 4: 0b11111}
    for m in models:
        for j in range(1, 4):
            for k in range(j + 1, 5):
                dv = deltas[m][pref[k]][2] - deltas[m][pref[j]][2]
                dtv = deltas[m][pref[k] & ~1][2] - deltas[m][pref[j] & ~1][2]
                assert dv == dtv, f"Mismatch in {m} ({k}/{j}): {dv} vs {dtv}"
    print("  [CERTIFIED] delta(V_k / V_j) == delta(tilde_V_k / tilde_V_j) for all 1<=j<k<=4 in all 6 models (incl. tN).")

    # Check {l, w2*l, w3*l} / {l, w2*l} (mask 26 / 10): fails M1, M2, PASSES M2'!
    B_mask, A_mask = 0b11010, 0b01010
    print(
        "  {l,w2*l,w3*l}/{l,w2*l}:",
        {m: deltas[m][B_mask][2] - deltas[m][A_mask][2] for m in models},
    )
    assert deltas["M1"][B_mask][2] - deltas["M1"][A_mask][2] == -1
    assert deltas["M2"][B_mask][2] - deltas["M2"][A_mask][2] == -1
    assert deltas["M2p"][B_mask][2] - deltas["M2p"][A_mask][2] == 0

    # Check all coordinate subspaces of R2 with delta == 0
    r2_zero = [mask for mask in range(32) if deltas["R2"][mask][2] == 0]
    assert r2_zero == [0, 1, 3, 7, 15, 31], f"Unexpected R2 delta=0 masks: {r2_zero}"
    print("  [CERTIFIED] Coordinate subspaces of V_4 with delta_R2 == 0 are strictly the 6 prefixes:", r2_zero)

    # Check 600 random non-coordinate subspaces of V_4 in R2
    rng = random.Random(999)
    xs_r2, ys_r2, syms_r2 = models["R2"]
    non_pref_zero = 0
    for _ in range(600):
        k = rng.randint(1, 4)
        rows = [[rng.randint(-2, 2) for _ in range(5)] for _ in range(k)]
        M = sp.Matrix(rows)
        if M.rank() < k:
            continue
        rref_cols = M.rref()[1]
        if list(rref_cols) == list(range(k)):
            # Check if literally equals prefix V_{k-1}
            if all(M[r, c] == 0 for r in range(k) for c in range(k, 5)):
                continue
        vx = [sum(M[r, c] * xs_r2[c] for c in range(5)) for r in range(k)]
        vy = [sp.prod(sp.sympify(ys_r2[c]) ** M[r, c] for c in range(5)) for r in range(k)]
        td = jacobian_ranks_dual(vx + vy, syms_r2)
        if td == k:
            non_pref_zero += 1
    assert non_pref_zero == 0
    print("  [CERTIFIED] 600 random non-prefix subspaces in R2 checked: 0 have delta == 0.")

    # Verify M2 algebraic-log subspace check: (i*pi, w3*l) has trdeg = 2
    m2_alogs = [sp.I * (N / w2 - w2), (N / w2) * l]
    assert jacobian_ranks_dual(m2_alogs, [l, w2]) == 2
    print("  [CERTIFIED] M2 algebraic-log basis (i*pi_K, w3*l) has exact trdeg = 2.")


# ---------------------------------------------------------------------------
# Check E: Inverse super-root series denominators (two independent methods)
# ---------------------------------------------------------------------------
def poly_mul(a: list[Fraction], b: list[Fraction], n: int) -> list[Fraction]:
    out = [Fraction(0)] * n
    for i in range(n):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(n - i):
            bj = b[j]
            if bj != 0:
                out[i + j] += ai * bj
    return out


def poly_log1p(f: list[Fraction], n: int) -> list[Fraction]:
    # f[0] == 0; exact ODE: g' = f' / (1 + f)
    fp = [f[i] * i for i in range(1, n)] + [Fraction(0)]
    g = [Fraction(0)] * n
    gp = [Fraction(0)] * n
    for k in range(n - 1):
        s = fp[k]
        for j in range(1, k + 1):
            s -= f[j] * gp[k - j]
        gp[k] = s
        g[k + 1] = s / (k + 1)
    return g


def poly_exp(f: list[Fraction], n: int) -> list[Fraction]:
    # f[0] == 0
    res = [Fraction(0)] * n
    res[0] = Fraction(1)
    for k in range(1, n):
        s = Fraction(0)
        for j in range(1, k + 1):
            s += j * f[j] * res[k - j]
        res[k] = s / k
    return res


def poly_comp(a: list[Fraction], b: list[Fraction], n: int) -> list[Fraction]:
    # a(b(v)) mod v^n, b[0] == 0
    out = [Fraction(0)] * n
    out[0] = a[0]
    pw = [Fraction(0)] * n
    pw[0] = Fraction(1)
    for k in range(1, n):
        pw = poly_mul(pw, b, n)
        ak = a[k]
        if ak != 0:
            for i in range(n):
                out[i] += ak * pw[i]
    return out


def inv_method1_reversion(a: list[Fraction], n: int) -> list[Fraction]:
    b = [Fraction(0)] * n
    b[1] = Fraction(1) / a[1]
    for k in range(2, n):
        # evaluate coeff k of a(b) with b[k]=0
        c = poly_comp(a[: k + 1], b[: k + 1], k + 1)[k]
        b[k] = -c / a[1]
    return b


def inv_method2_newton(a: list[Fraction], n: int) -> list[Fraction]:
    # Newton: b_{new} = b - (a(b) - v) / a'(b), doubling precision
    ap = [a[i] * i for i in range(1, n)] + [Fraction(0)]
    b = [Fraction(0)] * n
    b[1] = Fraction(1) / a[1]
    m = 2
    while m < n:
        m2 = min(2 * m, n)
        ab = poly_comp(a[:m2], b[:m2], m2)
        ab[1] -= Fraction(1)
        apb = poly_comp(ap[:m2], b[:m2], m2)
        # divide ab by apb mod v^{m2}
        q = [Fraction(0)] * m2
        inv0 = Fraction(1) / apb[0]
        for k in range(m2):
            s = ab[k]
            for j in range(1, k + 1):
                s -= apb[j] * q[k - j]
            q[k] = s * inv0
        for k in range(m2):
            b[k] -= q[k]
        m = m2
    return b


def run_check_e() -> None:
    print("\n=== CHECK E: Inverse Super-Root Series (two independent methods, N=41) ===")
    N = 41
    u = [Fraction(0)] * N
    u[1] = Fraction(1)
    lu = poly_log1p(u, N)
    x = [Fraction(0)] * N
    x[0] = Fraction(1)
    x[1] = Fraction(1)
    t2 = poly_exp(poly_mul(x, lu, N), N)
    t2[0] -= 1
    t3 = poly_exp(poly_mul([t2[0] + 1] + t2[1:], lu, N), N)
    t3[0] -= 1
    t4 = poly_exp(poly_mul([t3[0] + 1] + t3[1:], lu, N), N)
    t4[0] -= 1

    for name, f in [("inv_t2(1+v)-1", t2), ("inv_t4(1+v)-1", t4)]:
        b1 = inv_method1_reversion(f, N)
        b2 = inv_method2_newton(f, N)
        assert b1 == b2, f"Method mismatch on {name}"
        # Also verify f(b1(v)) == v mod v^N
        chk = poly_comp(f, b1, N)
        assert chk[1] == 1 and all(chk[i] == 0 for i in range(N) if i != 1)
        lcm_d = 1
        pts = []
        for k in range(1, N):
            lcm_d = math.lcm(lcm_d, b1[k].denominator)
            if k in (10, 20, 30, 40):
                pts.append((k, round(math.log(lcm_d) / (k * math.log(k)), 4)))
        slopes = {}
        for p in (2, 3, 5, 7, 11):
            mv = 0
            for k in range(1, N):
                d = b1[k].denominator
                v = 0
                while d % p == 0:
                    d //= p
                    v += 1
                if v > mv:
                    mv = v
            slopes[p] = (round(mv / (N - 1), 4), round(p / (p * p - 1), 4))
        print(f"  [CERTIFIED] {name}: log(lcm)/(n log n)={pts}")
        print(f"              max(-v_p)/40 vs p/(p^2-1): {slopes}")


if __name__ == "__main__":
    run_check_a()
    run_check_b()
    run_check_c()
    run_check_d()
    run_check_e()
    print("\nALL MOVE 1 SCRATCH CHECKS PASSED.")
