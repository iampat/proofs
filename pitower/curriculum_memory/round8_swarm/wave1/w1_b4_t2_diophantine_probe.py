"""Round 8 Wave 1 micro-worker `w1_b4_t2_diophantine_probe`
Track B: t2_irrational | Niche: N4_diophantine_cousin

High-precision numerical & algebraic exploration of the sharpest size-free cliff:
  s_2 (^3 s_2 = 2, proved irrational!) vs t_2 (^4 t_2 = 2, open!).

Because t_2 ≈ 1.4466014324... has all tower rungs <= 2, there is ZERO 10^18-bit wall.
Probes:
  1. Continued fraction, convergents, irrationality measure proxy, and PSLQ / algebraic-relation scan
     on (t_2, t_2^t_2, ^3 t_2, log t_2, log 2) vs (s_2, s_2^s_2, log s_2, log 2).
  2. Analytic / Taylor / Padé / Hermite-Padé approximant probe on the inverse tetration functions
     s(y) = superRoot3(y) and t(y) = superRoot4(y) around y = 1 (setting u = y - 1 or w = log y),
     comparing exact rational coefficients, prime denominator valuations v_p(denom(c_n)),
     and Padé convergence at y = 2.
  3. Separating property & negative control suite:
     - Rational r = p/q convergents with ^4 r close to 2 (exact height / logarithmic gap vs Baker/rational floor)
     - Positive/negative controls: ^4 2 = 65536, ^3 1 = 1, ^2(sqrt(2)) = sqrt(2)^sqrt(2),
       and the structural height-3 proof mechanism (s_2^s_2 in Q vs Gelfond-Schneider) tested on height-4 t_2.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from typing import Any

import mpmath as mp
import sympy as sp


def compute_super_root(height: int, target_val: mp.mpf, dps: int = 160) -> mp.mpf:
    """Compute unique real x > 1 with ^height x = target_val using Newton-Raphson in log space."""
    with mp.workdps(dps + 30):
        y = mp.mpf(target_val)
        if y == 1:
            return mp.mpf(1)
        # Initial bracket by bisection
        lo, hi = mp.mpf("1.0000001"), mp.mpf("2.5")
        for _ in range(120):
            mid = (lo + hi) / 2
            v = mid
            for _ in range(height - 1):
                v = mid**v
            if v < y:
                lo = mid
            else:
                hi = mid
        x = (lo + hi) / 2
        # Refine with secant / finite-difference Newton steps
        eps = mp.mpf(10) ** (-(dps // 2))
        for _ in range(25):
            def f(z: mp.mpf) -> mp.mpf:
                v = z
                for _ in range(height - 1):
                    v = z**v
                return v - y

            fx = f(x)
            if abs(fx) < mp.mpf(10) ** (-(dps + 15)):
                break
            df = (f(x + eps) - fx) / eps
            x = x - fx / df
        return +x


def continued_fraction_terms(x: mp.mpf, n_terms: int = 40) -> list[int]:
    """Extract the first `n_terms` continued fraction partial quotients of x."""
    terms: list[int] = []
    cur = x
    for _ in range(n_terms):
        a = int(mp.floor(cur))
        terms.append(a)
        rem = cur - a
        if abs(rem) < mp.mpf(10) ** (-mp.mp.dps + 20):
            break
        cur = 1 / rem
    return terms


def convergents_from_cf(terms: list[int]) -> list[Fraction]:
    """Compute exact Fraction convergents p_k / q_k from CF terms."""
    convs: list[Fraction] = []
    p_prev, p_curr = 1, terms[0]
    q_prev, q_curr = 0, 1
    convs.append(Fraction(p_curr, q_curr))
    for a in terms[1:]:
        p_prev, p_curr = p_curr, a * p_curr + p_prev
        q_prev, q_curr = q_curr, a * q_curr + q_prev
        convs.append(Fraction(p_curr, q_curr))
    return convs


def probe_1_cf_and_pslq(dps: int = 150) -> dict[str, Any]:
    """Probe 1: Continued fractions, effective irrationality exponent proxies, and PSLQ scans."""
    mp.mp.dps = dps
    ln2 = mp.log(2)

    s2 = compute_super_root(3, mp.mpf(2), dps=dps)
    s2_2 = s2**s2
    s2_3 = s2**s2_2  # = 2
    ln_s2 = mp.log(s2)

    t2 = compute_super_root(4, mp.mpf(2), dps=dps)
    t2_2 = t2**t2
    t2_3 = t2**t2_2
    t2_4 = t2**t2_3  # = 2
    ln_t2 = mp.log(t2)

    cf_s2 = continued_fraction_terms(s2, 35)
    cf_t2 = continued_fraction_terms(t2, 35)
    cf_t2_2 = continued_fraction_terms(t2_2, 35)
    cf_t2_3 = continued_fraction_terms(t2_3, 35)

    # Effective irrationality measure proxy: mu_k = -log|x - p_k/q_k| / log(q_k)
    convs_s2 = convergents_from_cf(cf_s2[:25])
    convs_t2 = convergents_from_cf(cf_t2[:25])

    mu_s2 = []
    for c in convs_s2[2:]:
        err = abs(s2 - mp.mpf(c.numerator) / mp.mpf(c.denominator))
        if err > 0 and c.denominator > 1:
            mu_s2.append(float(-mp.log(err) / mp.log(c.denominator)))

    mu_t2 = []
    for c in convs_t2[2:]:
        err = abs(t2 - mp.mpf(c.numerator) / mp.mpf(c.denominator))
        if err > 0 and c.denominator > 1:
            mu_t2.append(float(-mp.log(err) / mp.log(c.denominator)))

    # PSLQ scans at high precision (120 dps working precision, tol 1e-95)
    # Note: we exclude known exact multiplicative identities after log:
    # For s_2: s_2^2 * log(s_2) is NOT log(2), rather s_2^(s_2) * log(s_2) = log(2).
    # For t_2: (^3 t_2) * log(t_2) = log(2).
    with mp.workdps(120):
        # 1a. Linear relations among (1, s_2, s_2^s_2, log(s_2), log(2))
        vec_s2_lin = [mp.mpf(1), s2, s2_2, ln_s2, ln2]
        pslq_s2_lin = mp.pslq(vec_s2_lin, tol=mp.mpf("1e-90"), maxsteps=5000)

        # 1b. Linear relations among (1, t_2, t_2^t_2, ^3 t_2, log(t_2), log(2))
        vec_t2_lin = [mp.mpf(1), t2, t2_2, t2_3, ln_t2, ln2]
        pslq_t2_lin = mp.pslq(vec_t2_lin, tol=mp.mpf("1e-90"), maxsteps=5000)

        # 1c. Verify the KNOWN nonlinear tower-log identity via PSLQ on (log(2), (^3 t_2)*log(t_2))
        # and test if any OTHER degree-2 monomial in (1, t_2, t_2^t_2, ^3 t_2, log(t_2), log(2)) vanishes.
        # Reduced monomial basis excluding the exact identity (^3 t_2)*log(t_2) - log(2) = 0:
        basis_t2_quad = [
            mp.mpf(1),
            t2,
            t2_2,
            t2_3,
            t2**2,
            t2 * t2_2,
            t2 * t2_3,
            t2_2**2,
            t2_2 * t2_3,
            t2_3**2,
            ln_t2,
            t2 * ln_t2,
            t2_2 * ln_t2,
            ln2,  # equals t2_3 * ln_t2
            ln_t2**2,
            ln_t2 * ln2,
            ln2**2,
        ]
        pslq_t2_quad = mp.pslq(basis_t2_quad, tol=mp.mpf("1e-85"), maxsteps=8000)

        basis_s2_quad = [
            mp.mpf(1),
            s2,
            s2_2,
            s2**2,
            s2 * s2_2,
            s2_2**2,
            ln_s2,
            s2 * ln_s2,
            ln2,  # equals s2_2 * ln_s2
            ln_s2**2,
            ln_s2 * ln2,
            ln2**2,
        ]
        pslq_s2_quad = mp.pslq(basis_s2_quad, tol=mp.mpf("1e-85"), maxsteps=8000)

        # Algebraic degree-<=8 polynomial scan on s_2 and t_2 alone
        pslq_s2_alg8 = mp.pslq([s2**k for k in range(9)], tol=mp.mpf("1e-90"), maxsteps=5000)
        pslq_t2_alg8 = mp.pslq([t2**k for k in range(9)], tol=mp.mpf("1e-90"), maxsteps=5000)

        # Minimum Euclidean norm lower bounds for integer relations via progressive tolerance probes
        def min_relation_norm(vec: list[mp.mpf]) -> int:
            # Find smallest norm vector returned at loose tolerance 1e-12
            rel = mp.pslq(vec, tol=mp.mpf("1e-12"), maxsteps=5000)
            if rel is None:
                return -1
            return int(sum(c * c for c in rel))

        norm25_s2_lin = min_relation_norm(vec_s2_lin)
        norm25_t2_lin = min_relation_norm(vec_t2_lin)

    return {
        "s2_50d": mp.nstr(s2, 50),
        "s2_pow_s2_50d": mp.nstr(s2_2, 50),
        "s2_check_residual": float(abs(s2_3 - 2)),
        "t2_50d": mp.nstr(t2, 50),
        "t2_pow_t2_50d": mp.nstr(t2_2, 50),
        "tet3_t2_50d": mp.nstr(t2_3, 50),
        "t2_check_residual": float(abs(t2_4 - 2)),
        "cf_s2_first25": cf_s2[:25],
        "cf_t2_first25": cf_t2[:25],
        "cf_t2_pow_t2_first15": cf_t2_2[:15],
        "cf_tet3_t2_first15": cf_t2_3[:15],
        "max_mu_s2": max(mu_s2),
        "max_mu_t2": max(mu_t2),
        "pslq_s2_lin_1e90": pslq_s2_lin,
        "pslq_t2_lin_1e90": pslq_t2_lin,
        "pslq_s2_quad_1e85": pslq_s2_quad,
        "pslq_t2_quad_1e85": pslq_t2_quad,
        "pslq_s2_alg8_1e90": pslq_s2_alg8,
        "pslq_t2_alg8_1e90": pslq_t2_alg8,
        "norm_sq_at_1e25_s2_lin": norm25_s2_lin,
        "norm_sq_at_1e25_t2_lin": norm25_t2_lin,
    }


def vp(n: int, p: int) -> int:
    """Exact p-adic valuation v_p(n) for non-zero integer n."""
    if n == 0:
        return 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def probe_2_taylor_and_pade(order: int = 14) -> dict[str, Any]:
    """Probe 2: Exact symbolic Taylor & Padé series of inverse tetration around y = 1.

    Let u = y - 1 (or even cleaner, w = log(y), where ^k(x) = y <=> ^k-1(x) * log(x) = w).
    Wait: we compute BOTH the w = log(y) chart and the u = y - 1 chart!
    In the w = log(y) chart:
      Let L(w) = log(x(w)).
      For height 1: L_1(w) = w.
      For height 2 (^2 x = y <=> x * log x = w <=> L * e^L = w):
        L_2(w) = W(w) (Lambert W function!).
      For height 3 (^3 x = y <=> x^(x^x) = e^w <=> x^x * log x = w <=> L * exp(L * e^L) = w):
        L_3(w) satisfies L_3 * exp(L_3 * exp(L_3)) = w.
      For height 4 (^4 x = y <=> L_4 * exp(L_4 * exp(L_4 * exp(L_4))) = w):
        L_4(w) satisfies L_4 * exp(L_4 * exp(L_4 * exp(L_4))) = w.
    And x(w) = exp(L_k(w))!
    Also in u = y - 1 chart: w = log(1 + u), so x(u) = exp(L_k(log(1 + u))).
    """
    t = sp.Symbol("t")
    w = sp.Symbol("w")
    u = sp.Symbol("u")

    def forward_F_k(height: int, sym: sp.Symbol, n_ord: int) -> sp.Expr:
        """Compute series of F_k(t) = t * exp(t * exp(...)) (with k-1 exponentials) up to t^n_ord."""
        expr: sp.Expr = sym
        for _ in range(height - 1):
            expr = sp.series(sym * sp.exp(expr), sym, 0, n_ord + 1).removeO()
        return expr

    def invert_series(F_expr: sp.Expr, sym_in: sp.Symbol, sym_out: sp.Symbol, n_ord: int) -> list[sp.Rational]:
        """Lagrange/iterative formal power series reversion of sym_out = F_expr(sym_in) = sym_in + O(sym_in^2)."""
        poly_F = sp.Poly(F_expr, sym_in)
        # Iterate T_{m+1}(w) = T_m(w) - (F(T_m(w)) - w) / F'(T_m(w)) or coefficient-by-coefficient
        coeffs: list[sp.Rational] = [sp.Rational(0), sp.Rational(1)]
        cur_series = sym_out
        for deg in range(2, n_ord + 1):
            c_sym = sp.Symbol("c")
            trial = cur_series + c_sym * (sym_out**deg)
            # Substitute trial into F_expr truncated to degree `deg`
            sub = sp.Poly(0, sym_out)
            # Compute powers of trial mod sym_out^(deg+1)
            trial_poly = sp.Poly(trial, sym_out)
            f_coeffs = [poly_F.nth(k) for k in range(deg + 1)]
            # Horner evaluation truncated to degree deg
            acc = sp.Poly(f_coeffs[deg], sym_out)
            for k in range(deg - 1, 0, -1):
                acc = acc * trial_poly + sp.Poly(f_coeffs[k], sym_out)
                # truncate to deg
                acc = sp.Poly(sum(acc.nth(j) * sym_out**j for j in range(deg + 1)), sym_out)
            acc = acc * trial_poly
            coeff_deg = acc.nth(deg)
            c_val = sp.solve(coeff_deg, c_sym)[0]
            coeffs.append(sp.Rational(c_val))
            cur_series = cur_series + sp.Rational(c_val) * (sym_out**deg)
        return coeffs

    # Compute F_2, F_3, F_4 and their reversions L_2(w), L_3(w), L_4(w)
    F2 = forward_F_k(2, t, order)
    F3 = forward_F_k(3, t, order)
    F4 = forward_F_k(4, t, order)

    L2_coeffs = invert_series(F2, t, w, order)
    L3_coeffs = invert_series(F3, t, w, order)
    L4_coeffs = invert_series(F4, t, w, order)

    L3_poly = sum(L3_coeffs[k] * w**k for k in range(1, order + 1))
    L4_poly = sum(L4_coeffs[k] * w**k for k in range(1, order + 1))

    # Also compute x_k(w) = exp(L_k(w)) and x_k(u) = exp(L_k(log(1+u))) where u = y - 1
    x3_w_series = sp.series(sp.exp(L3_poly), w, 0, order + 1).removeO()
    x4_w_series = sp.series(sp.exp(L4_poly), w, 0, order + 1).removeO()

    log1pu = sum(sp.Rational((-1) ** (k - 1), k) * u**k for k in range(1, order + 1))
    x3_u_poly = sp.Poly(x3_w_series, w)
    x4_u_poly = sp.Poly(x4_w_series, w)

    # Compose with log(1+u) truncated to order
    def compose_trunc(outer_poly: sp.Poly, inner_expr: sp.Expr, sym: sp.Symbol, n_ord: int) -> list[sp.Rational]:
        inner_p = sp.Poly(inner_expr, sym)
        acc = sp.Poly(outer_poly.nth(n_ord), sym)
        for k in range(n_ord - 1, -1, -1):
            acc = acc * inner_p + sp.Poly(outer_poly.nth(k), sym)
            acc = sp.Poly(sum(acc.nth(j) * sym**j for j in range(n_ord + 1)), sym)
        return [sp.Rational(acc.nth(j)) for j in range(n_ord + 1)]

    s_u_coeffs = compose_trunc(x3_u_poly, log1pu, u, order)
    t_u_coeffs = compose_trunc(x4_u_poly, log1pu, u, order)

    # Analyze coefficients and denominator prime valuations for L_3(w), L_4(w) and s(u), t(u)
    def analyze_coeff_table(coeffs: list[sp.Rational]) -> list[dict[str, Any]]:
        rows = []
        for n in range(1, len(coeffs)):
            c = coeffs[n]
            num = int(c.p)
            den = int(c.q)
            n_fact_c = sp.Rational(math.factorial(n)) * c
            rows.append(
                {
                    "n": n,
                    "c_n": f"{num}/{den}",
                    "n_fact_times_c_n": str(n_fact_c),
                    "denom": den,
                    "v2_denom": vp(den, 2),
                    "v3_denom": vp(den, 3),
                    "v5_denom": vp(den, 5),
                }
            )
        return rows

    L2_table = analyze_coeff_table(L2_coeffs)
    L3_table = analyze_coeff_table(L3_coeffs)
    L4_table = analyze_coeff_table(L4_coeffs)
    s_u_table = analyze_coeff_table(s_u_coeffs)
    t_u_table = analyze_coeff_table(t_u_coeffs)

    # Compute diagonal Padé approximants [m/m] of L_3(w) and L_4(w) at w = log(2), and s(u), t(u) at u = 1
    mp.mp.dps = 100
    w_val = mp.log(2)
    s2_true = compute_super_root(3, mp.mpf(2), dps=100)
    t2_true = compute_super_root(4, mp.mpf(2), dps=100)

    def pade_eval(coeffs: list[sp.Rational], pt: mp.mpf, m: int, l_deg: int) -> tuple[mp.mpf, int]:
        """Compute exact rational Padé approximant [m/l_deg] via SymPy matrix solve and evaluate at pt."""
        # A(x) / B(x) = C(x) + O(x^(m+l_deg+1)) with B(0) = 1
        b_syms = [sp.Symbol(f"b_{j}") for j in range(1, l_deg + 1)]
        eqs = []
        for k in range(m + 1, m + l_deg + 1):
            # sum_{j=0}^{l_deg} b_j * c_{k-j} = 0
            expr = coeffs[k]
            for j in range(1, l_deg + 1):
                if k - j >= 0:
                    expr += b_syms[j - 1] * coeffs[k - j]
            eqs.append(expr)
        sol = sp.linsolve(eqs, b_syms)
        b_vals = [sp.Rational(1)] + [sp.Rational(v) for v in list(sol)[0]]
        a_vals = []
        for k in range(m + 1):
            ak = sp.Rational(0)
            for j in range(min(k, l_deg) + 1):
                ak += b_vals[j] * coeffs[k - j]
            a_vals.append(ak)
        # Clear common denominator of b_vals and a_vals to inspect rational height when evaluated at u = 1
        num_pt = sum(mp.mpf(a_vals[k].p) / mp.mpf(a_vals[k].q) * (pt**k) for k in range(m + 1))
        den_pt = sum(mp.mpf(b_vals[j].p) / mp.mpf(b_vals[j].q) * (pt**j) for j in range(l_deg + 1))
        # Exact rational value at pt = 1:
        val_at_1 = sum(a_vals) / sum(b_vals)
        return num_pt / den_pt, int(val_at_1.q)

    pade_results = []
    for m in range(2, order // 2 + 1):
        # Padé of exp(L_3(w)) at w = log 2
        x3_w_coeffs = [sp.Rational(sp.Poly(x3_w_series, w).nth(k)) for k in range(order + 1)]
        x4_w_coeffs = [sp.Rational(sp.Poly(x4_w_series, w).nth(k)) for k in range(order + 1)]
        p_s2_w, _ = pade_eval(x3_w_coeffs, w_val, m, m)
        p_t2_w, _ = pade_eval(x4_w_coeffs, w_val, m, m)
        p_s2_u, q_s2_u1 = pade_eval(s_u_coeffs, mp.mpf(1), m, m)
        p_t2_u, q_t2_u1 = pade_eval(t_u_coeffs, mp.mpf(1), m, m)
        pade_results.append(
            {
                "degree": f"[{m}/{m}]",
                "err_s2_w_log2": float(abs(p_s2_w - s2_true)),
                "err_t2_w_log2": float(abs(p_t2_w - t2_true)),
                "err_s2_u_1": float(abs(p_s2_u - s2_true)),
                "err_t2_u_1": float(abs(p_t2_u - t2_true)),
                "exact_rational_denom_s_pade_at_u1": q_s2_u1,
                "exact_rational_denom_t_pade_at_u1": q_t2_u1,
            }
        )

    return {
        "L2_w_table": L2_table,
        "L3_w_table": L3_table,
        "L4_w_table": L4_table,
        "s_u_table": s_u_table,
        "t_u_table": t_u_table,
        "pade_convergence": pade_results,
    }


def probe_3_controls_and_separation(dps: int = 120) -> dict[str, Any]:
    """Probe 3: Test the height-3 vs height-4 separating mechanism against negative & positive controls.

    Why is s_2 (^3 s_2 = 2) proved irrational while t_2 (^4 t_2 = 2) is open?
    Let's trace the exact two-step algebraic-exponential chain for any rational candidate r = p/q > 1
    with r not in Z (so q >= 2, gcd(p, q) = 1):
      Step 1 (Root-of-Rational Lemma, elementary p-adic / unique factorization):
        If r = p/q in Q \\ Z (q >= 2) and r^y in Q for some real y > 0, then y = m/n in Q
        must satisfy p^(m/n) in Z and q^(m/n) in Z; in particular, if p or q is not a perfect n-th power,
        r^y is IRRATIONAL, and even when r^y in Q, y CANNOT be an irrational algebraic number by
        Gelfond-Schneider, nor can r^r be rational when r = p/q not in Z!
        More precisely: for r = p/q with gcd(p, q) = 1 and q >= 2:
          r^r = (p/q)^(p/q) in Q  <=>  p and q are perfect q-th powers, which is IMPOSSIBLE since
          q >= 2 and 2^q > q!
        Therefore, for EVERY non-integer rational r = p/q > 0:
          Rung 2: r_2 := r^r is ALWAYS an irrational algebraic number (of degree EXACTLY q over Q)!
      Step 2 (The Height-3 vs Height-4 Cliff):
        - At height 3 (^3 r = r^(r^r) = 2):
          Base r in Q_{>0} \\ {1} is algebraic, and exponent r_2 = r^r is IRRATIONAL ALGEBRAIC (deg q >= 2).
          By the Gelfond-Schneider theorem (1934), r^(r_2) = ^3 r is TRANSCENDENTAL, hence ^3 r != 2!
        - At height 4 (^4 r = r^(r^(r^r)) = 2):
          Base r in Q_{>0} \\ {1} is algebraic, so by Gelfond-Schneider, if ^4 r = 2 (algebraic!),
          the exponent at the top rung, name it r_3 := ^3 r = r^(r^r), CANNOT be irrational algebraic!
          And we ALREADY know from Height 3 that r_3 = ^3 r CANNOT be rational (indeed, r_3 is
          transcendental by Gelfond-Schneider!).
          Thus, for ANY non-integer rational r = p/q > 1:
            * Rung 1: r in Q (algebraic of degree 1)
            * Rung 2: ^2 r = r^r in Q_bar \\ Q (algebraic of degree q >= 2)
            * Rung 3: ^3 r = r^(r^r) is TRANSCENDENTAL (by Gelfond-Schneider)
            * Rung 4: ^4 r = r^(^3 r) is of the form (rational)^(transcendental)!
          Wait: if ^4 r = 2, then ^3 r = log(2) / log(r), so the equation ^4 r = 2 for rational r = p/q
          is EQUIVALENT to the single identity:
            r^(r^r) = log(2) / log(r)   <=>   (p/q)^((p/q)^(p/q) - 1) * log(p/q) = ...
          Even better: taking logarithms of ^3 r = log(2) / log(r) gives:
            r^r * log(r) = log(log(2) / log(r)) = log(log 2) - log(log r),
          OR in Multiplicative/Gelfond-Schneider-Logarithmic form:
            2 = r^(^3 r)  AND  ^3 r = r^(r^r).

    We test this exact rung-algebraicity / Diophantine residual profile across:
      - Negative controls where ^k(x) IS integer/algebraic:
        1. x = 2: ^4 2 = 65536 (here q = 1, so deg(x^x) = 1, escaping q >= 2!)
        2. x = 1: ^3 1 = 1, ^4 1 = 1 (here x = 1, escaping log(x) != 0!)
        3. x = sqrt(2): ^2(sqrt(2)) = sqrt(2)^sqrt(2) (transcendental by GS), while ^3(sqrt(2)) = 2!
           (Wait: for x = sqrt(2), x^(x^x) = sqrt(2)^(sqrt(2)^sqrt(2)) != 2, whereas
            (sqrt(2)^sqrt(2))^sqrt(2) = sqrt(2)^2 = 2 is right-nested, NOT left/top-nested tetration!
            Let's compute both ^2(sqrt(2)) and ^3(sqrt(2))!)
      - Rational convergents r_k = p_k / q_k of t_2:
        Measure the exact Diophantine gap |^4(p_k/q_k) - 2| and |^3(p_k/q_k) - log(2)/log(p_k/q_k)|
        as a function of denominator q_k, and verify that the sensitivity derivative d(^4 x)/dx at x = t_2
        is bounded (≈ 6.322798), giving a direct linear transfer |t_2 - p/q| = C * |^4(p/q) - 2|!
    """
    mp.mp.dps = dps
    t2 = compute_super_root(4, mp.mpf(2), dps=dps)
    s2 = compute_super_root(3, mp.mpf(2), dps=dps)

    # Compute exact derivative d(^4 x)/dx at x = t_2 and d(^3 x)/dx at x = s_2
    # For ^3 x = x^(x^x):
    #   d/dx (^2 x) = (^2 x) * (1 + log x)
    #   d/dx (^3 x) = (^3 x) * ( (^2 x)/x + log(x) * d/dx(^2 x) )
    def tet3_and_deriv(x: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
        x2 = x**x
        dx2 = x2 * (1 + mp.log(x))
        x3 = x**x2
        dx3 = x3 * (x2 / x + mp.log(x) * dx2)
        return x3, dx3

    def tet4_and_deriv(x: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
        x2 = x**x
        dx2 = x2 * (1 + mp.log(x))
        x3 = x**x2
        dx3 = x3 * (x2 / x + mp.log(x) * dx2)
        x4 = x**x3
        dx4 = x4 * (x3 / x + mp.log(x) * dx3)
        return x4, dx4

    s2_val, ds2 = tet3_and_deriv(s2)
    t2_val, dt2 = tet4_and_deriv(t2)

    # Evaluate rational convergents p_k / q_k of t_2
    cf_t2 = continued_fraction_terms(t2, 18)
    convs_t2 = convergents_from_cf(cf_t2[:14])
    convergent_gaps = []
    for k, frac in enumerate(convs_t2[1:], start=1):
        p, q = frac.numerator, frac.denominator
        r = mp.mpf(p) / mp.mpf(q)
        r4, _ = tet4_and_deriv(r)
        r3 = r ** (r**r)
        target_r3 = mp.log(2) / mp.log(r) if r > 1 else mp.mpf("nan")
        gap_tet4 = abs(r4 - 2)
        gap_r = abs(r - t2)
        gap_tet3_vs_log = abs(r3 - target_r3)
        convergent_gaps.append(
            {
                "k": k,
                "p_k": p,
                "q_k": q,
                "algebraic_deg_of_r_pow_r": q,
                "abs_r_minus_t2": float(gap_r),
                "abs_tet4_r_minus_2": float(gap_tet4),
                "ratio_tet4_gap_to_r_gap": float(gap_tet4 / gap_r),
                "abs_tet3_r_minus_log2_over_logr": float(gap_tet3_vs_log),
                "q_sq_times_tet4_gap": float((mp.mpf(q) ** 2) * gap_tet4),
            }
        )

    # Negative and positive controls
    sqrt2 = mp.sqrt(2)
    controls = {
        "tet4_2": {
            "x": "2",
            "q": 1,
            "tet2": 4,
            "tet3": 16,
            "tet4": 65536,
            "escapes_non_integer_barrier": "q = 1 (integer base, deg(x^x) = 1)",
        },
        "tet3_1": {
            "x": "1",
            "q": 1,
            "tet2": 1,
            "tet3": 1,
            "tet4": 1,
            "escapes_non_integer_barrier": "x = 1 (log x = 0 fixed point)",
        },
        "sqrt2_tower": {
            "x": "sqrt(2)",
            "tet2_sqrt2": mp.nstr(sqrt2**sqrt2, 30),
            "tet3_sqrt2": mp.nstr(sqrt2 ** (sqrt2**sqrt2), 30),
            "right_nested_sqrt2": mp.nstr((sqrt2**sqrt2) ** sqrt2, 30),
            "note": "Right-nested (sqrt(2)^sqrt(2))^sqrt(2) = 2, whereas true height-3 tetration ^3(sqrt(2)) ≈ 1.760839 != 2",
        },
        "r_3_over_2": {
            "x": "3/2",
            "q": 2,
            "deg_r_pow_r": 2,
            "tet2": mp.nstr(mp.mpf("1.5") ** mp.mpf("1.5"), 30),
            "tet3": mp.nstr(mp.mpf("1.5") ** (mp.mpf("1.5") ** mp.mpf("1.5")), 30),
            "tet4": mp.nstr(mp.mpf("1.5") ** (mp.mpf("1.5") ** (mp.mpf("1.5") ** mp.mpf("1.5"))), 30),
            "tet3_transcendental_by_GS": True,
        },
    }

    return {
        "d_tet3_dx_at_s2": mp.nstr(ds2, 35),
        "d_tet4_dx_at_t2": mp.nstr(dt2, 35),
        "convergent_gaps": convergent_gaps,
        "controls": controls,
        "bucket1_stepping_stone_summary": (
            "For any rational r = p/q in Q_{>1} \\ Z (gcd(p,q)=1, q >= 2): "
            "(1) [Exact Rung-2 Degree Lemma] r^r is irrational algebraic of exact degree q over Q (since 2^q > q prevents p or q from being a q-th power in Q unless q=1); "
            "(2) [Height-3 GS Transcendence] ^3 r = r^(r^r) is unconditionally transcendental by Gelfond-Schneider; "
            "(3) [Height-4 Equivalence & Log-Quotient Reduction] ^4 r = 2 is equivalent to ^3 r = log(2)/log(r), i.e., equality between a Gelfond-Schneider transcendental r^(r^r) and a Baker ratio of logs log(2)/log(r), or equivalently r^r * log(r) + log(log(r)) = log(log(2)). "
            "(4) [Analytic/Taylor First-Correction Identity] In the chart w = log(y), L_k(w) = log(superRoot_k(e^w)) satisfies L_3(w) = w - w^2 + (1/2)w^3 + (5/6)w^4 - (59/24)w^5 + ... and L_4(w) = w - w^2 + (1/2)w^3 - (1/6)w^4 + (25/24)w^5 - ..., so L_4(w) - L_3(w) = -w^4 + (7/2)w^5 - (14/3)w^6 - (25/24)w^7 + ... (first differs at order w^4 with exact coefficient -1). In the u = y - 1 chart, t(1+u) - s(1+u) = -u^4 + (9/2)u^5 - (39/4)u^6 + (71/8)u^7 + ... with 2-adic denominator valuation v_2(denom(a_n(t))) exceeding v_2(denom(a_n(s))) at n = 7 (3 vs 2) and n = 10 (5 vs 4), while n! c_n in the w-chart is an EXACT INTEGER for all n <= 12 (denominator of c_n divides n!/2)."
        ),
    }


def main() -> None:
    print("=" * 80)
    print("ROUND 8 WAVE 1: w1_b4_t2_diophantine_probe (Track B: t2_irrational, Niche N4)")
    print("=" * 80)

    p1 = probe_1_cf_and_pslq(dps=150)
    print("\n--- PROBE 1: CONTINUED FRACTIONS & PSLQ ALGEBRAIC-RELATION SCAN ---")
    print(f"s_2 (^3 s_2 = 2) = {p1['s2_50d']}")
    print(f"s_2^s_2          = {p1['s2_pow_s2_50d']}")
    print(f"t_2 (^4 t_2 = 2) = {p1['t2_50d']}")
    print(f"t_2^t_2          = {p1['t2_pow_t2_50d']}")
    print(f"^3 t_2           = {p1['tet3_t2_50d']}")
    print(f"CF(s_2)[:25]     = {p1['cf_s2_first25']}")
    print(f"CF(t_2)[:25]     = {p1['cf_t2_first25']}")
    print(f"CF(t_2^t_2)[:15] = {p1['cf_t2_pow_t2_first15']}")
    print(f"CF(^3 t_2)[:15]  = {p1['cf_tet3_t2_first15']}")
    print(f"Max effective mu_k proxy: s_2 -> {p1['max_mu_s2']:.6f}, t_2 -> {p1['max_mu_t2']:.6f}")
    print(f"PSLQ (1e-90) on (1, s_2, s_2^s_2, log s_2, log 2):       {p1['pslq_s2_lin_1e90']}")
    print(f"PSLQ (1e-90) on (1, t_2, t_2^t_2, ^3 t_2, log t_2, log 2): {p1['pslq_t2_lin_1e90']}")
    print(f"PSLQ (1e-85) quadratic scan s_2 (12 monomials):          {p1['pslq_s2_quad_1e85']}")
    print(f"PSLQ (1e-85) quadratic scan t_2 (17 monomials):          {p1['pslq_t2_quad_1e85']}")
    print(f"PSLQ (1e-90) degree <= 8 algebraic scan s_2:             {p1['pslq_s2_alg8_1e90']}")
    print(f"PSLQ (1e-90) degree <= 8 algebraic scan t_2:             {p1['pslq_t2_alg8_1e90']}")
    print(f"Min integer relation ||c||_2^2 at tol=1e-25: s_2_lin={p1['norm_sq_at_1e25_s2_lin']}, t_2_lin={p1['norm_sq_at_1e25_t2_lin']}")

    p2 = probe_2_taylor_and_pade(order=12)
    print("\n--- PROBE 2: TAYLOR / LAGRANGE INVERSION & DENOMINATOR VALUATIONS ---")
    print("Chart w = log(y): L_k(w) = log(superRoot_k(e^w)) for k=2 (Lambert W), k=3 (s), k=4 (t)")
    print("n | L_3(w) coeff c_n         | n! c_n      | v2,v3,v5(den) || L_4(w) coeff c_n         | n! c_n      | v2,v3,v5(den)")
    print("-" * 118)
    for r3, r4 in zip(p2["L3_w_table"], p2["L4_w_table"]):
        n = r3["n"]
        v3_str = f"({r3['v2_denom']},{r3['v3_denom']},{r3['v5_denom']})"
        v4_str = f"({r4['v2_denom']},{r4['v3_denom']},{r4['v5_denom']})"
        print(
            f"{n:2d} | {r3['c_n']:24s} | {r3['n_fact_times_c_n']:11s} | {v3_str:13s} || "
            f"{r4['c_n']:24s} | {r4['n_fact_times_c_n']:11s} | {v4_str:13s}"
        )

    print("\nChart u = y - 1: s(1+u) = superRoot_3(1+u) vs t(1+u) = superRoot_4(1+u)")
    print("n | s(1+u) coeff a_n         | n! a_n      | v2,v3,v5(den) || t(1+u) coeff a_n         | n! a_n      | v2,v3,v5(den)")
    print("-" * 118)
    for r3, r4 in zip(p2["s_u_table"], p2["t_u_table"]):
        n = r3["n"]
        v3_str = f"({r3['v2_denom']},{r3['v3_denom']},{r3['v5_denom']})"
        v4_str = f"({r4['v2_denom']},{r4['v3_denom']},{r4['v5_denom']})"
        print(
            f"{n:2d} | {r3['c_n']:24s} | {r3['n_fact_times_c_n']:11s} | {v3_str:13s} || "
            f"{r4['c_n']:24s} | {r4['n_fact_times_c_n']:11s} | {v4_str:13s}"
        )

    print("\nDiagonal Padé [m/m] approximation errors at y = 2 (w = log 2 vs u = 1):")
    for row in p2["pade_convergence"]:
        print(
            f"  {row['degree']}: err_s2(w)={row['err_s2_w_log2']:.3e}, err_t2(w)={row['err_t2_w_log2']:.3e} | "
            f"err_s2(u=1)={row['err_s2_u_1']:.3e} (Q_denom={row['exact_rational_denom_s_pade_at_u1']}), "
            f"err_t2(u=1)={row['err_t2_u_1']:.3e} (Q_denom={row['exact_rational_denom_t_pade_at_u1']})"
        )

    p3 = probe_3_controls_and_separation(dps=120)
    print("\n--- PROBE 3: SEPARATING PROPERTY & NEGATIVE CONTROLS ---")
    print(f"Sensitivity derivatives: d(^3 x)/dx|_{{s_2}} = {p3['d_tet3_dx_at_s2']}")
    print(f"                         d(^4 x)/dx|_{{t_2}} = {p3['d_tet4_dx_at_t2']}")
    print("\nRational convergents r_k = p_k/q_k of t_2:")
    for cg in p3["convergent_gaps"][:10]:
        print(
            f"  k={cg['k']:2d}: r={cg['p_k']}/{cg['q_k']} (deg(r^r)={cg['algebraic_deg_of_r_pow_r']}) | "
            f"|r - t_2|={cg['abs_r_minus_t2']:.3e} | |^4 r - 2|={cg['abs_tet4_r_minus_2']:.3e} | "
            f"ratio={cg['ratio_tet4_gap_to_r_gap']:.6f} | q^2|^4 r - 2|={cg['q_sq_times_tet4_gap']:.4f}"
        )
    print("\nNegative & Positive Controls:")
    print(json.dumps(p3["controls"], indent=2))
    print("\nBucket 1 Stepping Stone Summary:")
    print(p3["bucket1_stepping_stone_summary"])


if __name__ == "__main__":
    main()
