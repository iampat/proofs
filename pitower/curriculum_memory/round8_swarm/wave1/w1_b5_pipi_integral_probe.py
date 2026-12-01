"""Round 8 Wave 1 micro-worker w1_b5_pipi_integral_probe.

Track B: pi_pow_pi_irrational, Niche N3_integral_functional.
High-variance lateral search at 80+ digits in mpmath for explicit integral,
contour, Mellin, or Sophomore's-dream linear-form families targeting
pi^pi notin Q (or pi*log(pi) - log(a/b) != 0).

Constructions tested:
  (A) Beukers/Hermite-Pade exponential integral:
        I_n^(A)(alpha) = int_0^1 (x^n (1-x)^n / n!) * alpha^(alpha*x) dx
      and direct x^x Beukers kernel:
        J_n^(A)(alpha) = int_0^1 x^n (1-x)^n * (alpha*x)^(alpha*x) dx
  (B) Mellin-Laguerre / Laplace-Hankel family:
        I_n^(B1)(alpha) = int_0^infty ((e^-t - e^(-alpha*t))/t) * L_n(t) dt
                        = int_1^alpha ((u-1)^n / u^(n+1)) du
      and Mellin-Barnes essential-singularity integral:
        I_n^(B2)(alpha) = int_0^1 x^n (1-x)^n * exp(-alpha / x) dx
  (C) Sophomore's-dream deformations shifted to [0, alpha] / [1, alpha]:
        I_n^(C1)(alpha) = int_0^1 x^n (1-x)^n * (alpha*x)^(-alpha*x) dx
        I_n^(C2)(alpha) = int_1^alpha (x-1)^n (alpha-x)^n * x^(-x) dx

Negative controls:
  - alpha = 2       (2^2 = 4 in Z)
  - alpha = r_0     (r_0^r_0 = 36 in Z, r_0 ~ 3.128674...)
"""

from __future__ import annotations

import math
import mpmath as mp

# Use 100 working dps so 80-digit outputs are free of rounding noise.
mp.mp.dps = 100
REPORT_DPS = 80


def fmt80(val: mp.mpf) -> str:
    return mp.nstr(val, REPORT_DPS)


def find_r0() -> mp.mpf:
    """Unique positive real root of r^r = 36."""
    return mp.findroot(lambda r: r * mp.log(r) - mp.log(36), mp.mpf("3.13"))


def lcm_upto(n: int) -> int:
    res = 1
    for k in range(1, n + 1):
        res = math.lcm(res, k)
    return res


# ---------------------------------------------------------------------------
# Construction A: Beukers / Hermite-Pade Exponential & x^x Kernel Integrals
# ---------------------------------------------------------------------------

def const_a1_exact_and_quad(alpha: mp.mpf, n: int, check_quad: bool = False):
    """I_n^(A1)(alpha) = int_0^1 (x^n(1-x)^n / n!) * alpha^(alpha*x) dx.

    Exact integration by parts gives:
      I_n^(A1)(alpha) = (P_n(z) * alpha^alpha - Q_n(z)) / z^(2n+1),  z = alpha*log(alpha)
    where
      P_n(z) = sum_{k=0}^n (-1)^(n-k) * ((2n-k)! / (k!(n-k)!)) * z^k
      Q_n(z) = (-1)^n * sum_{k=0}^n ((2n-k)! / (k!(n-k)!)) * z^k
    """
    z = alpha * mp.log(alpha)
    p_val = mp.mpf(0)
    q_val = mp.mpf(0)
    max_coeff = 0
    for k in range(n + 1):
        c = math.factorial(2 * n - k) // (math.factorial(k) * math.factorial(n - k))
        if c > max_coeff:
            max_coeff = c
        zk = z ** k
        sign_p = -1 if ((n - k) % 2 == 1) else 1
        p_val += sign_p * c * zk
        q_val += c * zk
    if n % 2 == 1:
        q_val = -q_val

    val_exact = (p_val * (alpha ** alpha) - q_val) / (z ** (2 * n + 1))

    quad_err = None
    if check_quad:
        inv_nfact = mp.mpf(1) / mp.factorial(n)
        val_quad = mp.quad(
            lambda x: inv_nfact * (x * (1 - x)) ** n * mp.exp(z * x),
            [0, 1],
        )
        quad_err = abs(val_exact - val_quad)

    # Margin: if one treated P_n(z) and Q_n(z) as the linear-form coefficients
    # in |P_n(z) * alpha^alpha - Q_n(z)| = |I_n * z^(2n+1)|:
    # upper = |P_n(z)| (or max(|P_n(z)|, |Q_n(z)|)), lower = 1 / |I_n * z^(2n+1)|
    # Equivalently, log|remainder| + log|P_n(z)| = log|I_n * z^(2n+1)| + log|P_n(z)|.
    # For a rational-approximation margin < 0 we need |coeff| * |remainder| < 1.
    rem = abs(p_val * (alpha ** alpha) - q_val)
    log_upper = mp.log(abs(p_val))
    log_lower_inv = mp.log(rem)  # log|P_n*alpha^alpha - Q_n|
    margin = log_upper + log_lower_inv  # need < 0 for Diophantine power
    return val_exact, p_val, q_val, max_coeff, margin, quad_err


def const_a2_xx_kernel(alpha: mp.mpf, n: int) -> mp.mpf:
    """J_n^(A2)(alpha) = int_0^1 x^n (1-x)^n * (alpha*x)^(alpha*x) dx."""
    return mp.quad(
        lambda x: (x * (1 - x)) ** n * mp.exp(alpha * x * mp.log(alpha * x)) if x > 0 else mp.mpf(0),
        [0, 1],
    )


# ---------------------------------------------------------------------------
# Construction B: Mellin-Laguerre & Mellin-Barnes Integrals
# ---------------------------------------------------------------------------

def laguerre_eval(n: int, t: mp.mpf) -> mp.mpf:
    """Evaluate L_n(t) stably via 3-term recurrence."""
    if n == 0:
        return mp.mpf(1)
    if n == 1:
        return 1 - t
    l_prev, l_curr = mp.mpf(1), 1 - t
    for k in range(1, n):
        l_next = ((2 * k + 1 - t) * l_curr - k * l_prev) / (k + 1)
        l_prev, l_curr = l_curr, l_next
    return l_curr


def const_b1_mellin_laguerre(alpha: mp.mpf, n: int, check_quad: bool = False):
    """I_n^(B1)(alpha) = int_0^infty ((e^-t - e^(-alpha*t))/t) * L_n(t) dt
                       = int_1^alpha ((u-1)^n / u^(n+1)) du
                       = log(alpha) - H_n + sum_{k=1}^n C(n,k)*(-1)^(k-1)/(k * alpha^k).
    """
    val_int = mp.quad(lambda u: ((u - 1) ** n) / (u ** (n + 1)), [1, alpha])

    hn = sum(mp.mpf(1) / k for k in range(1, n + 1))
    poly_inv_alpha = mp.mpf(0)
    for k in range(1, n + 1):
        term = mp.mpf(math.comb(n, k)) * ((-1) ** (k - 1)) / (k * (alpha ** k))
        poly_inv_alpha += term
    val_series = mp.log(alpha) - hn + poly_inv_alpha

    quad_err = None
    if check_quad:
        # e^(-300) ~ 5e-131 << 1e-100
        val_laplace = mp.quad(
            lambda t: ((mp.exp(-t) - mp.exp(-alpha * t)) / t) * laguerre_eval(n, t)
            if t > 0
            else (alpha - 1),
            [0, 300],
        )
        quad_err = abs(val_int - val_laplace)

    # Clear denominator D_n = lcm(1..n) and alpha^n:
    # D_n * alpha^n * I_n^(B1) = D_n * alpha^n * log(alpha) + (integer-coeff poly in alpha)
    dn = lcm_upto(n)
    log_denom = mp.log(dn) + n * mp.log(alpha)
    log_rem = mp.log(abs(val_int))
    margin = log_denom + log_rem  # need < 0 to beat D_n * alpha^n
    return val_int, abs(val_int - val_series), dn, margin, quad_err


def const_b2_mellin_barnes(alpha: mp.mpf, n: int) -> mp.mpf:
    """I_n^(B2)(alpha) = int_0^1 x^n (1-x)^n * exp(-alpha / x) dx."""
    return mp.quad(
        lambda x: (x * (1 - x)) ** n * mp.exp(-alpha / x) if x > 0 else mp.mpf(0),
        [0, 1],
    )


# ---------------------------------------------------------------------------
# Construction C: Sophomore's-Dream Deformations
# ---------------------------------------------------------------------------

def const_c1_sophomore_scaled(alpha: mp.mpf, n: int) -> mp.mpf:
    """I_n^(C1)(alpha) = int_0^1 x^n (1-x)^n * (alpha*x)^(-alpha*x) dx."""
    return mp.quad(
        lambda x: (x * (1 - x)) ** n * mp.exp(-alpha * x * mp.log(alpha * x)) if x > 0 else mp.mpf(0),
        [0, 1],
    )


def const_c2_sophomore_shifted(alpha: mp.mpf, n: int) -> mp.mpf:
    """I_n^(C2)(alpha) = int_1^alpha (x-1)^n (alpha-x)^n * x^(-x) dx."""
    return mp.quad(
        lambda x: ((x - 1) * (alpha - x)) ** n * mp.exp(-x * mp.log(x)),
        [1, alpha],
    )


def test_pslq_basis(val: mp.mpf, alpha: mp.mpf, label: str) -> str:
    """Test whether val lies in Q-span of linearly independent basis for alpha."""
    if alpha == 2:
        basis = [mp.mpf(1), mp.log(2), val]
        names = ["1", "log(2)", "val"]
    elif abs(alpha ** alpha - 36) < mp.mpf("1e-50"):
        basis = [mp.mpf(1), alpha, mp.log(alpha), val]
        names = ["1", "r0", "log(r0)", "val"]
    else:
        basis = [
            mp.mpf(1),
            alpha,
            mp.log(alpha),
            alpha ** alpha,
            alpha * mp.log(alpha),
            val,
        ]
        names = ["1", "pi", "log(pi)", "pi^pi", "pi*log(pi)", "val"]
    rel = mp.pslq(basis, tol=1e-60, maxcoeff=10**8, maxsteps=2000)
    if rel is None or rel[-1] == 0:
        return f"PSLQ({label}, basis={names[:-1]}): NO relation involving val (maxcoeff<=1e8)"
    return f"PSLQ({label}, basis={names}): FOUND relation {rel}"


def main() -> None:
    r0 = find_r0()
    targets = [
        ("pi", mp.pi),
        ("2 (control: 2^2=4)", mp.mpf(2)),
        ("r0 (decoy: r0^r0=36)", r0),
    ]

    print("=" * 80)
    print("ROUND 8 WAVE 1: w1_b5_pipi_integral_probe (80-digit mpmath probe)")
    print("=" * 80)
    print(f"pi      = {fmt80(mp.pi)}")
    print(f"pi^pi   = {fmt80(mp.pi ** mp.pi)}")
    print(f"r0      = {fmt80(r0)}")
    print(f"r0^r0   = {fmt80(r0 ** r0)}")
    print()

    # -----------------------------------------------------------------------
    # (A1) Beukers / Hermite-Pade Exponential Integral
    # -----------------------------------------------------------------------
    print("-" * 80)
    print("CONSTRUCTION A1: I_n^(A1)(alpha) = int_0^1 (x^n(1-x)^n/n!) * alpha^(alpha*x) dx")
    print("  Exact form: (P_n(z)*alpha^alpha - Q_n(z)) / z^(2n+1), z = alpha*log(alpha)")
    print("-" * 80)
    for name, alpha in targets:
        print(f"\nTarget: {name}")
        for n in [1, 5, 10, 20, 30]:
            val, p_val, q_val, max_c, margin, qerr = const_a1_exact_and_quad(
                alpha, n, check_quad=(n in [1, 5])
            )
            qerr_str = f", quad_err={mp.nstr(qerr, 6)}" if qerr is not None else ""
            if n in [1, 20]:
                print(f"  n={n:2d}: I_n = {fmt80(val)}")
            print(
                f"  n={n:2d}: log|I_n|={mp.nstr(mp.log(abs(val)), 8)}, "
                f"log|P_n|={mp.nstr(mp.log(abs(p_val)), 8)}, "
                f"log|P_n*a^a - Q_n|={mp.nstr(mp.log(abs(p_val*(alpha**alpha)-q_val)), 8)}, "
                f"margin(log|P_n|+log|rem|)={mp.nstr(margin, 8)}{qerr_str}"
            )
        # Note on A1: P_n(z), Q_n(z) are polynomials in z = alpha*log(alpha), NOT rationals!
        # Even for alpha=2, z = 2*log(2) is transcendental.

    # -----------------------------------------------------------------------
    # (A2) Direct x^x Beukers Kernel
    # -----------------------------------------------------------------------
    print("\n" + "-" * 80)
    print("CONSTRUCTION A2: J_n^(A2)(alpha) = int_0^1 x^n(1-x)^n * (alpha*x)^(alpha*x) dx")
    print("-" * 80)
    for name, alpha in targets:
        print(f"\nTarget: {name}")
        vals = []
        for n in [1, 5, 10, 15, 20]:
            val = const_a2_xx_kernel(alpha, n)
            vals.append((n, val))
            if n in [1, 15]:
                print(f"  n={n:2d}: J_n = {fmt80(val)}")
            print(f"  n={n:2d}: log|J_n| = {mp.nstr(mp.log(abs(val)), 8)}")
        print("  " + test_pslq_basis(vals[0][1], alpha, f"A2(n=1, {name.split()[0]})"))

    # -----------------------------------------------------------------------
    # (B1) Mellin-Laguerre / Frullani Integral
    # -----------------------------------------------------------------------
    print("\n" + "-" * 80)
    print("CONSTRUCTION B1: I_n^(B1)(alpha) = int_0^inf ((e^-t - e^(-alpha*t))/t)*L_n(t) dt")
    print("  Exact form: int_1^alpha ((u-1)^n / u^(n+1)) du = log(alpha) - H_n + poly(1/alpha)")
    print("-" * 80)
    for name, alpha in targets:
        print(f"\nTarget: {name}")
        for n in [1, 5, 10, 20, 40]:
            val, serr, dn, margin, qerr = const_b1_mellin_laguerre(
                alpha, n, check_quad=(n in [1, 5])
            )
            qerr_str = f", laplace_err={mp.nstr(qerr, 6)}" if qerr is not None else ""
            if n in [1, 20]:
                print(f"  n={n:2d}: I_n = {fmt80(val)}")
            print(
                f"  n={n:2d}: log|I_n|={mp.nstr(mp.log(abs(val)), 8)}, "
                f"log(lcm*a^n)={mp.nstr(mp.log(dn) + n*mp.log(alpha), 8)}, "
                f"margin={mp.nstr(margin, 8)}, series_err={mp.nstr(serr, 6)}{qerr_str}"
            )

    # -----------------------------------------------------------------------
    # (B2) Mellin-Barnes Essential-Singularity Integral
    # -----------------------------------------------------------------------
    print("\n" + "-" * 80)
    print("CONSTRUCTION B2: I_n^(B2)(alpha) = int_0^1 x^n(1-x)^n * exp(-alpha/x) dx")
    print("-" * 80)
    for name, alpha in targets:
        print(f"\nTarget: {name}")
        vals = []
        for n in [1, 5, 10, 15, 20]:
            val = const_b2_mellin_barnes(alpha, n)
            vals.append((n, val))
            if n in [1, 15]:
                print(f"  n={n:2d}: I_n = {fmt80(val)}")
            print(f"  n={n:2d}: log|I_n| = {mp.nstr(mp.log(abs(val)), 8)}")
        print("  " + test_pslq_basis(vals[0][1], alpha, f"B2(n=1, {name.split()[0]})"))

    # -----------------------------------------------------------------------
    # (C1 & C2) Sophomore's-Dream Deformations
    # -----------------------------------------------------------------------
    print("\n" + "-" * 80)
    print("CONSTRUCTION C1: I_n^(C1)(alpha) = int_0^1 x^n(1-x)^n * (alpha*x)^(-alpha*x) dx")
    print("-" * 80)
    for name, alpha in targets:
        print(f"\nTarget: {name}")
        vals = []
        for n in [1, 5, 10, 15, 20]:
            val = const_c1_sophomore_scaled(alpha, n)
            vals.append((n, val))
            if n in [1, 15]:
                print(f"  n={n:2d}: I_n = {fmt80(val)}")
            print(f"  n={n:2d}: log|I_n| = {mp.nstr(mp.log(abs(val)), 8)}")
        print("  " + test_pslq_basis(vals[0][1], alpha, f"C1(n=1, {name.split()[0]})"))

    print("\n" + "-" * 80)
    print("CONSTRUCTION C2: I_n^(C2)(alpha) = int_1^alpha (x-1)^n(alpha-x)^n * x^(-x) dx")
    print("-" * 80)
    for name, alpha in targets:
        print(f"\nTarget: {name}")
        vals = []
        for n in [1, 5, 10, 15]:
            val = const_c2_sophomore_shifted(alpha, n)
            vals.append((n, val))
            if n in [1, 10]:
                print(f"  n={n:2d}: I_n = {fmt80(val)}")
            print(f"  n={n:2d}: log|I_n| = {mp.nstr(mp.log(abs(val)), 8)}")
        print("  " + test_pslq_basis(vals[0][1], alpha, f"C2(n=1, {name.split()[0]})"))


if __name__ == "__main__":
    main()
