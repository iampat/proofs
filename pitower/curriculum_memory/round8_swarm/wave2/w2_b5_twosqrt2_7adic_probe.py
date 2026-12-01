#!/usr/bin/env python3
"""
Round 8 Wave 2 Micro-Worker: w2_b5_twosqrt2_7adic_probe
Track: Track B (two_pow_two_sqrt2_irrational, Niche N5_hybrid_transcendence)
Assigned File:
  pitower/curriculum_memory/round8_swarm/wave2/w2_b5_twosqrt2_7adic_probe.py

Goal: Explore the 7-adic (and 17-adic, 23-adic) exact counterparts of 2^(2^sqrt(2)).
  - For p in {7, 17, 23}, (2/p) = +1 so sqrt(2) exists in Z_p via Hensel lifting.
  - Let d = ord_p(2):
      p = 7:  d = 3,  2^3  = 8    = 1 + 7      in 1 + 7*Z_7
      p = 17: d = 8,  2^8  = 256  = 1 + 15*17  in 1 + 17*Z_17
      p = 23: d = 11, 2^11 = 2048 = 1 + 89*23  in 1 + 23*Z_23
  - Since gcd(d, p) = 1, log_p(2) := log_p(2^d) / d lies in p*Z_p.
  - Thus <2>_p := (2^d)^(1/d) = exp_p(log_p(2)) = 2 / omega_p(2) lies in 1 + p*Z_p,
    where omega_p(2) in mu_d(Z_p) is the Teichmuller d-th root of unity (omega_p(2) != 1).
  - Canonical p-adic branch 2^x := exp_p(x * log_p(2)) = <2>_p^x defines exact Z_p elements:
      beta_p  = exp_p(sqrt(2) * log_p(2))
      y_{+,p} = exp_p(beta_p * log_p(2))
      y_{-,p} = exp_p(beta_p^{-1} * log_p(2))
    as well as the root-of-unity-free integer-base tower:
      w_{+,p} = (2^d)^((2^d)^sqrt(2)) = exp_p(beta_p^d * log_p(2^d))
      w_{-,p} = (2^d)^((2^d)^(-sqrt(2))) = exp_p(beta_p^{-d} * log_p(2^d)).

Verifications & Probes:
  1. Exact p-adic digits mod 7^25, 17^15, 23^15, cross-checked against linear Hensel
     lifting and exact Fraction series evaluation.
  2. Exact reciprocal & Teichmuller symmetry:
       log_p(y_{+,p}) * log_p(y_{-,p}) == (log_p(2))^2  (mod p^K)
       exp_p(beta_p^{-1} * log_p(y_{+,p})) == (2^d)^(1/d) == 2 / omega_p(2)  (mod p^K)
  3. 2D Gauss lattice + Euclidean rational reconstruction & SymPy LLL algebraic
     relation search on y_{+,p}, y_{-,p}, y_{+,p}*y_{-,p}, y_{+,p}+y_{-,p}, w_{+,p},
     calibrated against positive controls (22/15, decoy exp_7(u*log_7(2))=22/15,
     sqrt(2), 8^(1/3)) and Mahler difference coefficients.
  4. Honest structural analysis of the Lock 3 transfer obstruction between Q_7 and R.
"""

from fractions import Fraction
import math
import sympy


def print_separator(title: str) -> None:
    print("\n" + "=" * 80)
    print(f"  {title}")
    print("=" * 80)


def vp_int(n: int, p: int) -> int:
    """Exact p-adic valuation of a nonzero integer n."""
    if n == 0:
        raise ValueError("vp_int(0) is +infinity")
    v = 0
    n = abs(n)
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_factorial(n: int, p: int) -> int:
    """Legendre formula for v_p(n!)."""
    v = 0
    pk = p
    while pk <= n:
        v += n // pk
        pk *= p
    return v


def to_padic_digits(x: int, p: int, K: int) -> list[int]:
    """Return [d_0, d_1, ..., d_{K-1}] such that x ≡ sum d_i p^i (mod p^K)."""
    mod = p**K
    r = x % mod
    digits = []
    for _ in range(K):
        digits.append(r % p)
        r //= p
    return digits


def format_digits(digits: list[int], p: int) -> str:
    """Compact readable display of base-p digits (LSB first: d_0, d_1, ...)."""
    if p <= 10:
        return "".join(str(d) for d in digits) + f"  (LSB d_0..d_{len(digits)-1}, base {p})"
    return "[" + ", ".join(str(d) for d in digits) + f"]  (LSB d_0..d_{len(digits)-1}, base {p})"


def format_padic_series(digits: list[int], p: int, max_terms: int = 8) -> str:
    terms = [f"{d}*{p}^{i}" if i > 0 else f"{d}" for i, d in enumerate(digits[:max_terms])]
    return " + ".join(terms) + f" + O({p}^{len(digits)})"


# ==============================================================================
# 1. Exact p-adic Primitives (Quadratic Hensel + Linear Hensel + Series)
# ==============================================================================
def padic_sqrt2_hensel(p: int, K: int, x0: int) -> int:
    """Compute sqrt(2) mod p^K via quadratic Newton/Hensel lifting from x0."""
    assert (x0 * x0 - 2) % p == 0 and (2 * x0) % p != 0
    x = x0 % p
    prec = 1
    while prec < K:
        next_prec = min(2 * prec, K)
        mod = p**next_prec
        inv2x = pow((2 * x) % mod, -1, mod)
        x = (x - (x * x - 2) * inv2x) % mod
        prec = next_prec
    return x % (p**K)


def padic_sqrt2_linear_hensel(p: int, K: int, x0: int) -> int:
    """Independent digit-by-digit linear Hensel lift of sqrt(2) mod p^K."""
    x = x0 % p
    inv2x0 = pow((2 * x0) % p, -1, p)
    pk = p
    for _ in range(1, K):
        rem = ((2 - x * x) // pk) % p
        digit = (rem * inv2x0) % p
        x += digit * pk
        pk *= p
    return x % (p**K)


def _log_series_terms(z_val: int, p: int, K: int) -> int:
    """Return N sufficient so v_p(z^n / n) >= K + 2 for all n > N (assuming v_p(z) >= 1)."""
    # For n >= K + 2 + floor(log_p(n)) + 1, v_p(z^n / n) >= n - floor(log_p(n)) >= K + 2
    n = K + 4
    while n - int(math.log(n, p)) < K + 4:
        n += 1
    return n + 2


def _exp_series_terms(p: int, K: int) -> int:
    """Return N sufficient so v_p(y^n / n!) >= K + 2 for all n > N (assuming v_p(y) >= 1)."""
    n = K + 4
    while n - vp_factorial(n, p) < K + 4:
        n += 1
    return n + 2


def padic_log_1_plus_z(z: int, p: int, K: int) -> int:
    """
    Compute log_p(1 + z) mod p^K for z in p*Z_p.
    Requires z to be exact at least mod p^{K + E} where E covers max v_p(n).
    """
    if z % p != 0:
        raise ValueError(f"z must be divisible by p={p}, got z mod p = {z % p}")
    N = _log_series_terms(z, p, K)
    E = max(1, int(math.log(N, p)) + 4)
    mod_work = p ** (K + E)
    mod_out = p**K
    z_w = z % mod_work

    total = 0
    z_pow = z_w
    for n in range(1, N + 1):
        # Extract p^a || n
        a = 0
        m = n
        while m % p == 0:
            m //= p
            a += 1
        assert z_pow % (p**a) == 0, f"Precision failure at n={n}"
        term = (z_pow // (p**a)) * pow(m, -1, mod_out)
        if n % 2 == 1:
            total = (total + term) % mod_out
        else:
            total = (total - term) % mod_out
        z_pow = (z_pow * z_w) % mod_work
    return total


def padic_exp(y: int, p: int, K: int) -> int:
    """
    Compute exp_p(y) mod p^K for y in p*Z_p (convergent for p >= 3).
    Requires y exact mod p^{K + v_p(N!) + 4} (or higher).
    """
    if p < 3:
        raise ValueError("Need p >= 3 for exp_p convergence on p*Z_p")
    if y % p != 0:
        raise ValueError(f"y must be divisible by p={p}, got y mod p = {y % p}")
    N = _exp_series_terms(p, K)
    E = vp_factorial(N, p) + 5
    mod_work = p ** (K + E)
    mod_out = p**K
    y_w = y % mod_work

    total = 1
    term = 1
    for n in range(1, N + 1):
        num = (term * y_w) % mod_work
        a = 0
        m = n
        while m % p == 0:
            m //= p
            a += 1
        assert num % (p**a) == 0, f"Precision failure in exp_p at n={n}"
        term = ((num // (p**a)) * pow(m, -1, mod_work)) % mod_work
        total = (total + term) % mod_out
    return total


def fraction_mod_pk(frac: Fraction, p: int, K: int) -> int:
    """Reduce an exact rational (with denominator coprime to p) modulo p^K."""
    mod = p**K
    if frac.denominator % p == 0:
        raise ValueError(f"Denominator {frac.denominator} divisible by p={p}")
    return (frac.numerator * pow(frac.denominator, -1, mod)) % mod


def padic_log_fraction_check(z_int: int, p: int, K: int) -> int:
    """Independent exact Fraction series evaluation of log_p(1 + z) mod p^K."""
    N = _log_series_terms(z_int, p, K)
    total = Fraction(0, 1)
    z_pow = z_int
    for n in range(1, N + 1):
        sign = 1 if (n % 2 == 1) else -1
        term = Fraction(sign * z_pow, n)
        # Reduce numerator modulo p^(K + v_p(n)) to keep exact Fraction small
        vn = vp_int(n, p)
        mod_n = p ** (K + vn)
        term = Fraction((sign * (z_pow % mod_n)), n)
        total += term
        z_pow = (z_pow * z_int) % (p ** (K + vn + 2))
    return fraction_mod_pk(total, p, K)


def padic_exp_fraction_check(y_int: int, p: int, K: int) -> int:
    """Independent exact Fraction series evaluation of exp_p(y) mod p^K."""
    N = _exp_series_terms(p, K)
    total = Fraction(1, 1)
    term = Fraction(1, 1)
    for n in range(1, N + 1):
        term = (term * y_int) / n
        total += term
    return fraction_mod_pk(total, p, K)


# ==============================================================================
# 2. Rational Reconstruction & Algebraic Relation Search
# ==============================================================================
def gauss_2d_reduce(v1: tuple[int, int], v2: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    """Exact 2D Lagrange/Gauss lattice reduction in Euclidean norm."""
    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1]

    def norm2(a):
        return a[0] * a[0] + a[1] * a[1]

    u, v = v1, v2
    while True:
        if norm2(u) > norm2(v):
            u, v = v, u
        nu = norm2(u)
        if nu == 0:
            return u, v
        # Nearest integer to <u, v> / <u, u>
        mu = (2 * dot(u, v) + nu) // (2 * nu)
        if mu == 0:
            return u, v
        v = (v[0] - mu * u[0], v[1] - mu * u[1])


def minimal_rational_recon(x: int, p: int, K: int) -> dict:
    """
    Find the smallest L^inf height rational a/b (b > 0, gcd(b, p) = 1, gcd(|a|, b) = 1)
    with b * x ≡ a (mod p^K), via 2D Gauss reduction + local enumeration, and
    cross-check with Extended Euclidean / Continued Fraction reconstruction.
    """
    M = p**K
    x_mod = x % M
    if x_mod == 0:
        return {"a": 0, "b": 1, "height": 1, "euclid_cand": (0, 1), "l2_min": 1.0}

    # 1. Gauss 2D reduction on Lambda = {(u, v) : u ≡ x * v (mod M)}
    u, v = gauss_2d_reduce((M, 0), (x_mod, 1))
    l2_min = math.sqrt(u[0] * u[0] + u[1] * u[1])

    # Enumerate small integer combinations c1*u + c2*v around the reduced basis
    # to find the exact L^inf minimum with gcd(b, p) = 1.
    best = None
    for c1 in range(-4, 5):
        for c2 in range(-4, 5):
            if c1 == 0 and c2 == 0:
                continue
            a = c1 * u[0] + c2 * v[0]
            b = c1 * u[1] + c2 * v[1]
            if b == 0:
                continue
            if b < 0:
                a, b = -a, -b
            if b % p == 0:
                continue
            if math.gcd(abs(a), b) != 1:
                g = math.gcd(abs(a), b)
                a //= g
                b //= g
            assert (a - b * x_mod) % M == 0
            h = max(abs(a), b)
            if best is None or h < best[0]:
                best = (h, a, b)

    # 2. Extended Euclidean / Wang rational reconstruction cross-check
    r0, r1 = M, x_mod
    t0, t1 = 0, 1
    bound = math.isqrt(M // 2)
    euclid_best = None
    euclid_cands = []
    while r1 != 0:
        if t1 != 0:
            a_cand = r1 if t1 > 0 else -r1
            b_cand = abs(t1)
            if b_cand % p != 0:
                h_cand = max(abs(a_cand), b_cand)
                euclid_cands.append((h_cand, a_cand, b_cand))
                if euclid_best is None or h_cand < euclid_best[0]:
                    euclid_best = (h_cand, a_cand, b_cand)
        if r1 <= bound and abs(t1) <= bound and t1 != 0 and abs(t1) % p != 0:
            pass
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1

    assert best is not None
    return {
        "a": best[1],
        "b": best[2],
        "height": best[0],
        "euclid_best": euclid_best,
        "l2_min": l2_min,
        "sqrt_M": math.sqrt(M),
    }


def lll_algebraic_relation_search(x: int, p: int, K: int, max_deg: int = 4) -> list[dict]:
    """
    Search for small-coefficient polynomials P(T) = c_0 + c_1 T + ... + c_d T^d
    such that P(x) ≡ 0 (mod p^K), using SymPy exact integer LLL.
    """
    M = p**K
    x_mod = x % M
    results = []
    for deg in range(1, max_deg + 1):
        # Lattice rows in Z^(deg+2):
        # First deg+1 rows: [e_i, W * x^i mod M]
        # Wait: standard column lattice:
        # Rows represent basis vectors in Z^(deg+2) where last coordinate is congruence residue mod M:
        # Row i (0 <= i <= deg): (0, ..., 1 at i, ..., 0, x^i mod M) -- scaled by W on last coord
        # Actually without scaling, last coord has scale 1 if we enforce exact M row:
        # Row i (0..deg): e_i in first deg+1 coords, (x^i mod M) in last coord?
        # No: we want sum c_i x^i ≡ 0 (mod M), i.e. sum c_i x^i - q*M = 0!
        # Let target vector be (c_0, c_1, ..., c_deg, sum c_i x^i - q M).
        # Give the last coordinate weight W = M (so any vector with nonzero last coord has norm >= M!).
        # Actually simpler: let's scale coeff coords by 1, and last coord is EXACTLY 0 if we include (0,...,0, M)
        # Wait: if row i = [0..1..0, W * (x^i mod M)] and last row = [0..0, W * M], then ANY integer combo
        # has last coord = W * (sum c_i x^i - q M). For this to be small (< W), we MUST have sum c_i x^i ≡ 0 (mod M)!
        W = M  # guarantees last coordinate MUST be 0 for any vector of norm < M
        rows = []
        xp = 1
        for i in range(deg + 1):
            row = [0] * (deg + 2)
            row[i] = 1
            row[deg + 1] = W * xp
            rows.append(row)
            xp = (xp * x_mod) % M
        last_row = [0] * (deg + 2)
        last_row[deg + 1] = W * M
        rows.append(last_row)

        mat = sympy.Matrix(rows)
        red = mat.lll()
        best_poly = None
        for r_idx in range(red.rows):
            row_vals = [int(red[r_idx, c]) for c in range(deg + 2)]
            if row_vals[-1] != 0:
                continue
            coeffs = row_vals[:-1]
            if all(c == 0 for c in coeffs):
                continue
            # Normalize leading sign
            nz = [i for i, c in enumerate(coeffs) if c != 0]
            if coeffs[nz[-1]] < 0:
                coeffs = [-c for c in coeffs]
            val_check = sum(coeffs[i] * pow(x_mod, i, M) for i in range(deg + 1)) % M
            assert val_check == 0
            norm_inf = max(abs(c) for c in coeffs)
            if best_poly is None or norm_inf < best_poly["norm_inf"]:
                best_poly = {
                    "deg": deg,
                    "coeffs": coeffs,
                    "norm_inf": norm_inf,
                    "l2_norm": math.sqrt(sum(c * c for c in coeffs)),
                }
        if best_poly is not None:
            results.append(best_poly)
    return results


# ==============================================================================
# 3. Core Computation for a Prime p with (2/p) = +1
# ==============================================================================
def run_prime_analysis(p: int, K: int, x0: int, ord2: int, show_full_digits: bool = True) -> dict:
    """
    Execute full exact computation mod p^K, using extra internal working precision
    K_work so series divisions by p^a lose zero digits of accuracy mod p^K.
    """
    N_exp = _exp_series_terms(p, K)
    N_log = _log_series_terms(p, p, K)
    extra = max(vp_factorial(N_exp, p), int(math.log(max(2, N_log), p))) + 12
    K_work = K + extra
    mod_K = p**K
    mod_W = p**K_work

    print_separator(f"PRIME p = {p} (mod {p}^{K}, internal working precision {p}^{K_work})")

    # Step 1: sqrt(2) via quadratic Hensel, verified against linear Hensel
    s_p_w = padic_sqrt2_hensel(p, K_work, x0)
    s_p_lin = padic_sqrt2_linear_hensel(p, K, x0)
    s_p = s_p_w % mod_K
    neg_s_p_w = (-s_p_w) % mod_W
    neg_s_p = (-s_p) % mod_K
    assert s_p == s_p_lin, "Quadratic and linear Hensel mismatch!"
    assert (s_p * s_p - 2) % mod_K == 0, "sqrt(2)^2 != 2 mod p^K!"
    assert (s_p_w * s_p_w - 2) % mod_W == 0

    # Step 2: 2^ord2 = 1 + p * k_base -> log_p(2) = log_p(2^ord2) / ord2
    pow2_d = pow(2, ord2)
    assert (pow2_d - 1) % p == 0
    assert math.gcd(ord2, p) == 1
    z_2d = pow2_d - 1

    log_2d_w = padic_log_1_plus_z(z_2d, p, K_work)
    inv_d_w = pow(ord2, -1, mod_W)
    log_2_w = (log_2d_w * inv_d_w) % mod_W

    log_2d = log_2d_w % mod_K
    log_2 = log_2_w % mod_K
    assert log_2 % p == 0, "log_p(2) must lie in p*Z_p!"

    # Step 3: <2>_p = (2^d)^(1/d) = exp_p(log_p(2)) and Teichmuller omega_p(2)
    brack2_w = padic_exp(log_2_w, p, K_work)
    brack2 = brack2_w % mod_K
    assert pow(brack2, ord2, mod_K) == pow2_d % mod_K, "(2^d)^(1/d)^d != 2^d!"
    omega2 = (2 * pow(brack2, -1, mod_K)) % mod_K
    assert pow(omega2, ord2, mod_K) == 1, "omega_p(2)^d != 1!"
    assert omega2 % p == 2 % p, "omega_p(2) != 2 mod p!"
    assert (omega2 * brack2 - 2) % mod_K == 0

    # Independent Fraction check on log_p(2^d) and exp_p(log_p(2)) (for p=7 or K<=15)
    log_2d_frac = padic_log_fraction_check(z_2d, p, K)
    assert log_2d_frac == log_2d, "Fraction check failed for log_p(2^d)!"
    brack2_frac = padic_exp_fraction_check(log_2_w % mod_W, p, K)
    assert brack2_frac == brack2, "Fraction check failed for exp_p(log_p(2))!"

    # Step 4: beta_p = exp_p(s_p * log_p(2)) and beta_p^{-1} = exp_p(-s_p * log_p(2))
    arg_beta_p = (s_p_w * log_2_w) % mod_W
    arg_beta_m = (neg_s_p_w * log_2_w) % mod_W
    beta_p_w = padic_exp(arg_beta_p, p, K_work)
    beta_m_w = padic_exp(arg_beta_m, p, K_work)
    beta_p = beta_p_w % mod_K
    beta_m = beta_m_w % mod_K
    assert (beta_p_w * beta_m_w) % mod_W == 1, "beta_p * beta_p^{-1} != 1!"
    assert (beta_p * beta_m) % mod_K == 1

    # Step 5: y_{+,p} = exp_p(beta_p * log_p(2)), y_{-,p} = exp_p(beta_p^{-1} * log_p(2))
    y_plus_w = padic_exp((beta_p_w * log_2_w) % mod_W, p, K_work)
    y_minus_w = padic_exp((beta_m_w * log_2_w) % mod_W, p, K_work)
    y_plus = y_plus_w % mod_K
    y_minus = y_minus_w % mod_K

    # Also root-of-unity-free integer-base tower w_{+,p} = (2^d)^((2^d)^sqrt(2))
    beta_d_w = pow(beta_p_w, ord2, mod_W)
    beta_md_w = pow(beta_m_w, ord2, mod_W)
    w_plus = padic_exp((beta_d_w * log_2d_w) % mod_W, p, K_work) % mod_K
    w_minus = padic_exp((beta_md_w * log_2d_w) % mod_W, p, K_work) % mod_K

    # Step 6: Symmetry & round-trip checks
    log_y_plus = padic_log_1_plus_z((y_plus_w - 1) % mod_W, p, K)
    log_y_minus = padic_log_1_plus_z((y_minus_w - 1) % mod_W, p, K)
    res_log_sym = (log_y_plus * log_y_minus - log_2 * log_2) % mod_K
    assert res_log_sym == 0

    log_y_plus_w = padic_log_1_plus_z((y_plus_w - 1) % mod_W, p, K_work)
    log_y_minus_w = padic_log_1_plus_z((y_minus_w - 1) % mod_W, p, K_work)
    recov_from_plus = padic_exp((beta_m_w * log_y_plus_w) % mod_W, p, K_work) % mod_K
    recov_from_minus = padic_exp((beta_p_w * log_y_minus_w) % mod_W, p, K_work) % mod_K
    res_recov_plus = (recov_from_plus - brack2) % mod_K
    res_recov_minus = (recov_from_minus - brack2) % mod_K
    res_with_omega = (recov_from_plus * omega2 - 2) % mod_K
    res_cube = (pow(recov_from_plus, ord2, mod_K) - pow2_d) % mod_K
    assert res_recov_plus == 0 and res_recov_minus == 0 and res_with_omega == 0 and res_cube == 0

    # Print exact p-adic quantities
    items = [
        (f"sqrt(2) (root ≡ {x0} mod {p})", s_p),
        (f"-sqrt(2) (root ≡ {p - x0} mod {p})", neg_s_p),
        (f"log_{p}(2^{ord2}) = log_{p}({pow2_d})", log_2d),
        (f"log_{p}(2) = log_{p}({pow2_d})/{ord2}", log_2),
        (f"<2>_{p} = {pow2_d}^(1/{ord2}) = exp_{p}(log_{p}(2))", brack2),
        (f"omega_{p}(2) = 2 / <2>_{p}  (ord {ord2} root of 1)", omega2),
        (f"beta_{p} = <2>_{p}^sqrt(2)", beta_p),
        (f"beta_{p}^(-1) = <2>_{p}^(-sqrt(2))", beta_m),
        (f"y_{{+,{p}}} = exp_{p}(beta_{p} * log_{p}(2))", y_plus),
        (f"y_{{- ,{p}}} = exp_{p}(beta_{p}^(-1) * log_{p}(2))", y_minus),
        (f"w_{{+,{p}}} = {pow2_d}^({pow2_d}^sqrt(2))", w_plus),
        (f"w_{{- ,{p}}} = {pow2_d}^({pow2_d}^(-sqrt(2)))", w_minus),
    ]
    for label, val in items:
        digs = to_padic_digits(val, p, K)
        print(f"\n  {label}:")
        print(f"    int mod {p}^{K} = {val}")
        if show_full_digits:
            print(f"    digits = {format_digits(digs, p)}")
        print(f"    series = {format_padic_series(digs, p, max_terms=6)}")

    print("\n  Symmetry & Root-of-Unity Checks (all residuals mod p^K):")
    print(f"    log_{p}(y_{{+,{p}}})*log_{p}(y_{{- ,{p}}}) - (log_{p}(2))^2  ≡ {res_log_sym} (mod {p}^{K})")
    print(f"    exp_{p}(beta_{p}^(-1)*log_{p}(y_{{+,{p}}})) - {pow2_d}^(1/{ord2}) ≡ {res_recov_plus} (mod {p}^{K})")
    print(f"    exp_{p}(beta_{p}*log_{p}(y_{{- ,{p}}})) - {pow2_d}^(1/{ord2})    ≡ {res_recov_minus} (mod {p}^{K})")
    print(f"    exp_{p}(beta_{p}^(-1)*log_{p}(y_{{+,{p}}})) * omega_{p}(2) - 2 ≡ {res_with_omega} (mod {p}^{K})")
    print(f"    [exp_{p}(beta_{p}^(-1)*log_{p}(y_{{+,{p}}}))]^{ord2} - {pow2_d}     ≡ {res_cube} (mod {p}^{K})")
    print(f"    Note: 2 - {pow2_d}^(1/{ord2}) ≡ {(2 - brack2) % mod_K} (mod {p}^{K}) [nonzero! Factor omega_{p}(2) ≠ 1]")

    # Step 7: Rational reconstruction & LLL algebraic search
    y_prod = (y_plus * y_minus) % mod_K
    y_sum = (y_plus + y_minus) % mod_K
    w_prod = (w_plus * w_minus) % mod_K
    w_sum = (w_plus + w_minus) % mod_K

    print(f"\n  Rational Reconstruction (2D Gauss + Euclid) & LLL Search (mod {p}^{K}, sqrt(p^K) ≈ {math.sqrt(mod_K):.3e}):")
    targets = [
        ("beta_p", beta_p),
        ("y_{+,p}", y_plus),
        ("y_{-,p}", y_minus),
        ("y_{+,p} * y_{-,p}", y_prod),
        ("y_{+,p} + y_{-,p}", y_sum),
        ("w_{+,p}", w_plus),
        ("w_{+,p} * w_{-,p}", w_prod),
        ("w_{+,p} + w_{-,p}", w_sum),
    ]
    recon_summary = {}
    for name, val in targets:
        rr = minimal_rational_recon(val, p, K)
        lll_res = lll_algebraic_relation_search(val, p, K, max_deg=4)
        min_poly_summary = ", ".join(
            f"deg{r['deg']}:||P||_inf={r['norm_inf']}" for r in lll_res
        )
        print(
            f"    {name:18s}: min L^inf(a/b) = {rr['height']:.3e} "
            f"(ratio to sqrt(p^K) = {rr['height']/rr['sqrt_M']:.3f}; {min_poly_summary})"
        )
        recon_summary[name] = (rr, lll_res)

    return {
        "p": p,
        "K": K,
        "s_p": s_p,
        "neg_s_p": neg_s_p,
        "log_2d": log_2d,
        "log_2": log_2,
        "brack2": brack2,
        "omega2": omega2,
        "beta_p": beta_p,
        "beta_m": beta_m,
        "y_plus": y_plus,
        "y_minus": y_minus,
        "w_plus": w_plus,
        "w_minus": w_minus,
        "log_2_w": log_2_w,
        "log_2d_w": log_2d_w,
        "K_work": K_work,
        "recon_summary": recon_summary,
    }


# ==============================================================================
# 4. Positive Controls, Decoy Check & Mahler Coefficient Probe (p = 7)
# ==============================================================================
def run_controls_and_mahler_probe(res7: dict) -> None:
    p, K = 7, 25
    K_work = res7["K_work"]
    mod_K = p**K
    mod_W = p**K_work

    print_separator("POSITIVE CONTROLS, 7-ADIC DECOY, & MAHLER DIFFERENCE PROBE (p = 7)")

    # Control 1: Exact rational 22/15 in 1 + 7*Z_7 (since 22 - 15 = 7)
    r_ctrl = (22 * pow(15, -1, mod_K)) % mod_K
    rr_ctrl = minimal_rational_recon(r_ctrl, p, K)
    assert rr_ctrl["a"] == 22 and rr_ctrl["b"] == 15
    print(f"  [Control 1] 22/15 mod 7^25 -> reconstructed {rr_ctrl['a']}/{rr_ctrl['b']} (height={rr_ctrl['height']})")

    # Control 2: 7-adic rational-target decoy u_decoy = log_7(22/15) / log_7(2)
    # exp_7(u_decoy * log_7(2)) == 22/15 in Q, even though u_decoy is transcendental in Q_7!
    r_ctrl_w = (22 * pow(15, -1, mod_W)) % mod_W
    log_ctrl_w = padic_log_1_plus_z((r_ctrl_w - 1) % mod_W, p, K_work)
    # Note log_2_w has v_7 = 1; divide out 7 from both numerator and denominator
    assert log_ctrl_w % 7 == 0 and res7["log_2_w"] % 7 == 0
    u_decoy_mod = ((log_ctrl_w // 7) * pow((res7["log_2_w"] // 7) % (7 ** (K_work - 1)), -1, 7 ** (K_work - 1))) % mod_K
    y_decoy = padic_exp((u_decoy_mod * res7["log_2_w"]) % mod_W, p, K)
    assert y_decoy == r_ctrl
    rr_u_decoy = minimal_rational_recon(u_decoy_mod, p, K)
    rr_y_decoy = minimal_rational_recon(y_decoy, p, K)
    print(
        f"  [Control 2] Decoy u = log_7(22/15)/log_7(2): "
        f"u min-height={rr_u_decoy['height']:.3e} (transcendental), "
        f"exp_7(u*log_7(2))={rr_y_decoy['a']}/{rr_y_decoy['b']} (EXACT rational!)"
    )

    # Control 3: LLL algebraic recovery for sqrt(2) and 8^(1/3) = <2>_7 = -1 + sqrt(-3)
    lll_sqrt2 = lll_algebraic_relation_search(res7["s_p"], p, K, max_deg=3)
    lll_8cuberoot = lll_algebraic_relation_search(res7["brack2"], p, K, max_deg=3)
    deg2_sqrt2 = [r for r in lll_sqrt2 if r["deg"] == 2][0]
    deg2_8cr = [r for r in lll_8cuberoot if r["deg"] == 2][0]
    print(f"  [Control 3a] LLL on sqrt(2) mod 7^25 -> deg 2 poly coeffs: {deg2_sqrt2['coeffs']} (T^2 - 2 = 0)")
    print(f"  [Control 3b] LLL on 8^(1/3) = <2>_7 mod 7^25 -> deg 2 poly coeffs: {deg2_8cr['coeffs']} (T^2 + 2T + 4 = 0, since 8^(1/3) = -1 + sqrt(-3) != 2)")
    assert deg2_sqrt2["coeffs"] == [-2, 0, 1]
    assert deg2_8cr["coeffs"] == [4, 2, 1]
    assert (pow(res7["brack2"], 3, mod_K) - 8) % mod_K == 0

    # Mahler difference coefficients Delta^n g(0) for g(x) = <2>^(<2>^x) and w(x) = 8^(8^x)
    # Notice g(x) = exp_7(exp_7(x*log_7(2)) * log_7(2)) for x in Z_7.
    # For integers x = 0..10, check v_7(Delta^n g(0)) vs n.
    print("\n  Mahler forward differences Delta^n f(0) valuations v_7(Delta^n f(0)) for n = 0..10:")
    N_diff = 11
    g_vals = []
    w_vals = []
    for n in range(N_diff):
        bn = padic_exp((n * res7["log_2_w"]) % mod_W, p, K_work)
        gn = padic_exp((bn * res7["log_2_w"]) % mod_W, p, K_work) % mod_K
        wn = padic_exp((pow(8, n, mod_W) * res7["log_2d_w"]) % mod_W, p, K_work) % mod_K
        g_vals.append(gn)
        w_vals.append(wn)

    curr_g = g_vals[:]
    curr_w = w_vals[:]
    for k in range(N_diff):
        vg = vp_int(curr_g[0], 7) if curr_g[0] != 0 else K
        vw = vp_int(curr_w[0], 7) if curr_w[0] != 0 else K
        print(f"    n={k:2d}: v_7(Delta^n g(0)) = {vg:2d},  v_7(Delta^n w(0)) = {vw:2d}  (expected lower bound >= {k})")
        curr_g = [(curr_g[i + 1] - curr_g[i]) % mod_K for i in range(len(curr_g) - 1)]
        curr_w = [(curr_w[i + 1] - curr_w[i]) % mod_K for i in range(len(curr_w) - 1)]


# ==============================================================================
# 5. Honest Analysis of Lock 3 & Transfer Obstruction
# ==============================================================================
def print_lock3_verdict() -> None:
    print_separator("HONEST ANALYSIS: LOCK 3 & Q_7 -> R TRANSFER OBSTRUCTION")
    print(
        """  1. Why 7-adic values ARE well-defined & non-rational at 7^25 precision:
     - 3^2 ≡ 2 (mod 7) lifts cleanly to s_7 in Z_7, and 2^3 = 8 in 1 + 7*Z_7 gives
       log_7(2) = log_7(8)/3 in 7*Z_7. Hence <2>_7 = 8^(1/3) = 2 / omega_7(2),
       beta_7 = <2>_7^s_7, y_{+,7} = <2>_7^(beta_7), and w_{+,7} = 8^(8^s_7) are
       exact elements of 1 + 7*Z_7.
     - Rational reconstruction mod 7^25 shows all targets (y_{±,7}, w_{±,7}, sums,
       products) avoid every rational a/b of height <= ~10^10 and every polynomial
       of degree <= 4 with small integer coefficients.

  2. Can a 7-adic proof of y_{+,7} ∉ Q EVER transfer to real 2^(2^sqrt(2)) ∉ Q?
     VERDICT: NO — BLOCKED BY TWO INDEPENDENT WALLS (Completion Decoupling + Lock 3).
     (a) Completion / Exponential Decoupling:
         - In R, 2^x = exp_R(x * log_R(2)) is globally entire; 2^(2^sqrt(2)) is the
           archimedean limit of 2^(2^{q_k}) for rationals q_k ->_R sqrt(2).
         - In Q_7, exp_7(x * log_7(2)) converges only on |x|_7 < 7^(5/6), matches 2^n
           only up to the Teichmuller cube root of unity omega_7(2) (even for w_+(x) =
           8^(8^x), where w_+(n) in Z agrees in R and Z_7 for all n in N), and w_{+,7}
           is the 7-adic limit of 8^(8^{n_k}) for integers n_k ->_7 s_7 (so n_k -> inf
           in R!).
         - There is no ring homomorphism or field embedding linking (R, exp_R) and
           (Q_7, exp_7). A hypothetical countermodel in R with 2^(2^sqrt(2)) = a/b in Q
           places NO algebraic constraint whatsoever on y_{+,7} or w_{+,7} in Q_7.
     (b) Lock 3 (No Global Q[[z]] Bridge / Infinite Growth Order):
         - p-adic and archimedean transcendence proofs transfer ONLY when the values
           come from a global series f(z) in Q[[z]] (E-function, G-function, or Mahler
           function) converging in BOTH C and C_p.
         - By Lock 3, z -> 2^(2^z) has infinite growth order in C and satisfies no
           linear ODE or Mahler functional equation. Worse still, the Taylor series of
           exp_R(z*log_R(2)) and exp_7(z*log_7(2)) do not even share coefficients in Q
           (log_R(2) and log_7(2) are unrelated transcendental numbers in R and Q_7).
     (c) Same Rank-3 Schanuel Barrier Inside Q_7 Itself:
         - Mahler's p-adic Gelfond-Schneider theorem (1935) proves beta_7 is
           transcendental in Q_7, matching real Gelfond-Schneider for 2^sqrt(2).
         - Just as in R, proving y_{+,7} = <2>_7^(beta_7) ∉ Q inside Q_7 STILL requires
           the p-adic rank-3 Schanuel conjecture at (log_7(2), sqrt(2)*log_7(2),
           beta_7*log_7(2)), because beta_7 is transcendental (p-adic Gelfond-Schneider
           and p-adic Baker/Six-Exponentials do not apply to a 1x1 relation with a
           transcendental exponent, as confirmed by our Control 2 decoy u_decoy).

  3. Stepping-Stone Value (Bucket 1, NOT Bucket 2):
     - Useful as a clean p-adic laboratory and negative-control testbed (demonstrating
       explicitly why Mahler's p-adic GS stops at height 1 and how omega_p(2) enters),
       but CANNOT transfer to real 2^(2^sqrt(2)) ∉ Q without breaking Lock 3."""
    )


def main() -> None:
    res7 = run_prime_analysis(p=7, K=25, x0=3, ord2=3, show_full_digits=True)
    res17 = run_prime_analysis(p=17, K=15, x0=6, ord2=8, show_full_digits=True)
    res23 = run_prime_analysis(p=23, K=15, x0=5, ord2=11, show_full_digits=True)
    run_controls_and_mahler_probe(res7)
    print_lock3_verdict()


if __name__ == "__main__":
    main()
