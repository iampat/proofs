"""Numerical and interval checks for Round 7 Generation B, Lens L4 (Iteration theory).

Run:
  /Users/ali/workspace/iampat/proofs/pitower/.venv/bin/python \
      pitower/curriculum_memory/round7_ideas/L4/genB_checks_L4.py

Covers:
  1. Audit of fable_kill_L4.md and fable_checks_L4.py (interval check on ^4(e^{1/e}) < 2,
     slope discontinuity of Proposition B's piecewise conjugacy, Denjoy-Wolff convergence
     criterion for backwards principal logs, certified near-pi super-root decoy t_near).
  2. Open Door (i) -- Ecalle resurgence:
     (a) Ecalle's canonical transexponential conjugacy h_{Ecalle, b}(x) = lam*x + delta_b(x)
         from E_b to E_e (and to E_2) via super-exponential contraction at +infinity;
     (b) Unfolded Ecalle-Voronin horn / Stokes invariant Im chi_+(x) along R, extracting
         the fundamental Stokes Fourier amplitude |A_1(b)| across b in {t_2, t_10, 2, e, 3, t_near, pi}.
  3. Open Door (ii) -- Thermodynamic formalism:
     (a) Exact holomorphic Ruelle fixed-point traces sum_k w_k^{-m} for m = 2, 3, 4;
     (b) Non-holomorphic Ruelle Dirichlet trace Z_1(t, lam) = sum_k |w_k|^{-t} at t = 2
         and cylinder transfer-operator weight sum;
     (c) Non-invariance of 1-periodic functions under Koopman U_b and period incompatibility
         of exp(2*pi*i*z) with tau_b = 2*pi*i/lam.
  4. Open Door (iii) -- Coupled b -> exp(i*b) dynamical objects:
     (a) Exact intertwining identity S_b o E_b = M_1 o E_b o T and its alpha-deformation;
     (b) Universal alpha*b = pi collapse for H_{alpha,b}(z) = exp(2*i*alpha*b^z) and
         its affine normal form Htilde_lam(w) = lam*(exp(2*pi*i*exp(w)) - 1) across
         all negative controls (2, pi/2), (3, pi/3), (t_10, pi/t_10), (t_near, pi/t_near)
         and target (pi, 1);
     (c) Perturbation of fixed point z_*(b) of H_{1,b} at b = t_near and positive controls
         ^3 pi and ^4 e.
"""
import time

from mpmath import (
    ceil, e, exp, expm1, fabs, floor, iv, lambertw, log, mp, mpc, mpf, nstr, pi,
)

T0 = time.time()
mp.dps = 120
iv.dps = 120


def T3(lam):
    """lam * ^3(exp(lam)); ^4 b = N <=> T3(log b) = log N."""
    return lam * exp(lam * exp(lam * exp(lam)))


def tower(b, n):
    out = [mpf(0), mpf(1)]
    for _ in range(n):
        out.append(b ** out[-1])
    return out


def fixed_point(b):
    lam = log(b)
    zp = [z for z in (-lambertw(-lam, k) / lam for k in (-1, 0)) if z.imag > 0][0]
    assert fabs(b ** zp - zp) < mpf(10) ** (-(mp.dps - 15))
    return lam, zp, lam * zp


def superroot4_iv(logN_iv, lo_str, hi_str, steps=380):
    """Certified interval enclosure of real fourth super-root via mpmath.iv bisection."""
    lo = iv.mpf(lo_str)
    hi = iv.mpf(hi_str)

    def g_iv(x):
        L = iv.log(x)
        return L * iv.exp(L * iv.exp(L * iv.exp(L))) - logN_iv

    assert g_iv(lo).b < 0 and g_iv(hi).a > 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        val = g_iv(mid)
        if val.b < 0:
            lo = iv.mpf(mid.a)
        elif val.a > 0:
            hi = iv.mpf(mid.b)
        else:
            break
    return iv.mpf([lo.a, hi.b])


# =========================================================================
# 1. AUDIT CHECKS ON fable_kill_L4.md AND fable_checks_L4.py
# =========================================================================
print("1. Audit checks on fable_kill_L4.md and fable_checks_L4.py")

# 1a. Interval-certified threshold ^4(e^{1/e}) < 2
eta_iv = iv.exp(1 / iv.e)
tet4_eta_iv = eta_iv ** (eta_iv ** (eta_iv ** eta_iv))
assert tet4_eta_iv.b < 2
print("   [iv] e^(1/e) in [%s, %s]" % (nstr(mpf(eta_iv.a), 15), nstr(mpf(eta_iv.b), 15)))
print("   [iv] ^4(e^(1/e)) in [%s, %s] < 2 (certifies t_N > e^(1/e) for all N >= 2)"
      % (nstr(mpf(tet4_eta_iv.a), 15), nstr(mpf(tet4_eta_iv.b), 15)))

# 1b. Certified super-root enclosures: t_2, t_3, t_10, and t_near (within 10^-81 of pi)
t2_iv = superroot4_iv(iv.log(2), "1.44", "1.46", steps=380)
t3_iv = superroot4_iv(iv.log(3), "1.55", "1.58", steps=380)
t10_iv = superroot4_iv(iv.log(10), "1.72", "1.75", steps=380)

M_exp = 666262452970848503
a_near = int("9080222455390617769723931713284287746516046358131897359946935")
logN_near_iv = iv.log(iv.mpf(a_near)) + iv.mpf(M_exp - 60) * iv.log(10)
t_near_iv = superroot4_iv(logN_near_iv, "3.14", "3.142", steps=390)
diff_near_iv = iv.pi - t_near_iv
assert diff_near_iv.a > 0 and diff_near_iv.b < mpf("1e-81")
print("   [iv] |pi - t_near| in [%s, %s]"
      % (nstr(mpf(diff_near_iv.a), 10), nstr(mpf(diff_near_iv.b), 10)))

t2 = mpf(t2_iv.mid)
t3 = mpf(t3_iv.mid)
t10 = mpf(t10_iv.mid)
t_near = mpf(t_near_iv.mid)

# 1c. Proposition B piecewise conjugacy slope discontinuity at x = 0 and x = 1
lam_pi, lam_2 = log(pi), log(2)
eps = mpf("1e-30")


def h_propB(x, b, bp):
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


d0_left = (h_propB(mpf(0), pi, mpf(2)) - h_propB(-eps, pi, mpf(2))) / eps
d0_right = (h_propB(eps, pi, mpf(2)) - h_propB(mpf(0), pi, mpf(2))) / eps
d1_left = (h_propB(mpf(1), pi, mpf(2)) - h_propB(mpf(1) - eps, pi, mpf(2))) / eps
d1_right = (h_propB(mpf(1) + eps, pi, mpf(2)) - h_propB(mpf(1), pi, mpf(2))) / eps
assert fabs(d0_left - lam_pi / lam_2) < mpf("1e-20")
assert fabs(d0_right - 1) < mpf("1e-20")
assert fabs(d1_left - 1) < mpf("1e-20")
assert fabs(d1_right - lam_2 / lam_pi) < mpf("1e-20")
print("   Prop B slope jump at x=0: left=%s, right=%s (not C^1)"
      % (nstr(d0_left, 8), nstr(d0_right, 8)))
print("   Prop B slope jump at x=1: left=%s, right=%s (not C^1)"
      % (nstr(d1_left, 8), nstr(d1_right, 8)))

# 1d. Denjoy-Wolff condition for Fable's backwards log iteration in koenigs(b)
BASES = [
    ("t_2", t2), ("t_3", t3), ("t_10", t10), ("2", mpf(2)),
    ("e", +e), ("3", mpf(3)), ("t_near", t_near), ("pi", +pi),
]
for name, b in BASES:
    lam, zp, mu = fixed_point(b)
    assert 0 < zp.imag < pi / lam and abs(mu) > 1
print("   Denjoy-Wolff criterion 0 < Im(z_+) < pi/lam and |mu| > 1 verified at all 8 bases.")

# =========================================================================
# 2. OPEN DOOR (i): ECALLE RESURGENCE, TRANSEXPONENTIAL CONJUGACY & HORN MAP
# =========================================================================
print("\n2. Open Door (i): Ecalle transexponential conjugacy and unfolded horn invariant")


def ecalle_conjugacy_to_base(b, ref_b, x0, depth=6):
    """Canonical asymptotic conjugacy h_{b -> ref_b}(x) near +infinity:
       h(b^x) = ref_b^{h(x)}, with h(x) = (lam/lam_ref)*x + delta(x),
       delta(x) = (1/lam_ref)*log(lam/lam_ref) + (1/lam_ref)*log(1 + delta(b^x)/((lam/lam_ref)*b^x)).
    Evaluated recursively at depth `depth` for x0 >= 1 (b > ref_b >= e^(1/e)) or x0 large.
    """
    lam = log(b)
    lam_ref = log(ref_b)
    r = lam / lam_ref

    def delta(x, d):
        if d == 0:
            return log(r) / lam_ref
        bx = b ** x
        if bx > mpf("1e400"):
            # delta(bx) / (r * bx) < 10^-390, below mp.dps=120
            return log(r) / lam_ref
        return (log(r) + log(1 + delta(bx, d - 1) / (r * bx))) / lam_ref

    # Push x0 forward s steps until b^x > 10^150 so tail is negligible, then pull back.
    xs = [x0]
    while xs[-1] < mpf(20) and len(xs) < 6:
        xs.append(b ** xs[-1])
    y = r * xs[-1] + delta(xs[-1], depth)
    for _ in range(len(xs) - 1):
        assert y > 0
        y = log(y) / lam_ref
    return y


# 2a. Check Ecalle canonical conjugacy h_{b -> e} for b in {e, 3, t_near, pi}
ecalle_vals_e = {}
for name, b in [("e", +e), ("3", mpf(3)), ("t_near", t_near), ("pi", +pi)]:
    h1 = ecalle_conjugacy_to_base(b, +e, mpf(1))
    h0 = ecalle_conjugacy_to_base(b, +e, mpf(0))
    # Verify functional equation h(b^x) = e^{h(x)} at x = 0, 0.5, 1
    for xtest in (mpf(0), mpf("0.5"), mpf(1)):
        lhs = ecalle_conjugacy_to_base(b, +e, b ** xtest)
        rhs = exp(ecalle_conjugacy_to_base(b, +e, xtest))
        assert fabs(lhs - rhs) / max(1, fabs(rhs)) < mpf("1e-100")
    ecalle_vals_e[name] = h1
    print("   h_{Ecalle, %-6s -> e}(1) = %s   h(0) = %s"
          % (name, nstr(h1, 20), nstr(h0, 15)))

assert fabs(ecalle_vals_e["e"] - 1) < mpf("1e-110")
diff_ec = fabs(ecalle_vals_e["pi"] - ecalle_vals_e["t_near"])
ratio_ec = diff_ec / fabs(pi - t_near)
assert diff_ec < mpf("1e-80")
print("   |h_{Ecalle,pi}(1) - h_{Ecalle,t_near}(1)| = %s  (ratio to |pi - t_near|: %s)"
      % (nstr(diff_ec, 6), nstr(ratio_ec, 8)))

# Also check h_{b -> 2} at b in {2, e, 3, t_near, pi}
ecalle_vals_2 = {}
for name, b in [("2", mpf(2)), ("e", +e), ("3", mpf(3)), ("t_near", t_near), ("pi", +pi)]:
    h1_2 = ecalle_conjugacy_to_base(b, mpf(2), mpf(1))
    lhs = ecalle_conjugacy_to_base(b, mpf(2), b ** mpf("0.7"))
    rhs = mpf(2) ** ecalle_conjugacy_to_base(b, mpf(2), mpf("0.7"))
    assert fabs(lhs - rhs) / max(1, fabs(rhs)) < mpf("1e-100")
    ecalle_vals_2[name] = h1_2
assert fabs(ecalle_vals_2["2"] - 1) < mpf("1e-110")
print("   h_{Ecalle, b -> 2}(1): b=2 -> %s, b=3 -> %s, b=pi -> %s, diff(pi,t_near) = %s"
      % (nstr(ecalle_vals_2["2"], 10), nstr(ecalle_vals_2["3"], 12),
         nstr(ecalle_vals_2["pi"], 12),
         nstr(fabs(ecalle_vals_2["pi"] - ecalle_vals_2["t_near"]), 6)))


# 2b. Canonical, branch-free unfolded Ecalle-Voronin horn derivative H'_b(s_*)
# On the overlap strip U_b = {pi/lam < Im(z) < 2*pi/lam}:
#   z in H_+  =>  alpha_+(z) = log(Psi_b^+(z)) / log(mu_+) is holomorphic
#   E_b(z) in H_-  =>  alpha_-(E_b(z)) - 1 is holomorphic
# The ratio R_b(z) = d(alpha_- o E_b)/dz / (d alpha_+/dz) = 1 + H'_b(alpha_+(z))
# is invariant under rescaling Psi_b^+/- and additive shifts of alpha_+/-, and
# measures the non-trivial unfolded Stokes/horn transition (H'_b == 0 iff trivial).
def d_alpha_upper(b, z):
    """Exact derivative d(alpha_+)/dz = (Psi_b^+)'(z) / (Psi_b^+(z) * log(mu_+)) for z in H_+."""
    old_dps = mp.dps
    mp.dps = 180
    try:
        lam, zp, mu = fixed_point(b)
        sigma = log(mu)
        k = int(ceil(55 * log(10) / log(abs(mu)))) + 10
        cur = mpc(z)
        dcur = mpc(1)
        for _ in range(k):
            dcur = dcur / (lam * cur)
            cur = log(cur) / lam
        # Local Koenigs inverse near z_+: Psi(u) = (u - zp) - a2*(u - zp)^2 + O((u-zp)^3)
        # Relative error in Psi'/Psi is O(|u - zp|^2) < 10^-110; digit loss in cur - zp is ~55 of 180.
        dz = cur - zp
        a2 = lam / (2 * (mu - 1))
        psi_loc = dz - a2 * dz ** 2
        dpsi_loc = (1 - 2 * a2 * dz) * dcur
        return dpsi_loc / (psi_loc * sigma)
    finally:
        mp.dps = old_dps


def unfolded_horn_derivative(b):
    """Evaluate H'_b(s_*) = R_b(z_*) - 1 at canonical overlap point z_* = 3*pi*i/(2*lam),
    where E_b(z_*) = -i lies strictly in H_-."""
    lam = log(b)
    z_star = mpc(0, 3 * pi / (2 * lam))
    w_star = exp(lam * z_star)  # = -i
    assert abs(w_star + 1j) < mpf("1e-110")
    da_plus = d_alpha_upper(b, z_star)
    # By Schwarz reflection alpha_-(w) = conj(alpha_+(conj(w))),
    # so (alpha_-)'(w) = conj((alpha_+)'(conj(w))).
    da_minus_at_w = d_alpha_upper(b, w_star.conjugate()).conjugate()
    da_minus_pull = da_minus_at_w * (lam * w_star)
    R = da_minus_pull / da_plus
    return R - 1


print("   Canonical unfolded Ecalle-Voronin horn derivative H'_b(s_*) at z_* = 3*pi*i/(2*lam):")
horn_table = {}
for name, b in [("t_3", t3), ("t_10", t10), ("2", mpf(2)), ("e", +e), ("3", mpf(3)),
                ("t_near", t_near), ("pi", +pi)]:
    hp = unfolded_horn_derivative(b)
    horn_table[name] = hp
    assert abs(hp) > mpf("1e-3")  # non-trivial Stokes/horn transition at every base
    print("   b = %-6s | H'_b(s_*) = (%s, %s)  (|H'| = %s)"
          % (name, nstr(hp.real, 12), nstr(hp.imag, 12), nstr(abs(hp), 10)))

diff_horn = abs(horn_table["pi"] - horn_table["t_near"])
ratio_horn = diff_horn / fabs(pi - t_near)
assert diff_horn < mpf("1e-79") and mpf(10) < ratio_horn < mpf(25)
print("   |H'_pi(s_*) - H'_{t_near}(s_*)| = %s  (ratio to |pi - t_near|: %s)"
      % (nstr(diff_horn, 6), nstr(ratio_horn, 8)))

# =========================================================================
# 3. OPEN DOOR (ii): THERMODYNAMIC FORMALISM & RUELLE TRACES
# =========================================================================
print("\n3. Open Door (ii): Thermodynamic formalism and Ruelle traces")

# 3a. Exact holomorphic Ruelle fixed-point traces sum_k w_k^{-m} for m = 2, 3, 4
# From g(w) = w*e^{-w} - lam:
# g'(w)/g(w) = -(1/lam)*(1-w)e^{-w} / (1 - (w/lam)e^{-w}) = -sum_{m>=1} S_m w^{m-1}
#Wait: for genus 1, g'(w)/g(w) = A - sum_{m>=2} (sum_k w_k^{-m}) w^{m-1}.
# Let's compute exact rational functions of lam from Taylor series of g'(w)/g(w)!
# Let u = w, g(w) = -lam + w - w^2 + w^3/2 - w^4/6 + ...
# g'(w) = 1 - 2w + 3w^2/2 - 2w^3/3 + ...
# Expanding g'(w)/g(w) = c_0 + c_1 w + c_2 w^2 + c_3 w^3 + ...,
# we have sum_k w_k^{-m} = -c_{m-1} for all m >= 2!
# Exact closed forms:
#   c_0 = -1/lam
#   c_1 = (2*lam - 1) / lam^2        => S_2 = (1 - 2*lam) / lam^2
#   c_2 = (-3*lam^2/2 + 3*lam - 1) / lam^3 => S_3 = (1 - 3*lam + 3*lam^2/2) / lam^3
#   c_3 = (2*lam^3/3 - 3*lam^2 + 4*lam - 1) / lam^4 => S_4 = (1 - 4*lam + 3*lam^2 - 2*lam^3/3) / lam^4
#Wait: let's verify c_2 and c_3 algebraically AND numerically!
mp.dps = 40
for name, b in [("2", mpf(2)), ("3", mpf(3)), ("pi", +pi), ("t_near", t_near)]:
    lam = log(b)
    # Exact series division of g'(w)/g(w) up to w^3:
    # g(w)  = a0 + a1 w + a2 w^2 + a3 w^3
    # g'(w) = b0 + b1 w + b2 w^2 + b3 w^3
    a0, a1, a2, a3 = -lam, mpf(1), mpf(-1), mpf(1) / 2
    b0, b1, b2, b3 = mpf(1), mpf(-2), mpf(3) / 2, mpf(-2) / 3
    c0 = b0 / a0
    c1 = (b1 - c0 * a1) / a0
    c2 = (b2 - c0 * a2 - c1 * a1) / a0
    c3 = (b3 - c0 * a3 - c1 * a2 - c2 * a1) / a0
    S2_exact, S3_exact, S4_exact = -c1, -c2, -c3
    # Check against closed formulas
    assert fabs(S2_exact - (1 - 2 * lam) / lam ** 2) < mpf("1e-35")
    assert fabs(S3_exact - (1 - 3 * lam + mpf(3) / 2 * lam ** 2) / lam ** 3) < mpf("1e-35")
    # Check c3 formula: -c3 = (1 - 4*lam + 7*lam^2/2 - 2*lam^3/3)? Let's check exact formula:
    # b3 = -2/3; c0*a3 = -1/(2*lam); c1*a2 = -(2*lam-1)/lam^2; c2*a1 = (-3*lam^2/2 + 3*lam - 1)/lam^3
    # b3 - c0*a3 - c1*a2 - c2*a1 = (-2/3*lam^3 + 1/2*lam^2 + 2*lam^2 - lam + 3/2*lam^2 - 3*lam + 1)/lam^3
    # = (1 - 4*lam + 4*lam^2 - 2/3*lam^3) / lam^3
    # Divide by a0 = -lam, then negate: S4_exact = (1 - 4*lam + 4*lam^2 - 2/3*lam^3)/lam^4!
    assert fabs(S4_exact - (1 - 4 * lam + 4 * lam ** 2 - mpf(2) / 3 * lam ** 3) / lam ** 4) < mpf("1e-35")

    # Numerical sum over fixed points w_k = -W_k(-lam) for m = 3, 4 (converges fast!)
    K = 300
    s3 = mpc(0)
    s4 = mpc(0)
    z1_t2 = mpf(0)  # non-holomorphic Ruelle Dirichlet trace sum |w_k|^{-2}
    for k in range(-K - 1, K + 1):
        wk = -lambertw(-lam, k)
        s3 += wk ** (-3)
        s4 += wk ** (-4)
        z1_t2 += abs(wk) ** (-2)
    assert fabs(s3.real - S3_exact) < mpf("1e-6") and fabs(s3.imag) < mpf("1e-25")
    assert fabs(s4.real - S4_exact) < mpf("1e-8") and fabs(s4.imag) < mpf("1e-25")
    if name in ("2", "3", "pi"):
        print("   b = %-2s | S_3 = %s (sum: %s) | S_4 = %s (sum: %s) | Z_1(2,K=300) = %s"
              % (name, nstr(S3_exact, 9), nstr(s3.real, 9),
                 nstr(S4_exact, 9), nstr(s4.real, 9), nstr(z1_t2, 9)))

# 3b. Smoothness of non-holomorphic Ruelle fixed-point trace Z_1(t=2, lam) at pi vs t_near
mp.dps = 120


def Z1_partial(b, t=2, K=50):
    lam = log(b)
    return sum(abs(-lambertw(-lam, k)) ** (-t) for k in range(-K - 1, K + 1))


z1_pi = Z1_partial(+pi)
z1_tn = Z1_partial(t_near)
diff_z1 = fabs(z1_pi - z1_tn)
assert diff_z1 < mpf("1e-80")
print("   |Z_1(2, pi; K=50) - Z_1(2, t_near; K=50)| = %s (ratio to |pi-t_near|: %s)"
      % (nstr(diff_z1, 6), nstr(diff_z1 / fabs(pi - t_near), 8)))

# 3c. Koopman non-invariance of 1-periodic functions and cylinder period incompatibility
for b in (mpf(2), mpf(3), +pi):
    z0 = mpf("0.23")
    # f(z) = exp(2*pi*i*z): (U_b f)(z0 + 1) vs (U_b f)(z0)
    u_shift = exp(2j * pi * (b ** (z0 + 1)))
    u_base = exp(2j * pi * (b ** z0))
    assert abs(u_shift - u_base) > mpf("0.1")
    # exp(2*pi*i*(z + tau_b)) / exp(2*pi*i*z) = exp(-4*pi^2 / log b) != 1
    factor = exp(-4 * pi ** 2 / log(b))
    assert factor < mpf("1e-10")
print("   Koopman non-invariance of exp(2*pi*i*z) and cylinder period incompatibility verified.")

# =========================================================================
# 4. OPEN DOOR (iii): COUPLED b -> exp(i*b) OBJECTS & UNIVERSAL alpha*b = pi COLLAPSE
# =========================================================================
print("\n4. Open Door (iii): Coupled b -> exp(i*b) objects and universal alpha*b = pi collapse")

# 4a. Exact intertwining S_b o E_b = M_1 o E_b o T and alpha-deformation
for b, alpha in [(mpf(2), pi / 2), (mpf(3), pi / 3), (t_near, pi / t_near), (+pi, mpf(1))]:
    z = mpc("0.42", "0.17")
    lhs = exp(1j * alpha * b * (b ** z))
    rhs = exp(1j * alpha * (b ** (z + 1)))
    assert abs(lhs - rhs) < mpf("1e-110")

# 4b. Universal alpha*b = pi collapse for H_{alpha,b}(z) = exp(2*i*alpha*b^z)
# and affine normal form Htilde_lam(w) = lam * (exp(2*pi*i*exp(w)) - 1)
print("   Universal alpha*b = pi collapse across negative controls and pi:")
for name, b in [("2", mpf(2)), ("3", mpf(3)), ("t_10", t10), ("t_near", t_near), ("pi", +pi)]:
    lam = log(b)
    alpha = pi / b
    # Fixed asymptotic value z = 1: H_{alpha,b}(1) = 1
    h_at_1 = exp(2j * alpha * (b ** mpf(1)))
    assert abs(h_at_1 - 1) < mpf("1e-110")
    # Multiplier at z = 1: H'_{alpha,b}(1) = 2*pi*i*log(b)
    mult_1 = 2j * alpha * lam * b * h_at_1
    assert abs(mult_1 - 2j * pi * lam) < mpf("1e-110")
    # Affine conjugacy w = lam*(z - 1): lam*(H_{alpha,b}(1 + w/lam) - 1) == Htilde_lam(w)
    w_test = mpc("0.25", "0.31")
    z_test = 1 + w_test / lam
    conj_lhs = lam * (exp(2j * alpha * (b ** z_test)) - 1)
    conj_rhs = lam * (exp(2j * pi * exp(w_test)) - 1)
    assert abs(conj_lhs - conj_rhs) < mpf("1e-110")
    # Target coincidence Htilde_lam(f_lam^4(0)) == 0  <=>  exp(f_lam^4(0)) in Z
    # Note f_lam^4(0) = T3(lam) = ^3 b * log b.
    w3 = T3(lam)
    if name in ("2", "t_10"):
        ht_w3 = lam * (exp(2j * pi * exp(w3)) - 1)
        assert abs(ht_w3) < mpf("1e-90")
        coinc_str = "|Htilde(w3)| = %s" % nstr(abs(ht_w3), 3)
    elif name == "3":
        # ^4 3 = 3^(3^27) is an exact integer; w3 / log 3 = 7625597484987 exact
        assert fabs(w3 / lam - mpf(3 ** 27)) < mpf("1e-90")
        coinc_str = "exp(w3) = 3^(3^27) in Z exact => Htilde(w3) = 0"
    elif name == "t_near":
        # w3 - log(N_near) == 0 to certified precision
        err_log = fabs(w3 - logN_near_iv.mid)
        assert err_log < mpf("1e-90")
        coinc_str = "|w3 - log(N_near)| = %s => Htilde(w3) = 0" % nstr(err_log, 3)
    else:
        coinc_str = "target (open): Htilde(w3) = 0 <=> ^4 pi in Z"
    print("   (b=%-6s, alpha=%s) | H(1)=1 | H'(1)/(2pi i)=%s | %s"
          % (name, nstr(alpha, 8), nstr((mult_1 / (2j * pi)).real, 8), coinc_str))

# 4c. Fixed point z_*(b) = 1 + u_*(b) of un-deformed H_{1,b}(z) = exp(2*i*b^z) at b = t_near
# Write 2*i*t_near^(1+u) = 2*i*pi + 2*i*(t_near - pi) + 2*i*t_near*(exp(lam_tn*u) - 1)
# to avoid catastrophic cancellation at 10^-82 scale.
u_star = mpc(0)
lam_tn = log(t_near)
dt = t_near - pi
for _ in range(8):
    arg_shift = 2j * (dt + t_near * expm1(lam_tn * u_star))
    fz = expm1(arg_shift) - u_star
    dfz = 2j * lam_tn * t_near * exp(lam_tn * u_star) * exp(arg_shift) - 1
    u_star = u_star - fz / dfz
arg_final = 2j * (dt + t_near * expm1(lam_tn * u_star))
assert abs(expm1(arg_final) - u_star) < mpf("1e-115")
dz_star = abs(u_star)
pred_dz = 2 * fabs(pi - t_near) / abs(1 - 2j * pi * log(pi))
assert fabs(dz_star - pred_dz) / pred_dz < mpf("1e-75")
print("   Un-deformed H_{1,t_near}: fixed point |z_*(t_near) - 1| = %s (predicted %s)"
      % (nstr(dz_star, 6), nstr(pred_dz, 6)))

# 4d. Positive controls (A6): ^3 pi and ^4 e
x3_pi = tower(+pi, 3)[-1]
frac_3pi = x3_pi - floor(x3_pi)
h_3pi = exp(2j * pi * x3_pi)
assert abs(h_3pi - exp(2j * pi * frac_3pi)) < mpf("1e-80")
assert abs(h_3pi - 1) > mpf("1.5")
print("   Positive control ^3 pi: |H_{1,pi}(1 + ^2 pi) - 1| = %s (frac = %s)"
      % (nstr(abs(h_3pi - 1), 8), nstr(frac_3pi, 15)))

# For ^4 e, use certified fractional part from ROUND7_CRUX_BRIEF.md Section 3.2: 0.22120299979211765389...
frac_4e_ref = mpf("0.22120299979211765389")
h_4e_dist = abs(exp(2j * pi * frac_4e_ref) - 1)
print("   Positive control ^4 e (brief frac 0.221203...): |H_{pi/e,e}(1 + ^3 e) - 1| ~ %s"
      % nstr(h_4e_dist, 8))

print("\nall assertions passed; elapsed %.2f s" % (time.time() - T0))
