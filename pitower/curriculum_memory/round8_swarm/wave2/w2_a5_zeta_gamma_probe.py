"""
Round 8 Wave 2 micro-worker: w2_a5_zeta_gamma_probe
Track A: tet4_pi & pi^pi | Niche: N3_integral_functional

High-variance lateral hunt across special functions where pi^s or e^(i*pi*s)
appears natively inside an exact functional equation:
1. Riemann zeta functional equation at s = pi, pi^pi vs decoys s = log(36)/log(pi), 2, 3.
2. Gamma reflection & Gauss multiplication at s = pi, pi^pi, 1/pi vs decoy s = r_0 (r_0^r_0 = 36).
3. Jacobi theta modular transformation & j-invariant at t = pi, pi^pi, log(pi), log(pi)/pi,
   pi*log(pi) vs decoy t_decoy = log(36)/pi.
"""

from mpmath import mp, mpf, pi, log, exp, cos, sin, tan, sqrt, gamma, digamma, zeta, jtheta, bernoulli, fac, rf, findroot

mp.dps = 110


def fmt(x, digits=30):
    return mp.nstr(x, digits)


def run_pslq(values, names, tol=1e-65, maxcoeff=10000, maxsteps=500):
    """Run PSLQ at current mp.dps and verify any candidate relation at full precision."""
    rel = mp.pslq(values, tol=tol, maxcoeff=maxcoeff, maxsteps=maxsteps)
    if rel is None:
        return None
    residual = abs(sum(c * v for c, v in zip(rel, values)))
    # Require residual to be genuinely near working precision (not a coincidence)
    terms = [f"({c})*{n}" for c, n in zip(rel, names) if c != 0]
    return {
        "coeffs": rel,
        "expr": " + ".join(terms),
        "residual": residual,
        "genuine": residual < mpf("1e-80"),
    }


def euler_maclaurin_zeta(s, N=12, M=10):
    """
    Compute Euler-Maclaurin decomposition of zeta(s) for Re(s) > 1:
      zeta(s) = main_sum + asym_terms + remainder
    Returns (main_sum, asym_terms, remainder, total_approx).
    """
    main_sum = sum(mpf(n) ** (-s) for n in range(1, N))
    asym_terms = mpf(N) ** (1 - s) / (s - 1) + mpf("0.5") * mpf(N) ** (-s)
    for k in range(1, M + 1):
        b2k = bernoulli(2 * k)
        # Rising factorial (s)_{2k-1} = s*(s+1)*...*(s+2k-2)
        poch = rf(s, 2 * k - 1)
        asym_terms += (b2k / fac(2 * k)) * poch * (mpf(N) ** (1 - s - 2 * k))
    exact_val = zeta(s)
    remainder = exact_val - (main_sum + asym_terms)
    return main_sum, asym_terms, remainder, exact_val


def section_1_zeta():
    print("=" * 80)
    print("SECTION 1: RIEMANN ZETA FUNCTIONAL EQUATION (mp.dps = 110)")
    print("zeta(1 - s) = 2 * (2*pi)^(-s) * cos(pi*s/2) * Gamma(s) * zeta(s)")
    print("=" * 80)

    s_pi = pi
    s_pipi = pi ** pi
    s_decoy36 = log(36) / log(pi)  # pi^s = 36
    candidates = [
        ("s = pi", s_pi),
        ("s = pi^pi", s_pipi),
        ("s = log(36)/log(pi) [decoy: pi^s = 36]", s_decoy36),
        ("s = 2 [decoy: trivial/exact]", mpf(2)),
        ("s = 3 [decoy: cos(3pi/2)=0]", mpf(3)),
    ]

    zeta_vals = {}
    for label, s in candidates:
        lhs = zeta(1 - s)
        prefactor = 2 * (2 * pi) ** (-s) * cos(pi * s / 2) * gamma(s)
        z_s = zeta(s)
        rhs = prefactor * z_s
        fe_res = abs(lhs - rhs)

        # Logarithmic derivatives: zeta'(s)/zeta(s) and zeta'(1-s)/zeta(1-s)
        # Use central derivative via mp.diff or zeta(s, derivative=1)
        zp_s = zeta(s, derivative=1)
        logder_s = zp_s / z_s
        if abs(lhs) > mpf("1e-90"):
            zp_1ms = zeta(1 - s, derivative=1)
            logder_1ms = zp_1ms / lhs
            logder_lhs = -logder_1ms
            logder_rhs = -log(2 * pi) - (pi / 2) * tan(pi * s / 2) + digamma(s) + logder_s
            logder_res = abs(logder_lhs - logder_rhs)
        else:
            zp_1ms = zeta(1 - s, derivative=1)
            logder_1ms = None
            logder_res = None

        print(f"\n--- {label} ---")
        print(f"  s             = {fmt(s)}")
        print(f"  pi^s          = {fmt(pi ** s)}")
        print(f"  zeta(s)       = {fmt(z_s)}")
        print(f"  zeta(1-s)     = {fmt(lhs)}")
        print(f"  FE residual   = {mp.nstr(fe_res, 6)}")
        print(f"  zeta'(s)/z(s) = {fmt(logder_s)}")
        if logder_1ms is not None:
            print(f"  z'(1-s)/z(1-s)= {fmt(logder_1ms)}")
            print(f"  logder FE res = {mp.nstr(logder_res, 6)}")
        else:
            print(f"  zeta'(1-s)    = {fmt(zp_1ms)} (zeta(1-s)=0)")

        # Euler-Maclaurin remainder
        msum, asym, rem, _ = euler_maclaurin_zeta(s, N=12, M=10)
        print(f"  EM(N=12,M=10) main={fmt(msum, 18)}, asym={fmt(asym, 18)}, rem={mp.nstr(rem, 12)}")

        zeta_vals[label] = {
            "s": s,
            "zeta_s": z_s,
            "zeta_1ms": lhs,
            "logder_s": logder_s,
            "logder_1ms": logder_1ms,
            "rem": rem,
        }

    # PSLQ checks on zeta(pi), zeta(1-pi), zeta'(pi)/zeta(pi), and decoy
    print("\n--- Section 1 PSLQ Probes (tol=1e-65, maxcoeff=10000) ---")
    pi_data = zeta_vals["s = pi"]
    dec_data = zeta_vals["s = log(36)/log(pi) [decoy: pi^s = 36]"]
    pipi_data = zeta_vals["s = pi^pi"]

    pslq_tests = [
        (
            "zeta(pi) & zeta(1-pi) vs {1, pi, log(pi), log(2), pi^pi, Gamma(pi)}",
            [pi_data["zeta_s"], pi_data["zeta_1ms"], mpf(1), pi, log(pi), log(2), pi ** pi, gamma(pi)],
            ["zeta(pi)", "zeta(1-pi)", "1", "pi", "log(pi)", "log(2)", "pi^pi", "Gamma(pi)"],
        ),
        (
            "zeta'(pi)/zeta(pi) & zeta'(1-pi)/zeta(1-pi) vs {1, pi, log(pi), log(2), tan(pi^2/2), psi(pi)}",
            [pi_data["logder_s"], pi_data["logder_1ms"], mpf(1), pi, log(pi), log(2), tan(pi ** 2 / 2), digamma(pi)],
            ["z'(pi)/z(pi)", "z'(1-pi)/z(1-pi)", "1", "pi", "log(pi)", "log(2)", "tan(pi^2/2)", "psi(pi)"],
        ),
        (
            "zeta(pi^pi) & zeta(1-pi^pi) vs {1, pi, log(pi), pi^pi, pi^(pi^pi)}",
            [pipi_data["zeta_s"], pipi_data["zeta_1ms"], mpf(1), pi, log(pi), pi ** pi, pi ** (pi ** pi)],
            ["zeta(pi^pi)", "zeta(1-pi^pi)", "1", "pi", "log(pi)", "pi^pi", "pi^(pi^pi)"],
        ),
        (
            "DECOY s_36: zeta(s_36) & zeta(1-s_36) vs {1, pi, log(pi), log(2), log(3), Gamma(s_36)}",
            [dec_data["zeta_s"], dec_data["zeta_1ms"], mpf(1), pi, log(pi), log(2), log(3), gamma(dec_data["s"])],
            ["zeta(s_36)", "zeta(1-s_36)", "1", "pi", "log(pi)", "log(2)", "log(3)", "Gamma(s_36)"],
        ),
    ]
    for title, vals, names in pslq_tests:
        res = run_pslq(vals, names)
        print(f"  PSLQ [{title}]:")
        if res is None:
            print("    -> No integer relation found.")
        else:
            print(f"    -> FOUND: {res['expr']} = 0 (residual={mp.nstr(res['residual'], 6)}, genuine={res['genuine']})")


def section_2_gamma():
    print("\n" + "=" * 80)
    print("SECTION 2: GAMMA REFLECTION & GAUSS MULTIPLICATION (mp.dps = 110)")
    print("Gamma(s)*Gamma(1-s) = pi / sin(pi*s)")
    print("=" * 80)

    # Decoy r_0: r_0^{r_0} = 36
    r0 = findroot(lambda x: x ** x - 36, mpf("3.13"))
    print(f"  Decoy r_0 (r_0^r_0 = 36) = {fmt(r0)}")
    print(f"  |pi - r_0|               = {fmt(abs(pi - r0), 20)}")
    print(f"  r_0^r_0 - 36             = {mp.nstr(r0 ** r0 - 36, 6)}")

    candidates = [
        ("s = pi", pi),
        ("s = pi^pi", pi ** pi),
        ("s = 1/pi", 1 / pi),
        ("s = r_0 [decoy: r_0^r_0 = 36]", r0),
    ]

    gamma_data = {}
    for label, s in candidates:
        g_s = gamma(s)
        g_1ms = gamma(1 - s)
        prod_refl = g_s * g_1ms
        rhs_refl = pi / sin(pi * s)
        refl_res = abs(prod_refl - rhs_refl)

        # Gauss multiplication n=2 (Legendre duplication) and n=3
        lhs_n2 = gamma(s) * gamma(s + mpf("0.5"))
        rhs_n2 = (2 * pi) ** mpf("0.5") * mpf(2) ** (mpf("0.5") - 2 * s) * gamma(2 * s)
        res_n2 = abs(lhs_n2 - rhs_n2)

        lhs_n3 = gamma(s) * gamma(s + mpf(1) / 3) * gamma(s + mpf(2) / 3)
        rhs_n3 = (2 * pi) * mpf(3) ** (mpf("0.5") - 3 * s) * gamma(3 * s)
        res_n3 = abs(lhs_n3 - rhs_n3)

        # Ratio Gamma(s)/Gamma(1-s) = Gamma(s)^2 * sin(pi*s) / pi
        ratio_refl = g_s / g_1ms

        print(f"\n--- {label} ---")
        print(f"  Gamma(s)            = {fmt(g_s)}")
        print(f"  Gamma(1-s)          = {fmt(g_1ms)}")
        print(f"  Gamma(s)*Gamma(1-s) = {fmt(prod_refl)}")
        print(f"  sin(pi*s)           = {fmt(sin(pi * s))}")
        print(f"  Reflection residual = {mp.nstr(refl_res, 6)}")
        print(f"  Gauss n=2 residual  = {mp.nstr(res_n2, 6)}")
        print(f"  Gauss n=3 residual  = {mp.nstr(res_n3, 6)}")
        print(f"  Gamma(s)/Gamma(1-s) = {fmt(ratio_refl)}")

        gamma_data[label] = {"s": s, "g_s": g_s, "g_1ms": g_1ms, "prod": prod_refl, "sin": sin(pi * s)}

    print("\n--- Section 2 PSLQ Probes ---")
    gpi = gamma_data["s = pi"]
    gr0 = gamma_data["s = r_0 [decoy: r_0^r_0 = 36]"]
    ginv = gamma_data["s = 1/pi"]

    pslq_tests = [
        (
            "Gamma(pi), Gamma(1-pi), sin(pi^2) vs {1, pi, pi^pi, log(pi), Gamma(1/4)}",
            [gpi["g_s"], gpi["g_1ms"], gpi["sin"], mpf(1), pi, pi ** pi, log(pi), gamma(mpf("0.25"))],
            ["Gamma(pi)", "Gamma(1-pi)", "sin(pi^2)", "1", "pi", "pi^pi", "log(pi)", "Gamma(1/4)"],
        ),
        (
            "Gamma(1/pi), Gamma(1-1/pi) vs {1, pi, 1/pi, log(pi), Gamma(pi)}",
            [ginv["g_s"], ginv["g_1ms"], mpf(1), pi, 1 / pi, log(pi), gpi["g_s"]],
            ["Gamma(1/pi)", "Gamma(1-1/pi)", "1", "pi", "1/pi", "log(pi)", "Gamma(pi)"],
        ),
        (
            "DECOY r_0: Gamma(r_0), Gamma(1-r_0) vs {1, pi, r_0, log(r_0), sin(pi*r_0)}",
            [gr0["g_s"], gr0["g_1ms"], mpf(1), pi, r0, log(r0), gr0["sin"]],
            ["Gamma(r_0)", "Gamma(1-r_0)", "1", "pi", "r_0", "log(r_0)", "sin(pi*r_0)"],
        ),
    ]
    for title, vals, names in pslq_tests:
        res = run_pslq(vals, names)
        print(f"  PSLQ [{title}]:")
        if res is None:
            print("    -> No integer relation found.")
        else:
            print(f"    -> FOUND: {res['expr']} = 0 (residual={mp.nstr(res['residual'], 6)}, genuine={res['genuine']})")


def modular_j_from_t(t):
    """
    Compute j(i*t) for t > 0 using Jacobi theta functions at q = exp(-pi*t).
    Also returns (theta2, theta3, theta4, lambda_val, j_val).
    """
    q = exp(-pi * t)
    t2 = jtheta(2, 0, q)
    t3 = jtheta(3, 0, q)
    t4 = jtheta(4, 0, q)
    # Verify Jacobi identity t3^4 = t2^4 + t4^4
    jac_res = abs(t3 ** 4 - (t2 ** 4 + t4 ** 4))
    lam = (t2 / t3) ** 4
    j_val = 256 * ((1 - lam + lam ** 2) ** 3) / (lam ** 2 * (1 - lam) ** 2)
    return t2, t3, t4, lam, j_val, jac_res


def section_3_theta():
    print("\n" + "=" * 80)
    print("SECTION 3: JACOBI THETA MODULAR TRANSFORMATION & j-INVARIANT (mp.dps = 110)")
    print("theta_3(i*t) = t^(-1/2) * theta_3(i/t),  q = exp(-pi*t),  q' = exp(-pi/t)")
    print("=" * 80)

    # Sanity check CM points j(i)=1728, j(i*sqrt(2))=8000, j(i*sqrt(3))=54000
    for name, t_cm, expected_j in [
        ("i", mpf(1), mpf(1728)),
        ("i*sqrt(2)", sqrt(2), mpf(8000)),
        ("i*sqrt(3)", sqrt(3), mpf(54000)),
    ]:
        _, _, _, _, j_cm, jac_res = modular_j_from_t(t_cm)
        print(f"  Sanity CM check j({name}): err={mp.nstr(abs(j_cm - expected_j), 6)}, jacobi_id_err={mp.nstr(jac_res, 6)}")

    t_list = [
        ("t = log(pi)          [q = pi^(-pi)]", log(pi)),
        ("t = log(pi)/pi       [q = 1/pi]", log(pi) / pi),
        ("t = pi*log(pi)       [q = pi^(-pi^2)]", pi * log(pi)),
        ("t = pi               [q = exp(-pi^2), q' = 1/e]", pi),
        ("t = pi^pi            [q = exp(-pi^(pi+1))]", pi ** pi),
        ("t = log(36)/pi       [DECOY: q = 1/36 in Q]", log(36) / pi),
    ]

    theta_data = {}
    for label, t in t_list:
        q = exp(-pi * t)
        qp = exp(-pi / t)
        th3_t = jtheta(3, 0, q)
        th3_inv = jtheta(3, 0, qp)
        mod_res = abs(th3_t - (t ** mpf("-0.5")) * th3_inv)

        t2, t3, t4, lam, j_val, jac_res = modular_j_from_t(t)
        # Check modular invariance j(i*t) == j(i/t)
        _, _, _, _, j_inv, _ = modular_j_from_t(1 / t)
        j_mod_res = abs(j_val - j_inv)

        print(f"\n--- {label} ---")
        print(f"  t                = {fmt(t)}")
        print(f"  q = exp(-pi*t)   = {fmt(q)}")
        print(f"  q' = exp(-pi/t)  = {fmt(qp)}")
        print(f"  theta_3(i*t)     = {fmt(th3_t)}")
        print(f"  theta_3(i/t)     = {fmt(th3_inv)}")
        print(f"  modular transf   = {mp.nstr(mod_res, 6)}")
        print(f"  lambda(i*t)      = {fmt(lam)}")
        print(f"  j(i*t)           = {fmt(j_val)}")
        print(f"  |j(it) - j(i/t)| = {mp.nstr(j_mod_res, 6)}")
        print(f"  Jacobi id err    = {mp.nstr(jac_res, 6)}")

        theta_data[label] = {
            "t": t,
            "q": q,
            "qp": qp,
            "th3_t": th3_t,
            "th3_inv": th3_inv,
            "lam": lam,
            "j": j_val,
        }

    # PSLQ probes
    print("\n--- Section 3 PSLQ Probes ---")
    g14 = gamma(mpf("0.25"))
    d_logpi = theta_data["t = log(pi)          [q = pi^(-pi)]"]
    d_pilogpi = theta_data["t = pi*log(pi)       [q = pi^(-pi^2)]"]
    d_logpipi = theta_data["t = log(pi)/pi       [q = 1/pi]"]
    d_pi = theta_data["t = pi               [q = exp(-pi^2), q' = 1/e]"]
    d_decoy = theta_data["t = log(36)/pi       [DECOY: q = 1/36 in Q]"]

    base5 = [mpf(1), pi, log(pi), pi ** pi, g14]
    base5_names = ["1", "pi", "log(pi)", "pi^pi", "Gamma(1/4)"]

    pslq_tests = [
        (
            "theta_3(i*log(pi)) vs {1, pi, log(pi), pi^pi, Gamma(1/4)}",
            [d_logpi["th3_t"]] + base5,
            ["theta_3(i*log(pi))"] + base5_names,
        ),
        (
            "theta_3(i*log(pi)) & theta_3(i/log(pi)) vs {1, pi, log(pi), pi^pi, Gamma(1/4), sqrt(log(pi))}",
            [d_logpi["th3_t"], d_logpi["th3_inv"], sqrt(log(pi))] + base5,
            ["theta_3(i*log(pi))", "theta_3(i/log(pi))", "sqrt(log(pi))"] + base5_names,
        ),
        (
            "theta_3(i*pi*log(pi)) vs {1, pi, log(pi), pi^pi, Gamma(1/4)}",
            [d_pilogpi["th3_t"]] + base5,
            ["theta_3(i*pi*log(pi))"] + base5_names,
        ),
        (
            "theta_3(i*log(pi)/pi) vs {1, pi, log(pi), pi^pi, Gamma(1/4)}",
            [d_logpipi["th3_t"]] + base5,
            ["theta_3(i*log(pi)/pi)"] + base5_names,
        ),
        (
            "j(i*log(pi)) vs {1, pi, log(pi), pi^pi, Gamma(1/4)}",
            [d_logpi["j"]] + base5,
            ["j(i*log(pi))"] + base5_names,
        ),
        (
            "j(i*pi*log(pi)) vs {1, pi, log(pi), pi^pi, Gamma(1/4)}",
            [d_pilogpi["j"]] + base5,
            ["j(i*pi*log(pi))"] + base5_names,
        ),
        (
            "theta_3(i*pi) vs {1, pi, log(pi), pi^pi, Gamma(1/4), exp(pi)}",
            [d_pi["th3_t"], exp(pi)] + base5,
            ["theta_3(i*pi)", "exp(pi)"] + base5_names,
        ),
        (
            "DECOY t_decoy=log(36)/pi: theta_3(i*t_decoy) vs {1, pi, log(36), pi^pi, Gamma(1/4)}",
            [d_decoy["th3_t"], mpf(1), pi, log(36), pi ** pi, g14],
            ["theta_3(i*log(36)/pi)", "1", "pi", "log(36)", "pi^pi", "Gamma(1/4)"],
        ),
        (
            "DECOY t_decoy=log(36)/pi: j(i*t_decoy) vs {1, pi, log(36), pi^pi, Gamma(1/4)}",
            [d_decoy["j"], mpf(1), pi, log(36), pi ** pi, g14],
            ["j(i*log(36)/pi)", "1", "pi", "log(36)", "pi^pi", "Gamma(1/4)"],
        ),
    ]
    for title, vals, names in pslq_tests:
        res = run_pslq(vals, names)
        print(f"  PSLQ [{title}]:")
        if res is None:
            print("    -> No integer relation found.")
        else:
            print(f"    -> FOUND: {res['expr']} = 0 (residual={mp.nstr(res['residual'], 6)}, genuine={res['genuine']})")

    # Also check algebraic degree of j(i*log(pi)) and theta_3(i*log(pi)) up to degree 8
    print("\n--- Algebraic Independence / Degree <= 8 PSLQ Check ---")
    for name, val in [
        ("theta_3(i*log(pi))", d_logpi["th3_t"]),
        ("j(i*log(pi))", d_logpi["j"]),
        ("theta_3(i*log(36)/pi) [decoy]", d_decoy["th3_t"]),
        ("j(i*log(36)/pi) [decoy]", d_decoy["j"]),
    ]:
        powers = [val ** k for k in range(9)]
        pnames = [f"x^{k}" for k in range(9)]
        res = run_pslq(powers, pnames, tol=1e-65, maxcoeff=10000)
        if res is None:
            print(f"  {name}: no algebraic relation of degree <= 8 (maxcoeff=10000).")
        else:
            print(f"  {name}: FOUND deg<=8 relation: {res['expr']} = 0 (res={mp.nstr(res['residual'], 6)})")


if __name__ == "__main__":
    section_1_zeta()
    section_2_gamma()
    section_3_theta()
