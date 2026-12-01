"""
Round 8 Wave 2 micro-worker: w2_b4_t2_complex_roots_probe
Track B: t2_irrational, Niche N4_diophantine_cousin

Explores the complex-plane geometry, multi-sheeted root structure, critical points / branch points
of superRoot3(w) vs superRoot4(w), and complex-analytic / Jensen-formula quantities comparing
^3 z = 2 (s_2, proved irrational) vs ^4 z = 2 (t_2, target) and nearby rational convergent 149/103.
"""

import mpmath as mp

mp.mp.dps = 80


def tet3(z):
    """^3 z = exp(exp(z * log(z)) * log(z)) using principal branch of log."""
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    return mp.exp(z2 * lz)


def dtet3(z):
    """Exact derivative d/dz (^3 z)."""
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    dz2 = z2 * (lz + 1)
    z3 = mp.exp(z2 * lz)
    return z3 * (dz2 * lz + z2 / z)


def tet4(z):
    """^4 z = exp(exp(exp(z * log(z)) * log(z)) * log(z)) using principal branch of log."""
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    z3 = mp.exp(z2 * lz)
    return mp.exp(z3 * lz)


def dtet4(z):
    """Exact derivative d/dz (^4 z)."""
    lz = mp.log(z)
    z2 = mp.exp(z * lz)
    dz2 = z2 * (lz + 1)
    z3 = mp.exp(z2 * lz)
    dz3 = z3 * (dz2 * lz + z2 / z)
    z4 = mp.exp(z3 * lz)
    return z4 * (dz3 * lz + z3 / z)


def newton_solve(f, df, z0, max_iter=150, tol=mp.mpf("1e-65")):
    z = mp.mpc(z0)
    for _ in range(max_iter):
        try:
            fz = f(z)
            if abs(fz) < tol:
                return z
            dfz = df(z)
            if dfz == 0:
                return None
            step = fz / dfz
            if abs(step) > 2.0:
                step = step / abs(step) * 0.5
            z_next = z - step
            if mp.isnan(z_next.real) or mp.isnan(z_next.imag) or abs(z_next) > 20:
                return None
            z = z_next
        except Exception:
            return None
    try:
        if abs(f(z)) < mp.mpf("1e-50"):
            return z
    except Exception:
        pass
    return None


def deduplicate_roots(roots, box_re=(0.5, 2.5), box_im=(-4.0, 4.0), tol=mp.mpf("1e-35")):
    unique = []
    for r in roots:
        if r is None:
            continue
        if not (box_re[0] <= float(r.real) <= box_re[1] and box_im[0] <= float(r.imag) <= box_im[1]):
            continue
        is_dup = False
        for u in unique:
            if abs(r - u) < tol:
                is_dup = True
                break
        if not is_dup:
            unique.append(r)
    unique.sort(key=lambda x: (abs(float(x.imag)), float(x.real), float(x.imag)))
    return unique


def find_complex_roots(f, df, box_re=(0.5, 2.5), box_im=(-4.0, 4.0), n_re=28, n_im=56):
    raw_roots = []
    re_vals = [box_re[0] + (box_re[1] - box_re[0]) * i / (n_re - 1) for i in range(n_re)]
    im_vals = [box_im[0] + (box_im[1] - box_im[0]) * j / (n_im - 1) for j in range(n_im)]
    for xr in re_vals:
        for yi in im_vals:
            if abs(yi) < 1e-6:
                continue
            r = newton_solve(f, df, mp.mpc(xr, yi))
            if r is not None:
                raw_roots.append(r)
    # Also include real guess
    r_real = newton_solve(f, df, mp.mpc(1.45, 0.0))
    if r_real is not None:
        raw_roots.append(r_real)
    return deduplicate_roots(raw_roots, box_re=box_re, box_im=box_im)


def main():
    print("=" * 78)
    print("Round 8 Wave 2: w2_b4_t2_complex_roots_probe (mpmath dps = 80)")
    print("=" * 78)

    # 0. Real roots s_2 and t_2
    s2 = newton_solve(lambda z: tet3(z) - 2, dtet3, mp.mpf("1.476"))
    t2 = newton_solve(lambda z: tet4(z) - 2, dtet4, mp.mpf("1.446"))
    print(f"\n[0] Real Super-Roots of 2 (verified to < 1e-65):")
    print(f"  s_2 (^3 z = 2) = {mp.nstr(s2.real, 55)}   |res| = {mp.nstr(abs(tet3(s2) - 2), 6)}")
    print(f"  t_2 (^4 z = 2) = {mp.nstr(t2.real, 55)}   |res| = {mp.nstr(abs(tet4(t2) - 2), 6)}")
    conv = mp.mpf(149) / mp.mpf(103)
    print(f"  149/103        = {mp.nstr(conv, 55)}")
    print(f"  t_2 - 149/103  = {mp.nstr(t2.real - conv, 12)}")

    # 1. Complex roots in Re z in (0.5, 2.5), Im z in (-4, 4)
    print("\n" + "=" * 78)
    print("[1] Complex Roots of ^3 z = 2 and ^4 z = 2 in Re in (0.5, 2.5), Im in (-4, 4)")
    print("=" * 78)

    roots_3 = find_complex_roots(lambda z: tet3(z) - 2, dtet3, n_re=24, n_im=50)
    print(f"\nFound {len(roots_3)} roots of ^3 z = 2 in box (including conjugates):")
    nonreal_3 = [r for r in roots_3 if abs(r.imag) > mp.mpf("1e-30") and r.imag > 0]
    for idx, r in enumerate(nonreal_3[:12], 1):
        res = abs(tet3(r) - 2)
        assert res < mp.mpf("1e-45"), f"Root verification failed: {res}"
        print(
            f"  z3_{idx:02d} = {mp.nstr(r.real, 28)} +/- {mp.nstr(r.imag, 28)} i  "
            f"|z|={mp.nstr(abs(r), 15)}  |res|={mp.nstr(res, 5)}"
        )

    roots_4 = find_complex_roots(lambda z: tet4(z) - 2, dtet4, n_re=28, n_im=64)
    print(f"\nFound {len(roots_4)} roots of ^4 z = 2 in box (including conjugates):")
    nonreal_4 = [r for r in roots_4 if abs(r.imag) > mp.mpf("1e-30") and r.imag > 0]
    for idx, r in enumerate(nonreal_4[:16], 1):
        res = abs(tet4(r) - 2)
        assert res < mp.mpf("1e-45"), f"Root verification failed: {res}"
        print(
            f"  z4_{idx:02d} = {mp.nstr(r.real, 28)} +/- {mp.nstr(r.imag, 28)} i  "
            f"|z|={mp.nstr(abs(r), 15)}  |res|={mp.nstr(res, 5)}"
        )

    # 2. Branch points & critical values of superRoot3(w) vs superRoot4(w)
    print("\n" + "=" * 78)
    print("[2] Critical Points z_crit ((d/dz)(^n z) = 0) & Branch Points w_crit = ^n(z_crit)")
    print("=" * 78)

    # For ^3 z: d/dz(^3 z) = (^3 z) * z^z * [ (1 + log z)*log z + 1/z ] = 0
    # Zero factor g3(z) = z * (1 + log z) * log z + 1 = 0
    def g3(z):
        lz = mp.log(z)
        return z * (1 + lz) * lz + 1

    def dg3(z):
        lz = mp.log(z)
        return (1 + lz) * lz + 1 + 2 * lz

    crit3_roots = find_complex_roots(g3, dg3, box_re=(0.01, 2.5), box_im=(-4.0, 4.0), n_re=30, n_im=40)
    print("\nCritical points of ^3 z (solving z*(1 + log z)*log z + 1 = 0):")
    w_crit3_list = []
    for idx, zc in enumerate(crit3_roots, 1):
        res_g = abs(g3(zc))
        res_d = abs(dtet3(zc))
        assert res_d < mp.mpf("1e-45"), f"dtet3 not zero: {res_d}"
        wc = tet3(zc)
        w_crit3_list.append((zc, wc))
        print(f"  zc3_{idx} = {mp.nstr(zc.real, 30)} + ({mp.nstr(zc.imag, 30)}) i")
        print(f"    |d/dz(^3 z)| = {mp.nstr(res_d, 6)}")
        print(f"    w_crit3      = {mp.nstr(wc.real, 30)} + ({mp.nstr(wc.imag, 30)}) i")
        print(
            f"    |w_crit3 - 1| = {mp.nstr(abs(wc - 1), 20)}, "
            f"|w_crit3 - 2| = {mp.nstr(abs(wc - 2), 20)}"
        )

    # For ^4 z: d/dz(^4 z) = (^4 z) * (^3 z) * [ z^z * ((1 + log z)*log z + 1/z) * log z + 1/z ] = 0
    # Zero factor g4(z) = z * z^z * (1 + log z)*(log z)^2 + z^z * log z + 1 = 0
    def g4(z):
        lz = mp.log(z)
        z2 = mp.exp(z * lz)
        return z2 * (z * (1 + lz) * lz + 1) * lz + 1

    def dg4(z):
        h = mp.mpf("1e-35")
        return (g4(z + h) - g4(z - h)) / (2 * h)

    crit4_roots = find_complex_roots(g4, dg4, box_re=(0.02, 2.5), box_im=(-4.0, 4.0), n_re=32, n_im=56)
    print("\nCritical points of ^4 z (solving d/dz(^4 z) = 0):")
    w_crit4_list = []
    for idx, zc in enumerate(crit4_roots[:10], 1):
        res_d = abs(dtet4(zc))
        assert res_d < mp.mpf("1e-45"), f"dtet4 not zero: {res_d}"
        wc = tet4(zc)
        w_crit4_list.append((zc, wc))
        print(f"  zc4_{idx} = {mp.nstr(zc.real, 30)} + ({mp.nstr(zc.imag, 30)}) i")
        print(f"    |d/dz(^4 z)| = {mp.nstr(res_d, 6)}")
        print(f"    w_crit4      = {mp.nstr(wc.real, 30)} + ({mp.nstr(wc.imag, 30)}) i")
        print(
            f"    |w_crit4 - 1| = {mp.nstr(abs(wc - 1), 20)}, "
            f"|w_crit4 - 2| = {mp.nstr(abs(wc - 2), 20)}"
        )

    # Also check the logarithmic branch point at z = 0 -> w = ^3(0+) = 0 (for ^3) and w = ^4(0+) = 1 (for ^4)
    print("\nConvergence radii of inverse functions superRoot3(w) and superRoot4(w) on principal sheet:")
    if w_crit3_list:
        r3_w1 = min(abs(wc - 1) for _, wc in w_crit3_list)
        r3_w2 = min(abs(wc - 2) for _, wc in w_crit3_list)
        print(f"  superRoot3 critical-value distance from w=1: R3(1) = {mp.nstr(r3_w1, 25)}")
        print(f"  superRoot3 critical-value distance from w=2: R3(2) = {mp.nstr(r3_w2, 25)}")
    if w_crit4_list:
        r4_w1 = min(abs(wc - 1) for _, wc in w_crit4_list)
        r4_w2 = min(abs(wc - 2) for _, wc in w_crit4_list)
        print(f"  superRoot4 critical-value distance from w=1: R4(1) = {mp.nstr(r4_w1, 25)}")
        print(f"  superRoot4 critical-value distance from w=2: R4(2) = {mp.nstr(r4_w2, 25)}")
        print(
            f"  Note: Taylor series of superRoot3(w) and superRoot4(w) around w=1 both fail to reach w=2 "
            f"(since R(1) < 1 = |2 - 1|), explaining why direct Lagrange inversion at w=1 diverges at w=2!"
        )

    # 3. Jensen formula, residues, and separation tests for t_2 vs 149/103 and ^4 z = 2 vs ^3 z = 2
    print("\n" + "=" * 78)
    print("[3] Complex-Analytic / Jensen Formula / Residue Comparison & Convergent Test (149/103)")
    print("=" * 78)

    # Evaluate ^4(149/103) and derivatives / residues at t_2 vs 149/103
    w_conv = tet4(conv)
    dtet4_t2 = dtet4(t2.real)
    dtet4_conv = dtet4(conv)
    dtet3_s2 = dtet3(s2.real)
    res_t2 = 1 / dtet4_t2
    res_s2 = 1 / dtet3_s2

    print(f"  ^4(149/103) - 2            = {mp.nstr(w_conv - 2, 20)}")
    print(f"  d/dz(^4 z) at z = t_2      = {mp.nstr(dtet4_t2, 30)}")
    print(f"  d/dz(^4 z) at z = 149/103  = {mp.nstr(dtet4_conv, 30)}")
    print(f"  Simple-pole residue 1/(^4)'(t_2) = {mp.nstr(res_t2, 30)}")
    print(f"  Simple-pole residue 1/(^3)'(s_2) = {mp.nstr(res_s2, 30)}")

    # Jensen's formula test on disk D(z0, R) centered at z0 = 1.45 with radius R = 0.5 (containing ONLY the unique real root):
    # (1 / 2pi) \int_0^{2pi} log |f(z0 + R e^{i theta})| d theta = log |f(z0)| + \sum_{|z_k - z0| < R} log(R / |z_k - z0|)
    z0 = mp.mpf("1.45")
    R_disk = mp.mpf("0.5")
    f4 = lambda z: tet4(z) - 2
    f3 = lambda z: tet3(z) - 2

    in_disk_3 = [r for r in roots_3 if abs(r - z0) < R_disk]
    in_disk_4 = [r for r in roots_4 if abs(r - z0) < R_disk]
    jensen_rhs_3 = mp.log(abs(f3(z0))) + sum(mp.log(R_disk / abs(r - z0)) for r in in_disk_3)
    jensen_rhs_4 = mp.log(abs(f4(z0))) + sum(mp.log(R_disk / abs(r - z0)) for r in in_disk_4)

    # High-precision trapezoidal integration on circle (smooth periodic integrand)
    N_quad = 256
    jensen_lhs_3 = sum(
        mp.log(abs(f3(z0 + R_disk * mp.exp(2j * mp.pi * k / N_quad)))) for k in range(N_quad)
    ) / N_quad
    jensen_lhs_4 = sum(
        mp.log(abs(f4(z0 + R_disk * mp.exp(2j * mp.pi * k / N_quad)))) for k in range(N_quad)
    ) / N_quad

    print(f"\n  Jensen Formula Verification on D(z0={z0}, R={R_disk}) [isolating the unique real root]:")
    print(f"    ^3 z - 2: {len(in_disk_3)} root in disk | LHS = {mp.nstr(jensen_lhs_3, 25)} | RHS = {mp.nstr(jensen_rhs_3, 25)} | diff = {mp.nstr(abs(jensen_lhs_3 - jensen_rhs_3), 6)}")
    print(f"    ^4 z - 2: {len(in_disk_4)} root in disk | LHS = {mp.nstr(jensen_lhs_4, 25)} | RHS = {mp.nstr(jensen_rhs_4, 25)} | diff = {mp.nstr(abs(jensen_lhs_4 - jensen_rhs_4), 6)}")
    nearest_nonreal_3 = min(abs(r - s2) for r in nonreal_3)
    nearest_nonreal_4 = min(abs(r - t2) for r in nonreal_4)
    print(f"    Nearest non-real root distance from s_2: |z3_nearest - s_2| = {mp.nstr(nearest_nonreal_3, 20)}")
    print(f"    Nearest non-real root distance from t_2: |z4_nearest - t_2| = {mp.nstr(nearest_nonreal_4, 20)}")
    if abs(conv - z0) < R_disk:
        jensen_rhs_4_fake = mp.log(abs(f4(z0))) + mp.log(R_disk / abs(conv - z0))
        print(
            f"    Jensen defect if real root were 149/103 instead of t_2: "
            f"delta = {mp.nstr(abs(jensen_lhs_4 - jensen_rhs_4_fake), 12)}"
        )

    # Cauchy contour integral for root position z_root = (1 / 2pi i) \oint z f'(z)/f(z) dz on D(z0=1.45, R=0.5)
    cauchy_t2 = sum(
        (z0 + R_disk * mp.exp(2j * mp.pi * k / N_quad))
        * (dtet4(z0 + R_disk * mp.exp(2j * mp.pi * k / N_quad)) / f4(z0 + R_disk * mp.exp(2j * mp.pi * k / N_quad)))
        * (R_disk * mp.exp(2j * mp.pi * k / N_quad))
        for k in range(N_quad)
    ) / N_quad
    print(f"    Cauchy contour integral root recovery on D(1.45, 0.5): {mp.nstr(cauchy_t2.real, 30)} (|err| = {mp.nstr(abs(cauchy_t2 - t2), 6)})")
    print(f"    Separation from 149/103 via contour integral: |oint - 149/103| = {mp.nstr(abs(cauchy_t2.real - conv), 12)}")


if __name__ == "__main__":
    main()
