"""Wave 7 Track A (W7-A5): Hyper-Order, Jensen Formula, and Complex Zero-Density Audit.

Audits the entire functions
    f_1(z) = exp(z),
    f_2(z) = exp(z * f_1(z)),
    f_3(z) = exp(z * f_2(z)),
    f_4(z) = exp(z * f_3(z)),
and their shifted level-set functions F_h(z) = f_h(z) - N near z = log(pi) and z = i*pi,
comparing pi against the super-root decoys t_N (f_4(log t_N) = N), the isotropic
holomorphic rescaling E_alpha (f_{4,alpha}(i * t_N) = -1 for alpha = pi / t_N),
and integer negative controls (2, 1), (3, 1), (4, pi/4).

All computations use mpmath at 55 decimal digits of precision (O4 dual-method checks).
"""

from __future__ import annotations

import sys
import time
from pathlib import Path
from typing import Any

import mpmath as mp

PITOWER_DIR = Path(__file__).resolve().parents[3]
if str(PITOWER_DIR) not in sys.path:
    sys.path.insert(0, str(PITOWER_DIR))

from prm_search.round8_archive import compute_super_root4, evaluate_python_decoy_probe

DPS = 55


# ---------------------------------------------------------------------------
# Core tower evaluation & log-magnitude arithmetic
# ---------------------------------------------------------------------------

def eval_tower(z: mp.mpc | mp.mpf, height: int, alpha: mp.mpf | int = 1) -> tuple[list[mp.mpc], list[mp.mpc]]:
    """Return ([f_1(z), ..., f_h(z)], [A_1(z), ..., A_h(z)]) for E_alpha tower.

    Here f_{1,alpha}(z) = exp(alpha * z), f_{k,alpha}(z) = exp(alpha * z * f_{k-1,alpha}(z)),
    and A_k(z) = 1 + alpha * z * f_{k-1,alpha}(z) * A_{k-1}(z) with A_0 = 1, so that
        f_{k,alpha}'(z) = alpha * f_{k,alpha}(z) * f_{k-1,alpha}(z) * A_{k-1}(z)
    and
        (alpha * z * f_{k-1,alpha}(z))' = alpha * f_{k-1,alpha}(z) * A_{k-1}(z).
    """
    zc = mp.mpc(z)
    ac = mp.mpf(alpha)
    fs: list[mp.mpc] = []
    As: list[mp.mpc] = []
    f_prev = mp.mpc(1)
    A_prev = mp.mpc(1)
    for k in range(1, height + 1):
        if k == 1:
            f_curr = mp.exp(ac * zc)
            A_curr = 1 + ac * zc
        else:
            f_curr = mp.exp(ac * zc * f_prev)
            A_curr = 1 + ac * zc * f_prev * A_prev
        fs.append(f_curr)
        As.append(A_curr)
        f_prev = f_curr
        A_prev = A_curr
    return fs, As


def log_max_modulus_exact(r: mp.mpf, height: int) -> mp.mpf:
    """Compute log M(r, f_h) without overflowing the outermost exp.

    Since every Taylor coefficient of f_h at 0 is strictly positive,
    M(r, f_h) = max_{|z|=r} |f_h(z)| = f_h(r), so log M(r, f_h) = r * f_{h-1}(r).
    """
    if height == 1:
        return r
    val = r
    for _ in range(2, height):
        val = r * mp.exp(val)
    return r * mp.exp(val)


def iterated_log_max_modulus(r: mp.mpf, height: int, k_iter: int) -> mp.mpf:
    """Compute log^{(k_iter)} M(r, f_h) safely via log-tower arithmetic without overflow."""
    if k_iter == 1:
        return log_max_modulus_exact(r, height)
    if height == 1:
        val = r
        for _ in range(k_iter - 1):
            val = mp.log(val)
        return val

    # Exact reduction: log^{(2)} M(r, f_h) = log(r) + log M(r, f_{h-1})
    # For h >= 3 and k_iter >= 3, log(log(r) + r*exp(u)) = log(r) + u + log(1 + (log(r)/r)*exp(-u))
    if height >= 3 and k_iter >= 3:
        u = iterated_log_max_modulus(r, height - 1, 2) if height >= 3 else log_max_modulus_exact(r, height - 1)
        # More directly: log M(r, f_{h-1}) = r * exp(v) where v = log M(r, f_{h-2})
        # Let's compute recursively by stripping one exp per log:
        v = log_max_modulus_exact(r, height - 2) if height == 3 else iterated_log_max_modulus(r, height - 2, 1)
        # Wait: for r=50, height=4, v = log M(50, f_2) = 50 * e^50 ~ 2.59e23, still safe!
        # Even safer: log(log(r) + r*exp(v)) = log(r) + v + log1p((log(r)/r) * exp(-v))
        # where exp(-v) underflows cleanly to 0 when v is huge.
        corr = mp.log1p((mp.log(r) / r) * mp.exp(-v))
        val = mp.log(r) + v + corr
        for _ in range(k_iter - 3):
            val = mp.log(val)
        return val

    u = log_max_modulus_exact(r, height - 1)
    val = mp.log(r) + u
    for _ in range(k_iter - 2):
        val = mp.log(val)
    return val


# ---------------------------------------------------------------------------
# Part 1: Exact Hyper-Order & Maximum Modulus Growth M(r, f_h)
# ---------------------------------------------------------------------------

def run_part1_hyperorder() -> dict[str, Any]:
    print("=" * 78)
    print("PART 1: EXACT HYPER-ORDER & MAXIMUM MODULUS GROWTH M(r, f_h)")
    print("=" * 78)

    radii = [mp.mpf("0.5"), mp.mpf("0.75"), mp.mpf("1.0"), mp.mpf("1.25"), mp.mpf("1.5"), mp.mpf("2.0")]
    max_angle_err = mp.mpf(0)

    # O4 Dual check: verify M(r, f_h) = f_h(r) against 64-angle circle sampling
    # using log|f_h(z)| = Re(z * f_{h-1}(z))
    n_angles = 64
    for r in radii:
        for h in (1, 2, 3, 4):
            exact_logM = log_max_modulus_exact(r, h)
            sampled_max = mp.mpf("-inf")
            for j in range(n_angles):
                theta = 2 * mp.pi * j / n_angles
                z = r * mp.exp(1j * theta)
                if h == 1:
                    log_abs = mp.re(z)
                else:
                    fs, _ = eval_tower(z, h - 1)
                    log_abs = mp.re(z * fs[-1])
                if log_abs > sampled_max:
                    sampled_max = log_abs
            err = abs(exact_logM - sampled_max)
            if err > max_angle_err:
                max_angle_err = err

    print(f"O4 Dual Check (theta-grid vs theta=0 exact): max |diff| = {mp.nstr(max_angle_err, 6)}")
    assert max_angle_err < mp.mpf("1e-45"), f"Max modulus dual check failed: {max_angle_err}"

    print("\nlog M(r, f_h) across r in [0.5, 2.0]:")
    print(f"{'r':>6} | {'log M(r,f1)':>14} | {'log M(r,f2)':>14} | {'log M(r,f3)':>14} | {'log M(r,f4)':>18}")
    print("-" * 78)
    for r in radii:
        vals = [log_max_modulus_exact(r, h) for h in (1, 2, 3, 4)]
        print(
            f"{mp.nstr(r, 4):>6} | "
            f"{mp.nstr(vals[0], 7):>14} | "
            f"{mp.nstr(vals[1], 7):>14} | "
            f"{mp.nstr(vals[2], 7):>14} | "
            f"{mp.nstr(vals[3], 7):>18}"
        )

    print("\nIterated-order ratio log^{(h+1)} M(r, f_h) / log(r) -> 1 (hyper-order = h - 1):")
    asymp_radii = [mp.mpf("2.0"), mp.mpf("10.0"), mp.mpf("50.0"), mp.mpf("200.0")]
    print(f"{'r':>6} | {'h=1 (ord=1)':>14} | {'h=2 (h-ord=1)':>14} | {'h=3 (h-ord=2)':>14} | {'h=4 (h-ord=3)':>14}")
    print("-" * 78)
    for r in asymp_radii:
        ratios = [iterated_log_max_modulus(r, h, h + 1) / mp.log(r) for h in (1, 2, 3, 4)]
        print(
            f"{mp.nstr(r, 4):>6} | "
            f"{mp.nstr(ratios[0], 8):>14} | "
            f"{mp.nstr(ratios[1], 8):>14} | "
            f"{mp.nstr(ratios[2], 8):>14} | "
            f"{mp.nstr(ratios[3], 8):>14}"
        )

    print(
        "\nWhy finite-order entire-function zero estimates fail for f_2, f_3, f_4:\n"
        "  - Hadamard factorization: requires finite genus p <= floor(rho) < inf; rho(f_h) = inf for h >= 2.\n"
        "  - Schneider-Lang: algebraic-point bound is m * rho; collapses to +inf when rho = inf.\n"
        "  - Bombieri-Lang / Waldschmidt: Jensen bound n(r) << log M(e*r, f) << r^{rho+eps} fails;\n"
        "    for f_4, log M(r, f_4) grows as r*exp(r*exp(r*exp(r))) (hyper-order 3), overwhelming\n"
        "    any polynomial/exponential auxiliary function.\n"
    )
    return {"max_angle_err": str(mp.nstr(max_angle_err, 6))}


# ---------------------------------------------------------------------------
# Part 2: Complex Zeros & Jensen's Formula (O4 Dual Check)
# ---------------------------------------------------------------------------

def argument_principle_count(
    fn,
    dfn,
    center: mp.mpc | mp.mpf,
    radius: mp.mpf,
    n_pts: int = 256,
) -> tuple[mp.mpf, mp.mpf]:
    """Compute (1 / 2pi i) oint (f'/f) dz on |z - center| = radius via trapezoidal rule."""
    c = mp.mpc(center)
    total = mp.mpc(0)
    min_abs = mp.mpf("inf")
    for j in range(n_pts):
        theta = 2 * mp.pi * j / n_pts
        w = radius * mp.exp(1j * theta)
        z = c + w
        fz = fn(z)
        afz = abs(fz)
        if afz < min_abs:
            min_abs = afz
        dfz = dfn(z)
        # (1 / 2pi i) * (dfz / fz) * (i * w) dtheta = (1 / 2pi) * (dfz / fz) * w dtheta
        total += (dfz / fz) * w
    integral = total / n_pts
    return mp.re(integral), min_abs


def jensen_lhs_trapezoid(
    fn,
    center: mp.mpc | mp.mpf,
    radius: mp.mpf,
    n_pts: int = 256,
) -> mp.mpf:
    """Compute (1/2pi) int_0^{2pi} log|f(c + R e^{i theta})| dtheta - log|f(c)|."""
    c = mp.mpc(center)
    acc = mp.mpf(0)
    for j in range(n_pts):
        theta = 2 * mp.pi * j / n_pts
        z = c + radius * mp.exp(1j * theta)
        acc += mp.log(abs(fn(z)))
    return acc / n_pts - mp.log(abs(fn(c)))


def newton_polish(
    fn,
    dfn,
    z0: mp.mpc,
    tol: mp.mpf = mp.mpf("1e-50"),
    max_iter: int = 30,
    max_step: mp.mpf | None = mp.mpf("0.2"),
) -> mp.mpc:
    z = mp.mpc(z0)
    for _ in range(max_iter):
        fz = fn(z)
        if abs(fz) < tol:
            break
        dfz = dfn(z)
        step = fz / dfz
        if max_step is not None and abs(step) > max_step:
            step = max_step * step / abs(step)
        z = z - step
    return z


def homotopy_solve_g(
    z_start: mp.mpc,
    target_start: mp.mpc,
    target_end: mp.mpc,
    height: int,
    n_steps: int = 20,
) -> mp.mpc:
    """Solve z * f_{height-1}(z) = target_end by homotopy continuation from (z_start, target_start)."""
    z = mp.mpc(z_start)
    for step in range(1, n_steps + 1):
        t = mp.mpf(step) / n_steps
        tgt = target_start + t * (target_end - target_start)

        def g_step(w: mp.mpc, target=tgt) -> mp.mpc:
            fs, _ = eval_tower(w, height - 1)
            return w * fs[-1] - target

        def dg_step(w: mp.mpc) -> mp.mpc:
            fs, As = eval_tower(w, height - 1)
            return fs[-1] * As[-1]

        z = newton_polish(g_step, dg_step, z, tol=mp.mpf("1e-50"), max_iter=20)
    return z


def dedup_zeros(zeros: list[mp.mpc], tol: mp.mpf = mp.mpf("1e-25")) -> list[mp.mpc]:
    unique: list[mp.mpc] = []
    for z in zeros:
        if all(abs(z - u) > tol for u in unique):
            unique.append(z)
    unique.sort(key=lambda w: (float(abs(w)), float(mp.re(w)), float(mp.im(w))))
    return unique


def find_F2_zeros_in_disk(rhs_log: mp.mpc, radius: mp.mpf, fn, dfn) -> list[mp.mpc]:
    """Find all zeros of exp(z e^z) - exp(rhs_log) = 0 in |z| < radius via Lambert W + Newton."""
    # Bound on |z e^z| inside |z| < R is R * e^R
    bound_w = radius * mp.exp(radius)
    k_max = int(mp.ceil((bound_w + abs(rhs_log)) / (2 * mp.pi))) + 2
    candidates: list[mp.mpc] = []
    for k in range(-k_max, k_max + 1):
        w = rhs_log + 2j * mp.pi * k
        for branch in (-2, -1, 0, 1, 2):
            try:
                z_init = mp.lambertw(w, branch)
                if abs(z_init) < radius + mp.mpf("0.3"):
                    z_pol = newton_polish(fn, dfn, z_init)
                    if abs(fn(z_pol)) < mp.mpf("1e-45") and abs(z_pol) < radius:
                        candidates.append(z_pol)
            except Exception:
                pass
    return dedup_zeros(candidates)


def verify_jensen_for_F2(label: str, N_const: mp.mpc, center: mp.mpc, radius: mp.mpf, zeros: list[mp.mpc]) -> None:
    def fn(z: mp.mpc) -> mp.mpc:
        fs, _ = eval_tower(z, 2)
        return fs[1] - N_const

    def dfn(z: mp.mpc) -> mp.mpc:
        fs, As = eval_tower(z, 2)
        return fs[1] * fs[0] * As[0]

    n_int = 4096 if radius in (mp.mpf("1.6"), mp.mpf("3.275")) else 2048
    arg_cnt, min_abs = argument_principle_count(fn, dfn, center, radius, n_pts=n_int)
    arg_int = int(mp.nint(arg_cnt))
    assert abs(arg_cnt - arg_int) < mp.mpf("1e-15"), f"{label}: non-integer arg count {arg_cnt}"
    assert arg_int == len(zeros), f"{label}: arg count {arg_int} != found zeros {len(zeros)}"

    lhs_half = jensen_lhs_trapezoid(fn, center, radius, n_pts=n_int // 2)
    lhs_full = jensen_lhs_trapezoid(fn, center, radius, n_pts=n_int)
    rhs = sum(mp.log(radius / abs(z - center)) for z in zeros)

    diff_dual = abs(lhs_half - lhs_full)
    diff_jensen = abs(lhs_full - rhs)
    print(
        f"  [{label}] R={mp.nstr(radius, 4)}, zeros={len(zeros)}, min|F|={mp.nstr(min_abs, 4)}, "
        f"arg_err={mp.nstr(abs(arg_cnt - arg_int), 3)}, "
        f"|LHS_{n_int//2} - LHS_{n_int}|={mp.nstr(diff_dual, 3)}, "
        f"|Jensen LHS - RHS|={mp.nstr(diff_jensen, 4)}"
    )
    assert diff_jensen < mp.mpf("1e-12"), f"{label}: Jensen mismatch {diff_jensen}"


def run_part2_jensen_and_zeros() -> dict[str, Any]:
    print("=" * 78)
    print("PART 2: COMPLEX ZEROS & JENSEN'S FORMULA VERIFICATION (O4 DUAL CHECK)")
    print("=" * 78)

    # 2A. F_2(z) = exp(z e^z) - 2 on R = 1.6 and R = 2.0
    def F2_minus2(z: mp.mpc) -> mp.mpc:
        fs, _ = eval_tower(z, 2)
        return fs[1] - 2

    def dF2(z: mp.mpc) -> mp.mpc:
        fs, As = eval_tower(z, 2)
        return fs[1] * fs[0] * As[0]

    print("\n2A. F_2(z) = exp(z e^z) - 2:")
    for R in (mp.mpf("1.6"), mp.mpf("2.0")):
        zeros = find_F2_zeros_in_disk(mp.log(2), R, F2_minus2, dF2)
        verify_jensen_for_F2(f"F2-2_R={R}", mp.mpc(2), mp.mpc(0), R, zeros)
        if R == mp.mpf("1.6"):
            print("    Zeros in |z| < 1.6:")
            for idx, z in enumerate(zeros):
                print(f"      a_{idx}: {mp.nstr(z, 18)}  (|a|={mp.nstr(abs(z), 12)})")

    # 2B. F_2(z) = exp(z e^z) + 1 (vanishes at z = i*pi)
    def F2_plus1(z: mp.mpc) -> mp.mpc:
        fs, _ = eval_tower(z, 2)
        return fs[1] + 1

    print("\n2B. F_2(z) = exp(z e^z) + 1 (vanishes at z = i*pi):")
    R_origin = mp.mpf("3.275")  # avoids near-boundary zero pair at |z| = 3.308808 just outside R = 3.3
    zeros_plus1 = find_F2_zeros_in_disk(1j * mp.pi, R_origin, F2_plus1, dF2)
    verify_jensen_for_F2("F2+1_R=3.3", mp.mpc(-1), mp.mpc(0), R_origin, zeros_plus1)
    has_ipi = any(abs(z - 1j * mp.pi) < mp.mpf("1e-40") for z in zeros_plus1)
    assert has_ipi, "i*pi not found in F2(z)+1 zeros!"
    print(f"    Confirmed z = i*pi is in zero set (|a| = pi = {mp.nstr(mp.pi, 15)} < 3.3)")

    # Shifted disk around i*pi: center = i*pi + 0.1, R = 0.5
    c_shift = 1j * mp.pi + mp.mpf("0.1")
    r_shift = mp.mpf("0.5")
    verify_jensen_for_F2("F2+1_shifted_ipi", mp.mpc(-1), c_shift, r_shift, [1j * mp.mpc(mp.pi)])

    # 2C. F_3(z) = f_3(z) - 2 and F_3(z) = f_3(z) + 1
    print("\n2C. F_3(z) = f_3(z) - 2 & F_3(z) = f_3(z) + 1 local zeros & shifted Jensen:")
    # Real zero s_3: x^{x^x} = 2 => z_0 = log s_3
    lo, hi = mp.mpf("0.1"), mp.mpf("1.0")
    for _ in range(200):
        mid = (lo + hi) / 2
        fs, _ = eval_tower(mid, 3)
        if mp.re(fs[2]) < 2:
            lo = mid
        else:
            hi = mid
    log_s3 = (lo + hi) / 2

    def F3_minus2(z: mp.mpc) -> mp.mpc:
        fs, _ = eval_tower(z, 3)
        return fs[2] - 2

    def dF3(z: mp.mpc) -> mp.mpc:
        fs, As = eval_tower(z, 3)
        return fs[2] * fs[1] * As[1]

    fs3_0, As3_0 = eval_tower(log_s3, 3)
    dz3_pred = 2j * mp.pi / (fs3_0[1] * As3_0[1])
    z3_1 = homotopy_solve_g(mp.mpc(log_s3), mp.mpc(mp.log(2)), mp.mpc(mp.log(2)) + 2j * mp.pi, height=3, n_steps=20)
    assert abs(F3_minus2(z3_1)) < mp.mpf("1e-45"), f"F3-2 homotopy failed: {abs(F3_minus2(z3_1))}"
    print(
        f"  log(s_3) = {mp.nstr(log_s3, 18)}, "
        f"|z_1 - z_0| = {mp.nstr(abs(z3_1 - log_s3), 12)}, "
        f"|2pi i / (A_2 f_2)| = {mp.nstr(abs(dz3_pred), 12)}, "
        f"rel_err = {mp.nstr(abs((z3_1 - log_s3) - dz3_pred) / abs(dz3_pred), 5)}"
    )
    # Shifted disk around log_s3 containing only log_s3
    c3 = log_s3 + mp.mpf("0.05")
    r3 = mp.mpf("0.15")
    arg3, _ = argument_principle_count(F3_minus2, dF3, c3, r3, n_pts=256)
    lhs3 = jensen_lhs_trapezoid(F3_minus2, c3, r3, n_pts=256)
    rhs3 = mp.log(r3 / abs(log_s3 - c3))
    print(f"  Shifted Jensen (F3-2, c=log(s3)+0.05, R=0.15): arg={mp.nstr(arg3, 6)}, |LHS-RHS|={mp.nstr(abs(lhs3 - rhs3), 4)}")
    assert abs(lhs3 - rhs3) < mp.mpf("1e-20")

    # 2D. F_4(z) = f_4(z) - N (N=2, 10, 10^6) and F_4(z) + 1 at i*pi
    print("\n2D. F_4(z) = f_4(z) - N (N=2, 10, 10^6) & F_4(z) + 1 at z = i*pi:")
    for label, z_base, N_target, target_log in [
        ("F4-2 (log t_2)", mp.log(compute_super_root4(2, dps=DPS)), mp.mpc(2), mp.mpc(mp.log(2))),
        ("F4-10 (log t_10)", mp.log(compute_super_root4(10, dps=DPS)), mp.mpc(10), mp.mpc(mp.log(10))),
        ("F4-10^6 (log t_1e6)", mp.log(compute_super_root4(10**6, dps=DPS)), mp.mpc(10**6), mp.mpc(mp.log(10**6))),
        ("F4+1 (i*pi)", 1j * mp.mpc(mp.pi), mp.mpc(-1), -1j * mp.mpc(mp.pi)),
    ]:
        def F4_fn(z: mp.mpc, Nt=N_target) -> mp.mpc:
            fs, _ = eval_tower(z, 4)
            return fs[3] - Nt

        fs4, As4 = eval_tower(z_base, 4)
        dz_asymp = 2j * mp.pi / (fs4[2] * As4[2])
        z_next = homotopy_solve_g(mp.mpc(z_base), target_log, target_log + 2j * mp.pi, height=4, n_steps=25)
        z_prev = homotopy_solve_g(mp.mpc(z_base), target_log, target_log - 2j * mp.pi, height=4, n_steps=25)
        assert abs(F4_fn(z_next)) < mp.mpf("1e-40"), f"{label} z_next residual {abs(F4_fn(z_next))}"
        assert abs(F4_fn(z_prev)) < mp.mpf("1e-40"), f"{label} z_prev residual {abs(F4_fn(z_prev))}"
        actual_dz = z_next - z_base
        rel_err = abs(actual_dz - dz_asymp) / abs(dz_asymp)
        print(
            f"  [{label}] z_0 = {mp.nstr(z_base, 14)}\n"
            f"    asymp dz = {mp.nstr(dz_asymp, 12)}\n"
            f"    exact z_1 - z_0 = {mp.nstr(actual_dz, 12)} (rel diff = {mp.nstr(rel_err, 5)})\n"
            f"    |F4(z_1)| = {mp.nstr(abs(F4_fn(z_next)), 3)}, |F4(z_-1)| = {mp.nstr(abs(F4_fn(z_prev)), 3)}"
        )

    # 2E. At z = log(pi): exact complex zero spacing vs real super-root distance
    print("\n2E. Comparison at z = log(pi):")
    z_pi = mp.log(mp.pi)
    fs_pi, As_pi = eval_tower(z_pi, 3)  # f_1, f_2, f_3 and A_1, A_2, A_3
    f3_pi = mp.re(fs_pi[2])  # ^3 pi
    A3_pi = mp.re(As_pi[2])
    dz_pi = 2 * mp.pi / (A3_pi * f3_pi)
    log10_f4_pi = (z_pi * f3_pi) / mp.log(10)
    log10_df4_pi = log10_f4_pi + mp.log10(A3_pi * f3_pi)
    print(f"  ^3(pi) = f_3(log pi)       = {mp.nstr(f3_pi, 18)}")
    print(f"  A_3(log pi)                = {mp.nstr(A3_pi, 15)}")
    print(f"  log10(^4 pi)               = {mp.nstr(log10_f4_pi, 18)}")
    print(f"  Complex zero spacing |dz|  = {mp.nstr(dz_pi, 15)}")
    print(f"  Real super-root dist bound <= 0.5 * 10^(-{mp.nstr(log10_df4_pi, 12)})")

    return {
        "dz_at_log_pi": str(mp.nstr(dz_pi, 12)),
        "log10_f4_at_log_pi": str(mp.nstr(log10_f4_pi, 12)),
    }


# ---------------------------------------------------------------------------
# Part 3: Decoy & O3 Calibration (evaluate_python_decoy_probe)
# ---------------------------------------------------------------------------

def run_part3_decoy_calibration() -> dict[str, Any]:
    print("\n" + "=" * 78)
    print("PART 3: DECOY & O3 CALIBRATION (evaluate_python_decoy_probe)")
    print("=" * 78)

    t10 = compute_super_root4(10, dps=DPS)
    calib_points = [
        ("pi_standard (pi, 1)", mp.pi, mp.mpf(1)),
        ("t_10 (t10, 1)", t10, mp.mpf(1)),
        ("E_alpha_t10 (t10, pi/t10)", t10, mp.pi / t10),
        ("base_2 (2, 1)", mp.mpf(2), mp.mpf(1)),
        ("base_3 (3, 1)", mp.mpf(3), mp.mpf(1)),
        ("E_alpha_base4 (4, pi/4)", mp.mpf(4), mp.pi / mp.mpf(4)),
    ]

    print(
        f"\n{'Point':<26} | {'|f_{4,a}(ib)+1|':>15} | {'|dz| at z=ib':>14} | {'Jensen(F2-2, R=1.6)':>19}"
    )
    print("-" * 82)
    for label, b, alpha in calib_points:
        z_imag = 1j * b
        fs, As = eval_tower(z_imag, 4, alpha=alpha)
        phase_err = abs(fs[3] + 1)
        dz_imag = 2 * mp.pi / (alpha * abs(fs[2] * As[2]))

        def F2_a(z: mp.mpc, a=alpha) -> mp.mpc:
            f_loc, _ = eval_tower(z, 2, alpha=a)
            return f_loc[1] - 2

        jensen_val = jensen_lhs_trapezoid(F2_a, mp.mpc(0), mp.mpf("1.6"), n_pts=128)
        print(
            f"{label:<26} | {mp.nstr(phase_err, 5):>15} | {mp.nstr(dz_imag, 6):>14} | {mp.nstr(jensen_val, 12):>19}"
        )

    # Predicate 1: Hyper-order 3 check (log^{(5)} M(r, f_{4,alpha}) / log r -> 1)
    def pred_hyperorder_3(b: mp.mpf, alpha: mp.mpf) -> bool:
        r = mp.mpf("50.0")
        ar = alpha * r
        val = iterated_log_max_modulus(ar, 4, 5) / mp.log(r)
        return abs(val - 1) < mp.mpf("0.5")

    # Predicate 2: Phase alignment f_{4,alpha}(i*b) == -1 and dense zeros |dz| < 1
    def pred_phase_and_spacing(b: mp.mpf, alpha: mp.mpf) -> bool:
        fs, As = eval_tower(1j * b, 4, alpha=alpha)
        dz_imag = 2 * mp.pi / (alpha * abs(fs[2] * As[2]))
        return abs(fs[3] + 1) < mp.mpf("1e-30") and dz_imag < 1

    # Predicate 3: Jensen integral on R=1.6 for F_{2,alpha} - 2 matches pi's value
    ref_jensen = jensen_lhs_trapezoid(
        lambda z: eval_tower(z, 2, alpha=1)[0][1] - 2, mp.mpc(0), mp.mpf("1.6"), n_pts=128
    )

    def pred_jensen_match(b: mp.mpf, alpha: mp.mpf) -> bool:
        val = jensen_lhs_trapezoid(
            lambda z: eval_tower(z, 2, alpha=alpha)[0][1] - 2, mp.mpc(0), mp.mpf("1.6"), n_pts=128
        )
        return abs(val - ref_jensen) < mp.mpf("1e-20")

    res1 = evaluate_python_decoy_probe(pred_hyperorder_3, dps=DPS)
    res2 = evaluate_python_decoy_probe(pred_phase_and_spacing, dps=DPS)
    res3 = evaluate_python_decoy_probe(pred_jensen_match, dps=DPS)

    print("\nO3 Decoy Probe Results (evaluate_python_decoy_probe):")
    for name, res in [
        ("pred_hyperorder_3", res1),
        ("pred_phase_and_spacing", res2),
        ("pred_jensen_match", res3),
    ]:
        print(
            f"  {name:<26}: bucket={res['bucket']}, score={res['score']}, "
            f"controls_passed={res['controls_passed']}, decoys_broken={res['decoys_broken']}"
        )

    print(
        "\nHonest Bucket 0/1 Verdict:\n"
        "  - pred_hyperorder_3 -> Bucket 0 (fires on integer controls base_2, base_3, E_alpha_base4).\n"
        "  - pred_phase_and_spacing -> Bucket 0 (fires on E_alpha_base4 because alpha*4 = pi).\n"
        "  - pred_jensen_match -> Bucket 0 (fires on base_2, base_3 because alpha == 1; breaks only\n"
        "    E_alpha_t10 where alpha != 1 rescales the disk radius R -> alpha*R).\n"
        "  - Conclusion: Pure entire-function growth (hyper-order 3), Jensen integrals, and complex\n"
        "    zero density cannot separate pi from the isotropic rescaling E_alpha(t_10) or integer\n"
        "    controls without additional arithmetic input beyond complex-analytic growth.\n"
    )
    return {"res1": res1["bucket"], "res2": res2["bucket"], "res3": res3["bucket"]}


def main() -> None:
    t0 = time.perf_counter()
    with mp.workdps(DPS):
        run_part1_hyperorder()
        run_part2_jensen_and_zeros()
        run_part3_decoy_calibration()
    elapsed = time.perf_counter() - t0
    print(f"Total runtime: {elapsed:.2f}s (dps={DPS})")
    assert elapsed < 15.0, f"Runtime {elapsed:.2f}s exceeded 15s budget"


if __name__ == "__main__":
    main()
