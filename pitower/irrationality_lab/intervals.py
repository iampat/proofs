"""Rigorous mpmath.iv interval-arithmetic primitives for irrationality-measure certification."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import mpmath as mp
import sympy as sp


@dataclass(frozen=True)
class CertifiedComplexRoot:
    """Interval enclosure of a simple complex polynomial root certified via Krawczyk."""

    box: mp.iv.mpc
    abs_interval: mp.iv.mpf
    log_abs_interval: mp.iv.mpf


def iv_mpf_from_fraction(frac: Fraction, dps: int) -> mp.iv.mpf:
    """Convert an exact rational Fraction into an mpmath.iv.mpf enclosure."""
    mp.iv.dps = dps
    return mp.iv.mpf(frac.numerator) / mp.iv.mpf(frac.denominator)


def iv_eval_poly(coeffs_desc: list[mp.iv.mpc], z_val: mp.iv.mpc) -> mp.iv.mpc:
    """Evaluate polynomial (highest-degree coeff first) using Horner's scheme in mp.iv."""
    acc = mp.iv.mpc(0)
    for c in coeffs_desc:
        acc = acc * z_val + c
    return acc


def iv_poly_derivative(coeffs_desc: list[mp.iv.mpc]) -> list[mp.iv.mpc]:
    """Return derivative polynomial coefficients (highest-degree coeff first)."""
    deg = len(coeffs_desc) - 1
    return [c * (deg - i) for i, c in enumerate(coeffs_desc[:-1])]


def _split_complex_iv(z_box: mp.iv.mpc) -> tuple[mp.iv.mpf, mp.iv.mpf]:
    return z_box.real, z_box.imag


def boxes_disjoint(a: mp.iv.mpc, b: mp.iv.mpc) -> bool:
    """Return True iff two complex interval boxes have empty intersection."""
    re_disjoint = (a.real.b < b.real.a) or (b.real.b < a.real.a)
    im_disjoint = (a.imag.b < b.imag.a) or (b.imag.b < a.imag.a)
    return bool(re_disjoint or im_disjoint)


def certify_polynomial_roots_iv(
    coeffs_desc_exact: list[tuple[Fraction, Fraction]],
    dps: int = 80,
    initial_radius_exp: int = -20,
) -> list[CertifiedComplexRoot]:
    """Find and rigorously certify all simple roots of a polynomial in mpmath.iv.

    Args:
        coeffs_desc_exact: Polynomial coefficients [(re_frac, im_frac), ...] from highest degree to 0.
        dps: Working decimal precision for interval arithmetic.
        initial_radius_exp: Base-10 exponent for initial Krawczyk enclosure radius.

    Returns:
        List of CertifiedComplexRoot objects, sorted by |root| lower bound.
    """
    mp.mp.dps = dps + 40
    mp.iv.dps = dps

    coeffs_mp = [
        mp.mpc(mp.mpf(r.numerator) / r.denominator, mp.mpf(i.numerator) / i.denominator)
        for r, i in coeffs_desc_exact
    ]
    coeffs_iv = [
        mp.iv.mpc(iv_mpf_from_fraction(r, dps), iv_mpf_from_fraction(i, dps))
        for r, i in coeffs_desc_exact
    ]
    dcoeffs_iv = iv_poly_derivative(coeffs_iv)
    dcoeffs_mp = [
        c * (len(coeffs_mp) - 1 - idx) for idx, c in enumerate(coeffs_mp[:-1])
    ]

    approx_roots = mp.polyroots(
        coeffs_mp, maxsteps=500, extraprec=max(80, dps)
    )
    deg = len(coeffs_desc_exact) - 1
    if len(approx_roots) != deg:
        raise ValueError(f"Expected {deg} roots, got {len(approx_roots)}")

    certified: list[CertifiedComplexRoot] = []
    base_radius = mp.mpf(10) ** initial_radius_exp

    for r_approx in approx_roots:
        # Polish midpoint at high mp precision before interval contraction.
        m_val = r_approx
        for _ in range(6):
            p_m = mp.mpc(0)
            for c in coeffs_mp:
                p_m = p_m * m_val + c
            dp_m = mp.mpc(0)
            for c in dcoeffs_mp:
                dp_m = dp_m * m_val + c
            if abs(dp_m) == 0:
                raise ValueError("Vanishing derivative at candidate root; non-simple root.")
            m_val = m_val - p_m / dp_m

        m_iv = mp.iv.mpc(mp.iv.mpf(m_val.real), mp.iv.mpf(m_val.imag))
        dp_m = mp.mpc(0)
        for c in dcoeffs_mp:
            dp_m = dp_m * m_val + c
        y_mp = 1 / dp_m
        y_iv = mp.iv.mpc(mp.iv.mpf(y_mp.real), mp.iv.mpf(y_mp.imag))

        rad = base_radius
        contracted_box: mp.iv.mpc | None = None
        for _ in range(8):
            x_re = mp.iv.mpf([m_val.real - rad, m_val.real + rad])
            x_im = mp.iv.mpf([m_val.imag - rad, m_val.imag + rad])
            x_box = mp.iv.mpc(x_re, x_im)
            p_m_iv = iv_eval_poly(coeffs_iv, m_iv)
            dp_x_iv = iv_eval_poly(dcoeffs_iv, x_box)
            k_box = m_iv - y_iv * p_m_iv + (mp.iv.mpc(1) - y_iv * dp_x_iv) * (x_box - m_iv)
            if (
                k_box.real.a > x_box.real.a
                and k_box.real.b < x_box.real.b
                and k_box.imag.a > x_box.imag.a
                and k_box.imag.b < x_box.imag.b
            ):
                # Refine once more inside contracted K(X)
                x_box = k_box
                dp_x_iv = iv_eval_poly(dcoeffs_iv, x_box)
                k_box2 = m_iv - y_iv * p_m_iv + (mp.iv.mpc(1) - y_iv * dp_x_iv) * (x_box - m_iv)
                if (
                    k_box2.real.a >= x_box.real.a
                    and k_box2.real.b <= x_box.real.b
                    and k_box2.imag.a >= x_box.imag.a
                    and k_box2.imag.b <= x_box.imag.b
                ):
                    contracted_box = k_box2
                else:
                    contracted_box = k_box
                break
            rad *= mp.mpf(10) ** 3

        if contracted_box is None:
            raise RuntimeError(f"Krawczyk root certification failed near {m_val}")

        abs_iv = abs(contracted_box)
        log_abs_iv = mp.iv.log(abs_iv)
        certified.append(
            CertifiedComplexRoot(
                box=contracted_box,
                abs_interval=abs_iv,
                log_abs_interval=log_abs_iv,
            )
        )

    for i in range(len(certified)):
        for j in range(i + 1, len(certified)):
            if not boxes_disjoint(certified[i].box, certified[j].box):
                raise RuntimeError("Certified root enclosures overlap; cannot guarantee distinctness.")

    certified.sort(key=lambda item: item.abs_interval.a)
    return certified


def certify_digamma_diff_iv(
    a_frac: Fraction,
    b_frac: Fraction,
    dps: int = 50,
    cutoff_k: int = 28,
    euler_maclaurin_order: int = 8,
) -> mp.iv.mpf:
    """Compute a rigorous mpmath.iv.mpf enclosure for psi(b) - psi(a) for 0 < a <= b.

    Uses the prime-valuation sum sum_{k=0}^inf (1/(k+a) - 1/(k+b)) and the
    Euler-Maclaurin expansion on the completely monotone tail k >= cutoff_k,
    where the remainder strictly lies between 0 and the first omitted Bernoulli term.
    """
    if a_frac <= 0 or b_frac < a_frac:
        raise ValueError(f"Require 0 < a <= b, got a={a_frac}, b={b_frac}")
    mp.mp.dps = dps + 20
    mp.iv.dps = dps
    if a_frac == b_frac:
        return mp.iv.mpf(0)

    a_iv = iv_mpf_from_fraction(a_frac, dps)
    b_iv = iv_mpf_from_fraction(b_frac, dps)

    partial = mp.iv.mpf(0)
    for k in range(cutoff_k):
        partial += 1 / (k + a_iv) - 1 / (k + b_iv)

    k_iv = mp.iv.mpf(cutoff_k)
    tail = mp.iv.log((k_iv + b_iv) / (k_iv + a_iv)) + mp.iv.mpf("0.5") * (
        1 / (k_iv + a_iv) - 1 / (k_iv + b_iv)
    )

    for j in range(1, euler_maclaurin_order + 1):
        b2j_sym = sp.bernoulli(2 * j)
        b2j_frac = Fraction(int(b2j_sym.p), int(b2j_sym.q))
        b2j_iv = iv_mpf_from_fraction(b2j_frac, dps)
        tail += (b2j_iv / (2 * j)) * ((k_iv + a_iv) ** (-2 * j) - (k_iv + b_iv) ** (-2 * j))

    next_j = euler_maclaurin_order + 1
    b_next_sym = sp.bernoulli(2 * next_j)
    b_next_frac = Fraction(int(b_next_sym.p), int(b_next_sym.q))
    b_next_iv = iv_mpf_from_fraction(b_next_frac, dps)
    rem_bound = (b_next_iv / (2 * next_j)) * (
        (k_iv + a_iv) ** (-2 * next_j) - (k_iv + b_iv) ** (-2 * next_j)
    )
    lo = min(mp.iv.mpf(0).a, rem_bound.a)
    hi = max(mp.iv.mpf(0).b, rem_bound.b)
    rem_iv = mp.iv.mpf([lo, hi])
    return partial + tail + rem_iv


def interval_to_str_pair(iv_val: mp.iv.mpf, digits: int = 24) -> list[str]:
    """Format an mpmath.iv.mpf [lo, hi] rigorously as scalar endpoint strings."""
    lo_val = mp.mpf(iv_val.a) if hasattr(iv_val.a, "a") else iv_val.a
    hi_val = mp.mpf(iv_val.b) if hasattr(iv_val.b, "b") else iv_val.b
    if hasattr(lo_val, "a"):
        lo_val = lo_val.a
    if hasattr(hi_val, "b"):
        hi_val = hi_val.b
    return [mp.nstr(mp.mpf(str(lo_val).strip("[]").split(",")[0]), digits), mp.nstr(mp.mpf(str(hi_val).strip("[]").split(",")[-1]), digits)]


def scalar_upper_bound_str(iv_val: mp.iv.mpf, digits: int = 18) -> str:
    """Format the upper endpoint of an mpmath.iv.mpf as a clean scalar string."""
    return interval_to_str_pair(iv_val, digits=digits)[1]


def intervals_overlap(a: mp.iv.mpf, b: mp.iv.mpf) -> bool:
    """Return True iff closed intervals a and b intersect."""
    return bool(max(a.a, b.a) <= min(a.b, b.b))
