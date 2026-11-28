"""Explicit 3-term degeneracy rejection guard for pi irrationality-measure claims."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import sympy as sp


class ThreeTermDegeneracyError(ValueError):
    """Raised when a candidate linear form has a non-collapsing ln(2) term (c_n != 0)."""


@dataclass(frozen=True)
class LinearFormDecomposition:
    """Symbolic/exact decomposition of an integral form into a_n + b_n*pi + c_n*ln(2)."""

    label: str
    a_re: Fraction
    a_im: Fraction
    b_re: Fraction
    b_im: Fraction
    c_ln2_re: Fraction
    c_ln2_im: Fraction

    @property
    def has_nonvanishing_ln2(self) -> bool:
        return self.c_ln2_re != 0 or self.c_ln2_im != 0

    @property
    def has_nonvanishing_pi(self) -> bool:
        return self.b_re != 0 or self.b_im != 0


def assert_two_term_pi_form(form: LinearFormDecomposition) -> None:
    """Reject any integral form containing a non-collapsing c_n * ln(2) component (c_n != 0)."""
    if form.has_nonvanishing_ln2:
        raise ThreeTermDegeneracyError(
            f"Rejected '{form.label}': non-collapsing 3-term linear form in (1, pi, ln 2) "
            f"with c_n = ({form.c_ln2_re}) + i*({form.c_ln2_im}) != 0 cannot directly claim "
            "a 2-term irrationality measure mu(pi)."
        )
    if not form.has_nonvanishing_pi:
        raise ThreeTermDegeneracyError(
            f"Rejected '{form.label}': degenerate pi coefficient b_n == 0."
        )


def decompose_pole_logarithms_on_interval(
    residues_at_poles: list[tuple[sp.Expr, sp.Expr]],
    start_point: sp.Expr,
    end_point: sp.Expr,
    label: str = "contour_integral",
) -> LinearFormDecomposition:
    """Extract exact (pi, ln 2) coefficients from simple-pole residues along a contour.

    For each simple pole p with residue R_p, integrating R_p / (z - p) from z_0 to z_1
    contributes R_p * log((z_1 - p) / (z_0 - p)).
    Combines poles with matching residues first (so Machin-like products such as
    ((4+2i)/(4-2i)) * ((6+2i)/(6-2i)) = i collapse directly before log/arg extraction),
    then decomposes into multiples of pi and ln(2).
    """
    nonzero_terms = [
        (pole, sp.simplify(res))
        for pole, res in residues_at_poles
        if sp.simplify(res) != 0
    ]

    # Group by residue up to sign so +res*log(r1) - res*log(r2) = res*log(r1/r2) combines
    grouped: dict[sp.Expr, sp.Expr] = {}
    for pole, res in nonzero_terms:
        ratio = sp.simplify((end_point - pole) / (start_point - pole))
        neg_res = sp.simplify(-res)
        if res in grouped:
            grouped[res] = sp.simplify(grouped[res] * ratio)
        elif neg_res in grouped:
            grouped[neg_res] = sp.simplify(grouped[neg_res] / ratio)
        else:
            grouped[res] = ratio

    b_expr = sp.Integer(0)
    c_ln2_expr = sp.Integer(0)

    for res, ratio in grouped.items():
        norm_sq = sp.simplify(ratio * sp.conjugate(ratio))
        if norm_sq != 1:
            log_ratio_2 = sp.simplify(sp.log(norm_sq, 2))
            if not log_ratio_2.is_Rational:
                raise ThreeTermDegeneracyError(
                    f"Rejected '{label}': combined pole ratio norm^2 = {norm_sq} "
                    "introduces a non-2 logarithm."
                )
            c_ln2_expr += res * (log_ratio_2 / 2)

        arg_over_pi = sp.simplify(sp.arg(ratio) / sp.pi)
        if not arg_over_pi.is_Rational:
            raise ThreeTermDegeneracyError(
                f"Rejected '{label}': combined pole ratio {ratio} produces non-rational "
                f"pi multiple arg/pi = {arg_over_pi}."
            )
        b_expr += sp.I * res * arg_over_pi

    b_re, b_im = sp.re(sp.expand(b_expr)), sp.im(sp.expand(b_expr))
    c_re, c_im = sp.re(sp.expand(c_ln2_expr)), sp.im(sp.expand(c_ln2_expr))

    def _to_frac(e: sp.Expr) -> Fraction:
        r = sp.Rational(sp.simplify(e))
        return Fraction(int(r.p), int(r.q))

    return LinearFormDecomposition(
        label=label,
        a_re=Fraction(0),
        a_im=Fraction(0),
        b_re=_to_frac(b_re),
        b_im=_to_frac(b_im),
        c_ln2_re=_to_frac(c_re),
        c_ln2_im=_to_frac(c_im),
    )


def check_rational_integral_3term_collapse(
    rational_expr: sp.Expr,
    var: sp.Symbol,
    start_point: sp.Expr,
    end_point: sp.Expr,
    label: str = "rational_integral",
) -> LinearFormDecomposition:
    """Compute exact poles/residues of a rational integrand and verify whether ln 2 collapses."""
    _, den = sp.fraction(sp.together(rational_expr))
    poles = list(sp.roots(sp.Poly(den, var)).keys())
    residues = [(p, sp.residue(rational_expr, var, p)) for p in poles]
    decomp = decompose_pole_logarithms_on_interval(
        residues, start_point, end_point, label=label
    )
    assert_two_term_pi_form(decomp)
    return decomp
