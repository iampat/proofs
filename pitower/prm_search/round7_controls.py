"""Round 7 Phase 0: numerical controls, the tower-of-e benchmark and tree coefficients.

This module serves `purposes_round7.md` section 5 (tests A5 and A6), section 7 (lenses L1, L5 and
L11) and section 10 (the numerics row of the model table). Its bearing is `tool`: the results are
inputs for thinkers and breakers. Nothing here moves the distance.

Contents
--------
1. Exact dyadic helpers and precision guards.
2. Negative controls (A5): bases 2 and 3, real fourth super-roots ``t_N``, the sensitivity of
   ``x -> tet4(x)`` at ``x = pi``, and odd multiples of ``pi``.
3. Positive controls (A6): ``tet3(pi)``, the parameters of ``tet4(e)``, and certified fractional
   parts of ``tet4(b)`` computed by two libraries.
4. Lens L1: scaling ladder, bit-dependence experiment and cost model for ``b = pi``.
5. Form F7: labelled rooted trees of bounded height, for lenses L5 and L11.
6. Command line: ``python -m prm_search.round7_controls <command>`` (run from ``pitower/``).

Notation: ``tet1(b) = b`` and ``tet(h+1)(b) = b ** tet_h(b)``; for ``b > 1`` every tower is real,
positive and strictly increasing in ``b``.

How enclosures are certified
----------------------------
Method ``mpfr`` (gmpy2 over MPFR): the tower is evaluated twice, once with every operation rounded
down and once with every operation rounded up. MPFR returns the correctly rounded result in the
requested direction. Every map in the chain (``log``, multiplication of positive numbers,
``exp``) is increasing on the arguments used, so the two results bracket the exact value.

Method ``iv`` (mpmath.iv): the same chain in mpmath interval arithmetic. It is an independent
implementation of ``exp`` and ``log``, used as the second method of oracle rule O4.

Integer parts and decimal digits are read from the exact dyadic endpoints ``man * 2**exp`` with
Python integer arithmetic, so no rounding enters after an enclosure has been computed.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import heapq
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Iterator, Literal, Sequence

import gmpy2
from gmpy2 import mpfr
import mpmath as mp
from mpmath import iv

PITOWER_DIR = Path(__file__).resolve().parent.parent

# Bases of the A5 negative controls and the super-roots required by the Round 7 brief.
SUPER_ROOT_TARGETS: tuple[int, ...] = (2, 3, 10, 65536)
# Odd multiples of pi for the control "e^{ix} = -1 holds, 3 < x < 4 fails".
ODD_MULTIPLES: tuple[int, ...] = (3, 5, -1)
# Scaling ladder for lens L1 (rational bases are exact fractions; "e" is Euler's number).
DEFAULT_LADDER: tuple[str, ...] = ("3/2", "21/10", "23/10", "5/2", "13/5", "53/20", "27/10", "e", "11/4")
LONG_LADDER_RUNG = "14/5"
# Rungs at or above this working precision enter the cost fit; smaller ones measure overhead.
FIT_MIN_PRECISION_BITS = 100_000
# Fixed headroom (bits) added on top of the error-amplification estimate of a tower chain.
HEADROOM_BITS = 64
# Bound in Lemma "nearest super-root": half-width of the neighbourhood J of pi is 2**PI_NEIGHBOURHOOD_LOG2.
PI_NEIGHBOURHOOD_LOG2 = -40
# Labelled rooted trees: heights and the largest number of nodes required by the brief.
TREE_HEIGHTS: tuple[int, ...] = (1, 2, 3, 4)
TREE_M_MAX = 30
TREE_PRIMES: tuple[int, ...] = (2, 3, 5, 7)
# Comparison record: the 314-trillion-digit computation of pi cited in compute_frontier (Round 3).
PI_RECORD_DECIMAL_DIGITS = 314 * 10**12


# ---------------------------------------------------------------------------
# 1. Exact dyadic helpers and precision guards
# ---------------------------------------------------------------------------


@contextmanager
def precision_bits(prec: int) -> Iterator[None]:
    """Set mpmath's real and interval precision to ``prec`` bits; restore both afterwards.

    Other test suites in the same pytest session change ``mp.dps`` and ``iv.dps``; every
    computation in this module runs inside this guard.
    """
    old_mp, old_iv = mp.mp.prec, iv.prec
    mp.mp.prec = prec
    iv.prec = prec
    try:
        yield
    finally:
        mp.mp.prec = old_mp
        iv.prec = old_iv


@dataclass(frozen=True)
class Dyadic:
    """The exact number ``man * 2**exp``."""

    man: int
    exp: int

    @classmethod
    def from_int(cls, n: int) -> "Dyadic":
        return cls(int(n), 0)

    @classmethod
    def from_mpf(cls, value: Any) -> "Dyadic":
        """Exact value of an mpmath real, or of a raw mpf tuple ``(sign, man, exp, bc)``."""
        tup = value if isinstance(value, tuple) else value._mpf_
        sign, man, exp, _bc = tup
        man = int(man)
        if man == 0:
            if int(exp) != 0:
                raise ValueError(f"not a finite number: {tup!r}")
            return cls(0, 0)
        return cls(-man if sign else man, int(exp))

    @classmethod
    def from_mpfr(cls, value: mpfr) -> "Dyadic":
        """Exact value of a gmpy2 ``mpfr``."""
        if not gmpy2.is_finite(value):
            raise ValueError(f"not a finite number: {value!r}")
        if value == 0:
            return cls(0, 0)
        man, exp = value.as_mantissa_exp()
        return cls(int(man), int(exp))

    def normalized(self) -> "Dyadic":
        """The same number with an odd mantissa (or ``0 * 2**0``), so equal numbers compare equal."""
        if self.man == 0:
            return Dyadic(0, 0)
        tz = (self.man & -self.man).bit_length() - 1
        return Dyadic(self.man >> tz, self.exp + tz)

    def __sub__(self, other: "Dyadic") -> "Dyadic":
        e = min(self.exp, other.exp)
        return Dyadic((self.man << (self.exp - e)) - (other.man << (other.exp - e)), e)

    def __add__(self, other: "Dyadic") -> "Dyadic":
        e = min(self.exp, other.exp)
        return Dyadic((self.man << (self.exp - e)) + (other.man << (other.exp - e)), e)

    def sign(self) -> int:
        return (self.man > 0) - (self.man < 0)

    def compare(self, other: "Dyadic") -> int:
        return (self - other).sign()

    def floor(self) -> int:
        return self.man << self.exp if self.exp >= 0 else self.man >> (-self.exp)

    def log2_abs(self) -> float:
        if self.man == 0:
            return float("-inf")
        return math.log2(abs(self.man)) + self.exp

    def digits_after_point(self, n: int) -> str:
        """``floor(value * 10**n)`` as ``n`` digits, for ``0 <= value < 1``."""
        if self.man < 0 or self.floor() != 0:
            raise ValueError("digits_after_point needs 0 <= value < 1")
        if self.exp >= 0:
            return "0" * n
        return f"{(self.man * 10**n) >> (-self.exp):0{n}d}"

    def to_mpf(self) -> mp.mpf:
        """The same number as an mpmath real, exactly (``mp.mpf(tuple)`` would round; ``make_mpf`` does not)."""
        return mp.make_mpf(mp.libmp.from_man_exp(self.man, self.exp))


def _common_prefix(a: str, b: str) -> str:
    return os.path.commonprefix([a, b])


@dataclass(frozen=True)
class FractionReading:
    """What a dyadic enclosure ``[lo, hi]`` of a positive real certifies about its integer part.

    ``certified_non_integer`` is True exactly when ``floor(lo) == floor(hi)`` and ``lo`` is not
    itself an integer: then ``floor(lo) < lo <= x <= hi < floor(lo) + 1``. The certified
    fractional digits are the common prefix of the truncated digits of both endpoints;
    truncation is monotone, so every number in ``[lo, hi]`` has the same leading digits.
    """

    floor_equal: bool
    certified_non_integer: bool
    integer_part: int | None
    frac_digits_lower: str
    frac_digits_upper: str
    frac_digits_certified: str
    log2_width: float
    log2_distance_to_integers_lower_bound: float | None


def read_enclosure(lo: Dyadic, hi: Dyadic, n_digits: int = 40) -> FractionReading:
    """Read the integer part, the certified fractional digits and the distance to Z from ``[lo, hi]``."""
    if lo.compare(hi) > 0:
        raise ValueError("enclosure has lo > hi")
    if lo.sign() <= 0:
        raise ValueError("read_enclosure expects a positive enclosure")
    width = hi - lo
    f_lo, f_hi = lo.floor(), hi.floor()
    if f_lo != f_hi:
        return FractionReading(
            floor_equal=False,
            certified_non_integer=False,
            integer_part=None,
            frac_digits_lower="",
            frac_digits_upper="",
            frac_digits_certified="",
            log2_width=width.log2_abs(),
            log2_distance_to_integers_lower_bound=None,
        )
    frac_lo = lo - Dyadic.from_int(f_lo)
    frac_hi = hi - Dyadic.from_int(f_lo)
    d_lo = frac_lo.digits_after_point(n_digits)
    d_hi = frac_hi.digits_after_point(n_digits)
    certified = frac_lo.man > 0
    dist: float | None = None
    if certified:
        to_next = Dyadic.from_int(1) - frac_hi
        dist = min(frac_lo.log2_abs(), to_next.log2_abs())
    return FractionReading(
        floor_equal=True,
        certified_non_integer=certified,
        integer_part=f_lo,
        frac_digits_lower=d_lo,
        frac_digits_upper=d_hi,
        frac_digits_certified=_common_prefix(d_lo, d_hi),
        log2_width=width.log2_abs(),
        log2_distance_to_integers_lower_bound=dist,
    )


def _iv_bounds(x: Any) -> tuple[Dyadic, Dyadic]:
    lo, hi = x._mpi_
    return Dyadic.from_mpf(lo), Dyadic.from_mpf(hi)


def _iv_str(x: Any, digits: int = 30) -> tuple[str, str]:
    lo, hi = x._mpi_
    return mp.nstr(mp.make_mpf(lo), digits), mp.nstr(mp.make_mpf(hi), digits)


def _iv_point(value: Dyadic) -> Any:
    """A degenerate interval at an exact dyadic (exact when the current precision holds it)."""
    return iv.mpf(value.to_mpf())


def peak_rss_bytes() -> int | None:
    """Peak resident set size of this process (``ru_maxrss`` is bytes on macOS, KiB on Linux)."""
    try:
        import resource
    except ImportError:  # pragma: no cover - non-POSIX
        return None
    ru = int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    return ru if sys.platform == "darwin" else ru * 1024


# ---------------------------------------------------------------------------
# Tower bases and the two certified evaluation methods
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TowerBase:
    """A base ``b > 1``: a rational number, ``e`` or ``pi``, optionally plus ``2**(-shift_bits)``."""

    label: str
    kind: Literal["rational", "e", "pi"]
    rational: Fraction | None = None
    shift_bits: int | None = None


def parse_base(label: str) -> TowerBase:
    """Parse ``"e"``, ``"pi"``, ``"p/q"`` or a decimal string such as ``"2.6"``."""
    text = label.strip()
    if text == "e":
        return TowerBase(label="e", kind="e")
    if text == "pi":
        return TowerBase(label="pi", kind="pi")
    value = Fraction(text)
    if value <= 1:
        raise ValueError(f"tower bases must exceed 1, got {label!r}")
    return TowerBase(label=text, kind="rational", rational=value)


def perturbed_base(base: TowerBase, shift_bits: int) -> TowerBase:
    """The base ``b + 2**(-shift_bits)``."""
    if base.shift_bits is not None:
        raise ValueError("base is already perturbed")
    return TowerBase(
        label=f"{base.label}+2^-{shift_bits}",
        kind=base.kind,
        rational=base.rational,
        shift_bits=shift_bits,
    )


def _mpfr_base_and_log(base: TowerBase) -> tuple[mpfr, mpfr]:
    """The base and its logarithm, rounded in the direction of the current gmpy2 context."""
    if base.kind == "e":
        b = gmpy2.exp(mpfr(1))
    elif base.kind == "pi":
        b = gmpy2.const_pi()
    else:
        assert base.rational is not None
        b = mpfr(base.rational.numerator) / base.rational.denominator
    if base.shift_bits is not None:
        b = b + gmpy2.mul_2exp(mpfr(1), -base.shift_bits)
    if base.kind == "e" and base.shift_bits is None:
        ln_b = mpfr(1)  # log e = 1 exactly
    else:
        ln_b = gmpy2.log(b)
    return b, ln_b


def mpfr_tower_endpoint(base: TowerBase, height: int, prec: int, upward: bool) -> tuple[Dyadic, float]:
    """``tet_height(base)`` with every MPFR operation rounded down (``upward=False``) or up.

    Returns the exact dyadic result and the elapsed wall-clock seconds.
    """
    if height < 1:
        raise ValueError("height must be at least 1")
    rnd = gmpy2.RoundUp if upward else gmpy2.RoundDown
    t0 = time.perf_counter()
    with gmpy2.context(
        gmpy2.get_context(),
        precision=prec,
        round=rnd,
        emax=gmpy2.get_emax_max(),
        emin=gmpy2.get_emin_min(),
    ):
        b, ln_b = _mpfr_base_and_log(base)
        if ln_b <= 0:
            raise ValueError("the directed-rounding chain needs log(base) > 0")
        t = b
        for _ in range(height - 1):
            t = gmpy2.exp(t * ln_b)
        result = Dyadic.from_mpfr(t)
    return result, time.perf_counter() - t0


def _mpfr_endpoint_job(args: tuple[TowerBase, int, int, bool]) -> tuple[Dyadic, float]:
    return mpfr_tower_endpoint(*args)


def mpfr_tower_bounds(
    base: TowerBase, height: int, prec: int, parallel: bool = False
) -> tuple[Dyadic, Dyadic, float, float]:
    """Certified enclosure ``[lo, hi]`` of ``tet_height(base)`` by MPFR directed rounding.

    Returns ``(lo, hi, seconds_lower_chain, seconds_upper_chain)``. With ``parallel=True`` the two
    chains run in two worker processes.
    """
    if parallel:
        with ProcessPoolExecutor(max_workers=2) as pool:
            fut_lo = pool.submit(_mpfr_endpoint_job, (base, height, prec, False))
            fut_hi = pool.submit(_mpfr_endpoint_job, (base, height, prec, True))
            lo, t_lo = fut_lo.result()
            hi, t_hi = fut_hi.result()
    else:
        lo, t_lo = mpfr_tower_endpoint(base, height, prec, upward=False)
        hi, t_hi = mpfr_tower_endpoint(base, height, prec, upward=True)
    return lo, hi, t_lo, t_hi


def _iv_base_and_log(base: TowerBase) -> tuple[Any, Any]:
    if base.kind == "e":
        b = iv.e
    elif base.kind == "pi":
        b = iv.pi
    else:
        assert base.rational is not None
        b = iv.mpf(base.rational.numerator) / iv.mpf(base.rational.denominator)
    if base.shift_bits is not None:
        b = b + iv.mpf(mp.ldexp(mp.mpf(1), -base.shift_bits))
    if base.kind == "e" and base.shift_bits is None:
        ln_b = iv.mpf(1)
    else:
        ln_b = iv.log(b)
    return b, ln_b


def iv_tower_bounds(base: TowerBase, height: int, prec: int) -> tuple[Dyadic, Dyadic, float]:
    """Enclosure ``[lo, hi]`` of ``tet_height(base)`` in mpmath interval arithmetic at ``prec`` bits."""
    t0 = time.perf_counter()
    with precision_bits(prec):
        b, ln_b = _iv_base_and_log(base)
        t = b
        for _ in range(height - 1):
            t = iv.exp(t * ln_b)
        lo, hi = _iv_bounds(t)
    return lo, hi, time.perf_counter() - t0


@dataclass(frozen=True)
class TowerParameters:
    """Size, precision budget and sensitivity of ``tet_height(base)``, from a low-precision enclosure.

    ``log2_value`` encloses ``log2 tet_h(b)``. ``floor_log2`` is ``K``; ``bits_needed`` is
    ``p* = ceil(log2 tet_h(b)) = K + 1`` (the number of bits of the integer part). The decimal digit
    count is ``floor(log10 tet_h(b)) + 1``. ``amplification_bits`` bounds the bits lost to error
    growth along the chain, ``ceil(sum_k log2(1 + y_k))`` with ``y_k = tet_(k-1)(b) * log b``.
    ``sensitivity_bits`` (height 4 only) encloses ``log2 g'(b)`` for ``g = log tet4``, so that
    ``log2 (d tet4 / dx)(b) = log2 tet4(b) + sensitivity_bits``.
    """

    base_label: str
    height: int
    precision_bits: int
    log2_value: tuple[str, str]
    log10_value: tuple[str, str]
    floor_log2: int | None
    bits_needed: int | None
    decimal_digits: int | None
    amplification_bits: int
    sensitivity_bits: tuple[str, str] | None
    log2_derivative: tuple[str, str] | None


def _g_prime_height4(x: Any, ln_x: Any) -> Any:
    """``g'(x)`` for ``g(x) = tet3(x) log x = log tet4(x)``, in interval arithmetic.

    With ``tet2 = x^x`` and ``tet3 = x^tet2``:
    ``g'(x) = tet3 * (tet2 * log x * ((1 + log x) log x + 1/x) + 1/x)``.
    """
    t2 = iv.exp(x * ln_x)
    t3 = iv.exp(t2 * ln_x)
    return t3 * (t2 * ln_x * ((1 + ln_x) * ln_x + 1 / x) + 1 / x)


def tower_parameters(base: TowerBase, height: int = 4, prec_bits: int = 128) -> TowerParameters:
    """Certified size, bit budget and sensitivity of ``tet_height(base)`` (no large operands)."""
    if height < 2:
        raise ValueError("height must be at least 2")
    with precision_bits(prec_bits):
        b, ln_b = _iv_base_and_log(base)
        t = b
        ys: list[Any] = []
        for k in range(height - 1):
            y = t * ln_b
            ys.append(y)
            if k < height - 2:
                t = iv.exp(y)
        y_last = ys[-1]  # log tet_h(b)
        l2 = y_last / iv.log(2)
        l10 = y_last / iv.log(10)
        l2_lo, l2_hi = _iv_bounds(l2)
        l10_lo, l10_hi = _iv_bounds(l10)
        k_lo, k_hi = l2_lo.floor(), l2_hi.floor()
        floor_log2 = k_lo if k_lo == k_hi else None
        bits_needed = None
        if floor_log2 is not None and l2_lo.compare(Dyadic.from_int(floor_log2)) > 0:
            bits_needed = floor_log2 + 1
        d_lo, d_hi = l10_lo.floor(), l10_hi.floor()
        decimal_digits = d_lo + 1 if d_lo == d_hi else None
        amp = 0.0
        for y in ys:
            amp += float(mp.log(1 + mp.make_mpf(y._mpi_[1]), 2))
        amplification_bits = int(math.ceil(amp))
        sens = None
        log2_deriv = None
        if height == 4 and base.shift_bits is None:
            gp = _g_prime_height4(b, ln_b)
            s = iv.log(gp) / iv.log(2)
            sens = _iv_str(s, 12)
            log2_deriv = _iv_str(l2 + s, 30)
        return TowerParameters(
            base_label=base.label,
            height=height,
            precision_bits=prec_bits,
            log2_value=_iv_str(l2, 30),
            log10_value=_iv_str(l10, 30),
            floor_log2=floor_log2,
            bits_needed=bits_needed,
            decimal_digits=decimal_digits,
            amplification_bits=amplification_bits,
            sensitivity_bits=sens,
            log2_derivative=log2_deriv,
        )


def working_precision(params: TowerParameters, guard_bits: int) -> int:
    """Working precision for a tower chain: ``K + 1 + guard + headroom + amplification`` bits."""
    if params.floor_log2 is None:
        raise ValueError(f"floor(log2) of tet{params.height}({params.base_label}) is not certified")
    return max(params.floor_log2 + 1, 1) + guard_bits + HEADROOM_BITS + params.amplification_bits


@dataclass(frozen=True)
class TowerFractionCertificate:
    """Certified integer and fractional part of ``tet_height(base)`` from one method at one precision."""

    base_label: str
    height: int
    method: str
    guard_bits: int
    working_precision_bits: int
    floor_log2: int
    bits_needed: int | None
    decimal_digits: int | None
    decimal_digits_checked_exactly: bool
    floor_equal: bool
    certified_non_integer: bool
    frac_digits_certified: str
    frac_digits_lower: str
    frac_digits_upper: str
    log2_width: float
    log2_distance_to_integers_lower_bound: float | None
    integer_part_leading_digits: str
    integer_part_trailing_digits: str
    lower_endpoint_sha256: str
    upper_endpoint_sha256: str
    elapsed_lower_seconds: float
    elapsed_upper_seconds: float
    elapsed_total_seconds: float

    def to_json(self) -> dict[str, Any]:
        return asdict(self)


def dyadic_sha256(value: Dyadic) -> str:
    """SHA-256 of the exact endpoint (odd mantissa bytes and exponent), to compare runs bit for bit."""
    value = value.normalized()
    nbytes = (value.man.bit_length() + 8) // 8
    payload = value.man.to_bytes(nbytes, "big", signed=True) + b"|" + str(value.exp).encode()
    return hashlib.sha256(payload).hexdigest()


def _integer_part_digits(f: int, decimal_digits: int | None, n: int = 20) -> tuple[bool, str, str]:
    """Check ``10**(D-1) <= f < 10**D`` exactly (gmpy2) and return leading and trailing digits."""
    fz = gmpy2.mpz(f)
    if decimal_digits is None:
        return False, "", ""
    checked = bool(gmpy2.mpz(10) ** (decimal_digits - 1) <= fz < gmpy2.mpz(10) ** decimal_digits)
    if decimal_digits <= n:
        s = str(int(fz))
        return checked, s, s
    leading = str(int(fz // gmpy2.mpz(10) ** (decimal_digits - n)))
    trailing = f"{int(fz % gmpy2.mpz(10) ** n):0{n}d}"
    return checked, leading, trailing


def certify_tower_fraction(
    base: TowerBase | str,
    height: int = 4,
    guard_bits: int = 128,
    method: Literal["mpfr", "iv"] = "mpfr",
    n_digits: int = 40,
    parallel: bool = False,
    params: TowerParameters | None = None,
) -> TowerFractionCertificate:
    """Certify the integer part and the leading fractional digits of ``tet_height(base)``.

    The working precision is ``K + 1 + guard_bits + 64 + amplification`` bits, so that roughly
    ``guard_bits + 64`` bits of the fractional part survive. The result is rigorous at any
    precision: a precision that is too low gives ``certified_non_integer = False``, never a wrong
    certificate.
    """
    if isinstance(base, str):
        base = parse_base(base)
    if params is None:
        params = tower_parameters(base, height)
    prec = working_precision(params, guard_bits)
    t0 = time.perf_counter()
    if method == "mpfr":
        lo, hi, t_lo, t_hi = mpfr_tower_bounds(base, height, prec, parallel=parallel)
    elif method == "iv":
        lo, hi, t_both = iv_tower_bounds(base, height, prec)
        t_lo = t_hi = t_both
    else:
        raise ValueError(f"unknown method {method!r}")
    reading = read_enclosure(lo, hi, n_digits=n_digits)
    elapsed = time.perf_counter() - t0
    checked, leading, trailing = (False, "", "")
    if reading.integer_part is not None:
        checked, leading, trailing = _integer_part_digits(reading.integer_part, params.decimal_digits)
    assert params.floor_log2 is not None
    return TowerFractionCertificate(
        base_label=base.label,
        height=height,
        method=method,
        guard_bits=guard_bits,
        working_precision_bits=prec,
        floor_log2=params.floor_log2,
        bits_needed=params.bits_needed,
        decimal_digits=params.decimal_digits,
        decimal_digits_checked_exactly=checked,
        floor_equal=reading.floor_equal,
        certified_non_integer=reading.certified_non_integer,
        frac_digits_certified=reading.frac_digits_certified,
        frac_digits_lower=reading.frac_digits_lower,
        frac_digits_upper=reading.frac_digits_upper,
        log2_width=reading.log2_width,
        log2_distance_to_integers_lower_bound=reading.log2_distance_to_integers_lower_bound,
        integer_part_leading_digits=leading,
        integer_part_trailing_digits=trailing,
        lower_endpoint_sha256=dyadic_sha256(lo),
        upper_endpoint_sha256=dyadic_sha256(hi),
        elapsed_lower_seconds=t_lo,
        elapsed_upper_seconds=t_hi,
        elapsed_total_seconds=elapsed,
    )


def compare_methods(
    base: TowerBase | str, height: int = 4, guard_bits: int = 128, params: TowerParameters | None = None
) -> dict[str, Any]:
    """Run both methods at the same precision and compare the enclosures exactly.

    MPFR's directed rounding returns, at each step, the closest representable bound for the given
    inputs. A valid mpmath.iv chain at the same precision can therefore only be equal or wider:
    ``iv_contains_mpfr`` must be True. False would mean that one of the two libraries returned an
    invalid bound.
    """
    if isinstance(base, str):
        base = parse_base(base)
    if params is None:
        params = tower_parameters(base, height)
    prec = working_precision(params, guard_bits)
    lo_a, hi_a, t_a_lo, t_a_hi = mpfr_tower_bounds(base, height, prec)
    lo_b, hi_b, t_b = iv_tower_bounds(base, height, prec)
    low_gap = lo_a - lo_b
    up_gap = hi_b - hi_a
    return {
        "base_label": base.label,
        "height": height,
        "working_precision_bits": prec,
        "iv_contains_mpfr": low_gap.sign() >= 0 and up_gap.sign() >= 0,
        "lower_endpoints_identical": low_gap.sign() == 0,
        "upper_endpoints_identical": up_gap.sign() == 0,
        "log2_lower_gap": low_gap.log2_abs(),
        "log2_upper_gap": up_gap.log2_abs(),
        "log2_mpfr_width": (hi_a - lo_a).log2_abs(),
        "log2_iv_width": (hi_b - lo_b).log2_abs(),
        "mpfr_seconds": t_a_lo + t_a_hi,
        "iv_seconds": t_b,
    }


# ---------------------------------------------------------------------------
# 2. Negative controls (A5)
# ---------------------------------------------------------------------------


def base2_control(prec_list: Sequence[int] = (128, 256)) -> dict[str, Any]:
    """Base 2: ``tet3(2) = 16``, ``tet4(2) = 65536`` and ``tet3(2) log 2 = log 65536`` exactly.

    The crux relation ``tet3(x) log x = log N`` holds at ``x = 2`` with ``N = 65536``.
    """
    towers = [2]
    for _ in range(3):
        towers.append(2 ** towers[-1])
    exact_identity = towers[2] == 16 and 2**16 == 65536 and towers[3] == 65536
    residuals = []
    for prec in prec_list:
        with precision_bits(prec):
            r = iv.mpf(towers[2]) * iv.log(2) - iv.log(iv.mpf(65536))
            r_lo, r_hi = _iv_bounds(r)
            residuals.append(
                {
                    "precision_bits": prec,
                    "residual_enclosure": _iv_str(r, 10),
                    "contains_zero": r_lo.sign() <= 0 <= r_hi.sign(),
                    "log2_width": (r_hi - r_lo).log2_abs(),
                }
            )
    return {
        "towers_exact": towers,
        "tet3_times_log_base_equals_log_N_exactly": exact_identity,
        "N": 65536,
        "interval_residuals": residuals,
    }


def _crt_power_mod_10k(base: int, exponent: int, k: int) -> int:
    """``base**exponent mod 10**k`` through Euler's theorem modulo ``2**k`` and ``5**k`` and CRT."""
    m2, m5 = 2**k, 5**k
    phi2, phi5 = 2 ** (k - 1), 4 * 5 ** (k - 1)
    if base % 2 == 0 or base % 5 == 0:
        raise ValueError("base must be coprime to 10")
    r2 = pow(base, exponent % phi2, m2)
    r5 = pow(base, exponent % phi5, m5)
    # x = r2 mod 2^k, x = r5 mod 5^k
    inv = pow(m2, -1, m5)
    return (r2 + m2 * (((r5 - r2) * inv) % m5)) % (m2 * m5)


def base3_control(prec_list: Sequence[int] = (128, 256), n_leading: int = 20, k_trailing: int = 20) -> dict[str, Any]:
    """Base 3: ``tet3(3) = 3**27`` and the certified size of the integer ``tet4(3) = 3**(3**27)``.

    The digit count ``floor(3**27 log10 3) + 1`` and the leading digits ``10**frac(3**27 log10 3)``
    are certified at each precision of ``prec_list``. The trailing digits come from modular
    exponentiation, computed twice (directly, and through Euler's theorem plus CRT). Modular
    arithmetic is available here because the base is an integer; for base ``pi`` it is not.
    """
    t2 = 3**3
    t3 = 3**t2
    per_prec = []
    for prec in prec_list:
        with precision_bits(prec):
            L = iv.mpf(t3) * iv.log(3) / iv.log(10)
            L_lo, L_hi = _iv_bounds(L)
            f_lo, f_hi = L_lo.floor(), L_hi.floor()
            digits = f_lo + 1 if f_lo == f_hi else None
            lead = ""
            if digits is not None:
                lead_iv = iv.power(10, L - f_lo)  # in [1, 10)
                a, b = _iv_bounds(lead_iv * 10 ** (n_leading - 1))
                da, db = str(a.floor()), str(b.floor())
                lead = _common_prefix(da, db)
            per_prec.append(
                {
                    "precision_bits": prec,
                    "log10_tet4_3_enclosure": _iv_str(L, 30),
                    "decimal_digits": digits,
                    "leading_digits_certified": lead,
                }
            )
    trailing_direct = pow(3, t3, 10**k_trailing)
    trailing_crt = _crt_power_mod_10k(3, t3, k_trailing)
    return {
        "tet2_3": t2,
        "tet3_3": t3,
        "tet4_3_is_integer_because": "3**27 is a positive integer, so 3**(3**27) is an integer",
        "per_precision": per_prec,
        "trailing_digits": f"{trailing_direct:0{k_trailing}d}",
        "trailing_digits_crt_agree": trailing_direct == trailing_crt,
        "crux_relation_holds": "tet3(3) * log 3 = log N with N = tet4(3), an integer",
    }


@dataclass(frozen=True)
class SuperRootCertificate:
    """Certified enclosure of the real fourth super-root ``t_N > 1`` with ``tet4(t_N) = N``."""

    N: int
    approx: str
    lower: str
    upper: str
    log2_width: float
    g_at_lower_upper_bound: str
    g_at_upper_lower_bound: str
    sign_change_certified: bool
    tet4_image: tuple[str, str]
    tet4_epsilon_upper_bound: str
    euler_residual_lower_bound: str
    euler_residual_positive: bool
    contains_two: bool


def certify_fourth_super_root(N: int, solve_dps: int = 80, prec_bits: int = 320, grid_bits: int = 160) -> SuperRootCertificate:
    """Enclose ``t_N`` and certify ``tet4(t_N) = N`` by a sign change, and ``e^{i t_N} != -1``.

    ``g(x) = tet3(x) log x - log N`` is strictly increasing on ``(1, inf)``; a certified
    ``g(lo) < 0 < g(hi)`` places the unique root in ``(lo, hi)``. On that interval
    ``|e^{ix} + 1| = 2 |cos(x/2)|`` is bounded below in interval arithmetic. The approximate root
    comes from the red-team decoy solver (``redteam_filter.decoy_bases``); only the interval
    check certifies.
    """
    from redteam_filter.decoy_bases import _solve_fourth_super_root_from_log_target

    if N < 2:
        raise ValueError("N must be at least 2")
    with precision_bits(prec_bits):
        t = _solve_fourth_super_root_from_log_target(mp.log(mp.mpf(N)), dps=solve_dps)
        q = int(mp.floor(t * mp.mpf(2) ** grid_bits))
        lo = Dyadic(q - 1, -grid_bits)
        hi = Dyadic(q + 2, -grid_bits)
        ln_N = iv.log(iv.mpf(N))

        def g(x: Any) -> Any:
            ln_x = iv.log(x)
            return iv.exp(iv.exp(x * ln_x) * ln_x) * ln_x - ln_N

        g_lo = g(_iv_point(lo))
        g_hi = g(_iv_point(hi))
        g_lo_upper = Dyadic.from_mpf(g_lo._mpi_[1])
        g_hi_lower = Dyadic.from_mpf(g_hi._mpi_[0])
        sign_change = g_lo_upper.sign() < 0 < g_hi_lower.sign()
        X = iv.mpf([lo.to_mpf(), hi.to_mpf()])
        ln_X = iv.log(X)
        image = iv.exp(iv.exp(iv.exp(X * ln_X) * ln_X) * ln_X)
        im_lo, im_hi = _iv_bounds(image)
        eps = max((Dyadic.from_int(N) - im_lo).to_mpf(), (im_hi - Dyadic.from_int(N)).to_mpf())
        euler = 2 * abs(iv.cos(X / 2))
        euler_lo = Dyadic.from_mpf(euler._mpi_[0])
        two = Dyadic.from_int(2)
        return SuperRootCertificate(
            N=N,
            approx=mp.nstr(t, 40),
            lower=mp.nstr(lo.to_mpf(), 55),
            upper=mp.nstr(hi.to_mpf(), 55),
            log2_width=(hi - lo).log2_abs(),
            g_at_lower_upper_bound=mp.nstr(g_lo_upper.to_mpf(), 8),
            g_at_upper_lower_bound=mp.nstr(g_hi_lower.to_mpf(), 8),
            sign_change_certified=sign_change,
            tet4_image=_iv_str(image, 45),
            tet4_epsilon_upper_bound=mp.nstr(eps, 8),
            euler_residual_lower_bound=mp.nstr(euler_lo.to_mpf(), 20),
            euler_residual_positive=euler_lo.sign() > 0,
            contains_two=lo.compare(two) < 0 < hi.compare(two),
        )


@dataclass(frozen=True)
class PiSensitivity:
    """Certified sensitivity of ``f(x) = tet4(x)`` at ``x = pi`` and what it implies for super-roots.

    Write ``g = log f``, so ``f' = f g'``. On ``J = [pi - d, pi + d]`` (``d = 2**-40``) interval
    arithmetic gives ``m_J <= g' <= M_J``. Let ``N`` be an integer nearest to ``f(pi)``. Then
    ``|log N - g(pi)| <= 1/f(pi)``, which is far below ``d * m_J``, so ``t_N`` lies in ``J`` and the
    mean value theorem gives ``|t_N - pi| <= 1 / (f(pi) m_J)``. Every other super-root ``t_M`` has
    ``|log M - g(pi)| >= 1/(2 f(pi) + 1)`` and so ``|t_M - pi| >= 1 / ((2 f(pi) + 1) M_J)``.
    Consecutive super-roots ``t_M < t_(M+1)`` with ``f(pi)/2 <= M <= 2 f(pi)`` are spaced by
    ``log(1 + 1/M) / g'(xi)``, which lies in ``[1/((2 f(pi) + 1) M_J), 2/(f(pi) m_J)]``.
    Finally ``|e^{i t} + 1| = 2 |sin((t - pi)/2)| <= |t - pi|``.

    All exponents are base-10 logarithms, reported as decimal strings.
    """

    precision_bits: int
    log10_tet4_pi: tuple[str, str]
    decimal_digits_tet4_pi: int | None
    log2_tet4_pi: tuple[str, str]
    bits_needed_tet4_pi: int | None
    sensitivity_bits_at_pi: tuple[str, str]
    log10_derivative_at_pi: tuple[str, str]
    g_prime_on_J: tuple[str, str]
    neighbourhood_log2: int
    log10_containment_margin: str
    containment_certified: bool
    log10_nearest_root_distance_upper: str
    agreement_decimal_places_lower: int
    log10_other_roots_distance_lower: str
    log10_spacing_bracket: tuple[str, str]
    log10_euler_residual_at_nearest_root_upper: str


def pi_sensitivity(prec_bits: int = 256, neighbourhood_log2: int = PI_NEIGHBOURHOOD_LOG2) -> PiSensitivity:
    """Certified ``log10 f'(pi)``, super-root spacing near ``pi`` and the agreement of ``t_N`` with ``pi``."""
    with precision_bits(prec_bits):
        P = iv.pi
        ln_P = iv.log(P)
        t2 = iv.exp(P * ln_P)
        t3 = iv.exp(t2 * ln_P)
        y = t3 * ln_P  # log tet4(pi)
        ln10, ln2 = iv.log(10), iv.log(2)
        L10 = y / ln10
        L2 = y / ln2
        L10_lo, L10_hi = _iv_bounds(L10)
        L2_lo, L2_hi = _iv_bounds(L2)
        digits = L10_lo.floor() + 1 if L10_lo.floor() == L10_hi.floor() else None
        k2 = L2_lo.floor()
        bits_needed = k2 + 1 if (k2 == L2_hi.floor() and L2_lo.compare(Dyadic.from_int(k2)) > 0) else None

        gp_P = _g_prime_height4(P, ln_P)
        sens = iv.log(gp_P) / ln2
        log10_deriv = L10 + iv.log(gp_P) / ln10

        d = mp.ldexp(mp.mpf(1), neighbourhood_log2)
        J = P + iv.mpf([-d, d])
        gp_J = _g_prime_height4(J, iv.log(J))
        m_J = iv.mpf(mp.make_mpf(gp_J._mpi_[0]))
        M_J = iv.mpf(mp.make_mpf(gp_J._mpi_[1]))
        if Dyadic.from_mpf(gp_J._mpi_[0]).sign() <= 0:
            raise ArithmeticError("lower bound of g' on J is not positive")
        # Containment: d * m_J must exceed 1/f(pi) = 10**(-L10); we check d * m_J > 1, far stronger.
        margin = iv.log(iv.mpf(d) * m_J) / ln10
        containment = Dyadic.from_mpf(margin._mpi_[0]).sign() > 0
        # |t_N - pi| <= 1 / (f(pi) m_J): log10 bound -L10 - log10 m_J (upper endpoint).
        near = -(L10 + iv.log(m_J) / ln10)
        near_upper = mp.make_mpf(near._mpi_[1])
        agreement = int(mp.floor(-near_upper))
        # Other super-roots: |t_M - pi| >= 1/((2 f + 1) M_J) >= 1/(3 f M_J): log10 >= -L10 - log10 3 - log10 M_J.
        other = -(L10 + iv.log(iv.mpf(3)) / ln10 + iv.log(M_J) / ln10)
        other_lower = mp.make_mpf(other._mpi_[0])
        # Spacing of consecutive super-roots near pi: [1/(3 f M_J), 2/(f m_J)].
        sp_lo = mp.make_mpf(other._mpi_[0])
        sp_hi_iv = -(L10 + iv.log(m_J) / ln10) + iv.log(iv.mpf(2)) / ln10
        sp_hi = mp.make_mpf(sp_hi_iv._mpi_[1])
        return PiSensitivity(
            precision_bits=prec_bits,
            log10_tet4_pi=_iv_str(L10, 30),
            decimal_digits_tet4_pi=digits,
            log2_tet4_pi=_iv_str(L2, 30),
            bits_needed_tet4_pi=bits_needed,
            sensitivity_bits_at_pi=_iv_str(sens, 15),
            log10_derivative_at_pi=_iv_str(log10_deriv, 30),
            g_prime_on_J=_iv_str(gp_J, 15),
            neighbourhood_log2=neighbourhood_log2,
            log10_containment_margin=mp.nstr(mp.make_mpf(margin._mpi_[0]), 12),
            containment_certified=containment,
            log10_nearest_root_distance_upper=mp.nstr(near_upper, 30),
            agreement_decimal_places_lower=agreement,
            log10_other_roots_distance_lower=mp.nstr(other_lower, 30),
            log10_spacing_bracket=(mp.nstr(sp_lo, 30), mp.nstr(sp_hi, 30)),
            log10_euler_residual_at_nearest_root_upper=mp.nstr(near_upper, 30),
        )


def odd_multiple_controls(multipliers: Sequence[int] = ODD_MULTIPLES, prec_bits: int = 256) -> list[dict[str, Any]]:
    """For ``x = k pi`` (k odd, and ``k = 1`` for reference): ``e^{ix} = -1``, and whether ``3 < x < 4``.

    ``e^{i k pi} = (e^{i pi})^k = -1`` is exact for odd ``k``; the interval value of
    ``|e^{ix} + 1| = 2|cos(x/2)|`` only confirms it is consistent (its enclosure contains 0).
    Only ``k = 1`` lies in ``(3, 4)``: the pair "``e^{ix} = -1`` and ``3 < x < 4``" pins down ``pi``.
    """
    rows = []
    with precision_bits(prec_bits):
        three, four = Dyadic.from_int(3), Dyadic.from_int(4)
        for k in (1, *multipliers):
            X = k * iv.pi
            x_lo, x_hi = _iv_bounds(X)
            res = 2 * abs(iv.cos(X / 2))
            r_lo, r_hi = _iv_bounds(res)
            inside = x_lo.compare(three) > 0 and x_hi.compare(four) < 0
            outside = x_hi.compare(three) < 0 or x_lo.compare(four) > 0
            rows.append(
                {
                    "multiplier": k,
                    "x_enclosure": _iv_str(X, 25),
                    "euler_residual_enclosure": _iv_str(res, 6),
                    "euler_residual_contains_zero": r_lo.sign() <= 0 <= r_hi.sign(),
                    "log2_euler_residual_upper": r_hi.log2_abs(),
                    "certified_inside_3_4": inside,
                    "certified_outside_3_4": outside,
                }
            )
    return rows


# ---------------------------------------------------------------------------
# 3. Positive controls (A6)
# ---------------------------------------------------------------------------


def tet3_pi_certificates(guards: Sequence[int] = (128, 512)) -> list[TowerFractionCertificate]:
    """``tet3(pi) = pi^(pi^pi)`` by mpmath.iv at each guard, plus one MPFR cross-check."""
    base = parse_base("pi")
    params = tower_parameters(base, height=3)
    certs = [certify_tower_fraction(base, 3, g, method="iv", params=params) for g in guards]
    certs.append(certify_tower_fraction(base, 3, guards[0], method="mpfr", params=params))
    return certs


# ---------------------------------------------------------------------------
# 4. Lens L1: bit dependence, scaling ladder and cost model
# ---------------------------------------------------------------------------


def bit_dependence_experiment(
    base_label: str = "e",
    offsets: Sequence[int] = (-16, 0, 16),
    guard_bits: int = 128,
    parallel: bool = False,
) -> dict[str, Any]:
    """Perturb the base at bit ``j`` and measure the certified change of ``tet4``.

    First order: ``tet4(b + 2**-j) - tet4(b) ~ 2**(log2 f'(b) - j)``. With ``j0 = round(log2 f'(b))``
    a change at bit ``j0 + s`` moves the tower by about ``2**(-s)``. So bits of ``b`` past position
    ``log2 f'(b) + g`` move ``tet4(b)`` by less than about ``2**(-g)``. Such a move can still flip
    the ``g``-th fractional bit through a carry; deciding non-integrality needs about
    ``log2 f'(b) + log2(1/dist(tet4(b), Z))`` bits of ``b``.
    """
    base = parse_base(base_label)
    params = tower_parameters(base, 4)
    assert params.log2_derivative is not None
    log2_fprime = float(params.log2_derivative[0])
    j0 = int(round(log2_fprime))
    prec = working_precision(params, guard_bits)
    if prec < j0 + max(offsets) + 32:
        raise ValueError("working precision too small for the requested offsets")
    ref_lo, ref_hi, _, _ = mpfr_tower_bounds(base, 4, prec, parallel=parallel)
    rows = []
    for off in offsets:
        j = j0 + off
        lo, hi, t_lo, t_hi = mpfr_tower_bounds(perturbed_base(base, j), 4, prec, parallel=parallel)
        delta_lo = lo - ref_hi
        delta_hi = hi - ref_lo
        rows.append(
            {
                "bit_position": j,
                "offset_from_log2_derivative": off,
                "predicted_log2_change": log2_fprime - j,
                "certified_log2_change_lower": delta_lo.log2_abs() if delta_lo.sign() > 0 else None,
                "certified_log2_change_upper": delta_hi.log2_abs(),
                "seconds": t_lo + t_hi,
            }
        )
    return {
        "base": base_label,
        "working_precision_bits": prec,
        "log2_tet4": params.log2_value,
        "sensitivity_bits": params.sensitivity_bits,
        "log2_derivative": params.log2_derivative,
        "rows": rows,
    }


def multiplication_cost_model(p: float) -> float:
    """Schonhage-Strassen bound for one ``p``-bit product, up to a constant: ``p log2 p log2 log2 p``."""
    lp = math.log2(p)
    return p * lp * math.log2(lp)


def exp_cost_model(p: float, log_power: int = 1) -> float:
    """Cost of ``exp`` or ``log`` at ``p`` bits, up to a constant: ``M(p) (log2 p)**log_power``.

    ``log_power = 1`` is the AGM / Newton bound ``O(M(p) log p)`` (Brent 1976); ``log_power = 2`` is
    the binary-splitting bound ``O(M(p) log^2 p)``.
    """
    return multiplication_cost_model(p) * math.log2(p) ** log_power


def fit_power_law(precisions: Sequence[float], seconds: Sequence[float]) -> tuple[float, float]:
    """Least-squares fit of ``log t = alpha log p + c``; returns ``(alpha, c)`` (natural logs)."""
    xs = [math.log(p) for p in precisions]
    ys = [math.log(t) for t in seconds]
    n = len(xs)
    if n < 2:
        raise ValueError("need at least two points")
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    alpha = sxy / sxx
    return alpha, my - alpha * mx


def fit_model_constant(precisions: Sequence[float], seconds: Sequence[float], log_power: int) -> float:
    """Geometric-mean constant ``c`` in ``t = c * exp_cost_model(p, log_power)``."""
    logs = [math.log(t) - math.log(exp_cost_model(p, log_power)) for p, t in zip(precisions, seconds)]
    return math.exp(sum(logs) / len(logs))


def pi_target_precision(guard_bits: int = 128) -> dict[str, Any]:
    """The working precision the same chain would need for ``tet4(pi)``, from certified parameters."""
    params = tower_parameters(parse_base("pi"), 4)
    return {
        "floor_log2": params.floor_log2,
        "bits_needed": params.bits_needed,
        "decimal_digits": params.decimal_digits,
        "amplification_bits": params.amplification_bits,
        "sensitivity_bits": params.sensitivity_bits,
        "working_precision_bits": working_precision(params, guard_bits),
    }


def _core_seconds(row: dict[str, Any]) -> float:
    """Single-core seconds of one certification: both MPFR chains, or the one mpmath.iv chain."""
    if row["method"] == "iv":
        return float(row["elapsed_total_seconds"])
    return float(row["elapsed_lower_seconds"]) + float(row["elapsed_upper_seconds"])


def extrapolate_cost(ladder_rows: Sequence[dict[str, Any]], guard_bits: int = 128) -> dict[str, Any]:
    """Fit the measured ladder and extrapolate core-seconds and memory to ``tet4(pi)``.

    Uses rungs with working precision at least ``FIT_MIN_PRECISION_BITS``. Time is the sum of the
    two single-threaded chains (core-seconds). Memory is extrapolated from the largest rung as a
    multiple of one operand (``p/8`` bytes) above the baseline resident set.
    """
    rows = [r for r in ladder_rows if r["working_precision_bits"] >= FIT_MIN_PRECISION_BITS]
    if len(rows) < 2:
        raise ValueError("need at least two ladder rungs above the fit threshold")
    ps = [float(r["working_precision_bits"]) for r in rows]
    ts = [_core_seconds(r) for r in rows]
    alpha, c = fit_power_law(ps, ts)
    c1 = fit_model_constant(ps, ts, 1)
    c2 = fit_model_constant(ps, ts, 2)
    target = pi_target_precision(guard_bits)
    p_pi = float(target["working_precision_bits"])
    year = 365.25 * 86400.0
    pred_power = math.exp(c) * p_pi**alpha
    pred_m1 = c1 * exp_cost_model(p_pi, 1)
    pred_m2 = c2 * exp_cost_model(p_pi, 2)
    largest = max(rows, key=lambda r: r["working_precision_bits"])
    mem_ratio = None
    if largest.get("peak_rss_bytes") and largest.get("baseline_rss_bytes") is not None:
        operand = largest["working_precision_bits"] / 8.0
        mem_ratio = (largest["peak_rss_bytes"] - largest["baseline_rss_bytes"]) / operand
    operand_pi = p_pi / 8.0
    e_rows = [r for r in rows if r["base_label"] == "e"]
    return {
        "fit_rungs": [r["base_label"] for r in rows],
        "power_law_alpha": alpha,
        "power_law_log_constant": c,
        "model_constant_M_log_p": c1,
        "model_constant_M_log2_p": c2,
        "pi_working_precision_bits": int(target["working_precision_bits"]),  # exact; p_pi is a float
        "pi_operand_bytes": operand_pi,
        "predicted_core_seconds": {
            "power_law": pred_power,
            "M(p) log p": pred_m1,
            "M(p) log^2 p": pred_m2,
        },
        "predicted_core_years": {
            "power_law": pred_power / year,
            "M(p) log p": pred_m1 / year,
            "M(p) log^2 p": pred_m2 / year,
        },
        "ratio_pi_to_e_precision": p_pi / float(e_rows[0]["working_precision_bits"]) if e_rows else None,
        "memory_operands_above_baseline_at_largest_rung": mem_ratio,
        "largest_rung": largest["base_label"],
        "predicted_working_memory_bytes": (mem_ratio * operand_pi) if mem_ratio is not None else None,
        "ratio_tet4_pi_digits_to_pi_record": (
            target["decimal_digits"] / PI_RECORD_DECIMAL_DIGITS if target["decimal_digits"] else None
        ),
    }


def run_rung_in_subprocess(
    base_label: str, height: int = 4, guard_bits: int = 128, method: str = "mpfr", timeout: float = 7200.0
) -> dict[str, Any]:
    """Run one certification in a fresh interpreter so that its peak memory can be measured."""
    cmd = [
        sys.executable,
        "-m",
        "prm_search.round7_controls",
        "rung",
        "--base",
        base_label,
        "--height",
        str(height),
        "--guard",
        str(guard_bits),
        "--method",
        method,
    ]
    proc = subprocess.run(cmd, cwd=PITOWER_DIR, capture_output=True, text=True, timeout=timeout, check=True)
    return json.loads(proc.stdout)


# ---------------------------------------------------------------------------
# 5. Form F7: labelled rooted trees of bounded height
# ---------------------------------------------------------------------------


def tree_counts(height: int, m_max: int = TREE_M_MAX) -> tuple[int, ...]:
    """``t_{height, m}`` for ``m = 0..m_max`` (``t_{h,0} = 0``): labelled rooted trees of height <= h.

    Integer recurrence from the combinatorics, with no generating function:
    ``t_{0,1} = 1`` and ``t_{0,m} = 0`` otherwise; ``t_{h+1,m} = m * F_h(m-1)``, where
    ``F_h(n) = sum_j C(n-1, j-1) t_{h,j} F_h(n-j)`` counts rooted forests on ``n`` labelled nodes
    with every tree of height at most ``h`` (``j`` is the size of the tree that holds the smallest
    label), ``F_h(0) = 1``.
    """
    if height < 0 or m_max < 1:
        raise ValueError("need height >= 0 and m_max >= 1")
    t = [0] * (m_max + 1)
    t[1] = 1
    for _ in range(height):
        forests = [0] * (m_max + 1)
        forests[0] = 1
        for n in range(1, m_max + 1):
            forests[n] = sum(math.comb(n - 1, j - 1) * t[j] * forests[n - j] for j in range(1, n + 1))
        t = [0] + [m * forests[m - 1] for m in range(1, m_max + 1)]
    return tuple(t)


def _series_exp(u: Sequence[Fraction], n: int) -> list[Fraction]:
    """Coefficients of ``exp(U(s))`` up to ``s**n`` for ``U(0) = 0``: ``m e_m = sum_j j u_j e_(m-j)``."""
    if u[0] != 0:
        raise ValueError("series exp needs U(0) = 0")
    e = [Fraction(0)] * (n + 1)
    e[0] = Fraction(1)
    for m in range(1, n + 1):
        e[m] = sum((j * u[j] * e[m - j] for j in range(1, m + 1)), Fraction(0)) / m
    return e


def tree_counts_from_tower_series(height: int, m_max: int = TREE_M_MAX) -> tuple[int, ...]:
    """``m! [s^m] (s * tet_height(e^s))`` for ``m = 0..m_max``, in exact rational arithmetic.

    Uses the tower definition with ``x = e^s`` and ``log x = s``: ``X_0 = 1``,
    ``X_k = x ** X_(k-1) = exp(s X_(k-1))``, so ``X_k = tet_k(e^s)``. Raises if a coefficient
    ``m! [s^m]`` is not an integer.
    """
    X = [Fraction(0)] * (m_max + 1)
    X[0] = Fraction(1)
    for _ in range(height):
        X = _series_exp([Fraction(0)] + X[:m_max], m_max)
    T = [Fraction(0)] + X[:m_max]
    out = []
    for m, c in enumerate(T):
        v = c * math.factorial(m)
        if v.denominator != 1:
            raise ArithmeticError(f"m! [s^m] T_{height} is not an integer at m = {m}")
        out.append(int(v))
    return tuple(out)


def _pruefer_tree(seq: Sequence[int], m: int) -> list[list[int]]:
    """Adjacency lists of the labelled tree on ``0..m-1`` with Pruefer sequence ``seq``."""
    degree = [1] * m
    for v in seq:
        degree[v] += 1
    leaves = [v for v in range(m) if degree[v] == 1]
    heapq.heapify(leaves)
    adj: list[list[int]] = [[] for _ in range(m)]
    for v in seq:
        leaf = heapq.heappop(leaves)
        adj[leaf].append(v)
        adj[v].append(leaf)
        degree[v] -= 1
        if degree[v] == 1:
            heapq.heappush(leaves, v)
    a, b = heapq.heappop(leaves), heapq.heappop(leaves)
    adj[a].append(b)
    adj[b].append(a)
    return adj


def _eccentricity(adj: list[list[int]], root: int) -> int:
    dist = [-1] * len(adj)
    dist[root] = 0
    queue = [root]
    i = 0
    while i < len(queue):
        v = queue[i]
        i += 1
        for w in adj[v]:
            if dist[w] < 0:
                dist[w] = dist[v] + 1
                queue.append(w)
    return max(dist)


def tree_height_census(m_max: int = 7) -> dict[int, dict[int, int]]:
    """Brute force: for each ``m <= m_max``, the number of labelled rooted trees of each exact height.

    Enumerates the ``m**(m-2)`` labelled trees by Pruefer sequences and every choice of root.
    """
    census: dict[int, dict[int, int]] = {1: {0: 1}}
    for m in range(2, m_max + 1):
        counts: dict[int, int] = {}
        if m == 2:
            adjs = [[[1], [0]]]
        else:
            adjs = (_pruefer_tree(seq, m) for seq in itertools.product(range(m), repeat=m - 2))
        for adj in adjs:
            for r in range(m):
                h = _eccentricity(adj, r)
                counts[h] = counts.get(h, 0) + 1
        census[m] = counts
    return census


def tree_counts_cauchy(
    height: int, m_max: int = TREE_M_MAX, radius: str = "0.25", n_points: int = 128, dps: int = 80
) -> list[mp.mpf]:
    """Numerical ``m! [s^m] (s * tet_height(e^s))`` from the tower function itself.

    Trapezoidal rule for the Cauchy integral on ``|s| = radius``, with ``tet_height(x)``
    evaluated as nested complex powers ``x ** (...)`` (principal branch) at ``x = e^s``. This checks
    the identity ``T_k(s) = s tet_k(e^s)`` against the actual tower function, not the recursion.
    """
    with mp.workdps(dps):
        r = mp.mpf(radius)
        vals = []
        for j in range(n_points):
            s = r * mp.expjpi(mp.mpf(2 * j) / n_points)
            x = mp.exp(s)
            tower = x
            for _ in range(height - 1):
                tower = mp.power(x, tower)
            vals.append(s * tower)
        coeffs = []
        for m in range(m_max + 1):
            acc = mp.mpc(0)
            for j, v in enumerate(vals):
                acc += v * mp.expjpi(-mp.mpf(2 * j * m) / n_points)
            coeffs.append(mp.re(acc) / n_points / r**m * mp.factorial(m))
        return coeffs


def p_adic_valuation(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("valuation of 0")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def tree_count_diagnostics(height: int, m_max: int = TREE_M_MAX, primes: Sequence[int] = TREE_PRIMES) -> list[dict[str, Any]]:
    """Per ``m``: ``t_{h,m}``, ``v_p``, ``t mod m``, forest number ``t/m`` mod ``p`` and growth.

    ``t_{h,m} = m F_{h-1}(m-1)`` (choose the root), so ``t mod m`` is always 0; the forest number
    ``F = t/m`` carries the arithmetic. Growth: ``log(t/m!)`` (natural log), its ratio to ``m log m``,
    and the share ``t / m^(m-1)`` of all labelled rooted trees (Cayley).
    """
    t = tree_counts(height, m_max)
    rows = []
    with mp.workdps(30):
        for m in range(1, m_max + 1):
            val = t[m]
            log_a = mp.log(mp.mpf(val)) - mp.log(mp.factorial(m))
            rows.append(
                {
                    "m": m,
                    "t": val,
                    "valuations": {p: p_adic_valuation(val, p) for p in primes},
                    "t_mod_m": val % m,
                    "forest_number_mod_p": {p: (val // m) % p for p in primes},
                    "log_t_over_m_factorial": float(log_a),
                    "log_t_over_m_factorial_per_m_log_m": float(log_a / (m * mp.log(m))) if m > 1 else None,
                    "share_of_all_rooted_trees": float(mp.mpf(val) / mp.mpf(m) ** (m - 1)),
                }
            )
    return rows


def tree_function_order_profile(height: int, radii: Sequence[int] = (2, 4, 8, 16), dps: int = 30) -> list[dict[str, Any]]:
    """``log log M(r) / log r`` for ``T_h(s) = s tet_h(e^s)``; its limsup is the order of ``T_h``.

    The coefficients are nonnegative, so ``M(r) = max_{|s| = r} |T_h(s)| = T_h(r)``. With
    ``X_j = tet_j(e^r)`` (``X_0 = 1``, ``X_j = exp(r X_(j-1))``) one has
    ``log T_h(r) = log r + r X_(h-1)``, so for ``h >= 2``
    ``log log T_h(r) = log r + r X_(h-2) + log1p(log r / (r exp(r X_(h-2))))``, which mpmath evaluates
    without forming ``T_h(r)``. Order 1 for ``h = 1``; for ``h >= 2`` the ratio is unbounded, since
    ``log log T_h(r) >= r`` (infinite order).
    """
    rows = []
    with mp.workdps(dps):
        for r_int in radii:
            r = mp.mpf(r_int)
            if height == 1:
                ll = mp.log(mp.log(r) + r)
            else:
                x = mp.mpf(1)
                for _ in range(height - 2):
                    x = mp.exp(r * x)
                u = r * x
                ll = mp.log(r) + u
                if u < 1000:
                    ll += mp.log1p(mp.log(r) / (r * mp.exp(u)))
                # else the omitted term lies in (0, exp(-u)), far below the working precision, and
                # computing exp(u) would make mpmath reduce a huge argument by log 2 at huge precision.
            ratio = ll / mp.log(r)
            rows.append(
                {
                    "r": r_int,
                    "log_log_M": mp.nstr(ll, 8),
                    "order_ratio": mp.nstr(ratio, 8),
                    "log10_order_ratio": float(mp.log10(ratio)),
                }
            )
    return rows


# ---------------------------------------------------------------------------
# Fast summary of the controls (used by the tests' command and the benchmark note)
# ---------------------------------------------------------------------------


def run_fast_controls() -> dict[str, Any]:
    """All controls that need no large operands, as one JSON-ready dictionary."""
    e_params = [asdict(tower_parameters(parse_base("e"), 4, p)) for p in (128, 256)]
    return {
        "base2": base2_control(),
        "base3": base3_control(),
        "super_roots": [asdict(certify_fourth_super_root(N)) for N in SUPER_ROOT_TARGETS],
        "pi_sensitivity": [asdict(pi_sensitivity(p)) for p in (256, 512)],
        "odd_multiples": odd_multiple_controls(),
        "tet3_pi": [c.to_json() for c in tet3_pi_certificates()],
        "tet4_e_parameters": e_params,
        "pi_target_precision": pi_target_precision(),
        "tree_order_profiles": {k: tree_function_order_profile(k) for k in TREE_HEIGHTS},
    }


# ---------------------------------------------------------------------------
# 6. Command line
# ---------------------------------------------------------------------------


def _cmd_rung(args: argparse.Namespace) -> int:
    baseline = peak_rss_bytes()
    cert = certify_tower_fraction(args.base, args.height, args.guard, method=args.method)
    out = cert.to_json()
    out["baseline_rss_bytes"] = baseline
    out["peak_rss_bytes"] = peak_rss_bytes()
    out["python"] = sys.version.split()[0]
    out["gmpy2"] = gmpy2.version()
    out["mpfr"] = gmpy2.mpfr_version()
    out["mpmath"] = mp.__version__
    print(json.dumps(out))
    return 0 if cert.certified_non_integer else 1


def _cmd_controls(_args: argparse.Namespace) -> int:
    print(json.dumps(run_fast_controls(), indent=2, default=str))
    return 0


def _cmd_trees(args: argparse.Namespace) -> int:
    out = {}
    for k in TREE_HEIGHTS:
        out[k] = tree_count_diagnostics(k, args.m_max)
    print(json.dumps(out, indent=1, default=str))
    return 0


def machine_info() -> dict[str, Any]:
    """Interpreter, library versions and processor, recorded with every benchmark."""
    import platform

    cpu = platform.processor()
    if sys.platform == "darwin":
        try:
            cpu = subprocess.run(
                ["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True, check=True
            ).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            pass
    return {
        "platform": platform.platform(),
        "processor": cpu,
        "cpu_count": os.cpu_count(),
        "python": sys.version.split()[0],
        "gmpy2": gmpy2.version(),
        "mpfr": gmpy2.mpfr_version(),
        "gmp": gmpy2.mp_version(),
        "mpmath": mp.__version__,
        "mpmath_backend": mp.libmp.BACKEND,
        "module_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


def _cmd_bench(args: argparse.Namespace) -> int:
    """Run the tower-of-e benchmark, the bit-dependence experiment and the scaling ladder.

    The JSON file named by ``--out`` is rewritten after every stage; the long rung runs last.
    """
    started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    result: dict[str, Any] = {"started_utc": started, "machine": machine_info()}

    def log(msg: str) -> None:
        print(msg, file=sys.stderr, flush=True)

    def save() -> str:
        text = json.dumps(result, indent=2, default=str)
        if args.out:
            Path(args.out).write_text(text + "\n", encoding="utf-8")
        return text

    tet4e = []
    methods = ["mpfr"] if args.skip_iv else ["mpfr", "iv"]
    for method in methods:
        for guard in (128, 256):
            log(f"tet4(e): method {method}, guard {guard}")
            tet4e.append(run_rung_in_subprocess("e", 4, guard, method))
            result["tet4_e"] = tet4e
            save()
    if not args.skip_iv:
        log("tet4(e): exact comparison of the two libraries at guard 128")
        result["tet4_e_method_comparison"] = compare_methods("e", 4, 128)
        save()

    log("bit dependence at e")
    result["bit_dependence_e"] = bit_dependence_experiment("e")
    save()

    ladder = []
    for label in DEFAULT_LADDER:
        log(f"ladder: {label}")
        ladder.append(run_rung_in_subprocess(label, 4, 128, "mpfr"))
        result["ladder"] = ladder
        save()
    result["cost_extrapolation"] = extrapolate_cost(ladder)
    save()
    if args.include_long:
        log(f"ladder: {LONG_LADDER_RUNG}")
        ladder.append(run_rung_in_subprocess(LONG_LADDER_RUNG, 4, 128, "mpfr"))
        result["ladder"] = ladder
        result["cost_extrapolation_with_long_rung"] = extrapolate_cost(ladder)
    result["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    print(save())
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m prm_search.round7_controls", description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)

    p_rung = sub.add_parser("rung", help="certify the fractional part of one tower (JSON with timing and peak memory)")
    p_rung.add_argument("--base", required=True)
    p_rung.add_argument("--height", type=int, default=4)
    p_rung.add_argument("--guard", type=int, default=128)
    p_rung.add_argument("--method", choices=("mpfr", "iv"), default="mpfr")
    p_rung.set_defaults(func=_cmd_rung)

    p_ctrl = sub.add_parser("controls", help="all fast controls as JSON")
    p_ctrl.set_defaults(func=_cmd_controls)

    p_trees = sub.add_parser("trees", help="tree counts and diagnostics as JSON")
    p_trees.add_argument("--m-max", type=int, default=TREE_M_MAX)
    p_trees.set_defaults(func=_cmd_trees)

    p_bench = sub.add_parser("bench", help="tower-of-e benchmark, scaling ladder, bit dependence")
    p_bench.add_argument("--out", default="")
    p_bench.add_argument("--include-long", action="store_true", help=f"add the {LONG_LADDER_RUNG} rung")
    p_bench.add_argument("--skip-iv", action="store_true", help="skip the mpmath.iv runs of tet4(e)")
    p_bench.set_defaults(func=_cmd_bench)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
