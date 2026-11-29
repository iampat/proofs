"""Exact gmpy2.mpq Conservative Matrix Field (CMF) cocycle walker and coboundary engine.

Derives multi-axis conservative matrix fields directly from hypergeometric / Euler
contiguous shift algebras and Apéry/Beukers recurrences, verifying discrete
zero-curvature conservativity:
    M_i(x + e_j) M_j(x) = M_j(x + e_i) M_i(x)
and walking exact rational matrix products:
    P_n = M_v(x_0 + (n - 1) v) ... M_v(x_0).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Callable, Sequence

import gmpy2
from gmpy2 import mpq, mpz
import sympy as sp


def to_mpq(val: int | Fraction | mpq | mpz | sp.Rational) -> mpq:
    """Convert an exact rational/integer scalar into gmpy2.mpq."""
    if isinstance(val, mpq):
        return val
    if isinstance(val, (int, mpz)):
        return mpq(val)
    if isinstance(val, Fraction):
        return mpq(val.numerator, val.denominator)
    if isinstance(val, sp.Rational):
        return mpq(int(val.p), int(val.q))
    raise TypeError(f"Unsupported exact scalar type: {type(val)!r}")


def mpq_mat_eye(rank: int) -> list[list[mpq]]:
    """Return the rank x rank identity matrix over gmpy2.mpq."""
    one = mpq(1)
    zero = mpq(0)
    return [[one if i == j else zero for j in range(rank)] for i in range(rank)]


def mpq_mat_mul(a: list[list[mpq]], b: list[list[mpq]]) -> list[list[mpq]]:
    """Exact matrix multiplication over gmpy2.mpq."""
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    zero = mpq(0)
    out = [[zero] * cols for _ in range(rows)]
    for i in range(rows):
        ai = a[i]
        oi = out[i]
        for k in range(inner):
            aik = ai[k]
            if aik:
                bk = b[k]
                for j in range(cols):
                    bkj = bk[j]
                    if bkj:
                        oi[j] += aik * bkj
    return out


def mpq_mat_vec(a: list[list[mpq]], v: Sequence[mpq]) -> list[mpq]:
    """Exact matrix-vector multiplication over gmpy2.mpq."""
    out: list[mpq] = []
    for row in a:
        acc = mpq(0)
        for mij, vj in zip(row, v):
            if mij and vj:
                acc += mij * vj
        out.append(acc)
    return out


def mpq_mat_inv(mat: list[list[mpq]]) -> list[list[mpq]]:
    """Exact Gauss-Jordan matrix inversion over gmpy2.mpq."""
    n = len(mat)
    aug = [list(mat[i]) + [mpq(1) if i == j else mpq(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ZeroDivisionError("Singular gmpy2.mpq matrix cannot be inverted.")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_val = aug[col][col]
        if piv_val != 1:
            inv_piv = 1 / piv_val
            aug[col] = [x * inv_piv for x in aug[col]]
        row_c = aug[col]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][j] - factor * row_c[j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def mpq_mat_det(mat: list[list[mpq]]) -> mpq:
    """Exact Gaussian-elimination determinant over gmpy2.mpq."""
    n = len(mat)
    work = [list(row) for row in mat]
    det = mpq(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if work[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return mpq(0)
        if pivot != col:
            work[col], work[pivot] = work[pivot], work[col]
            det = -det
        piv = work[col][col]
        det *= piv
        inv_piv = 1 / piv
        for r in range(col + 1, n):
            if work[r][col] != 0:
                fac = work[r][col] * inv_piv
                for j in range(col, n):
                    work[r][j] -= fac * work[col][j]
    return det


def mpq_charpoly_desc(mat: list[list[mpq]]) -> list[mpq]:
    """Compute exact characteristic polynomial det(lambda*I - M) coeffs (highest degree first)."""
    n = len(mat)
    # Faddeev-LeVerrier algorithm over gmpy2.mpq (exact for any small rank n).
    coeffs = [mpq(1)]
    b_mat = [list(row) for row in mat]
    for k in range(1, n + 1):
        tr = sum(b_mat[i][i] for i in range(n))
        c_k = -tr / k
        coeffs.append(c_k)
        if k < n:
            shifted = [list(row) for row in b_mat]
            for i in range(n):
                shifted[i][i] += c_k
            b_mat = mpq_mat_mul(mat, shifted)
    return coeffs


def lcm_mpz_list(vals: Sequence[mpz]) -> mpz:
    """Exact LCM of positive mpz integers."""
    acc = mpz(1)
    for v in vals:
        if v > 1:
            acc = gmpy2.lcm(acc, v)
    return acc


def lcm_sequence_table(max_n: int) -> list[mpz]:
    """Precompute L_n = lcm(1, 2, ..., n) for 0 <= n <= max_n as mpz."""
    table = [mpz(1)] * (max_n + 1)
    acc = mpz(1)
    for k in range(1, max_n + 1):
        acc = gmpy2.lcm(acc, mpz(k))
        table[k] = acc
    return table


def _is_prime_small(p: int) -> bool:
    if p < 2:
        return False
    if p in (2, 3):
        return True
    if p % 2 == 0 or p % 3 == 0:
        return False
    d = 5
    while d * d <= p:
        if p % d == 0 or p % (d + 2) == 0:
            return False
        d += 6
    return True


@lru_cache(maxsize=8)
def primes_up_to(limit: int) -> tuple[int, ...]:
    """Return all primes <= limit."""
    return tuple(p for p in range(2, limit + 1) if _is_prime_small(p))


def padic_valuation_mpz(val: mpz, prime: int) -> int:
    """Compute exact p-adic valuation v_p(val) for non-zero mpz."""
    if val == 0:
        raise ValueError("v_p(0) is infinite.")
    _, count = gmpy2.remove(abs(val), mpz(prime))
    return int(count)


def _clear_rational_to_int_poly(
    expr: sp.Expr, variables: tuple[sp.Symbol, ...]
) -> tuple[tuple[tuple[mpz, tuple[int, ...]], ...], tuple[tuple[mpz, tuple[int, ...]], ...]]:
    """Compile a SymPy rational expression into exact integer numerator/denominator polynomials."""
    num_expr, den_expr = sp.fraction(sp.together(sp.expand(expr)))
    num_poly = sp.Poly(sp.expand(num_expr), *variables, domain="QQ") if num_expr != 0 else None
    den_poly = sp.Poly(sp.expand(den_expr), *variables, domain="QQ")

    den_lcm = mpz(1)
    if num_poly is not None:
        for c in num_poly.coeffs():
            r = sp.Rational(c)
            den_lcm = gmpy2.lcm(den_lcm, mpz(int(r.q)))
    for c in den_poly.coeffs():
        r = sp.Rational(c)
        den_lcm = gmpy2.lcm(den_lcm, mpz(int(r.q)))

    def _compile(p: sp.Poly | None) -> tuple[tuple[mpz, tuple[int, ...]], ...]:
        if p is None:
            return ()
        terms: list[tuple[mpz, tuple[int, ...]]] = []
        for monom, coeff in p.terms():
            r = sp.Rational(coeff)
            c_int = (mpz(int(r.p)) * den_lcm) // mpz(int(r.q))
            if c_int != 0:
                terms.append((c_int, tuple(int(e) for e in monom)))
        return tuple(terms)

    return _compile(num_poly), _compile(den_poly)


def _eval_compiled_poly_mpq(
    terms: tuple[tuple[mpz, tuple[int, ...]], ...], x: Sequence[mpq]
) -> mpq:
    """Evaluate compiled Z[x] polynomial at x in gmpy2.mpq."""
    if not terms:
        return mpq(0)
    # Cache powers x_i**e per coordinate for speed
    pow_cache: list[dict[int, mpq]] = [{0: mpq(1)} for _ in range(len(x))]
    acc = mpq(0)
    for coeff, exps in terms:
        term_val = mpq(coeff)
        for i, e in enumerate(exps):
            if e:
                pc = pow_cache[i]
                pw = pc.get(e)
                if pw is None:
                    pw = x[i] ** e
                    pc[e] = pw
                term_val *= pw
        acc += term_val
    return acc


@dataclass(frozen=True)
class _CompiledMatrix:
    """Compiled r x r matrix of exact rational polynomials for fast gmpy2.mpq evaluation."""

    rank: int
    entries: tuple[
        tuple[
            tuple[tuple[tuple[mpz, tuple[int, ...]], ...], tuple[tuple[mpz, tuple[int, ...]], ...]],
            ...,
        ],
        ...,
    ]

    @classmethod
    def from_sympy(cls, mat: sp.Matrix, variables: tuple[sp.Symbol, ...]) -> "_CompiledMatrix":
        rank = mat.rows
        rows = tuple(
            tuple(_clear_rational_to_int_poly(mat[i, j], variables) for j in range(rank))
            for i in range(rank)
        )
        return cls(rank=rank, entries=rows)

    def eval_mpq(self, x: Sequence[mpq]) -> list[list[mpq]]:
        out: list[list[mpq]] = []
        for row in self.entries:
            out_row: list[mpq] = []
            for num_terms, den_terms in row:
                den_val = _eval_compiled_poly_mpq(den_terms, x)
                if den_val == 0:
                    raise ZeroDivisionError(f"Pole encountered in CMF evaluation at x={x}")
                num_val = _eval_compiled_poly_mpq(num_terms, x)
                out_row.append(num_val / den_val)
            out.append(out_row)
        return out


# ---- Exact Truncated Laurent Series in u = 1/n over gmpy2.mpq ----

def _laurent_trim(series: dict[int, mpq], max_rel_order: int) -> dict[int, mpq]:
    nonzero = {k: v for k, v in series.items() if v != 0}
    if not nonzero:
        return {}
    k_min = min(nonzero)
    return {k: v for k, v in nonzero.items() if k <= k_min + max_rel_order}


def _laurent_add(a: dict[int, mpq], b: dict[int, mpq], max_rel_order: int) -> dict[int, mpq]:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, mpq(0)) + v
    return _laurent_trim(out, max_rel_order)


def _laurent_mul(a: dict[int, mpq], b: dict[int, mpq], max_rel_order: int) -> dict[int, mpq]:
    if not a or not b:
        return {}
    min_k = min(a) + min(b)
    cutoff = min_k + max_rel_order
    out: dict[int, mpq] = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = ka + kb
            if k <= cutoff:
                out[k] = out.get(k, mpq(0)) + va * vb
    return _laurent_trim(out, max_rel_order)


def _laurent_div(num: dict[int, mpq], den: dict[int, mpq], max_rel_order: int) -> dict[int, mpq]:
    if not den:
        raise ZeroDivisionError("Identically zero denominator along trajectory ray.")
    if not num:
        return {}
    k_den = min(den)
    d0 = den[k_den]
    inv_d0 = 1 / d0
    k_num = min(num)
    k_shift = k_num - k_den

    # Normalize num_s(u) = sum_{j>=0} a_j u^j, den_s(u) = 1 + sum_{j>=1} b_j u^j
    a_norm = {k - k_num: v * inv_d0 for k, v in num.items()}
    b_tail = {k - k_den: v * inv_d0 for k, v in den.items() if k > k_den}

    q: dict[int, mpq] = {}
    for m in range(max_rel_order + 1):
        val = a_norm.get(m, mpq(0))
        for j, bj in b_tail.items():
            if j <= m and (m - j) in q:
                val -= bj * q[m - j]
        if val != 0:
            q[m] = val
    return {k + k_shift: v for k, v in q.items()}


def _laurent_eval_poly(
    terms: tuple[tuple[mpz, tuple[int, ...]], ...],
    x_rays: Sequence[dict[int, mpq]],
    max_rel_order: int,
) -> dict[int, mpq]:
    acc: dict[int, mpq] = {}
    pow_cache: list[dict[int, dict[int, mpq]]] = [{0: {0: mpq(1)}} for _ in range(len(x_rays))]
    for coeff, exps in terms:
        term: dict[int, mpq] = {0: mpq(coeff)}
        for i, e in enumerate(exps):
            if e:
                pc = pow_cache[i]
                pw = pc.get(e)
                if pw is None:
                    pw = {0: mpq(1)}
                    base = x_rays[i]
                    for _ in range(e):
                        pw = _laurent_mul(pw, base, max_rel_order + 6)
                    pc[e] = pw
                term = _laurent_mul(term, pw, max_rel_order + 6)
        acc = _laurent_add(acc, term, max_rel_order + 6)
    return _laurent_trim(acc, max_rel_order + 6)


def _laurent_mat_mul(
    a: list[list[dict[int, mpq]]], b: list[list[dict[int, mpq]]], max_rel_order: int
) -> list[list[dict[int, mpq]]]:
    r = len(a)
    out = [[{} for _ in range(r)] for _ in range(r)]
    for i in range(r):
        for k in range(r):
            aik = a[i][k]
            if not aik:
                continue
            for j in range(r):
                bkj = b[k][j]
                if bkj:
                    out[i][j] = _laurent_add(
                        out[i][j], _laurent_mul(aik, bkj, max_rel_order + 4), max_rel_order + 4
                    )
    return out


def _laurent_mat_inv(mat: list[list[dict[int, mpq]]], max_rel_order: int) -> list[list[dict[int, mpq]]]:
    r = len(mat)
    aug = [
        [dict(mat[i][j]) for j in range(r)] + [{0: mpq(1)} if i == j else {} for j in range(r)]
        for i in range(r)
    ]
    for col in range(r):
        # Pick row with smallest valuation (highest asymptotic magnitude in n)
        best_r = None
        best_k = None
        for row_idx in range(col, r):
            entry = aug[row_idx][col]
            if entry:
                k_val = min(entry)
                if best_k is None or k_val < best_k:
                    best_k = k_val
                    best_r = row_idx
        if best_r is None:
            raise ZeroDivisionError("Asymptotically singular matrix in Laurent inversion.")
        if best_r != col:
            aug[col], aug[best_r] = aug[best_r], aug[col]
        piv = aug[col][col]
        aug[col] = [_laurent_div(x, piv, max_rel_order + 4) for x in aug[col]]
        for row_idx in range(r):
            if row_idx != col and aug[row_idx][col]:
                fac = aug[row_idx][col]
                aug[row_idx] = [
                    _laurent_add(
                        aug[row_idx][j],
                        _laurent_mul({k: -v for k, v in fac.items()}, aug[col][j], max_rel_order + 4),
                        max_rel_order + 4,
                    )
                    for j in range(2 * r)
                ]
    return [row[r:] for row in aug]


@dataclass(frozen=True)
class CocycleWalkResult:
    """Exact gmpy2.mpq cocycle trajectory evaluation and finite-n denominator slopes."""

    cmf_name: str
    x0: tuple[mpq, ...]
    direction: tuple[int, ...]
    n_steps: int
    final_matrix: list[list[mpq]]
    step_matrices: dict[int, list[list[mpq]]]
    q_values: dict[int, mpq]
    p_values: dict[int, mpq]
    common_denominators: dict[int, mpz]
    cumulative_denominators: dict[int, mpz]
    reduced_denominators: dict[int, mpz]
    raw_lcm_slope: float
    pnt_normalized_slope: float
    large_p_lcm_slope: float
    tail_lcm_slope: float
    reduced_sigma_slope: float
    v2_slope: float
    v3_slope: float
    prime_valuations_final: dict[int, int]
    path_independence_verified: bool


class ConservativeMatrixField:
    """d-dimensional rank-r Conservative Matrix Field over Q(x)."""

    def __init__(
        self,
        name: str,
        variables: Sequence[sp.Symbol],
        matrices: Sequence[sp.Matrix],
        *,
        default_x0: Sequence[int | Fraction | mpq] | None = None,
        default_init_basis: list[list[mpq]] | None = None,
        default_row: int = 0,
        verify_symbolic: bool = False,
    ) -> None:
        if not variables or len(variables) != len(matrices):
            raise ValueError("Number of variables must equal number of axis matrices.")
        rank = matrices[0].rows
        for m in matrices:
            if m.rows != rank or m.cols != rank:
                raise ValueError(f"All CMF matrices must be square of equal rank {rank}.")
        self.name = name
        self.variables = tuple(variables)
        self.dim = len(variables)
        self.rank = rank
        self.matrices = tuple(matrices)
        self.compiled_matrices = tuple(
            _CompiledMatrix.from_sympy(m, self.variables) for m in self.matrices
        )
        self.default_x0 = (
            tuple(to_mpq(v) for v in default_x0)
            if default_x0 is not None
            else tuple(mpq(1) for _ in range(self.dim))
        )
        self.default_init_basis = default_init_basis
        self.default_row = default_row
        self._symbolic_verified: bool | None = None
        if verify_symbolic:
            if not self.verify_conservativity_symbolic():
                raise ValueError(f"CMF '{name}' failed symbolic conservativity check.")

    def verify_conservativity_symbolic(self) -> bool:
        """Verify M_i(x + e_j) M_j(x) == M_j(x + e_i) M_i(x) symbolically for all i < j."""
        if self._symbolic_verified is not None:
            return self._symbolic_verified
        for i in range(self.dim):
            xi = self.variables[i]
            mi = self.matrices[i]
            for j in range(i + 1, self.dim):
                xj = self.variables[j]
                mj = self.matrices[j]
                lhs = mi.subs(xj, xj + 1) * mj
                rhs = mj.subs(xi, xi + 1) * mi
                diff = lhs - rhs
                for r in range(self.rank):
                    for c in range(self.rank):
                        if sp.cancel(diff[r, c]) != 0:
                            self._symbolic_verified = False
                            return False
        self._symbolic_verified = True
        return True

    def verify_conservativity_at(self, x: Sequence[int | Fraction | mpq]) -> bool:
        """Verify M_i(x + e_j) M_j(x) == M_j(x + e_i) M_i(x) in exact gmpy2.mpq at point x."""
        xq = [to_mpq(v) for v in x]
        one = mpq(1)
        for i in range(self.dim):
            for j in range(i + 1, self.dim):
                x_ej = list(xq)
                x_ej[j] += one
                x_ei = list(xq)
                x_ei[i] += one
                lhs = mpq_mat_mul(
                    self.compiled_matrices[i].eval_mpq(x_ej),
                    self.compiled_matrices[j].eval_mpq(xq),
                )
                rhs = mpq_mat_mul(
                    self.compiled_matrices[j].eval_mpq(x_ei),
                    self.compiled_matrices[i].eval_mpq(xq),
                )
                if lhs != rhs:
                    return False
        return True

    def _apply_unit_step(
        self, curr: list[mpq], axis: int, sign: int
    ) -> tuple[list[list[mpq]], list[mpq]]:
        """Return (step_matrix, next_point) for +/- e_axis from curr."""
        nxt = list(curr)
        if sign > 0:
            mat = self.compiled_matrices[axis].eval_mpq(curr)
            nxt[axis] += mpq(1)
            return mat, nxt
        nxt[axis] -= mpq(1)
        mat = mpq_mat_inv(self.compiled_matrices[axis].eval_mpq(nxt))
        return mat, nxt

    def step_matrix_mpq(
        self,
        x: Sequence[mpq | int | Fraction],
        v: Sequence[int],
        path_order: Sequence[int] | None = None,
    ) -> list[list[mpq]]:
        """Compute exact gmpy2.mpq cocycle matrix along lattice displacement v from x.

        By default tries axis-ordered positive/negative sweeps; if an intermediate lattice
        point hits a removable pole, automatically falls back to alternative non-singular
        lattice step orders (including negative-first or positive-first interleaving).
        """
        if len(v) != self.dim:
            raise ValueError(f"Direction length {len(v)} != dim {self.dim}")
        x_start = [to_mpq(val) for val in x]
        if all(vi == 0 for vi in v):
            return mpq_mat_eye(self.rank)

        def _run_sequence(seq: Sequence[int]) -> list[list[mpq]]:
            curr = list(x_start)
            prod = mpq_mat_eye(self.rank)
            for s_ax in seq:
                ax = abs(s_ax) - 1
                sgn = 1 if s_ax > 0 else -1
                m_step, curr = self._apply_unit_step(curr, ax, sgn)
                prod = mpq_mat_mul(m_step, prod)
            return prod

        if path_order is not None:
            return _run_sequence(path_order)

        # Build candidate path orders: positive-decreasing/negative-increasing axes first
        # (helpful for hypergeometric d+e - a - b - c > 0 safety), then standard, reversed, zigzag.
        pos_steps = [ax + 1 for ax, c in enumerate(v) if c > 0 for _ in range(c)]
        neg_steps = [-(ax + 1) for ax, c in enumerate(v) if c < 0 for _ in range(-c)]
        rev_pos_steps = [ax + 1 for ax in range(self.dim - 1, -1, -1) if v[ax] > 0 for _ in range(v[ax])]
        rev_neg_steps = [-(ax + 1) for ax in range(self.dim - 1, -1, -1) if v[ax] < 0 for _ in range(-v[ax])]

        # Interleaved greedy step schedule
        rem = list(v)
        zigzag: list[int] = []
        while any(rem):
            for ax in range(self.dim - 1, -1, -1):
                if rem[ax] > 0:
                    zigzag.append(ax + 1)
                    rem[ax] -= 1
                elif rem[ax] < 0:
                    zigzag.append(-(ax + 1))
                    rem[ax] += 1

        candidates = [
            rev_pos_steps + neg_steps,
            pos_steps + neg_steps,
            rev_pos_steps + rev_neg_steps,
            neg_steps + pos_steps,
            zigzag,
        ]
        last_exc: Exception | None = None
        for seq in candidates:
            try:
                return _run_sequence(seq)
            except ZeroDivisionError as exc:
                last_exc = exc
                continue
        raise ZeroDivisionError(f"All tested lattice paths hit a pole at x={x_start}, v={v}: {last_exc}")

    def verify_trajectory_path_independence(
        self,
        x0: Sequence[mpq | int | Fraction],
        v: Sequence[int],
    ) -> bool:
        """Verify two or more distinct lattice paths from x0 to x0 + v agree in gmpy2.mpq."""
        x_start = [to_mpq(val) for val in x0]
        active = [ax for ax, c in enumerate(v) if c != 0]
        if len(active) <= 1:
            # For 1D shifts, verify 2D square conservativity with another axis if dim >= 2.
            if self.dim >= 2:
                return self.verify_conservativity_at(x_start)
            return True

        fwd: list[int] = []
        rev: list[int] = []
        for ax in range(self.dim):
            c = v[ax]
            fwd.extend([ax + 1 if c > 0 else -(ax + 1)] * abs(c))
        for ax in range(self.dim - 1, -1, -1):
            c = v[ax]
            rev.extend([ax + 1 if c > 0 else -(ax + 1)] * abs(c))

        rem = list(v)
        interleaved: list[int] = []
        while any(rem):
            for ax in range(self.dim):
                if rem[ax] > 0:
                    interleaved.append(ax + 1)
                    rem[ax] -= 1
                elif rem[ax] < 0:
                    interleaved.append(-(ax + 1))
                    rem[ax] += 1

        mats: list[list[list[mpq]]] = []
        for seq in (fwd, rev, interleaved):
            try:
                mats.append(self.step_matrix_mpq(x_start, v, path_order=seq))
            except ZeroDivisionError:
                continue
        if len(mats) < 2:
            # Test at shifted point x_start + 2*v where removable poles are avoided.
            x_alt = [x_start[i] + 2 * v[i] for i in range(self.dim)]
            mats = []
            for seq in (fwd, rev, interleaved):
                try:
                    mats.append(self.step_matrix_mpq(x_alt, v, path_order=seq))
                except ZeroDivisionError:
                    continue
        if len(mats) < 2:
            return False
        first = mats[0]
        return all(m == first for m in mats[1:])

    def asymptotic_step_matrix(
        self,
        x0: Sequence[mpq | int | Fraction],
        v: Sequence[int],
        max_order: int = 8,
    ) -> tuple[int, list[list[mpq]]]:
        """Compute exact leading asymptotic M_v(x0 + n*v) = n^(-k_min) * (M_inf + O(1/n)).

        Uses exact gmpy2.mpq truncated Laurent series in u = 1/n along the lattice path,
        avoiding symbolic multivariate explosion and handling cancellations cleanly.
        """
        x_start = [to_mpq(val) for val in x0]
        r = self.rank
        # Build step schedule avoiding negative-first if hypergeometric denominator shifts exist.
        seq: list[int] = []
        for ax in range(self.dim - 1, -1, -1):
            c = v[ax]
            if c > 0:
                seq.extend([ax + 1] * c)
        for ax in range(self.dim):
            c = v[ax]
            if c < 0:
                seq.extend([-(ax + 1)] * (-c))

        # Representation of x(n) = x_0 + n*v = v * u^{-1} + x_0 * u^0
        curr_offset = list(x_start)
        prod_mat: list[list[dict[int, mpq]]] = [
            [{0: mpq(1)} if i == j else {} for j in range(r)] for i in range(r)
        ]

        for s_ax in seq:
            ax = abs(s_ax) - 1
            sgn = 1 if s_ax > 0 else -1
            if sgn < 0:
                curr_offset[ax] -= mpq(1)
            x_rays = []
            for i in range(self.dim):
                ray: dict[int, mpq] = {}
                if v[i] != 0:
                    ray[-1] = mpq(v[i])
                if curr_offset[i] != 0:
                    ray[0] = curr_offset[i]
                x_rays.append(ray)

            cm = self.compiled_matrices[ax]
            step_l: list[list[dict[int, mpq]]] = [[{} for _ in range(r)] for _ in range(r)]
            for i in range(r):
                for j in range(r):
                    num_terms, den_terms = cm.entries[i][j]
                    num_l = _laurent_eval_poly(num_terms, x_rays, max_order + 4)
                    den_l = _laurent_eval_poly(den_terms, x_rays, max_order + 4)
                    step_l[i][j] = _laurent_div(num_l, den_l, max_order + 4)
            if sgn < 0:
                step_l = _laurent_mat_inv(step_l, max_order + 4)
            else:
                curr_offset[ax] += mpq(1)
            prod_mat = _laurent_mat_mul(step_l, prod_mat, max_order + 4)

        k_min: int | None = None
        for i in range(r):
            for j in range(r):
                entry = prod_mat[i][j]
                if entry:
                    ek = min(entry)
                    if k_min is None or ek < k_min:
                        k_min = ek
        if k_min is None:
            return 0, [[mpq(0)] * r for _ in range(r)]

        m_inf = [[prod_mat[i][j].get(k_min, mpq(0)) for j in range(r)] for i in range(r)]
        return k_min, m_inf

    def apply_coboundary_twist(
        self,
        gauge_matrix: sp.Matrix,
        name_suffix: str = "twisted",
        verify_symbolic: bool = False,
    ) -> "ConservativeMatrixField":
        """Return gauge-equivalent CMF M~_i(x) = G(x + e_i)^(-1) M_i(x) G(x)."""
        if gauge_matrix.rows != self.rank or gauge_matrix.cols != self.rank:
            raise ValueError("Gauge matrix rank mismatch.")
        det_g = sp.cancel(gauge_matrix.det())
        if det_g == 0:
            raise ValueError("Singular coboundary gauge matrix (det == 0).")

        g_inv = sp.Matrix(gauge_matrix).inv()
        new_mats: list[sp.Matrix] = []
        for ax, xi in enumerate(self.variables):
            g_inv_shift = g_inv.subs(xi, xi + 1)
            m_tilde = g_inv_shift * self.matrices[ax] * gauge_matrix
            m_tilde = m_tilde.applyfunc(sp.cancel)
            new_mats.append(m_tilde)

        return ConservativeMatrixField(
            name=f"{self.name}__{name_suffix}",
            variables=self.variables,
            matrices=new_mats,
            default_x0=self.default_x0,
            default_init_basis=self.default_init_basis,
            default_row=self.default_row,
            verify_symbolic=verify_symbolic,
        )

    def walk_cocycle(
        self,
        x0: Sequence[int | Fraction | mpq] | None = None,
        v: Sequence[int] | None = None,
        n_steps: int = 80,
        *,
        init_basis: list[list[mpq]] | None = None,
        coboundary_eval: Callable[[Sequence[mpq]], list[list[mpq]]] | None = None,
        row_index: int | None = None,
        col_q: int = 0,
        col_p: int = 1,
        record_steps: Sequence[int] | None = None,
        verify_path_indep: bool = True,
    ) -> CocycleWalkResult:
        """Walk P_n = M_v(x_0 + (n-1)v) ... M_v(x_0) in exact gmpy2.mpq.

        Optionally applies right initial basis C and step-n coboundary gauge G(x)
        so P~_n = G(x_0 + n*v)^(-1) P_n G(x_0) C.
        """
        x_start = [to_mpq(val) for val in (x0 if x0 is not None else self.default_x0)]
        direction = tuple(v) if v is not None else tuple([1] + [0] * (self.dim - 1))
        if len(direction) != self.dim:
            raise ValueError("Direction dimension mismatch.")
        if n_steps < 2:
            raise ValueError("n_steps must be >= 2.")

        basis = init_basis if init_basis is not None else self.default_init_basis
        r_idx = self.default_row if row_index is None else row_index

        path_ok = True
        if verify_path_indep:
            path_ok = self.verify_trajectory_path_independence(x_start, direction)

        g0 = coboundary_eval(x_start) if coboundary_eval is not None else None
        right_mult: list[list[mpq]] | None = None
        if g0 is not None and basis is not None:
            right_mult = mpq_mat_mul(g0, basis)
        elif g0 is not None:
            right_mult = g0
        elif basis is not None:
            right_mult = basis

        rec_set = set(record_steps) if record_steps is not None else set(range(1, n_steps + 1))
        rec_set.add(n_steps)
        tail_lo = min(n_steps - 1, max(1, n_steps // 2))
        rec_set.add(tail_lo)

        curr_x = list(x_start)
        p_raw = mpq_mat_eye(self.rank)
        step_matrices: dict[int, list[list[mpq]]] = {}
        q_vals: dict[int, mpq] = {}
        p_vals: dict[int, mpq] = {}
        common_denoms: dict[int, mpz] = {}
        cum_denoms: dict[int, mpz] = {}
        reduced_denoms: dict[int, mpz] = {}
        cum_lcm = mpz(1)

        col_vec_q = [right_mult[j][col_q] for j in range(self.rank)] if right_mult is not None else None
        col_vec_p = [right_mult[j][col_p] for j in range(self.rank)] if right_mult is not None else None

        for n in range(1, n_steps + 1):
            step_m = self.step_matrix_mpq(curr_x, direction)
            p_raw = mpq_mat_mul(step_m, p_raw)
            for i in range(self.dim):
                curr_x[i] += mpq(direction[i])

            if coboundary_eval is None:
                if col_vec_q is not None and col_vec_p is not None:
                    row_raw = p_raw[r_idx]
                    qn = sum((row_raw[j] * col_vec_q[j] for j in range(self.rank)), mpq(0))
                    pn = sum((row_raw[j] * col_vec_p[j] for j in range(self.rank)), mpq(0))
                else:
                    qn = p_raw[r_idx][col_q]
                    pn = p_raw[r_idx][col_p]
                d_step = gmpy2.lcm(mpz(qn.denominator), mpz(pn.denominator))
                cum_lcm = gmpy2.lcm(cum_lcm, d_step)
                if n in rec_set:
                    mat_n = (
                        mpq_mat_mul(p_raw, right_mult)
                        if right_mult is not None
                        else [list(row) for row in p_raw]
                    )
                    step_matrices[n] = mat_n
                    q_vals[n] = qn
                    p_vals[n] = pn
                    common_denoms[n] = d_step
                    cum_denoms[n] = cum_lcm
                    reduced_denoms[n] = mpz((pn / qn).denominator) if qn != 0 else d_step
            else:
                mat_n = p_raw
                if right_mult is not None:
                    mat_n = mpq_mat_mul(mat_n, right_mult)
                gn_inv = mpq_mat_inv(coboundary_eval(curr_x))
                mat_n = mpq_mat_mul(gn_inv, mat_n)
                qn = mat_n[r_idx][col_q]
                pn = mat_n[r_idx][col_p]
                d_step = gmpy2.lcm(mpz(qn.denominator), mpz(pn.denominator))
                cum_lcm = gmpy2.lcm(cum_lcm, d_step)
                if n in rec_set:
                    step_matrices[n] = mat_n
                    q_vals[n] = qn
                    p_vals[n] = pn
                    common_denoms[n] = d_step
                    cum_denoms[n] = cum_lcm
                    reduced_denoms[n] = mpz((pn / qn).denominator) if qn != 0 else d_step

        lcm_tbl = lcm_sequence_table(n_steps)
        d_final = cum_denoms[n_steps]
        log_d_final = float(gmpy2.log(mpz(d_final))) if d_final > 1 else 0.0
        raw_slope = log_d_final / n_steps

        log_lcm_final = float(gmpy2.log(lcm_tbl[n_steps])) if lcm_tbl[n_steps] > 1 else 1.0
        pnt_slope = log_d_final / log_lcm_final if log_lcm_final > 0 else 0.0

        d_tail = cum_denoms[tail_lo]
        log_d_tail = float(gmpy2.log(mpz(d_tail))) if d_tail > 1 else 0.0
        tail_slope = (log_d_final - log_d_tail) / max(1, n_steps - tail_lo)

        # Large-prime PNT-corrected p-adic valuation slope on sqrt(n) < p <= max_prime
        step_scale = max(1, sum(abs(c) for c in direction))
        p_bound = min(4000, max(n_steps + 25, n_steps * step_scale + 30))
        pval_profile: dict[int, int] = {}
        sqrt_n = math.isqrt(n_steps)
        num_large_log = 0.0
        den_unit_log = 0.0
        for pr in primes_up_to(p_bound):
            vp = padic_valuation_mpz(d_final, pr)
            if vp > 0 and pr <= 250:
                pval_profile[pr] = vp
            if pr > sqrt_n:
                lp = math.log(pr)
                if pr <= n_steps:
                    den_unit_log += lp
                if vp > 0:
                    num_large_log += vp * lp
        large_p_slope = (num_large_log / den_unit_log) if den_unit_log > 0 else pnt_slope

        v2_slope = padic_valuation_mpz(d_final, 2) * math.log(2.0) / n_steps if d_final > 0 else 0.0
        v3_slope = padic_valuation_mpz(d_final, 3) * math.log(3.0) / n_steps if d_final > 0 else 0.0

        r_hi = reduced_denoms[n_steps]
        r_lo = reduced_denoms[tail_lo]
        log_r_hi = float(gmpy2.log(mpz(r_hi))) if r_hi > 1 else 0.0
        log_r_lo = float(gmpy2.log(mpz(r_lo))) if r_lo > 1 else 0.0
        reduced_sigma_slope = (log_r_hi - log_r_lo) / max(1, n_steps - tail_lo)

        return CocycleWalkResult(
            cmf_name=self.name,
            x0=tuple(x_start),
            direction=direction,
            n_steps=n_steps,
            final_matrix=step_matrices[n_steps],
            step_matrices=step_matrices,
            q_values=q_vals,
            p_values=p_vals,
            common_denominators=common_denoms,
            cumulative_denominators=cum_denoms,
            reduced_denominators=reduced_denoms,
            raw_lcm_slope=raw_slope,
            pnt_normalized_slope=pnt_slope,
            large_p_lcm_slope=large_p_slope,
            tail_lcm_slope=tail_slope,
            reduced_sigma_slope=reduced_sigma_slope,
            v2_slope=v2_slope,
            v3_slope=v3_slope,
            prime_valuations_final=pval_profile,
            path_independence_verified=path_ok,
        )


# ---- Clean-Room Mathematical CMF Constructors ----

def build_apery_zeta2_cmf() -> ConservativeMatrixField:
    """Apéry (1979) exact rank-2 cocycle for zeta(2) in normalized rational form."""
    n = sp.Symbol("n")
    mat = sp.Matrix([
        [sp.Integer(0), sp.Integer(1)],
        [n**2 / (n + 1) ** 2, (11 * n**2 + 11 * n + 3) / (n + 1) ** 2],
    ])
    init_basis = [[mpq(1), mpq(0)], [mpq(3), mpq(5)]]
    return ConservativeMatrixField(
        name="apery_zeta2_1d",
        variables=(n,),
        matrices=(mat,),
        default_x0=(mpq(1),),
        default_init_basis=init_basis,
        default_row=0,
    )


def build_apery_zeta3_cmf() -> ConservativeMatrixField:
    """Apéry (1979) exact rank-2 cocycle for zeta(3) in normalized rational form."""
    n = sp.Symbol("n")
    mat = sp.Matrix([
        [sp.Integer(0), sp.Integer(1)],
        [-(n**3) / (n + 1) ** 3, (34 * n**3 + 51 * n**2 + 27 * n + 5) / (n + 1) ** 3],
    ])
    init_basis = [[mpq(1), mpq(0)], [mpq(5), mpq(6)]]
    return ConservativeMatrixField(
        name="apery_zeta3_1d",
        variables=(n,),
        matrices=(mat,),
        default_x0=(mpq(1),),
        default_init_basis=init_basis,
        default_row=0,
    )


def build_hypergeometric_cmf(
    p_num: int,
    q_den: int,
    z_val: Fraction | sp.Rational = Fraction(1),
    name: str | None = None,
    verify_symbolic: bool = False,
) -> ConservativeMatrixField:
    """Derive exact rank-r (d = p_num + q_den)-dimensional CMF from pFq(a; b; z) contiguous shifts.

    Let f(k; a, b) = prod_{i=1}^p (a_i)_k / (prod_{j=1}^q (b_j)_k * k!) * z^k, and S_m = sum_{k>=0} k^m f(k).
    The telescoping identity sum_{k>=0} [k prod_j (b_j + k - 1) - z prod_i (a_i + k)] f(k) = 0
    has degree p at z=1 (assuming p = q+1) and degree max(p, q+1) at z != 1, giving rank:
      - rank = p - 1 when z == 1 and p == q + 1 (e.g. rank 2 for 3F2(1), rank 3 for 4F3(1))
      - rank = max(p, q + 1) when z != 1 (e.g. rank 3 for 3F2(-1), rank 2 for 2F1(z)).
    """
    if p_num < 1 or q_den < 1:
        raise ValueError("Require p_num >= 1, q_den >= 1.")
    z_sym = sp.Rational(z_val.numerator, z_val.denominator) if isinstance(z_val, Fraction) else sp.Rational(z_val)
    if z_sym == 0:
        raise ValueError("z_val must be non-zero.")

    a_syms = tuple(sp.Symbol(f"a{i}") for i in range(1, p_num + 1))
    b_syms = tuple(sp.Symbol(f"b{j}") for j in range(1, q_den + 1))
    all_vars = a_syms + b_syms
    k = sp.Symbol("_k_idx")

    lhs_poly = k
    for bs in b_syms:
        lhs_poly *= bs + k - 1
    rhs_poly = z_sym
    for a_s in a_syms:
        rhs_poly *= a_s + k

    rel_poly = sp.Poly(sp.expand(lhs_poly - rhs_poly), k)
    deg = rel_poly.degree()
    if deg < 1:
        raise ValueError("Degenerate contiguous relation of degree < 1.")

    # Coeffs from highest degree deg down to 0: c_deg * S_deg + ... + c_0 * S_0 = 0
    coeffs_desc = rel_poly.all_coeffs()
    c_top = coeffs_desc[0]

    def _plus_shift_matrix(param: sp.Symbol) -> sp.Matrix:
        # S_m(param + 1) = S_m + (1/param) * S_{m+1}, reducing S_deg via rel_poly = 0
        m_mat = sp.zeros(deg, deg)
        for m in range(deg):
            m_mat[m, m] = sp.Integer(1)
            if m + 1 < deg:
                m_mat[m, m + 1] = sp.Rational(1) / param
            else:
                for idx in range(deg):
                    coeff_s_idx = coeffs_desc[deg - idx]
                    m_mat[m, idx] += -coeff_s_idx / (param * c_top)
        return m_mat.applyfunc(sp.cancel)

    mats: list[sp.Matrix] = [_plus_shift_matrix(a_s) for a_s in a_syms]
    for b_s in b_syms:
        # Shifting b -> b - 1 multiplies f(k) by (b - 1 + k)/(b - 1).
        # Inverting gives Y(b + 1) = M_{b-}(b + 1)^(-1) Y(b).
        m_b_minus = sp.zeros(deg, deg)
        for m in range(deg):
            m_b_minus[m, m] = sp.Integer(1)
            if m + 1 < deg:
                m_b_minus[m, m + 1] = sp.Rational(1) / (b_s - 1)
            else:
                for idx in range(deg):
                    coeff_s_idx = coeffs_desc[deg - idx]
                    m_b_minus[m, idx] += -coeff_s_idx / ((b_s - 1) * c_top)
        m_b_plus = sp.Matrix(m_b_minus.subs(b_s, b_s + 1)).inv().applyfunc(sp.cancel)
        mats.append(m_b_plus)

    cmf_name = name or f"{p_num}F{q_den}_z{z_sym}_cmf"
    return ConservativeMatrixField(
        name=cmf_name,
        variables=all_vars,
        matrices=mats,
        verify_symbolic=verify_symbolic,
    )


def build_projected_sublattice_cmf(
    parent: ConservativeMatrixField,
    directions: Sequence[Sequence[int]],
    base_offset: Sequence[int | Fraction | mpq] | None = None,
    name: str | None = None,
    verify_symbolic: bool = False,
) -> ConservativeMatrixField:
    """Restrict a high-dimensional CMF onto k commuting lattice directions (e.g., 2D or 3D CMF).

    If x(u_1, ..., u_k) = base_offset + sum_j u_j * v_j, then stepping u_j -> u_j + 1
    applies the parent cocycle step along v_j, producing an exact k-dimensional CMF.
    """
    k = len(directions)
    if k < 1:
        raise ValueError("Require at least 1 direction.")
    for d in directions:
        if len(d) != parent.dim:
            raise ValueError("Direction length must match parent CMF dimension.")

    u_vars = tuple(sp.Symbol(f"u{i+1}") for i in range(k))
    offset_exprs = [
        sp.Rational(v.numerator, v.denominator) if isinstance(v, Fraction) else sp.Integer(v)
        if isinstance(v, int) else sp.Rational(int(v.numerator), int(v.denominator))
        for v in (base_offset if base_offset is not None else [0] * parent.dim)
    ]
    coord_exprs = [
        offset_exprs[ax] + sum(u_vars[j] * directions[j][ax] for j in range(k))
        for ax in range(parent.dim)
    ]

    axis_mats: list[sp.Matrix] = []
    for j, vec in enumerate(directions):
        # Compute symbolic step along vec starting from coord_exprs
        curr = list(coord_exprs)
        prod = sp.eye(parent.rank)
        # Positive b-axis shifts (latter half or positive entries) before negative/numerator shifts
        step_seq = [ax + 1 for ax in range(parent.dim - 1, -1, -1) if vec[ax] > 0 for _ in range(vec[ax])]
        step_seq += [-(ax + 1) for ax in range(parent.dim) if vec[ax] < 0 for _ in range(-vec[ax])]
        for s_ax in step_seq:
            ax = abs(s_ax) - 1
            sgn = 1 if s_ax > 0 else -1
            if sgn > 0:
                subs = {parent.variables[idx]: curr[idx] for idx in range(parent.dim)}
                m_step = parent.matrices[ax].subs(subs)
                curr[ax] = curr[ax] + 1
            else:
                curr[ax] = curr[ax] - 1
                subs = {parent.variables[idx]: curr[idx] for idx in range(parent.dim)}
                m_step = parent.matrices[ax].subs(subs).inv()
            prod = (m_step * prod).applyfunc(sp.cancel)
        axis_mats.append(prod)

    return ConservativeMatrixField(
        name=name or f"{parent.name}_proj{k}d",
        variables=u_vars,
        matrices=axis_mats,
        verify_symbolic=verify_symbolic,
    )


def sp_mat_exterior2(mat: sp.Matrix) -> sp.Matrix:
    """Compute the 2nd exterior power Lambda^2(M) on ordered index pairs [(0,1), (0,2), (1,2)]."""
    if mat.rows != 3 or mat.cols != 3:
        raise ValueError("Exterior square helper currently targets rank-3 matrices.")
    pairs = ((0, 1), (0, 2), (1, 2))
    out = sp.zeros(3, 3)
    for r_i, (i0, i1) in enumerate(pairs):
        for c_j, (j0, j1) in enumerate(pairs):
            out[r_i, c_j] = sp.cancel(mat[i0, j0] * mat[i1, j1] - mat[i0, j1] * mat[i1, j0])
    return out


def mpq_mat_exterior2(mat: list[list[mpq]]) -> list[list[mpq]]:
    """Compute exact gmpy2.mpq 2nd exterior power Lambda^2(M) for a 3x3 matrix."""
    pairs = ((0, 1), (0, 2), (1, 2))
    return [
        [mat[i0][j0] * mat[i1][j1] - mat[i0][j1] * mat[i1][j0] for j0, j1 in pairs]
        for i0, i1 in pairs
    ]


def build_exterior_square_cmf(
    parent: ConservativeMatrixField,
    name: str | None = None,
    verify_symbolic: bool = False,
) -> ConservativeMatrixField:
    """Construct the rank-3 Lambda^2 CMF (preserving conservativity via functoriality)."""
    if parent.rank != 3:
        raise ValueError("build_exterior_square_cmf requires rank == 3.")
    ext_mats = [sp_mat_exterior2(m) for m in parent.matrices]
    return ConservativeMatrixField(
        name=name or f"{parent.name}_ext2",
        variables=parent.variables,
        matrices=ext_mats,
        default_x0=parent.default_x0,
        verify_symbolic=verify_symbolic,
    )

