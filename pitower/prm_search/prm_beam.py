"""Extended PRM + Deterministic <5s Step-Verifier Beam Search for CMF & Tower Trajectories.

Implements:
  - Hard O3 true-negative / degeneracy gate (reward = -inf on super-root decoy survival,
    path-dependence failure, vanishing target coefficient b_n = 0, rational collapse, or
    non-collapsing multi-period contamination);
  - Dual mpmath.iv characteristic-polynomial root enclosure + empirical Poincare-Perron
    convergence check alongside exact gmpy2.mpq p-adic lcm denominator slope;
  - Configurable beam search (default beam_width = 4) over CMF shift directions and
    polynomial coboundary twists.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable, Sequence

import gmpy2
from gmpy2 import mpq, mpz
import mpmath as mp
import sympy as sp

from irrationality_lab.intervals import (
    CertifiedComplexRoot,
    certify_polynomial_roots_iv,
    interval_to_str_pair,
    iv_mpf_from_fraction,
)
from prm_search.cmf_cocycle import (
    CocycleWalkResult,
    ConservativeMatrixField,
    mpq_charpoly_desc,
    to_mpq,
)


def _mpq_to_iv(val: mpq, dps: int) -> mp.iv.mpf:
    mp.iv.dps = dps
    return mp.iv.mpf(int(val.numerator)) / mp.iv.mpf(int(val.denominator))


def _mpq_to_mpf(val: mpq, dps: int) -> mp.mpf:
    with mp.workdps(dps):
        return mp.mpf(int(val.numerator)) / mp.mpf(int(val.denominator))


def certify_matrix_charpoly_roots_iv(
    mat_mpq: list[list[mpq]],
    dps: int = 80,
) -> tuple[list[CertifiedComplexRoot], int]:
    """Certify non-zero roots of det(lambda*I - M_inf) via square-free factorization + Krawczyk.

    Returns (certified_roots_sorted_by_abs_asc, zero_multiplicity).
    """
    coeffs_mpq = mpq_charpoly_desc(mat_mpq)
    deg = len(coeffs_mpq) - 1
    zero_mult = 0
    while len(coeffs_mpq) > 1 and coeffs_mpq[-1] == 0:
        coeffs_mpq.pop()
        zero_mult += 1

    if len(coeffs_mpq) <= 1:
        return [], zero_mult

    # Square-free factor over QQ so multiple roots (if any) still certify cleanly.
    lam = sp.Symbol("_lam")
    poly_expr = sum(
        sp.Rational(int(c.numerator), int(c.denominator)) * (lam ** (len(coeffs_mpq) - 1 - idx))
        for idx, c in enumerate(coeffs_mpq)
    )
    _, sqf_factors = sp.sqf_list(sp.Poly(poly_expr, lam, domain="QQ"))
    all_roots: list[CertifiedComplexRoot] = []
    for fac_poly, _mult in sqf_factors:
        if fac_poly.degree() < 1:
            continue
        fac_coeffs = [
            (Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)), Fraction(0))
            for c in fac_poly.all_coeffs()
        ]
        if len(fac_coeffs) == 2:
            # Exact degree-1 root -c0 / c1
            c1, c0 = fac_coeffs[0][0], fac_coeffs[1][0]
            root_frac = -c0 / c1
            mp.iv.dps = dps
            r_iv = iv_mpf_from_fraction(root_frac, dps)
            z_box = mp.iv.mpc(r_iv, mp.iv.mpf(0))
            abs_iv = abs(r_iv)
            if abs_iv.a <= 0:
                continue
            log_abs_iv = mp.iv.log(abs_iv)
            all_roots.append(
                CertifiedComplexRoot(box=z_box, abs_interval=abs_iv, log_abs_interval=log_abs_iv)
            )
        elif len(fac_coeffs) == 3:
            # Exact quadratic formula in mpmath.iv (handles wide coefficient spans without stall)
            a_f, b_f, c_f = fac_coeffs[0][0], fac_coeffs[1][0], fac_coeffs[2][0]
            span = max(
                abs(int(a_f.numerator)).bit_length() + abs(int(c_f.numerator)).bit_length(),
                abs(int(b_f.numerator)).bit_length(),
            )
            work_iv_dps = max(dps, int(span * 0.35) + 80)
            mp.iv.dps = work_iv_dps
            a_iv = iv_mpf_from_fraction(a_f, work_iv_dps)
            b_iv = iv_mpf_from_fraction(b_f, work_iv_dps)
            c_iv = iv_mpf_from_fraction(c_f, work_iv_dps)
            disc_iv = b_iv * b_iv - 4 * a_iv * c_iv
            if disc_iv.a >= 0:
                sqrt_disc = mp.iv.sqrt(disc_iv)
                for sgn in (-1, 1):
                    r_iv = (-b_iv + sgn * sqrt_disc) / (2 * a_iv)
                    z_box = mp.iv.mpc(r_iv, mp.iv.mpf(0))
                    abs_iv = abs(r_iv)
                    if abs_iv.a > 0:
                        all_roots.append(
                            CertifiedComplexRoot(
                                box=z_box,
                                abs_interval=abs_iv,
                                log_abs_interval=mp.iv.log(abs_iv),
                            )
                        )
            else:
                sqrt_neg = mp.iv.sqrt(-disc_iv)
                re_iv = -b_iv / (2 * a_iv)
                im_mag = sqrt_neg / abs(2 * a_iv)
                for sgn in (-1, 1):
                    z_box = mp.iv.mpc(re_iv, sgn * im_mag)
                    abs_iv = abs(z_box)
                    if abs_iv.a > 0:
                        all_roots.append(
                            CertifiedComplexRoot(
                                box=z_box,
                                abs_interval=abs_iv,
                                log_abs_interval=mp.iv.log(abs_iv),
                            )
                        )
            mp.iv.dps = dps
        else:
            max_bits = max(
                abs(int(c_re.numerator)).bit_length() + abs(int(c_re.denominator)).bit_length()
                for c_re, _ in fac_coeffs
                if c_re != 0
            )
            cert_dps = max(dps, int(max_bits * 0.35) + 60)
            roots = certify_polynomial_roots_iv(fac_coeffs, dps=cert_dps)
            all_roots.extend(roots)

    all_roots.sort(key=lambda r: r.abs_interval.a)
    if deg == 0:
        return [], zero_mult
    return all_roots, zero_mult


@dataclass
class BeamCandidateSpec:
    """Specification of a candidate CMF trajectory or tower ansatz to score."""

    node_id: str
    target_constant: str
    cmf: ConservativeMatrixField
    x0: tuple[mpq, ...]
    direction: tuple[int, ...]
    coboundary_label: str = "identity"
    coboundary_eval: Callable[[Sequence[mpq]], list[list[mpq]]] | None = None
    init_basis: list[list[mpq]] | None = None
    row_index: int = 0
    col_q: int = 0
    col_p: int = 1
    expected_limit_fn: Callable[[mp.mpf], mp.mpf] | None = None
    depth: int = 0
    parent_id: str | None = None
    # Optional tower-ansatz fields for O3 redteam_filter super-root gate
    tower_inequalities: Sequence[Any] | None = None
    tower_residual_expr: str | None = None
    tower_branch_pin: str | None = None
    tower_params: dict[str, Any] | None = None


@dataclass
class BeamNode:
    """Scored search tree node produced by PRMStepScorer and ranked by PRMBeamSearch."""

    node_id: str
    target_constant: str
    cmf_name: str
    x0: tuple[str, ...]
    direction: tuple[int, ...]
    coboundary_label: str
    depth: int
    parent_id: str | None
    passed_gate: bool
    rejection_reason: str | None
    reward: float
    c0_decay_iv: tuple[str, str] | None = None
    c1_growth_iv: tuple[str, str] | None = None
    s_lcm_slope: float | None = None
    raw_lcm_slope: float | None = None
    pnt_lcm_slope: float | None = None
    reduced_c2_slope: float | None = None
    v2_slope: float | None = None
    v3_slope: float | None = None
    tau_iv: tuple[str, str] | None = None
    sigma_iv: tuple[str, str] | None = None
    mu_hat_iv: tuple[str, str] | None = None
    mu_hat_upper: float | None = None
    reduced_mu_hat_upper: float | None = None
    baseline_mu: float | None = None
    empirical_error_final: str | None = None
    empirical_decay_rate: float | None = None
    empirical_growth_rate: float | None = None
    dual_roots_agreed: bool = False
    path_independence_verified: bool = False
    elapsed_seconds: float = 0.0
    spec: BeamCandidateSpec | None = field(default=None, repr=False)


class PRMStepScorer:
    """Deterministic <5s process-reward scorer combining O3 gate + dual iv / mpq metrics."""

    def __init__(
        self,
        *,
        n_walk_steps: int = 50,
        dps: int = 80,
        node_timeout_seconds: float = 4.8,
        use_pnt_lcm_slope: bool = True,
    ) -> None:
        self.n_walk_steps = n_walk_steps
        self.dps = dps
        self.node_timeout_seconds = node_timeout_seconds
        self.use_pnt_lcm_slope = use_pnt_lcm_slope

    @staticmethod
    def check_tower_superroot_gate(
        *,
        inequalities: Sequence[Any] | None = None,
        residual_expr_sympy: str | None = None,
        branch_pinning_condition: str | None = None,
        parameters: dict[str, Any] | None = None,
    ) -> tuple[bool, str | None]:
        """Run redteam_filter O3 super-root falsification (<2s) on tower ansatzes."""
        from redteam_filter.decoy_bases import check_o3_superroot_falsification

        res = check_o3_superroot_falsification(
            inequalities,
            residual_expr_sympy=residual_expr_sympy,
            branch_pinning_condition=branch_pinning_condition,
            parameters=parameters,
        )
        if not res.passed:
            surv = ", ".join(o.decoy_name for o in res.surviving_superroots[:5])
            return False, f"O3 super-root survival ({len(res.surviving_superroots)} decoys): {surv}"
        return True, None

    def score_candidate(
        self,
        spec: BeamCandidateSpec,
        target_value: mp.mpf | Callable[[int], mp.mpf],
        baseline_mu: float | None = None,
    ) -> BeamNode:
        """Evaluate O3 degeneracy gate + dual mpmath.iv & gmpy2.mpq effective exponent."""
        t0 = time.perf_counter()

        def _reject(reason: str, path_ok: bool = False) -> BeamNode:
            return BeamNode(
                node_id=spec.node_id,
                target_constant=spec.target_constant,
                cmf_name=spec.cmf.name,
                x0=tuple(str(v) for v in spec.x0),
                direction=spec.direction,
                coboundary_label=spec.coboundary_label,
                depth=spec.depth,
                parent_id=spec.parent_id,
                passed_gate=False,
                rejection_reason=reason,
                reward=-math.inf,
                baseline_mu=baseline_mu,
                path_independence_verified=path_ok,
                elapsed_seconds=time.perf_counter() - t0,
                spec=spec,
            )

        # 0. Optional O3 super-root decoy falsification if candidate carries tower claims.
        if (
            spec.tower_inequalities is not None
            or spec.tower_residual_expr is not None
            or spec.tower_branch_pin is not None
        ):
            ok_sr, reason_sr = self.check_tower_superroot_gate(
                inequalities=spec.tower_inequalities,
                residual_expr_sympy=spec.tower_residual_expr,
                branch_pinning_condition=spec.tower_branch_pin,
                parameters=spec.tower_params,
            )
            if not ok_sr:
                return _reject(reason_sr or "O3 super-root gate failed")

        # 1. Exact path-independence and asymptotic matrix check.
        if all(c == 0 for c in spec.direction):
            return _reject("Zero shift vector v == 0")

        try:
            path_ok = spec.cmf.verify_trajectory_path_independence(spec.x0, spec.direction)
        except Exception as exc:
            return _reject(f"Path-independence check raised {exc}", path_ok=False)
        if not path_ok:
            return _reject("CMF path-independence failed", path_ok=False)

        try:
            _k_min, m_inf = spec.cmf.asymptotic_step_matrix(spec.x0, spec.direction)
            roots_asc, _zero_mult = certify_matrix_charpoly_roots_iv(m_inf, dps=self.dps)
        except Exception as exc:
            return _reject(f"Asymptotic step matrix / root enclosure failed: {exc}", path_ok=True)

        if not roots_asc:
            return _reject("Nilpotent asymptotic matrix M_inf (all eigenvalues 0)", path_ok=True)

        # Group roots by distinct modulus so complex conjugate pairs don't split artificially.
        distinct_mod_groups: list[list[CertifiedComplexRoot]] = []
        for rt in roots_asc:
            if not distinct_mod_groups:
                distinct_mod_groups.append([rt])
            else:
                prev = distinct_mod_groups[-1][-1]
                # Distinct if intervals are strictly separated or differ by > 1e-12
                if rt.abs_interval.a > prev.abs_interval.b and abs(rt.abs_interval.a - prev.abs_interval.b) > mp.mpf("1e-15"):
                    distinct_mod_groups.append([rt])
                else:
                    distinct_mod_groups[-1].append(rt)

        if len(distinct_mod_groups) < 2:
            return _reject("Degenerate spectrum: fewer than 2 distinct eigenvalue moduli", path_ok=True)

        if time.perf_counter() - t0 > self.node_timeout_seconds:
            return _reject("Timeout prior to cocycle walk", path_ok=True)

        # 2. Exact gmpy2.mpq cocycle walk.
        n_hi = self.n_walk_steps
        probes = sorted({k for k in (6, 10, 14, 18, 24, n_hi // 3, n_hi // 2, (2 * n_hi) // 3, n_hi) if 4 <= k <= n_hi})
        rec_steps = tuple(sorted(set(probes) | {n_hi - 1, n_hi}))
        try:
            walk = spec.cmf.walk_cocycle(
                x0=spec.x0,
                v=spec.direction,
                n_steps=n_hi,
                init_basis=spec.init_basis,
                coboundary_eval=spec.coboundary_eval,
                row_index=spec.row_index,
                col_q=spec.col_q,
                col_p=spec.col_p,
                record_steps=rec_steps,
                verify_path_indep=False,
            )
        except Exception as exc:
            return _reject(f"Cocycle walk failed: {exc}", path_ok=True)

        q_hi = walk.q_values[n_hi]
        p_hi = walk.p_values[n_hi]
        q_prev = walk.q_values[n_hi - 1]
        p_prev = walk.p_values[n_hi - 1]

        # Hard degeneracy gate: b_n == 0 (q_n == 0) or exact rational collapse
        if q_hi == 0:
            return _reject("Degenerate linear form: denominator/target coefficient b_n == 0", path_ok=True)
        if p_hi * q_prev - p_prev * q_hi == 0:
            return _reject("Degenerate linear form: consecutive determinant p_n q_{n-1} - p_{n-1} q_n == 0", path_ok=True)

        # Size working precision dynamically to prevent rounding interval blowup in |q_n * L - p_n|.
        d_q = max(len(str(abs(q_hi.numerator))), len(str(abs(q_hi.denominator))))
        if callable(target_value):
            work_dps = max(self.dps, 2 * d_q + 80)
            mp.mp.dps = work_dps + 20
            mp.iv.dps = work_dps
            tval_mp = target_value(work_dps + 20)
        else:
            avail_dps = max(self.dps, mp.mp.dps)
            work_dps = avail_dps
            mp.mp.dps = work_dps + 20
            mp.iv.dps = work_dps
            tval_mp = target_value

        expected_val = spec.expected_limit_fn(tval_mp) if spec.expected_limit_fn else tval_mp
        expected_iv = mp.iv.mpf(expected_val)

        # Evaluate error & residual across recorded probes safely above precision floor.
        floor_thresh = mp.mpf(10) ** (-(work_dps - 25))
        valid_probes: list[tuple[int, mp.iv.mpf, mp.iv.mpf, mp.mpf]] = []
        for k_step in probes:
            qk = walk.q_values[k_step]
            pk = walk.p_values[k_step]
            if qk == 0:
                continue
            qk_iv = _mpq_to_iv(qk, work_dps)
            pk_iv = _mpq_to_iv(pk, work_dps)
            err_k = abs(pk_iv / qk_iv - expected_iv)
            res_k = abs(qk_iv * expected_iv - pk_iv)
            # Check if q_k * L - p_k is still resolved above target_value precision floor
            if res_k.a > abs(qk_iv.b) * floor_thresh and err_k.a > floor_thresh:
                valid_probes.append((k_step, err_k, res_k, abs(_mpq_to_mpf(qk, work_dps))))

        err_hi = abs(_mpq_to_iv(p_hi, work_dps) / _mpq_to_iv(q_hi, work_dps) - expected_iv)
        if err_hi.a >= mp.mpf("1e-3"):
            return _reject(
                f"Target mismatch or non-convergence (err_hi={mp.nstr(err_hi.b, 6)})",
                path_ok=True,
            )

        if len(valid_probes) < 2:
            return _reject(
                "Insufficient resolved steps above precision floor (possible rational collapse)",
                path_ok=True,
            )

        n_a, err_a, res_a, q_a_abs = valid_probes[0]
        n_b, err_b, res_b, q_b_abs = valid_probes[-1]
        if err_b.b >= err_a.a:
            return _reject(
                f"Non-convergent ratio (err_{n_a}={mp.nstr(err_a.b, 6)}, err_{n_b}={mp.nstr(err_b.b, 6)})",
                path_ok=True,
            )

        r_a_abs = abs(mp.mpf(res_a.mid))
        r_b_abs = abs(mp.mpf(res_b.mid))
        dn = n_b - n_a
        emp_growth = float((mp.log(q_b_abs) - mp.log(q_a_abs)) / dn)
        emp_decay = float((mp.log(r_a_abs) - mp.log(r_b_abs)) / dn)

        # Method 1 (Characteristic polynomial root enclosure)
        mp.iv.dps = self.dps
        dom_group = distinct_mod_groups[-1]
        c1_iv = dom_group[0].log_abs_interval
        c1_float = float(c1_iv.mid)

        # Select the subdominant root group matching empirical error decay -log|lambda_err|
        sub_groups = distinct_mod_groups[:-1]
        best_sub = min(
            sub_groups,
            key=lambda grp: abs(float(-grp[0].log_abs_interval.mid) - emp_decay),
        )
        c0_iv = -best_sub[0].log_abs_interval
        c0_float = float(c0_iv.mid)

        # Method 2 consistency check: charpoly rates must agree with empirical Poincare-Perron rates
        # allowing O(log n / n) finite-n polynomial prefactor slack.
        tol = max(0.35, 3.0 * math.log(max(n_b, 4)) / max(1, dn))
        dual_ok = (abs(c1_float - emp_growth) <= tol) and (abs(c0_float - emp_decay) <= tol)
        if not dual_ok:
            return _reject(
                f"Dual eigenvalue/empirical mismatch: c1={c1_float:.3f} vs emp_g={emp_growth:.3f}, "
                f"c0={c0_float:.3f} vs emp_d={emp_decay:.3f}",
                path_ok=True,
            )

        # Exact mpq p-adic lcm slope (large-prime PNT-unbiased cumulative slope)
        s_lcm_val = (
            max(walk.large_p_lcm_slope, walk.pnt_normalized_slope)
            if self.use_pnt_lcm_slope
            else walk.raw_lcm_slope
        )
        s_lcm_iv = mp.iv.mpf(mp.mpf(s_lcm_val))

        sigma_iv = c1_iv + s_lcm_iv
        tau_iv = c0_iv - s_lcm_iv

        red_c2 = max(0.0, walk.reduced_sigma_slope - emp_growth)
        red_tau = c0_float - red_c2
        red_mu = (1.0 + (c1_float + red_c2) / red_tau) if red_tau > 0 else None

        if tau_iv.a <= 0:
            mu_hat_iv = None
            mu_upper = None
            reward = float(tau_iv.b) - 100.0
            if red_mu is not None:
                # Slight bonus if reduced GCD reveals Phi-group cancellation while keeping negative rank
                reward += 0.1 / max(1.0, red_mu)
        else:
            mu_hat_iv = mp.iv.mpf(1) + sigma_iv / tau_iv
            mu_upper = float(mu_hat_iv.b)
            if baseline_mu is not None:
                reward = (baseline_mu - mu_upper) + 1.0 / max(1.0, mu_upper)
            else:
                reward = 10.0 / max(1.0, mu_upper)

        return BeamNode(
            node_id=spec.node_id,
            target_constant=spec.target_constant,
            cmf_name=spec.cmf.name,
            x0=tuple(str(v) for v in spec.x0),
            direction=spec.direction,
            coboundary_label=spec.coboundary_label,
            depth=spec.depth,
            parent_id=spec.parent_id,
            passed_gate=True,
            rejection_reason=None,
            reward=reward,
            c0_decay_iv=tuple(interval_to_str_pair(c0_iv, digits=18)),
            c1_growth_iv=tuple(interval_to_str_pair(c1_iv, digits=18)),
            s_lcm_slope=s_lcm_val,
            raw_lcm_slope=walk.raw_lcm_slope,
            pnt_lcm_slope=walk.pnt_normalized_slope,
            reduced_c2_slope=red_c2,
            v2_slope=walk.v2_slope,
            v3_slope=walk.v3_slope,
            tau_iv=tuple(interval_to_str_pair(tau_iv, digits=18)),
            sigma_iv=tuple(interval_to_str_pair(sigma_iv, digits=18)),
            mu_hat_iv=tuple(interval_to_str_pair(mu_hat_iv, digits=18)) if mu_hat_iv is not None else None,
            mu_hat_upper=mu_upper,
            reduced_mu_hat_upper=red_mu,
            baseline_mu=baseline_mu,
            empirical_error_final=mp.nstr(err_hi.b, 12),
            empirical_decay_rate=emp_decay,
            empirical_growth_rate=emp_growth,
            dual_roots_agreed=dual_ok,
            path_independence_verified=path_ok,
            elapsed_seconds=time.perf_counter() - t0,
            spec=spec,
        )


class PRMBeamSearch:
    """Configurable beam search driven by PRMStepScorer over CMF shifts & coboundary twists."""

    def __init__(
        self,
        scorer: PRMStepScorer | None = None,
        beam_width: int = 4,
    ) -> None:
        if beam_width < 1:
            raise ValueError("beam_width must be >= 1")
        self.scorer = scorer or PRMStepScorer()
        self.beam_width = beam_width

    @staticmethod
    def _state_key(spec: BeamCandidateSpec) -> tuple[Any, ...]:
        # Canonicalize proportional positive rays gcd(v) == 1 when coboundary & x0 match
        g = math.gcd(*[abs(c) for c in spec.direction])
        canon_v = tuple(c // g for c in spec.direction) if g > 0 else spec.direction
        return (spec.cmf.name, spec.x0, canon_v, spec.coboundary_label)

    def run(
        self,
        seeds: Sequence[BeamCandidateSpec],
        neighbor_fn: Callable[[BeamNode], Sequence[BeamCandidateSpec]],
        target_value: mp.mpf | Callable[[int], mp.mpf],
        *,
        baseline_mu: float | None = None,
        max_depth: int = 3,
    ) -> dict[str, Any]:
        """Run beam search up to max_depth and return ranked valid nodes + pruned telemetry."""
        visited: set[tuple[Any, ...]] = set()
        all_valid: list[BeamNode] = []
        pruned_nodes: list[BeamNode] = []

        frontier: list[BeamNode] = []
        for s in seeds:
            key = self._state_key(s)
            if key in visited:
                continue
            visited.add(key)
            node = self.scorer.score_candidate(s, target_value, baseline_mu=baseline_mu)
            if node.passed_gate:
                all_valid.append(node)
                frontier.append(node)
            else:
                pruned_nodes.append(node)

        frontier.sort(key=lambda n: n.reward, reverse=True)
        frontier = frontier[: self.beam_width]

        for _depth in range(1, max_depth + 1):
            next_pool: list[BeamNode] = []
            for parent in frontier:
                for child_spec in neighbor_fn(parent):
                    key = self._state_key(child_spec)
                    if key in visited:
                        continue
                    visited.add(key)
                    c_node = self.scorer.score_candidate(
                        child_spec, target_value, baseline_mu=baseline_mu
                    )
                    if c_node.passed_gate:
                        all_valid.append(c_node)
                        next_pool.append(c_node)
                    else:
                        pruned_nodes.append(c_node)

            if not next_pool:
                break
            next_pool.sort(key=lambda n: n.reward, reverse=True)
            frontier = next_pool[: self.beam_width]

        all_valid.sort(key=lambda n: n.reward, reverse=True)
        return {
            "best": all_valid[0] if all_valid else None,
            "beam": frontier,
            "all_valid": all_valid,
            "pruned": pruned_nodes,
            "total_evaluated": len(all_valid) + len(pruned_nodes),
        }
