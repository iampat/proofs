import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import PiTower.Verified.FrozenRound4

/-!
# Arithmetic Holonomy & Borel–Dwork Overconvergent Integrality Bound (`PiTower.Verified.HolonomyDimensionBound`)

Clean-room Lean 4 formalization of Round 4 Target `R4.3b` (Gold):
- Applies Cauchy's integral estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`)
  to bound Taylor coefficients `iteratedDeriv n f 0` of functions holomorphic on `‖z‖ ≤ R` (`R > 1`).
- Proves the explicit Borel–Dwork / Calegari–Dimitrov–Tang (`arXiv:2510.04156` §2–§3) cutoff:
  if `f : ℂ → ℂ` is entire, `‖f z‖ ≤ M` for `‖z‖ ≤ R` (`1 < R`, `0 < M`), and
  `iteratedDeriv n f 0 / n! ∈ ℤ` for all `n ≥ N₀`, then `iteratedDeriv n f 0 = 0` for all
  `n ≥ max N₀ (⌊Real.log M / Real.log R⌋₊ + 1)`.
- Deduces explicit polynomiality (`f z = P.eval z` with `P.natDegree < B`) and the finite-dimensional
  holonomy subspace bound (`Module.finrank ℂ V ≤ B`) for any `ℂ`-subspace `V` of entire functions
  whose Taylor coefficients vanish from order `B` onward.
- Discharges `PiTower.FrozenRound4.T_R4_3b` as `theorem r4_3b`, and provides the O3 integrality-necessity
  witness `theorem r4_3b_integrality_needed : PiTower.FrozenRound4.W_R4_3b_integrality_needed`.
-/

namespace PiTower.HolonomyDimensionBound

open Complex Metric Finset

/-- Explicit cutoff index `B(R, M, N₀) = max N₀ (⌊log M / log R⌋₊ + 1)` beyond which
`M < R^n` forces integer Taylor coefficients to vanish. -/
noncomputable def holonomyCutoff (R M : ℝ) (N₀ : ℕ) : ℕ :=
  max N₀ (Nat.floor (Real.log M / Real.log R) + 1)

/-- For `1 < R` and `0 < M`, every `n ≥ ⌊log M / log R⌋₊ + 1` satisfies `M < R ^ n`. -/
theorem lt_pow_of_floor_log_div_add_one_le {R M : ℝ} (hR : 1 < R) (hM : 0 < M)
    {n : ℕ} (hn : Nat.floor (Real.log M / Real.log R) + 1 ≤ n) :
    M < R ^ n := by
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hlt_div : Real.log M / Real.log R < (n : ℝ) := by
    have h1 : Real.log M / Real.log R < (Nat.floor (Real.log M / Real.log R) : ℝ) + 1 :=
      Nat.lt_floor_add_one (Real.log M / Real.log R)
    have h2 : (Nat.floor (Real.log M / Real.log R) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn
    exact lt_of_lt_of_le h1 h2
  have hlog_lt : Real.log M < Real.log (R ^ n) := by
    rw [Real.log_pow]
    exact (div_lt_iff₀ hlogR).mp hlt_div
  calc M = Real.exp (Real.log M) := (Real.exp_log hM).symm
    _ < Real.exp (Real.log (R ^ n)) := Real.exp_lt_exp.mpr hlog_lt
    _ = R ^ n := Real.exp_log (pow_pos hR_pos n)

/-- Single-coefficient Borel–Dwork integrality cutoff: if `‖iteratedDeriv n f 0‖ ≤ n! * M / R^n`,
`iteratedDeriv n f 0 = n! * a` with `a : ℤ`, and `M < R^n`, then `a = 0` and
`iteratedDeriv n f 0 = 0`. -/
theorem iteratedDeriv_eq_zero_of_cauchy_and_int {f : ℂ → ℂ} {R M : ℝ} {n : ℕ} {a : ℤ}
    (hR : 0 < R) (hM_lt : M < R ^ n)
    (hcauchy : ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * M / R ^ n)
    (hint : iteratedDeriv n f 0 = (n.factorial : ℂ) * (a : ℂ)) :
    iteratedDeriv n f 0 = 0 := by
  have ha0 : a = 0 := by
    by_contra ha
    have h1_le_abs : (1 : ℝ) ≤ |(a : ℝ)| := by
      exact_mod_cast Int.one_le_abs ha
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hRn_pos : (0 : ℝ) < R ^ n := pow_pos hR n
    have hnorm_ge : (n.factorial : ℝ) ≤ ‖iteratedDeriv n f 0‖ := by
      rw [hint, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
      calc (n.factorial : ℝ) = (n.factorial : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n.factorial : ℝ) * |(a : ℝ)| := mul_le_mul_of_nonneg_left h1_le_abs hfac_pos.le
    have hle : (n.factorial : ℝ) ≤ (n.factorial : ℝ) * M / R ^ n := hnorm_ge.trans hcauchy
    have hmul : (n.factorial : ℝ) * R ^ n ≤ (n.factorial : ℝ) * M :=
      (le_div_iff₀ hRn_pos).mp hle
    have hRn_le_M : R ^ n ≤ M := le_of_mul_le_mul_left hmul hfac_pos
    linarith
  simp [hint, ha0]

/-- Explicit overconvergent Borel–Dwork vanishing theorem: under `Differentiable ℂ f`, `1 < R`,
`0 < M`, `‖f z‖ ≤ M` for `‖z‖ ≤ R`, and integer Taylor coefficients `iteratedDeriv n f 0 / n! ∈ ℤ`
for all `n ≥ N₀`, every derivative of order `n ≥ holonomyCutoff R M N₀` vanishes at `0`. -/
theorem iteratedDeriv_eq_zero_of_overconvergent_int
    {f : ℂ → ℂ} {R M : ℝ} {N₀ : ℕ}
    (hf : Differentiable ℂ f) (hR : 1 < R) (hM : 0 < M)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M)
    (hint : ∀ n : ℕ, N₀ ≤ n → ∃ a : ℤ, iteratedDeriv n f 0 = (n.factorial : ℂ) * (a : ℂ)) :
    ∀ n : ℕ, holonomyCutoff R M N₀ ≤ n → iteratedDeriv n f 0 = 0 := by
  intro n hn
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hN₀_le : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hfloor_le : Nat.floor (Real.log M / Real.log R) + 1 ≤ n :=
    le_trans (le_max_right _ _) hn
  obtain ⟨a, ha⟩ := hint n hN₀_le
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M := by
    intro z hz
    apply hbound z
    have hnorm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    exact hnorm.le
  have hcauchy : ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * M / R ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hf.diffContOnCl hsphere
  have hM_lt : M < R ^ n := lt_pow_of_floor_log_div_add_one_le hR hM hfloor_le
  exact iteratedDeriv_eq_zero_of_cauchy_and_int hR_pos hM_lt hcauchy ha

/-- **Round 4 Target `R4.3b` (Gold):** Exact proof of `PiTower.FrozenRound4.T_R4_3b`. -/
theorem r4_3b : PiTower.FrozenRound4.T_R4_3b := by
  intro f R M N₀ hf hR hM hbound hint
  exact ⟨holonomyCutoff R M N₀,
    iteratedDeriv_eq_zero_of_overconvergent_int hf hR hM hbound hint⟩

/-- Explicit polynomial representation: an entire function `f : ℂ → ℂ` whose derivatives at `0`
vanish for all `n ≥ B` equals its degree-`< B` Taylor polynomial everywhere on `ℂ`. -/
theorem entire_eq_taylor_poly_of_vanish {f : ℂ → ℂ} {B : ℕ}
    (hf : Differentiable ℂ f) (hvanish : ∀ n : ℕ, B ≤ n → iteratedDeriv n f 0 = 0) (z : ℂ) :
    f z = ∑ n ∈ Finset.range B, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * z ^ n := by
  have htaylor := Complex.taylorSeries_eq_of_entire' (c := (0 : ℂ)) (z := z) hf
  rw [← htaylor]
  rw [tsum_eq_sum (s := Finset.range B)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp
  · intro n hn
    have hge : B ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
    simp [hvanish n hge]

/-- Linear evaluation map sending coefficient tuples `c : Fin B → ℂ` to polynomial functions
`z ↦ ∑ i : Fin B, c i * z ^ i.1`. -/
def polyEvalLinearMap (B : ℕ) : (Fin B → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun c z := ∑ i : Fin B, c i * z ^ i.1
  map_add' c₁ c₂ := by
    funext z
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext z
    simp [Finset.mul_sum, mul_assoc]

/-- **Finite-Dimensional Holonomy Subspace Bound:** Every `ℂ`-linear subspace `V` of `ℂ → ℂ`
consisting of entire functions whose derivatives at `0` vanish for all `n ≥ B` has
`Module.finrank ℂ V ≤ B`. -/
theorem holonomy_subspace_finrank_le (B : ℕ) (V : Submodule ℂ (ℂ → ℂ))
    (hV : ∀ f ∈ V, Differentiable ℂ f ∧ ∀ n : ℕ, B ≤ n → iteratedDeriv n f 0 = 0) :
    Module.finrank ℂ V ≤ B := by
  have hle_range : V ≤ LinearMap.range (polyEvalLinearMap B) := by
    intro f hfV
    obtain ⟨hf_diff, hf_vanish⟩ := hV f hfV
    refine ⟨fun i : Fin B => (i.1.factorial : ℂ)⁻¹ * iteratedDeriv i.1 f 0, ?_⟩
    funext z
    change (∑ i : Fin B, ((i.1.factorial : ℂ)⁻¹ * iteratedDeriv i.1 f 0) * z ^ i.1) = f z
    rw [entire_eq_taylor_poly_of_vanish hf_diff hf_vanish z]
    exact Fin.sum_univ_eq_sum_range
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * z ^ n) B
  have hfin_range : FiniteDimensional ℂ (LinearMap.range (polyEvalLinearMap B)) :=
    LinearMap.finiteDimensional_range (polyEvalLinearMap B)
  calc Module.finrank ℂ V
      ≤ Module.finrank ℂ (LinearMap.range (polyEvalLinearMap B)) :=
        Submodule.finrank_mono hle_range
    _ ≤ Module.finrank ℂ (Fin B → ℂ) := LinearMap.finrank_range_le (polyEvalLinearMap B)
    _ = B := Module.finrank_fin_fun ℂ

/-- Every iterated complex derivative of `Complex.exp` equals `Complex.exp`. -/
theorem iteratedDeriv_exp (n : ℕ) : iteratedDeriv n Complex.exp = Complex.exp := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

/-- **O3 Witness for `R4.3b`:** Dropping integrality of `iteratedDeriv n f 0 / n!` (weakening
`ℤ` to `ℚ`) allows `f(z) = exp(z)` with `R = 2`, `M = Real.exp 2` and infinitely many nonzero
derivatives (`iteratedDeriv n exp 0 = 1 ≠ 0` for all `n`). -/
theorem r4_3b_integrality_needed : PiTower.FrozenRound4.W_R4_3b_integrality_needed := by
  refine ⟨Complex.exp, 2, Real.exp 2, Complex.differentiable_exp, by norm_num, Real.exp_pos 2,
    ?_, ?_, ?_⟩
  · intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
  · intro n
    refine ⟨((n.factorial : ℚ))⁻¹, ?_⟩
    rw [iteratedDeriv_exp, Complex.exp_zero]
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    exact (mul_inv_cancel₀ hfac_ne).symm
  · intro B
    refine ⟨B, le_rfl, ?_⟩
    rw [iteratedDeriv_exp, Complex.exp_zero]
    exact one_ne_zero

end PiTower.HolonomyDimensionBound
