import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.FrozenRound5

/-!
# Cubic-grid `(3 × 2)` corollaries: `exp(i π^k)` for `k ∈ {2, 3, 4}` and the `log α` family
(`PiTower.Verified.EulerGeometricCubicGrid`, Round 5 Track `R5.15b`)

All results are corollaries of the landed `3 × 2` engine with derivatives
`PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two` (Gel'fond's method for
`𝔾_a × 𝔾_m³`, the case `(d, ℓ) = (3, 2)`) applied to the geometric grid
`x = (1, w, w²)`, `y = (c w, c w²)`, for which `x i * y j = c * w ^ (i + j + 1)`.  The corner
`(0, 0)` gives `exp (c w)`, which is assumed algebraic; the other five products give
`exp (c w^k)` for `k ∈ {2, 3, 4}`.

## Main results
1. **Geometric grid engine** (`exists_transcendental_exp_mul_pow`): if `w` is transcendental
   over `ℚ`, `c ≠ 0`, and `w`, `c`, `exp (c w)` are algebraic over `ℚ(θ)`, then some
   `exp (c w^k)`, `k ∈ Icc 2 4`, is transcendental over `ℚ(θ)`.
2. **Uniform (`O2`) `log α` family** (`c = 1`, `θ = w`): for every `w ≠ 0` with `exp w`
   algebraic, `log_alg_exists_transcendental_over`, `log_alg_exists_algIndep_pow`
   (`∃ k ∈ Icc 2 4, AlgebraicIndependent ℚ ![w, exp (w^k)]`), `two_le_trdeg_log_alg_pow_set` and
   `two_le_trdeg_field_log_alg_pow_set`; the real version `real_log_alg_exists_algIndep_pow`
   for algebraic `α > 0`, `α ≠ 1`, its `rpow` form `real_log_alg_exists_algIndep_rpow`
   (`exp ((log α)^k) = α ^ ((log α)^(k-1))`) and the instance `α = 2`.
3. **Euler–geometric `exp(i π^k)`** (`w = π`, `c = i`, `θ = π`, corner `exp (i π) = -1`):
   `euler_geometric_exists_algIndep_Icc_two_four`
   (`∃ k ∈ Icc 2 4, AlgebraicIndependent ℚ ![π, exp (i π^k)]`), which implies the
   pre-registered `PiTower.FrozenRound5.T_R5_euler_geometric_trdeg2` (stated with `Icc 2 6`):
   `euler_geometric_trdeg2_of_cubic_grid`.
4. **Alternating real/imaginary `π` family** (`w = i π`, `c = 1`, `θ = π`):
   `alternating_real_imag_pi_exists_algIndep`: one of `exp (π²)`, `exp (i π³)`, `exp (π⁴)` is
   algebraically independent of `π` over `ℚ`.
5. **O3 witnesses**: the hypothesis `w ≠ 0` cannot be dropped (`w = 0`), the hypothesis
   "`exp w` algebraic" cannot be dropped (`w = 1`), and the range cannot start at `k = 1`
   (`exp (i π) = -1`, and `exp w` itself in the `log α` family).

Unconditional; kernel-checked against `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace PiTower.EulerGeometricCubicGrid

open IntermediateField
open PiTower.PiTowerTrdegTwo
open PiTower.CoupledPiTowerTrdegTwo

section GeometricGrid

/-- The points `x = (1, w, w²)`. -/
noncomputable def geoX (w : ℂ) : Fin 3 → ℂ := fun i => w ^ (i : ℕ)

/-- The points `y = (c w, c w²)`. -/
noncomputable def geoY (c w : ℂ) : Fin 2 → ℂ := fun j => c * w ^ ((j : ℕ) + 1)

theorem geoX_mul_geoY (c w : ℂ) (i : Fin 3) (j : Fin 2) :
    geoX w i * geoY c w j = c * w ^ ((i : ℕ) + (j : ℕ) + 1) := by
  simp only [geoX, geoY]
  ring

theorem linearIndependent_geoX {w : ℂ} (hw : Transcendental ℚ w) :
    LinearIndependent ℚ (geoX w) :=
  linearIndependent_pow_of_transcendental hw 3

theorem linearIndependent_geoY {c w : ℂ} (hw : Transcendental ℚ w) (hc : c ≠ 0) :
    LinearIndependent ℚ (geoY c w) := by
  have hcw : c * w ≠ 0 := mul_ne_zero hc hw.ne_zero
  have h := (linearIndependent_pow_of_transcendental hw 2).map'
    (LinearMap.mulLeft ℚ (c * w)) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hcw))
  convert h using 1
  funext j
  simp only [geoY, Function.comp_apply, LinearMap.mulLeft_apply]
  ring

/-- Algebraic over `ℚ` implies algebraic over `ℚ(θ)`. -/
theorem isAlgebraic_over_adjoin_of_isAlgebraic {θ v : ℂ} (h : IsAlgebraic ℚ v) :
    IsAlgebraic ℚ⟮θ⟯ v :=
  h.extendScalars (algebraMap ℚ ℚ⟮θ⟯).injective

/-- **Geometric grid engine.**  If `w` is transcendental over `ℚ`, `c ≠ 0`, and `w`, `c` and
`exp (c w)` are algebraic over `ℚ(θ)`, then one of `exp (c w²)`, `exp (c w³)`, `exp (c w⁴)` is
transcendental over `ℚ(θ)`. -/
theorem exists_transcendental_exp_mul_pow {w c θ : ℂ} (hw : Transcendental ℚ w) (hc : c ≠ 0)
    (hwθ : IsAlgebraic ℚ⟮θ⟯ w) (hcθ : IsAlgebraic ℚ⟮θ⟯ c)
    (h1 : IsAlgebraic ℚ⟮θ⟯ (Complex.exp (c * w))) :
    ∃ k ∈ Finset.Icc 2 4, Transcendental ℚ⟮θ⟯ (Complex.exp (c * w ^ k)) := by
  by_contra hcon
  push Not at hcon
  refine ga2_gm2_trdeg_two_three_two (linearIndependent_geoX hw)
    (linearIndependent_geoY hw hc) θ ⟨fun i => hwθ.pow _, fun j => hcθ.mul (hwθ.pow _),
      fun i j => ?_⟩
  rw [geoX_mul_geoY]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hn : (i : ℕ) + (j : ℕ) + 1 = 1
  · rw [hn, pow_one]
    exact h1
  · have hk : (i : ℕ) + (j : ℕ) + 1 ∈ Finset.Icc 2 4 := by
      rw [Finset.mem_Icc]
      omega
    exact not_not.mp (hcon _ hk)

end GeometricGrid

section LogAlgFamily

/-- Hermite–Lindemann, contrapositive: `w ≠ 0` with `exp w` algebraic is transcendental. -/
theorem transcendental_of_isAlgebraic_exp {w : ℂ} (hw0 : w ≠ 0)
    (hα : IsAlgebraic ℚ (Complex.exp w)) : Transcendental ℚ w := fun h =>
  PiTower.transcendental_exp_of_isAlgebraic_ne_zero h hw0 hα

/-- **Uniform `log α` family, transcendence over `ℚ(w)`.**  For every `w ≠ 0` with `exp w`
algebraic over `ℚ`, one of `exp (w²)`, `exp (w³)`, `exp (w⁴)` is transcendental over `ℚ(w)`. -/
theorem log_alg_exists_transcendental_over (w : ℂ) (hw0 : w ≠ 0)
    (hα : IsAlgebraic ℚ (Complex.exp w)) :
    ∃ k ∈ Finset.Icc 2 4, Transcendental ℚ⟮w⟯ (Complex.exp (w ^ k)) := by
  obtain ⟨k, hk, h⟩ := exists_transcendental_exp_mul_pow (c := 1) (θ := w)
    (transcendental_of_isAlgebraic_exp hw0 hα) one_ne_zero (isAlgebraic_gen w) isAlgebraic_one
    (by rw [one_mul]; exact isAlgebraic_over_adjoin_of_isAlgebraic hα)
  exact ⟨k, hk, by simpa only [one_mul] using h⟩

/-- **Uniform `log α` family, algebraic independence.**  For every `w ≠ 0` with `exp w`
algebraic over `ℚ`, `w` is algebraically independent over `ℚ` of one of `exp (w^k)`,
`k ∈ {2, 3, 4}`. -/
theorem log_alg_exists_algIndep_pow (w : ℂ) (hw0 : w ≠ 0)
    (hα : IsAlgebraic ℚ (Complex.exp w)) :
    ∃ k ∈ Finset.Icc 2 4, AlgebraicIndependent ℚ ![w, Complex.exp (w ^ k)] := by
  obtain ⟨k, hk, h⟩ := log_alg_exists_transcendental_over w hw0 hα
  exact ⟨k, hk, algebraicIndependent_pair_of_transcendental
    (transcendental_of_isAlgebraic_exp hw0 hα) h⟩

/-- The four numbers `w`, `exp (w²)`, `exp (w³)`, `exp (w⁴)`. -/
noncomputable def logAlgPowSet (w : ℂ) : Set ℂ :=
  {w, Complex.exp (w ^ 2), Complex.exp (w ^ 3), Complex.exp (w ^ 4)}

theorem exp_pow_mem_logAlgPowSet (w : ℂ) {k : ℕ} (hk : k ∈ Finset.Icc 2 4) :
    Complex.exp (w ^ k) ∈ logAlgPowSet w := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hk4⟩ := hk
  interval_cases k <;> simp [logAlgPowSet]

/-- **Transcendence degree `≥ 2`.**  For `w ≠ 0` with `exp w` algebraic,
`2 ≤ trdeg_ℚ ℚ[w, exp (w²), exp (w³), exp (w⁴)]`. -/
theorem two_le_trdeg_log_alg_pow_set (w : ℂ) (hw0 : w ≠ 0)
    (hα : IsAlgebraic ℚ (Complex.exp w)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (logAlgPowSet w)) := by
  obtain ⟨k, hk, h⟩ := log_alg_exists_algIndep_pow w hw0 hα
  exact two_le_trdeg_adjoin_of_pair (by simp [logAlgPowSet]) (exp_pow_mem_logAlgPowSet w hk) h

/-- **Transcendence degree `≥ 2`, field form.**
`2 ≤ trdeg_ℚ ℚ(w, exp (w²), exp (w³), exp (w⁴))`. -/
theorem two_le_trdeg_field_log_alg_pow_set (w : ℂ) (hw0 : w ≠ 0)
    (hα : IsAlgebraic ℚ (Complex.exp w)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (logAlgPowSet w)) := by
  obtain ⟨k, hk, h⟩ := log_alg_exists_algIndep_pow w hw0 hα
  exact two_le_trdeg_field_adjoin_of_pair (by simp [logAlgPowSet])
    (exp_pow_mem_logAlgPowSet w hk) h

/-- **Real logarithms of algebraic numbers.**  For an algebraic `α > 0`, `α ≠ 1`, `log α` is
algebraically independent over `ℚ` of one of `exp ((log α)^k)`, `k ∈ {2, 3, 4}`. -/
theorem real_log_alg_exists_algIndep_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hα : IsAlgebraic ℚ α) :
    ∃ k ∈ Finset.Icc 2 4,
      AlgebraicIndependent ℚ ![Real.log α, Real.exp ((Real.log α) ^ k)] := by
  have hw0 : ((Real.log α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hα0 hα1)
  have hexp : Complex.exp ((Real.log α : ℝ) : ℂ) = ((α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hα0]
  have hαC : IsAlgebraic ℚ (Complex.exp ((Real.log α : ℝ) : ℂ)) := by
    rw [hexp]
    exact (isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
      (algebraMap ℝ ℂ).injective).mpr hα
  obtain ⟨k, hk, h⟩ := log_alg_exists_transcendental_over _ hw0 hαC
  refine ⟨k, hk, algebraicIndependent_real_pair (transcendental_of_isAlgebraic_exp hw0 hαC) ?_⟩
  rw [Complex.ofReal_exp, Complex.ofReal_pow]
  exact h

/-- `exp ((log α)^k) = α ^ ((log α)^(k-1))` for `α > 0`, `k ≥ 1`. -/
theorem exp_log_pow_eq_rpow {α : ℝ} (hα0 : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp ((Real.log α) ^ k) = α ^ ((Real.log α) ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Real.rpow_def_of_pos hα0, Nat.add_sub_cancel, pow_succ']

/-- `rpow` form: `log α` is algebraically independent of one of `α^(log α)`, `α^((log α)²)`,
`α^((log α)³)`. -/
theorem real_log_alg_exists_algIndep_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hα : IsAlgebraic ℚ α) :
    ∃ k ∈ Finset.Icc 2 4,
      AlgebraicIndependent ℚ ![Real.log α, α ^ ((Real.log α) ^ (k - 1))] := by
  obtain ⟨k, hk, h⟩ := real_log_alg_exists_algIndep_pow hα0 hα1 hα
  have hk1 : 1 ≤ k := le_trans (by norm_num) (Finset.mem_Icc.mp hk).1
  exact ⟨k, hk, by rwa [← exp_log_pow_eq_rpow hα0 hk1]⟩

/-- **Instance `α = 2`.**  `log 2` is algebraically independent of one of `2^(log 2)`,
`2^((log 2)²)`, `2^((log 2)³)`. -/
theorem log_two_exists_algIndep_rpow :
    ∃ k ∈ Finset.Icc 2 4,
      AlgebraicIndependent ℚ ![Real.log 2, (2 : ℝ) ^ ((Real.log 2) ^ (k - 1))] :=
  real_log_alg_exists_algIndep_rpow (by norm_num) (by norm_num) (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

end LogAlgFamily

section EulerGeometric

theorem isAlgebraic_I_over (θ : ℂ) : IsAlgebraic ℚ⟮θ⟯ Complex.I :=
  isAlgebraic_over_adjoin_of_isAlgebraic (Complex.isIntegral_I ℚ).isAlgebraic

theorem isAlgebraic_neg_one : IsAlgebraic ℚ (-1 : ℂ) := by
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)

theorem exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

/-- **Euler–geometric `exp(i π^k)`, transcendence over `ℚ(π)`.**  One of `exp (i π²)`,
`exp (i π³)`, `exp (i π⁴)` is transcendental over `ℚ(π)`. -/
theorem euler_geometric_exists_transcendental_over :
    ∃ k ∈ Finset.Icc 2 4,
      Transcendental ℚ⟮(Real.pi : ℂ)⟯ (Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)) :=
  exists_transcendental_exp_mul_pow transcendental_pi_complex Complex.I_ne_zero
    (isAlgebraic_gen _) (isAlgebraic_I_over _)
    (by rw [exp_I_mul_pi]; exact isAlgebraic_over_adjoin_of_isAlgebraic isAlgebraic_neg_one)

/-- **Euler–geometric `exp(i π^k)`, algebraic independence (`k ∈ Icc 2 4`).**  `π` is
algebraically independent over `ℚ` of one of `exp (i π²)`, `exp (i π³)`, `exp (i π⁴)`. -/
theorem euler_geometric_exists_algIndep_Icc_two_four :
    ∃ k ∈ Finset.Icc 2 4,
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)] := by
  obtain ⟨k, hk, h⟩ := euler_geometric_exists_transcendental_over
  exact ⟨k, hk, algebraicIndependent_pair_of_transcendental transcendental_pi_complex h⟩

/-- Explicit three-fold disjunction. -/
theorem euler_geometric_algIndep_disjunction :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4)] := by
  obtain ⟨k, hk, h⟩ := euler_geometric_exists_algIndep_Icc_two_four
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hk4⟩ := hk
  interval_cases k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The cubic-grid result implies the pre-registered Round 5 target (stated with `Icc 2 6`). -/
theorem euler_geometric_trdeg2_of_cubic_grid :
    PiTower.FrozenRound5.T_R5_euler_geometric_trdeg2 := by
  obtain ⟨k, hk, h⟩ := euler_geometric_exists_algIndep_Icc_two_four
  exact ⟨k, Finset.Icc_subset_Icc_right (by norm_num) hk, h⟩

/-- The four numbers `π`, `exp (i π²)`, `exp (i π³)`, `exp (i π⁴)`. -/
noncomputable def eulerGeometricSet : Set ℂ :=
  {(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
    Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4)}

/-- `2 ≤ trdeg_ℚ ℚ(π, exp (i π²), exp (i π³), exp (i π⁴))`. -/
theorem two_le_trdeg_field_eulerGeometricSet :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ eulerGeometricSet) := by
  rcases euler_geometric_algIndep_disjunction with h | h | h <;>
    exact two_le_trdeg_field_adjoin_of_pair (by simp [eulerGeometricSet])
      (by simp [eulerGeometricSet]) h

end EulerGeometric

section AlternatingPi

theorem I_mul_pi_ne_zero : Complex.I * (Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem transcendental_I_mul_pi : Transcendental ℚ (Complex.I * (Real.pi : ℂ)) :=
  transcendental_of_isAlgebraic_exp I_mul_pi_ne_zero (by rw [exp_I_mul_pi]; exact isAlgebraic_neg_one)

theorem transcendental_of_inv {K : Type*} [Field K] [Algebra K ℂ] {z : ℂ}
    (h : Transcendental K z⁻¹) : Transcendental K z := fun hz =>
  h (IsAlgebraic.inv_iff.mpr hz)

/-- **Alternating real/imaginary `π` family.**  `π` is algebraically independent over `ℚ` of
one of `exp (π²)`, `exp (i π³)`, `exp (π⁴)` (grid `w = i π`, `c = 1`, `θ = π`; the corner is
`exp (i π) = -1`, and `(i π)² = -π²`, `(i π)³ = -i π³`, `(i π)⁴ = π⁴`). -/
theorem alternating_real_imag_pi_exists_algIndep :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 4)] := by
  obtain ⟨k, hk, h⟩ := exists_transcendental_exp_mul_pow (c := 1) (θ := (Real.pi : ℂ))
    transcendental_I_mul_pi one_ne_zero ((isAlgebraic_I_over _).mul (isAlgebraic_gen _))
    isAlgebraic_one
    (by rw [one_mul, exp_I_mul_pi]; exact isAlgebraic_over_adjoin_of_isAlgebraic isAlgebraic_neg_one)
  simp only [one_mul] at h
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hk4⟩ := hk
  interval_cases k
  · refine Or.inl (algebraicIndependent_pair_of_transcendental transcendental_pi_complex ?_)
    have e : (Complex.I * (Real.pi : ℂ)) ^ 2 = -((Real.pi : ℂ) ^ 2) := by
      linear_combination (Real.pi : ℂ) ^ 2 * Complex.I_sq
    rw [e, Complex.exp_neg] at h
    exact transcendental_of_inv h
  · refine Or.inr (Or.inl (algebraicIndependent_pair_of_transcendental
      transcendental_pi_complex ?_))
    have e : (Complex.I * (Real.pi : ℂ)) ^ 3 = -(Complex.I * (Real.pi : ℂ) ^ 3) := by
      linear_combination (Complex.I * (Real.pi : ℂ) ^ 3) * Complex.I_sq
    rw [e, Complex.exp_neg] at h
    exact transcendental_of_inv h
  · refine Or.inr (Or.inr (algebraicIndependent_pair_of_transcendental
      transcendental_pi_complex ?_))
    have e : (Complex.I * (Real.pi : ℂ)) ^ 4 = (Real.pi : ℂ) ^ 4 := by
      linear_combination ((Real.pi : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq
    rwa [e] at h

end AlternatingPi

section O3Witnesses

/-- **O3 (`w ≠ 0` is necessary).**  At `w = 0` the hypothesis "`exp w` algebraic" holds
(`exp 0 = 1`), but `![0, exp (0^k)]` is never algebraically independent. -/
theorem o3_ne_zero_necessary :
    IsAlgebraic ℚ (Complex.exp 0) ∧
      ¬ ∃ k ∈ Finset.Icc 2 4, AlgebraicIndependent ℚ ![(0 : ℂ), Complex.exp (0 ^ k)] := by
  refine ⟨by rw [Complex.exp_zero]; exact isAlgebraic_one, ?_⟩
  rintro ⟨k, -, h⟩
  exact h.transcendental 0 (by simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ)))

/-- **O3 (algebraicity of `exp w` is necessary).**  At `w = 1 ≠ 0`, `exp 1 = e` is
transcendental, and `![1, exp (1^k)]` is never algebraically independent. -/
theorem o3_exp_algebraic_necessary :
    (1 : ℂ) ≠ 0 ∧ ¬ IsAlgebraic ℚ (Complex.exp 1) ∧
      ¬ ∃ k ∈ Finset.Icc 2 4, AlgebraicIndependent ℚ ![(1 : ℂ), Complex.exp (1 ^ k)] := by
  refine ⟨one_ne_zero,
    PiTower.transcendental_exp_of_isAlgebraic_ne_zero isAlgebraic_one one_ne_zero, ?_⟩
  rintro ⟨k, -, h⟩
  exact h.transcendental 0 (by simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)))

/-- **O3 (`k ≥ 2` is necessary, Euler–geometric).**  At `k = 1`, `exp (i π¹) = -1` is algebraic,
so `![π, exp (i π¹)]` is algebraically dependent. -/
theorem o3_euler_k_one_excluded :
    IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ) ^ 1)) ∧
      ¬ AlgebraicIndependent ℚ
        ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 1)] := by
  have ha : IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ) ^ 1)) := by
    rw [pow_one, exp_I_mul_pi]
    exact isAlgebraic_neg_one
  exact ⟨ha, fun h => h.transcendental 1 (by simpa using ha)⟩

/-- **O3 (`k ≥ 2` is necessary, `log α` family).**  Under the hypothesis "`exp w` algebraic",
`![w, exp (w¹)]` is algebraically dependent. -/
theorem o3_log_alg_k_one_excluded (w : ℂ) (hα : IsAlgebraic ℚ (Complex.exp w)) :
    ¬ AlgebraicIndependent ℚ ![w, Complex.exp (w ^ 1)] := fun h =>
  h.transcendental 1 (by simpa using hα)

end O3Witnesses

end PiTower.EulerGeometricCubicGrid
