import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.LogTranscendence

/-!
# Moonshot R6.M1c: Lock 4B (arithmetic derivative obstruction on `𝔾_m²`, `𝔾_a × 𝔾_m²`) and
the `4 × 4` Kronecker determinant order drop `6 → 4`
(`PiTower.Verified.MoonshotDerivativeObstructionAndKroneckerDrop`)

## Scope (read first)

No round target is proved here. This module turns two prose remarks of Round 6 into
kernel-checked statements:

* the **arithmetic derivative obstruction** left in prose after Lock 4A
  (`MoonshotZeroDefectAnalyticRigidity.kronecker_stall`): on the analytic subgroup
  `t ↦ (e^{x₁ t}, e^{x₂ t})` of `𝔾_m²` with `x₁, x₂` linearly independent over `ℚ`, as soon as
  one point `y ≠ 0` has both coordinates algebraic, every tangent derivation with algebraic
  coefficients is zero (Gel'fond–Schneider); adding a `𝔾_a` coordinate does not help either
  (Hermite–Lindemann);
* the **exact determinant order drop** found symbolically in R6.M1b
  (`MOONSHOT_ZERO_DEFECT_REPORT.md` §4): the 2-variable Kronecker interpolation determinant on a
  `2 × 2` product grid vanishes at `s = 0` to order exactly `4`, the 1-variable Vandermonde
  determinant on the 4 products `x_i y_j` to order exactly `6`, and the 1-variable determinant
  collapses identically on `(1, √2) × (log 2, √2 log 2)`.

## Contents

1. `gelfond_schneider_pair_of_isAlgebraic_div`, `transcendental_div_of_exp_pair_algebraic`,
   `transcendental_exp_of_exp_eq_one`. The root-of-unity case `exp(x₁ y) = 1` needs no
   separate argument: `PiTower.gelfond_schneider_complex` only asks for a nonzero logarithm
   `lam = x₁ y` of the algebraic number `α`, and `α = 1`, `lam = 2πik` is allowed.
2. `lock4b_gm2_no_algebraic_tangent_derivation`, `lock4b_ga_gm2_no_algebraic_point_and_tangent`,
   instances `lock4b_pi_pow_pi_instance` (under `π^π ∈ ℚ̄`, at `x = (log π, i)`, `y = π`),
   `lock4b_one_pi_tangent_unconditional` (the briefed `x = (1, π)` form, where
   `exp(1 · log π) = π` is transcendental so the hypothesis of the `𝔾_m²` theorem fails; the
   tangent statement holds with no hypothesis), `lock4b_two_tower_sqrt2_instance` (under
   `2^{2^{√2}} ∈ ℚ̄`; its conclusions are also unconditional, see the docstring), and the
   unconditional instance `lock4b_i_pi_log_two_instance` (`x = (iπ, log 2)`, `y = 1`).
3. `kroneckerPolyMat4_det` (`= -(x₂ - x₁)² (y₂ - y₁)²`), `kroneckerExpMat4_det`,
   `kroneckerExpMat4_tendsto` (order exactly `4`), `oneVarEvalMat4_det_eq_zero_of_eq`,
   `oneVar_twoSqrt2_grid_det_eq_zero`, `twoSqrt2_grid_kronecker_det_ne_zero`,
   `vandermonde4_order_six` (monomial model `(1, sw, (sw)²/2, (sw)³/6)`),
   `taylorExpModel4_order_six` (degree-`3` truncation of `{1, sw, e^{sw}, sw e^{sw}}`),
   `pi_grid_products_pairwise_ne`, `kronecker_order_drop_six_to_four_pi_grid`.
4. O3: `o3_rational_ratio_allows_algebraic_tangent`, `o3_y_zero_allows_algebraic_pair`,
   `o3_ga_gm3_two_var_escapes_lock4b`.

## Not delivered

The untruncated exponential 1-variable model `{1, sw, e^{sw}, sw e^{sw}}` is NOT treated
analytically: order exactly `6` is proved for the monomial Vandermonde model
(`vandermonde4_order_six`) and for its degree-`3` Taylor truncation
(`taylorExpModel4_order_six`), not for the limit `det / s⁶` of the exponential model itself.
-/

namespace PiTower.MoonshotDerivativeObstructionAndKroneckerDrop

open Complex Filter Topology

/-! ## Section 0: linear independence helpers -/

theorem ne_zero_left_of_linIndep {x₁ x₂ : ℂ} (hli : LinearIndependent ℚ ![x₁, x₂]) :
    x₁ ≠ 0 := by
  simpa using hli.ne_zero 0

theorem ne_zero_right_of_linIndep {x₁ x₂ : ℂ} (hli : LinearIndependent ℚ ![x₁, x₂]) :
    x₂ ≠ 0 := by
  simpa using hli.ne_zero 1

theorem div_not_rat_of_linIndep {x₁ x₂ : ℂ} (hli : LinearIndependent ℚ ![x₁, x₂]) :
    ¬ ∃ q : ℚ, x₂ / x₁ = (q : ℂ) := by
  rintro ⟨q, hq⟩
  have hx₁ := ne_zero_left_of_linIndep hli
  rw [div_eq_iff hx₁] at hq
  have h := (LinearIndependent.pair_iff.1 hli) q (-1) (by
    rw [Rat.smul_def, Rat.smul_def, hq]; push_cast; ring)
  exact absurd h.2 (by norm_num)

theorem isAlgebraic_div {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul hb.inv

theorem isAlgebraic_I' : IsAlgebraic ℚ Complex.I := (Complex.isIntegral_I ℚ).isAlgebraic

theorem isAlgebraic_complex_nat (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := isAlgebraic_natCast n

theorem transcendental_ofReal {r : ℝ} (h : Transcendental ℚ r) : Transcendental ℚ (r : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr h

/-- `1` and `r` are `ℚ`-linearly independent in `ℂ` for irrational real `r`. -/
theorem linIndep_one_ofReal {r : ℝ} (hr : Irrational r) :
    LinearIndependent ℚ ![(1 : ℂ), (r : ℂ)] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  rw [Rat.smul_def, Rat.smul_def] at hst
  have hre : (s : ℝ) + (t : ℝ) * r = 0 := by
    have := congrArg Complex.re hst
    simpa using this
  by_cases ht : t = 0
  · subst ht; simp at hre; exact ⟨by exact_mod_cast hre, rfl⟩
  · exfalso
    have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    have : r = ((-s / t : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact hr ⟨-s / t, this.symm⟩

/-- A nonzero real and a nonzero purely imaginary number are `ℚ`-linearly independent. -/
theorem linIndep_ofReal_mul_I {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℚ ![(a : ℂ), (b : ℂ) * Complex.I] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  rw [Rat.smul_def, Rat.smul_def] at hst
  have hre : (s : ℝ) * a = 0 := by simpa using congrArg Complex.re hst
  have him : (t : ℝ) * b = 0 := by simpa using congrArg Complex.im hst
  refine ⟨?_, ?_⟩
  · exact_mod_cast (mul_eq_zero.1 hre).resolve_right ha
  · exact_mod_cast (mul_eq_zero.1 him).resolve_right hb

/-! ## Section 1: single-point Gel'fond–Schneider tangent dichotomy on `𝔾_m²` -/

/-- **Gel'fond–Schneider dichotomy at one point.** If `x₁, x₂` are `ℚ`-linearly independent
and `x₂ / x₁` is algebraic, then at every `y ≠ 0` one of `e^{x₁ y}`, `e^{x₂ y}` is
transcendental. Covers `e^{x₁ y} = 1` (then `x₁ y = 2πik`, `k ≠ 0`, is a nonzero logarithm of
`1`). -/
theorem gelfond_schneider_pair_of_isAlgebraic_div {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) (hβ : IsAlgebraic ℚ (x₂ / x₁)) {y : ℂ}
    (hy : y ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨ Transcendental ℚ (Complex.exp (x₂ * y)) := by
  by_cases h : IsAlgebraic ℚ (Complex.exp (x₁ * y))
  · right
    have hx₁ := ne_zero_left_of_linIndep hli
    have hgs := PiTower.gelfond_schneider_complex h hβ (div_not_rat_of_linIndep hli)
      (mul_ne_zero hx₁ hy) rfl
    have heq : x₂ / x₁ * (x₁ * y) = x₂ * y := by field_simp
    rwa [heq] at hgs
  · exact Or.inl h

/-- The root-of-unity branch, stated separately: if `e^{x₁ y} = 1` with `y ≠ 0`, then
`e^{x₂ y}` is transcendental. -/
theorem transcendental_exp_of_exp_eq_one {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) (hβ : IsAlgebraic ℚ (x₂ / x₁)) {y : ℂ}
    (hy : y ≠ 0) (h1 : Complex.exp (x₁ * y) = 1) :
    Transcendental ℚ (Complex.exp (x₂ * y)) := by
  rcases gelfond_schneider_pair_of_isAlgebraic_div hli hβ hy with h | h
  · exact absurd (h1 ▸ isAlgebraic_one) h
  · exact h

/-- **Transcendence of the ratio.** If `x₁, x₂` are `ℚ`-linearly independent and both
`e^{x₁ y}`, `e^{x₂ y}` are algebraic at one `y ≠ 0`, then `x₂ / x₁` is transcendental. -/
theorem transcendental_div_of_exp_pair_algebraic {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) {y : ℂ} (hy : y ≠ 0)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y))) (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y))) :
    Transcendental ℚ (x₂ / x₁) := by
  intro hβ
  rcases gelfond_schneider_pair_of_isAlgebraic_div hli hβ hy with h | h
  · exact h h₁
  · exact h h₂

/-! ## Section 2: Lock 4B -/

/-- **Lock 4B on `𝔾_m²`.** Under the hypotheses of `transcendental_div_of_exp_pair_algebraic`,
(i) every tangent vector `(γ₁, γ₂)` with algebraic coordinates to the line `ℂ · (x₁, x₂)`
(`γ₁ x₂ = γ₂ x₁`) is zero, so the derivation `γ₁ X₁ ∂₁ + γ₂ X₂ ∂₂` with algebraic coefficients
restricting to a multiple of `d/dt` is zero; (ii) for every `γ ≠ 0` and `t ≥ 1` one of the
derivative factors `(γ x₁)^t`, `(γ x₂)^t` is transcendental. -/
theorem lock4b_gm2_no_algebraic_tangent_derivation {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) {y : ℂ} (hy : y ≠ 0)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y))) (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y))) :
    (∀ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ → IsAlgebraic ℚ γ₂ → γ₁ * x₂ = γ₂ * x₁ →
      γ₁ = 0 ∧ γ₂ = 0) ∧
    (∀ γ : ℂ, γ ≠ 0 → ∀ t : ℕ, 1 ≤ t →
      Transcendental ℚ ((γ * x₁) ^ t) ∨ Transcendental ℚ ((γ * x₂) ^ t)) := by
  have htr := transcendental_div_of_exp_pair_algebraic hli hy h₁ h₂
  have hx₁ := ne_zero_left_of_linIndep hli
  refine ⟨fun γ₁ γ₂ hγ₁ hγ₂ htan => ?_, fun γ hγ t ht => ?_⟩
  · by_cases h0 : γ₁ = 0
    · subst h0
      refine ⟨rfl, ?_⟩
      have : γ₂ * x₁ = 0 := by rw [← htan]; ring
      exact (mul_eq_zero.1 this).resolve_right hx₁
    · exfalso
      apply htr
      have : x₂ / x₁ = γ₂ / γ₁ := by
        rw [div_eq_div_iff hx₁ h0]; linear_combination htan
      rw [this]; exact isAlgebraic_div hγ₂ hγ₁
  · by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [Transcendental, not_not] at ha hb
    apply htr
    refine IsAlgebraic.of_pow (n := t) (by omega) ?_
    have : (x₂ / x₁) ^ t = (γ * x₂) ^ t / (γ * x₁) ^ t := by
      rw [← div_pow, mul_div_mul_left _ _ hγ]
    rw [this]; exact isAlgebraic_div hb ha

/-- **Lock 4B on `𝔾_a × 𝔾_m²`.** For `x₁, x₂` `ℚ`-linearly independent there is no `y ≠ 0`
such that the tangent `(1, x₁, x₂)` of `t ↦ (t, e^{x₁ t}, e^{x₂ t})` has an algebraic
multiplicative coordinate and the point `(y, e^{x₁ y}, e^{x₂ y})` is algebraic: `x_i y` would
be a nonzero algebraic number with algebraic exponential (Hermite–Lindemann). -/
theorem lock4b_ga_gm2_no_algebraic_point_and_tangent {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) :
    ¬ ∃ y : ℂ, y ≠ 0 ∧ (IsAlgebraic ℚ x₁ ∨ IsAlgebraic ℚ x₂) ∧ IsAlgebraic ℚ y ∧
      IsAlgebraic ℚ (Complex.exp (x₁ * y)) ∧ IsAlgebraic ℚ (Complex.exp (x₂ * y)) := by
  rintro ⟨y, hy, hx | hx, hyA, h1, h2⟩
  · exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero (hx.mul hyA)
      (mul_ne_zero (ne_zero_left_of_linIndep hli) hy) h1
  · exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero (hx.mul hyA)
      (mul_ne_zero (ne_zero_right_of_linIndep hli) hy) h2

theorem log_pi_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])

theorem exp_log_pi_mul_pi :
    Complex.exp ((Real.log Real.pi : ℂ) * (Real.pi : ℂ)) = ((Real.pi ^ Real.pi : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]; push_cast; rfl

/-- **Instance `π^π`.** Under the hypothesis `π^π ∈ ℚ̄`, at `x = (log π, i)` and `y = π` both
coordinates `e^{π log π} = π^π`, `e^{iπ} = -1` are algebraic, so no nonzero algebraic tangent
derivation exists, `log π` is transcendental (this part is conditional), and the `𝔾_a`
evaluation `π` is transcendental (here derived from the `𝔾_a × 𝔾_m²` theorem since `x₂ = i` is
algebraic; it is also Lindemann's theorem, unconditionally). -/
theorem lock4b_pi_pow_pi_instance (hpp : IsAlgebraic ℚ ((Real.pi ^ Real.pi : ℝ) : ℂ)) :
    LinearIndependent ℚ ![(Real.log Real.pi : ℂ), Complex.I] ∧
    IsAlgebraic ℚ (Complex.exp ((Real.log Real.pi : ℂ) * (Real.pi : ℂ))) ∧
    IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ))) ∧
    (∀ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ → IsAlgebraic ℚ γ₂ →
      γ₁ * Complex.I = γ₂ * (Real.log Real.pi : ℂ) → γ₁ = 0 ∧ γ₂ = 0) ∧
    Transcendental ℚ (Real.log Real.pi : ℂ) ∧ Transcendental ℚ (Real.pi : ℂ) := by
  have hli : LinearIndependent ℚ ![(Real.log Real.pi : ℂ), Complex.I] := by
    simpa using linIndep_ofReal_mul_I log_pi_pos.ne' one_ne_zero
  have hy : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h₁ : IsAlgebraic ℚ (Complex.exp ((Real.log Real.pi : ℂ) * (Real.pi : ℂ))) := by
    rw [exp_log_pi_mul_pi]; exact hpp
  have h₂ : IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ))) := by
    rw [mul_comm, Complex.exp_pi_mul_I]; exact isAlgebraic_one.neg
  refine ⟨hli, h₁, h₂, (lock4b_gm2_no_algebraic_tangent_derivation hli hy h₁ h₂).1, ?_, ?_⟩
  · intro hlog
    exact transcendental_div_of_exp_pair_algebraic hli hy h₁ h₂ (isAlgebraic_div isAlgebraic_I' hlog)
  · intro hpi
    exact lock4b_ga_gm2_no_algebraic_point_and_tangent hli
      ⟨_, hy, Or.inr isAlgebraic_I', hpi, h₁, h₂⟩

/-- **The briefed form `x = (1, π)`, hypothesis-free.** At `y = log π` the first coordinate
`e^{1 · log π} = π` is transcendental, so the `𝔾_m²` theorem does not apply there; the tangent
conclusion holds anyway, because `π` is transcendental. -/
theorem lock4b_one_pi_tangent_unconditional :
    Transcendental ℚ (Complex.exp (1 * (Real.log Real.pi : ℂ))) ∧
    (∀ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ → IsAlgebraic ℚ γ₂ →
      γ₁ * (Real.pi : ℂ) = γ₂ * 1 → γ₁ = 0 ∧ γ₂ = 0) := by
  have hpi := transcendental_ofReal PiTower.transcendental_pi
  refine ⟨?_, fun γ₁ γ₂ hγ₁ hγ₂ htan => ?_⟩
  · rw [one_mul, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]; exact hpi
  · by_cases h0 : γ₁ = 0
    · subst h0; refine ⟨rfl, ?_⟩; simpa using htan.symm
    · exfalso; apply hpi
      have : (Real.pi : ℂ) = γ₂ / γ₁ := by rw [eq_div_iff h0]; linear_combination htan
      rw [this]; exact isAlgebraic_div hγ₂ hγ₁

theorem exp_two_rpow_sqrt_two_mul_log_two :
    Complex.exp (((2 : ℝ) ^ Real.sqrt 2 : ℝ) * (Real.log 2 : ℂ)) =
      (((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((2 : ℝ) ^ Real.sqrt 2),
    Complex.ofReal_exp]
  push_cast; ring_nf

/-- **Instance `2^{2^{√2}}`.** Under `2^{2^{√2}} ∈ ℚ̄`, at `x = (1, 2^{√2})` and `y = log 2`
both coordinates `2`, `2^{2^{√2}}` are algebraic, so no nonzero algebraic tangent derivation
exists and the `𝔾_a` evaluation `log 2` is transcendental. **Both conclusions are also
unconditional** (`PiTower.transcendental_two_rpow_sqrt_two`, `PiTower.transcendental_log_nat`):
the hypothesis only shows that the Section 2 theorems apply at this point; it adds no
transcendence information. -/
theorem lock4b_two_tower_sqrt2_instance
    (htw : IsAlgebraic ℚ (((2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) : ℝ) : ℂ)) :
    LinearIndependent ℚ ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)] ∧
    IsAlgebraic ℚ (Complex.exp (1 * (Real.log 2 : ℂ))) ∧
    IsAlgebraic ℚ (Complex.exp ((((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) * (Real.log 2 : ℂ))) ∧
    (∀ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ → IsAlgebraic ℚ γ₂ →
      γ₁ * (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) = γ₂ * 1 → γ₁ = 0 ∧ γ₂ = 0) ∧
    Transcendental ℚ (Real.log 2 : ℂ) := by
  have hli : LinearIndependent ℚ ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)] :=
    linIndep_one_ofReal PiTower.transcendental_two_rpow_sqrt_two.irrational
  have hy : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have h₁ : IsAlgebraic ℚ (Complex.exp (1 * (Real.log 2 : ℂ))) := by
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa using isAlgebraic_complex_nat 2
  have h₂ : IsAlgebraic ℚ
      (Complex.exp ((((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) * (Real.log 2 : ℂ))) := by
    rw [exp_two_rpow_sqrt_two_mul_log_two]; exact htw
  refine ⟨hli, h₁, h₂, (lock4b_gm2_no_algebraic_tangent_derivation hli hy h₁ h₂).1, ?_⟩
  intro hlog
  exact lock4b_ga_gm2_no_algebraic_point_and_tangent hli
    ⟨_, hy, Or.inl isAlgebraic_one, hlog, h₁, h₂⟩

/-- **Unconditional instance.** At `x = (iπ, log 2)` and `y = 1` the coordinates `e^{iπ} = -1`
and `e^{log 2} = 2` are algebraic, so the Section 2 hypotheses hold with no conjecture: every
algebraic tangent `(γ₁, γ₂)` with `γ₁ log 2 = γ₂ iπ` is zero, and `log 2 / (iπ)` is
transcendental. -/
theorem lock4b_i_pi_log_two_instance :
    LinearIndependent ℚ ![(Real.pi : ℂ) * Complex.I, (Real.log 2 : ℂ)] ∧
    Complex.exp ((Real.pi : ℂ) * Complex.I * 1) = -1 ∧
    Complex.exp ((Real.log 2 : ℂ) * 1) = 2 ∧
    (∀ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ → IsAlgebraic ℚ γ₂ →
      γ₁ * (Real.log 2 : ℂ) = γ₂ * ((Real.pi : ℂ) * Complex.I) → γ₁ = 0 ∧ γ₂ = 0) ∧
    Transcendental ℚ ((Real.log 2 : ℂ) / ((Real.pi : ℂ) * Complex.I)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hli : LinearIndependent ℚ ![(Real.pi : ℂ) * Complex.I, (Real.log 2 : ℂ)] := by
    have h := linIndep_ofReal_mul_I hlog2 Real.pi_ne_zero
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    exact (h t s (by rw [add_comm]; exact hst)).symm
  have he₁ : Complex.exp ((Real.pi : ℂ) * Complex.I * 1) = -1 := by
    rw [mul_one, Complex.exp_pi_mul_I]
  have he₂ : Complex.exp ((Real.log 2 : ℂ) * 1) = 2 := by
    rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; push_cast; rfl
  have h₁ : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I * 1)) := by
    rw [he₁]; exact isAlgebraic_one.neg
  have h₂ : IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℂ) * 1)) := by
    rw [he₂]; simpa using isAlgebraic_complex_nat 2
  exact ⟨hli, he₁, he₂, (lock4b_gm2_no_algebraic_tangent_derivation hli one_ne_zero h₁ h₂).1,
    transcendental_div_of_exp_pair_algebraic hli one_ne_zero h₁ h₂⟩

/-! ## Section 3: `4 × 4` Kronecker versus 1-variable determinants -/

open Matrix in
/-- Cofactor expansion of a `4 × 4` determinant along the first row. -/
theorem det_fin_four' {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
      - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
        + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.castSucc, Fin.succ]
  simp [Fin.lt_def, Fin.castAdd, Fin.castLE]
  ring

/-- The 2-variable bilinear basis `(1, z₁, z₂, z₁ z₂)` evaluated on the product grid
`p₀ = (x₁, y₁), p₁ = (x₁, y₂), p₂ = (x₂, y₁), p₃ = (x₂, y₂)` (rows). -/
def kroneckerPolyMat4 (x₁ x₂ y₁ y₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, x₁, y₁, x₁ * y₁;
     1, x₁, y₂, x₁ * y₂;
     1, x₂, y₁, x₂ * y₁;
     1, x₂, y₂, x₂ * y₂]

theorem kroneckerPolyMat4_det (x₁ x₂ y₁ y₂ : ℂ) :
    (kroneckerPolyMat4 x₁ x₂ y₁ y₂).det = -((x₂ - x₁) ^ 2 * (y₂ - y₁) ^ 2) := by
  rw [det_fin_four']; simp [kroneckerPolyMat4]; ring

theorem kroneckerPolyMat4_det_ne_zero_iff (x₁ x₂ y₁ y₂ : ℂ) :
    (kroneckerPolyMat4 x₁ x₂ y₁ y₂).det ≠ 0 ↔ x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
  rw [kroneckerPolyMat4_det, neg_ne_zero, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero,
    pow_ne_zero_iff two_ne_zero, sub_ne_zero, sub_ne_zero, ne_comm, ne_comm (a := y₂)]

/-- The dilated 2-variable exponential Kronecker matrix: columns
`(1, s z₁, s z₂, e^{s² z₁ z₂})` on the same grid. -/
noncomputable def kroneckerExpMat4 (x₁ x₂ y₁ y₂ s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, s * x₁, s * y₁, Complex.exp (s ^ 2 * (x₁ * y₁));
     1, s * x₁, s * y₂, Complex.exp (s ^ 2 * (x₁ * y₂));
     1, s * x₂, s * y₁, Complex.exp (s ^ 2 * (x₂ * y₁));
     1, s * x₂, s * y₂, Complex.exp (s ^ 2 * (x₂ * y₂))]

theorem kroneckerExpMat4_det (x₁ x₂ y₁ y₂ s : ℂ) :
    (kroneckerExpMat4 x₁ x₂ y₁ y₂ s).det = s ^ 2 * ((x₂ - x₁) * (y₂ - y₁)) *
      (-Complex.exp (s ^ 2 * (x₁ * y₁)) + Complex.exp (s ^ 2 * (x₁ * y₂)) +
        Complex.exp (s ^ 2 * (x₂ * y₁)) - Complex.exp (s ^ 2 * (x₂ * y₂))) := by
  rw [det_fin_four']; simp [kroneckerExpMat4]; ring

/-- Second-order Taylor remainder of `e^{s² w}`, divided by `s²`, tends to `0`. -/
theorem tendsto_exp_sq_remainder (w : ℂ) :
    Tendsto (fun s : ℂ => (Complex.exp (s ^ 2 * w) - 1 - s ^ 2 * w) / s ^ 2) (𝓝[≠] 0)
      (𝓝 0) := by
  have hcont : Tendsto (fun s : ℂ => s ^ 2 * w) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun s : ℂ => s ^ 2 * w) := by fun_prop
    simpa using this.tendsto 0
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s ^ 2 * w‖ ≤ 1 :=
    (hcont.norm.eventually (ge_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1)))
  have hbound : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖(Complex.exp (s ^ 2 * w) - 1 - s ^ 2 * w) / s ^ 2‖ ≤ ‖s‖ ^ 2 * ‖w‖ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with s hs hs0
    have hs0' : s ≠ 0 := hs0
    have hpos : 0 < ‖s‖ ^ 2 := by positivity
    rw [norm_div, div_le_iff₀ (by rw [norm_pow]; exact hpos)]
    calc ‖Complex.exp (s ^ 2 * w) - 1 - s ^ 2 * w‖ ≤ ‖s ^ 2 * w‖ ^ 2 :=
          Complex.norm_exp_sub_one_sub_id_le hs
      _ = ‖s‖ ^ 2 * ‖w‖ ^ 2 * ‖s ^ 2‖ := by rw [norm_mul, norm_pow]; ring
  have hlim : Tendsto (fun s : ℂ => ‖s‖ ^ 2 * ‖w‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun s : ℂ => ‖s‖ ^ 2 * ‖w‖ ^ 2) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.tendsto 0)
  exact squeeze_zero_norm' hbound hlim

/-- **Exact vanishing order `4` of the 2-variable Kronecker determinant.**
`det M₂(s) / s⁴ → det(1, z₁, z₂, z₁ z₂) = -(x₂ - x₁)² (y₂ - y₁)²` as `s → 0`, `s ≠ 0`. -/
theorem kroneckerExpMat4_tendsto (x₁ x₂ y₁ y₂ : ℂ) :
    Tendsto (fun s : ℂ => (kroneckerExpMat4 x₁ x₂ y₁ y₂ s).det / s ^ 4) (𝓝[≠] 0)
      (𝓝 (kroneckerPolyMat4 x₁ x₂ y₁ y₂).det) := by
  set D₀ := (x₂ - x₁) * (y₂ - y₁)
  let R : ℂ → ℂ → ℂ := fun w s => (Complex.exp (s ^ 2 * w) - 1 - s ^ 2 * w) / s ^ 2
  have heq : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      D₀ * (-R (x₁ * y₁) s + R (x₁ * y₂) s + R (x₂ * y₁) s - R (x₂ * y₂) s) - D₀ ^ 2 =
        (kroneckerExpMat4 x₁ x₂ y₁ y₂ s).det / s ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [kroneckerExpMat4_det]
    simp only [R, D₀]
    field_simp
    ring
  have hR : ∀ w, Tendsto (R w) (𝓝[≠] 0) (𝓝 0) := tendsto_exp_sq_remainder
  have hlim := ((((hR (x₁ * y₁)).neg.add (hR (x₁ * y₂))).add (hR (x₂ * y₁))).sub
    (hR (x₂ * y₂))).const_mul D₀ |>.sub_const (D₀ ^ 2)
  rw [kroneckerPolyMat4_det]
  refine Tendsto.congr' heq ?_
  convert hlim using 2
  simp only [D₀]; ring

/-- The order-`4` leading coefficient is nonzero exactly on a genuine `2 × 2` grid. -/
theorem kroneckerExpMat4_leading_ne_zero_iff (x₁ x₂ y₁ y₂ : ℂ) :
    (kroneckerPolyMat4 x₁ x₂ y₁ y₂).det ≠ 0 ↔ x₁ ≠ x₂ ∧ y₁ ≠ y₂ :=
  kroneckerPolyMat4_det_ne_zero_iff x₁ x₂ y₁ y₂

/-- A 1-variable evaluation matrix `(f_m(s w_k))_{k, m}`. -/
def oneVarEvalMat4 (f : Fin 4 → ℂ → ℂ) (w : Fin 4 → ℂ) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k m => f m (s * w k)

/-- The four products `x_i y_j` of a `2 × 2` grid, in the row order of `kroneckerPolyMat4`. -/
def gridProducts (x₁ x₂ y₁ y₂ : ℂ) : Fin 4 → ℂ := ![x₁ * y₁, x₁ * y₂, x₂ * y₁, x₂ * y₂]

theorem oneVarEvalMat4_det_eq_zero_of_eq (f : Fin 4 → ℂ → ℂ) (w : Fin 4 → ℂ) (s : ℂ)
    {i j : Fin 4} (hij : i ≠ j) (hw : w i = w j) : (oneVarEvalMat4 f w s).det = 0 :=
  Matrix.det_zero_of_row_eq hij (by funext m; simp [oneVarEvalMat4, hw])

/-- **1-variable collapse on `(1, √2) × (log 2, √2 log 2)`.** Since `1 · √2 log 2 = √2 · log 2`,
rows `1` and `2` coincide and EVERY 1-variable `4 × 4` evaluation determinant vanishes for
every `s`. -/
theorem oneVar_twoSqrt2_grid_det_eq_zero (f : Fin 4 → ℂ → ℂ) (s : ℂ) :
    (oneVarEvalMat4 f (gridProducts 1 (Real.sqrt 2 : ℂ) (Real.log 2 : ℂ)
      ((Real.sqrt 2 : ℂ) * (Real.log 2 : ℂ))) s).det = 0 :=
  oneVarEvalMat4_det_eq_zero_of_eq f _ s (i := 1) (j := 2) (by decide)
    (by simp [gridProducts])

theorem one_lt_sqrt_two' : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **The 2-variable determinant does not collapse there.** On the same grid the Kronecker
determinant is `-(√2 - 1)² ((√2 - 1) log 2)²`, with `(√2 - 1)² ((√2 - 1) log 2)² > 0`. -/
theorem twoSqrt2_grid_kronecker_det_ne_zero :
    (kroneckerPolyMat4 1 (Real.sqrt 2 : ℂ) (Real.log 2 : ℂ)
        ((Real.sqrt 2 : ℂ) * (Real.log 2 : ℂ))).det =
      -(((Real.sqrt 2 - 1) ^ 2 * ((Real.sqrt 2 - 1) * Real.log 2) ^ 2 : ℝ) : ℂ) ∧
    0 < (Real.sqrt 2 - 1) ^ 2 * ((Real.sqrt 2 - 1) * Real.log 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [kroneckerPolyMat4_det]; push_cast; ring
  · have h1 : 0 < Real.sqrt 2 - 1 := by linarith [one_lt_sqrt_two']
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity

/-- The 4 Taylor monomials `(1, u, u²/2, u³/6)`. -/
noncomputable def taylorBasis4 : Fin 4 → ℂ → ℂ :=
  ![fun _ => 1, fun u => u, fun u => u ^ 2 / 2, fun u => u ^ 3 / 6]

/-- Leading coefficient `∏_{i<j} (w_j - w_i) / 12` of the 1-variable Vandermonde model. -/
noncomputable def vandermondeConst4 (w : Fin 4 → ℂ) : ℂ :=
  (w 1 - w 0) * (w 2 - w 0) * (w 3 - w 0) * (w 2 - w 1) * (w 3 - w 1) * (w 3 - w 2) / 12

/-- **Exact vanishing order `6` of the 1-variable Vandermonde model.**
`det(1, s w_k, (s w_k)²/2, (s w_k)³/6) = s⁶ · ∏_{i<j}(w_j - w_i)/12` (`0 + 1 + 2 + 3 = 6`). -/
theorem vandermonde4_order_six (w : Fin 4 → ℂ) (s : ℂ) :
    (oneVarEvalMat4 taylorBasis4 w s).det = s ^ 6 * vandermondeConst4 w := by
  rw [det_fin_four']; simp [oneVarEvalMat4, taylorBasis4, vandermondeConst4]; ring

/-- The degree-`3` truncations of the exponential model `{1, u, e^u, u e^u}`:
`(1, u, 1 + u + u²/2 + u³/6, u (1 + u + u²/2))`. -/
noncomputable def taylorExpBasis4 : Fin 4 → ℂ → ℂ :=
  ![fun _ => 1, fun u => u, fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6,
    fun u => u * (1 + u + u ^ 2 / 2)]

/-- **Truncated exponential model, order exactly `6`.** The determinant of the degree-`3`
truncation of `{1, s w, e^{s w}, s w e^{s w}}` is again `s⁶ ∏_{i<j}(w_j - w_i)/12` (column
operations reduce it to the Vandermonde model). The untruncated analytic model is not treated. -/
theorem taylorExpModel4_order_six (w : Fin 4 → ℂ) (s : ℂ) :
    (oneVarEvalMat4 taylorExpBasis4 w s).det = s ^ 6 * vandermondeConst4 w := by
  rw [det_fin_four']; simp [oneVarEvalMat4, taylorExpBasis4, vandermondeConst4]; ring

theorem vandermondeConst4_ne_zero {w : Fin 4 → ℂ} (h01 : w 0 ≠ w 1) (h02 : w 0 ≠ w 2)
    (h03 : w 0 ≠ w 3) (h12 : w 1 ≠ w 2) (h13 : w 1 ≠ w 3) (h23 : w 2 ≠ w 3) :
    vandermondeConst4 w ≠ 0 := by
  unfold vandermondeConst4
  have := sub_ne_zero.2 h01.symm; have := sub_ne_zero.2 h02.symm
  have := sub_ne_zero.2 h03.symm; have := sub_ne_zero.2 h12.symm
  have := sub_ne_zero.2 h13.symm; have := sub_ne_zero.2 h23.symm
  simp_all

/-- The Vandermonde model vanishes to order `> 4`: `det / s⁴ → 0`. -/
theorem vandermonde4_div_pow_four_tendsto_zero (w : Fin 4 → ℂ) :
    Tendsto (fun s : ℂ => (oneVarEvalMat4 taylorBasis4 w s).det / s ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have heq : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ^ 2 * vandermondeConst4 w =
      (oneVarEvalMat4 taylorBasis4 w s).det / s ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [vandermonde4_order_six]; field_simp
  refine Tendsto.congr' heq ?_
  have : Continuous (fun s : ℂ => s ^ 2 * vandermondeConst4 w) := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.tendsto 0)

/-- The 4 products on `(1, π) × (log π, i)`: `log π, i, π log π, π i` are pairwise distinct. -/
theorem pi_grid_products_pairwise_ne :
    let w := gridProducts 1 (Real.pi : ℂ) (Real.log Real.pi : ℂ) Complex.I
    w 0 ≠ w 1 ∧ w 0 ≠ w 2 ∧ w 0 ≠ w 3 ∧ w 1 ≠ w 2 ∧ w 1 ≠ w 3 ∧ w 2 ≠ w 3 := by
  intro w
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hl := log_pi_pos
  simp only [w, gridProducts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrArg Complex.im h; simp at this
  · have := congrArg Complex.re h; simp at this
    nlinarith
  · have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos]
  · have := congrArg Complex.im h; simp at this
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos]

/-- **The `6 → 4` order drop on `(1, π) × (log π, i)`.** The 2-variable Kronecker determinant
vanishes to order exactly `4` (limit `-(π - 1)² (i - log π)² ≠ 0`), while the 1-variable
Vandermonde model on the 4 products equals `s⁶ c` with `c ≠ 0` (order exactly `6`). -/
theorem kronecker_order_drop_six_to_four_pi_grid :
    Tendsto (fun s : ℂ =>
        (kroneckerExpMat4 1 (Real.pi : ℂ) (Real.log Real.pi : ℂ) Complex.I s).det / s ^ 4)
      (𝓝[≠] 0) (𝓝 (-(((Real.pi : ℂ) - 1) ^ 2 * (Complex.I - (Real.log Real.pi : ℂ)) ^ 2))) ∧
    -(((Real.pi : ℂ) - 1) ^ 2 * (Complex.I - (Real.log Real.pi : ℂ)) ^ 2) ≠ 0 ∧
    (∀ s : ℂ, (oneVarEvalMat4 taylorBasis4
        (gridProducts 1 (Real.pi : ℂ) (Real.log Real.pi : ℂ) Complex.I) s).det =
      s ^ 6 * vandermondeConst4
        (gridProducts 1 (Real.pi : ℂ) (Real.log Real.pi : ℂ) Complex.I)) ∧
    vandermondeConst4 (gridProducts 1 (Real.pi : ℂ) (Real.log Real.pi : ℂ) Complex.I) ≠ 0 := by
  have hdet := kroneckerExpMat4_tendsto 1 (Real.pi : ℂ) (Real.log Real.pi : ℂ) Complex.I
  rw [kroneckerPolyMat4_det] at hdet
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pi_grid_products_pairwise_ne
  refine ⟨hdet, ?_, fun s => vandermonde4_order_six _ s,
    vandermondeConst4_ne_zero h01 h02 h03 h12 h13 h23⟩
  rw [← kroneckerPolyMat4_det, kroneckerPolyMat4_det_ne_zero_iff]
  refine ⟨?_, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith [Real.pi_gt_three]
  · intro h; have := congrArg Complex.im h; simp at this

/-! ## Section 4: O3 hypothesis-necessity witnesses -/

theorem exp_log_three : Complex.exp (Real.log 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; push_cast; rfl

/-- **`ℚ`-linear independence is necessary.** At `x = (1, 2)` (`x₂ / x₁ = 2 ∈ ℚ`) and
`y = log 3 ≠ 0`, `e^{y} = 3` and `e^{2y} = 9` are rational and `(γ₁, γ₂) = (1, 2)` is a nonzero
rational tangent with `γ₁ x₂ = γ₂ x₁`. -/
theorem o3_rational_ratio_allows_algebraic_tangent :
    ¬ LinearIndependent ℚ ![(1 : ℂ), 2] ∧ (Real.log 3 : ℂ) ≠ 0 ∧
    Complex.exp (1 * (Real.log 3 : ℂ)) = 3 ∧ Complex.exp (2 * (Real.log 3 : ℂ)) = 9 ∧
    IsAlgebraic ℚ ((2 : ℂ) / 1) ∧
    ∃ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ ∧ IsAlgebraic ℚ γ₂ ∧ γ₁ * 2 = γ₂ * 1 ∧
      ¬ (γ₁ = 0 ∧ γ₂ = 0) := by
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by simpa using isAlgebraic_complex_nat 2
  refine ⟨fun hli => ?_, ?_, ?_, ?_, ?_, 1, 2, isAlgebraic_one, h2, by ring, by simp⟩
  · have h := (LinearIndependent.pair_iff.1 hli) 2 (-1)
      (by rw [Rat.smul_def, Rat.smul_def]; push_cast; ring)
    norm_num at h
  · exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  · rw [one_mul, exp_log_three]
  · rw [two_mul, Complex.exp_add, exp_log_three]; norm_num
  · simpa using h2

theorem isAlgebraic_sqrt_two_complex : IsAlgebraic ℚ (Real.sqrt 2 : ℂ) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simpa using isAlgebraic_complex_nat 2

/-- **`y ≠ 0` is necessary.** `x = (1, √2)` is `ℚ`-linearly independent with algebraic ratio
`√2`, yet at `y = 0` both `e^{x₁ y} = e^{x₂ y} = 1` are rational. -/
theorem o3_y_zero_allows_algebraic_pair :
    LinearIndependent ℚ ![(1 : ℂ), (Real.sqrt 2 : ℂ)] ∧
    IsAlgebraic ℚ ((Real.sqrt 2 : ℂ) / 1) ∧
    Complex.exp (1 * 0) = 1 ∧ Complex.exp ((Real.sqrt 2 : ℂ) * 0) = 1 ∧
    ¬ (Transcendental ℚ (Complex.exp (1 * 0)) ∨
      Transcendental ℚ (Complex.exp ((Real.sqrt 2 : ℂ) * 0))) := by
  refine ⟨linIndep_one_ofReal irrational_sqrt_two, by simpa using isAlgebraic_sqrt_two_complex,
    by simp, by simp, ?_⟩
  simp only [mul_zero, Complex.exp_zero, or_self]
  exact fun h => h isAlgebraic_one

/-- **Why `𝔾_a × 𝔾_m³` escapes Lock 4B.** For
`φ(z₁, z₂) = (z₁, e^{a(z₁+z₂)}, e^{b(z₁+z₂)}, e^{γ z₂})` (the map of
`ZeroEstimateGaGm3TwoVar`), moving along `W = (1, -1)` keeps both multiplicative coordinates
`e^{a(z₁+z₂)}`, `e^{b(z₁+z₂)}` fixed, while `X₀` moves with speed `1` and `X₃` with speed
`-γ X₃`: the derivation `D_W = ∂_{X₀} - γ X₃ ∂_{X₃}` has coefficients `(1, -γ)` that do not
involve `a, b`. Concretely, at `(a, b, γ) = (1, 2, 1)` and `(z₁, z₂) = (0, log 2)` the point is
`(0, 2, 4, 2)` and the coefficients are `(1, -1)`: an algebraic point with a nonzero algebraic
derivation and algebraic `𝔾_a` coordinate. This concrete triple is `ℚ`-linearly DEPENDENT, so
it only illustrates the geometry and is not an instance of the five-exponentials setting
(where `(a, b, γ)` is `ℚ`-linearly independent). In `𝔾_a × 𝔾_m²` (`x = (1, √2)`) no such point with
`y ≠ 0` exists (`lock4b_ga_gm2_no_algebraic_point_and_tangent`). -/
theorem o3_ga_gm3_two_var_escapes_lock4b :
    (∀ a b γ z₁ z₂ : ℂ,
      (∀ t : ℂ, Complex.exp (a * ((z₁ + t) + (z₂ - t))) = Complex.exp (a * (z₁ + z₂))) ∧
      (∀ t : ℂ, Complex.exp (b * ((z₁ + t) + (z₂ - t))) = Complex.exp (b * (z₁ + z₂))) ∧
      HasDerivAt (fun t : ℂ => z₁ + t) 1 0 ∧
      HasDerivAt (fun t : ℂ => Complex.exp (γ * (z₂ - t))) (-γ * Complex.exp (γ * z₂)) 0) ∧
    (Complex.exp (1 * (0 + (Real.log 2 : ℂ))) = 2 ∧
      Complex.exp (2 * (0 + (Real.log 2 : ℂ))) = 4 ∧
      Complex.exp (1 * (Real.log 2 : ℂ)) = 2 ∧ (1 : ℂ) ≠ 0 ∧ -(1 : ℂ) ≠ 0) ∧
    ¬ ∃ y : ℂ, y ≠ 0 ∧ (IsAlgebraic ℚ (1 : ℂ) ∨ IsAlgebraic ℚ (Real.sqrt 2 : ℂ)) ∧
      IsAlgebraic ℚ y ∧ IsAlgebraic ℚ (Complex.exp (1 * y)) ∧
      IsAlgebraic ℚ (Complex.exp ((Real.sqrt 2 : ℂ) * y)) := by
  have he2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; push_cast; rfl
  refine ⟨fun a b γ z₁ z₂ => ⟨fun t => by ring_nf, fun t => by ring_nf, ?_, ?_⟩, ?_,
    lock4b_ga_gm2_no_algebraic_point_and_tangent (linIndep_one_ofReal irrational_sqrt_two)⟩
  · simpa using (hasDerivAt_id (0 : ℂ)).const_add z₁
  · have h := (((hasDerivAt_id' (0 : ℂ)).const_sub z₂).const_mul γ).cexp
    convert h using 1
    rw [sub_zero]; ring
  · refine ⟨by rw [zero_add, one_mul, he2], ?_, by rw [one_mul, he2], one_ne_zero,
      neg_ne_zero.2 one_ne_zero⟩
    rw [zero_add, two_mul, Complex.exp_add, he2]; norm_num

end PiTower.MoonshotDerivativeObstructionAndKroneckerDrop
