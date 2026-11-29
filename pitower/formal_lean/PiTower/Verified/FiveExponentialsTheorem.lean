import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.GelfondSchneider

/-!
# Algebraic-Slope Exponentials & the Five Exponentials Statement
(`PiTower.Verified.FiveExponentialsTheorem`)

## Scope (read first)

**Waldschmidt's Five Exponentials Theorem is STATED here (`FiveExponentialsStatement`) but NOT
proved.** The true theorem (Waldschmidt 1988, Cor. 2.2, as cited by the Wikipedia article
"Six exponentials theorem", fetched 2026-11-29) reads: if `x₁, x₂` are `ℚ`-linearly
independent, `y₁, y₂` are `ℚ`-linearly independent and `γ ≠ 0` is algebraic, then one of

  `e^{x₁y₁}, e^{x₁y₂}, e^{x₂y₁}, e^{x₂y₂}, e^{γ x₂/x₁}`

is transcendental. Its only non-trivial case is a *transcendental* slope `x₂/x₁`
(`fiveExponentialsStatement_iff_transcendental_slope`). The cited source derives it from the
sharp six exponentials theorem plus Baker's theorem, neither of which is in this repository.

What IS proved here, unconditionally:

1. `two_point_algebraic_slope` (sharp form): if `x₁, x₂` are `ℚ`-independent with algebraic
   slope `x₂/x₁` and `y ≠ 0`, then `e^{x₁y}` or `e^{x₂y}` is transcendental. This is a direct
   corollary of `PiTower.gelfond_schneider_complex`, and is in fact *equivalent* to the complex
   Gelfond–Schneider statement (`algebraicSlopeTwoPoint_iff_gelfondSchneider`, proved without
   using either theorem). The briefed "algebraic-slope / `𝔾_a × 𝔾_m²`" four- and five-number
   forms (`algebraic_slope_four_exponentials`, `algebraic_slope_five_numbers`,
   `algebraic_slope_exists_transcendental`) follow; they never use `y₂` or the
   `ℚ`-independence of `y` beyond `y₁ ≠ 0`.
2. `fiveExponentials_of_algebraic_slope`: the algebraic-slope case of the real Five
   Exponentials statement (by Hermite–Lindemann on `γ x₂/x₁`).
3. `pi_three_value_of_fiveExponentials` (conditional, `restatement (conditional)`):
   `FiveExponentialsStatement → ` one of `π^π, π^{π²}, π^{π³}` is transcendental
   (`x = (1, π)`, `y = (π log π, π² log π)`, `γ = i`, `e^{iπ} = -1`).
4. O3 witnesses: `x`-independence is necessary (`o3_x_independence_necessary`),
   `y ≠ 0` is necessary (`o3_y_nonzero_necessary`), `y`-independence is NOT necessary
   (`o3_y_independence_not_necessary`: for `x = (1, √2)`, `y = (2πi, 4πi)` the number
   `e^{2πi√2}` is transcendental), and the pure-`π` slope is transcendental, so the
   algebraic-slope forms say nothing on `x = (1, π)` (`o3_pure_pi_slope_is_transcendental`).

O5: items 1, 2, 4 are `routine` (corollaries of the repository's Gelfond–Schneider and
Hermite–Lindemann modules); item 3 is `restatement (conditional)`. Evidence class: Lean kernel.
-/

namespace PiTower.FiveExponentialsTheorem

open Complex

/-! ## Section 1: `ℚ`-independence of a pair -/

theorem ne_zero_left_of_linIndep {x₁ x₂ : ℂ} (hx : LinearIndependent ℚ ![x₁, x₂]) :
    x₁ ≠ 0 := by
  simpa using hx.ne_zero 0

theorem ne_zero_right_of_linIndep {x₁ x₂ : ℂ} (hx : LinearIndependent ℚ ![x₁, x₂]) :
    x₂ ≠ 0 := by
  simpa using hx.ne_zero 1

/-- A `ℚ`-independent pair has irrational ratio. -/
theorem ratio_not_rat_of_linIndep {x₁ x₂ : ℂ} (hx : LinearIndependent ℚ ![x₁, x₂]) :
    ¬ ∃ q : ℚ, x₂ / x₁ = (q : ℂ) := by
  rintro ⟨q, hq⟩
  have hx₁ := ne_zero_left_of_linIndep hx
  refine (LinearIndependent.pair_iff' hx₁).mp hx q ?_
  rw [div_eq_iff hx₁] at hq
  rw [Rat.smul_def, hq]

/-- Conversely, a pair `(1, β)` with `β ∉ ℚ` is `ℚ`-independent. -/
theorem linIndep_one_of_not_rat {β : ℂ} (hβ : ¬ ∃ q : ℚ, β = (q : ℂ)) :
    LinearIndependent ℚ ![(1 : ℂ), β] := by
  refine (LinearIndependent.pair_iff' one_ne_zero).mpr fun a ha => hβ ⟨a, ?_⟩
  rw [← ha, Rat.smul_def, mul_one]

/-- For real `u ≠ 0` and irrational real `r`, the complex pair `(u, r u)` is `ℚ`-independent. -/
theorem linIndep_ofReal_mul_of_irrational {u r : ℝ} (hu : u ≠ 0) (hr : Irrational r) :
    LinearIndependent ℚ ![(u : ℂ), ((r * u : ℝ) : ℂ)] := by
  refine (LinearIndependent.pair_iff' (Complex.ofReal_ne_zero.mpr hu)).mpr fun a ha => ?_
  rw [Rat.smul_def] at ha
  have hreal : (a : ℝ) * u = r * u := by exact_mod_cast ha
  exact hr.ne_rat a (mul_right_cancel₀ hu hreal).symm

/-! ## Section 2: The two-point algebraic-slope theorem (Gelfond–Schneider strength) -/

/-- **Sharp algebraic-slope form.** If `x₁, x₂` are `ℚ`-linearly independent with algebraic
slope `x₂ / x₁` and `y ≠ 0`, then `e^{x₁ y}` or `e^{x₂ y}` is transcendental.
(Direct corollary of `PiTower.gelfond_schneider_complex`.) -/
theorem two_point_algebraic_slope {x₁ x₂ y : ℂ}
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hslope : IsAlgebraic ℚ (x₂ / x₁)) (hy : y ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨ Transcendental ℚ (Complex.exp (x₂ * y)) := by
  have hx₁ := ne_zero_left_of_linIndep hx
  by_contra h
  rw [not_or] at h
  obtain ⟨h₁, h₂⟩ := h
  have hgs := PiTower.gelfond_schneider_complex (of_not_not h₁) hslope
    (ratio_not_rat_of_linIndep hx) (mul_ne_zero hx₁ hy) rfl
  have heq : x₂ / x₁ * (x₁ * y) = x₂ * y := by field_simp
  rw [heq] at hgs
  exact hgs (of_not_not h₂)

/-- **Briefed form (A), four exponentials.** With algebraic slope, one of the four numbers
`e^{xᵢ yⱼ}` is transcendental. Only `y₁ ≠ 0` is used from `ℚ`-independence of `y`. -/
theorem algebraic_slope_four_exponentials {x₁ x₂ y₁ y₂ : ℂ}
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hy : LinearIndependent ℚ ![y₁, y₂])
    (hslope : IsAlgebraic ℚ (x₂ / x₁)) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₂ * y₂)) := by
  rcases two_point_algebraic_slope hx hslope (ne_zero_left_of_linIndep hy) with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))

/-- **Briefed form (A), five-number (ratio) form.** The five numbers
`x₂/x₁, e^{x₁y₁}, e^{x₁y₂}, e^{x₂y₁}, e^{x₂y₂}` are not all algebraic. -/
theorem algebraic_slope_five_numbers {x₁ x₂ y₁ y₂ : ℂ}
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hy : LinearIndependent ℚ ![y₁, y₂]) :
    ¬ (IsAlgebraic ℚ (x₂ / x₁) ∧ IsAlgebraic ℚ (Complex.exp (x₁ * y₁)) ∧
      IsAlgebraic ℚ (Complex.exp (x₁ * y₂)) ∧ IsAlgebraic ℚ (Complex.exp (x₂ * y₁)) ∧
      IsAlgebraic ℚ (Complex.exp (x₂ * y₂))) := by
  rintro ⟨hs, h₁₁, h₁₂, h₂₁, h₂₂⟩
  rcases algebraic_slope_four_exponentials hx hy hs with h | h | h | h
  · exact h h₁₁
  · exact h h₁₂
  · exact h h₂₁
  · exact h h₂₂

/-- `Fin 2`-indexed form of (A). -/
theorem algebraic_slope_exists_transcendental (x y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hslope : IsAlgebraic ℚ (x 1 / x 0)) :
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j)) := by
  have hxe : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hye : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
  rw [hxe] at hx
  rw [hye] at hy
  rcases algebraic_slope_four_exponentials hx hy hslope with h | h | h | h
  · exact ⟨0, 0, h⟩
  · exact ⟨0, 1, h⟩
  · exact ⟨1, 0, h⟩
  · exact ⟨1, 1, h⟩

/-! ## Section 3: Exactly Gelfond–Schneider strength -/

/-- The two-point algebraic-slope statement, as a `Prop`. -/
def AlgebraicSlopeTwoPoint : Prop :=
  ∀ x₁ x₂ y : ℂ, LinearIndependent ℚ ![x₁, x₂] → IsAlgebraic ℚ (x₂ / x₁) → y ≠ 0 →
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨ Transcendental ℚ (Complex.exp (x₂ * y))

/-- The complex Gelfond–Schneider statement (the signature of
`PiTower.gelfond_schneider_complex`), as a `Prop`. -/
def GelfondSchneiderComplexStatement : Prop :=
  ∀ α β lam : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (¬ ∃ q : ℚ, β = (q : ℂ)) →
    lam ≠ 0 → Complex.exp lam = α → Transcendental ℚ (Complex.exp (β * lam))

/-- The two-point algebraic-slope statement is *equivalent* to complex Gelfond–Schneider.
The proof uses neither theorem, so it records that form (A) has exactly Gelfond–Schneider
strength. -/
theorem algebraicSlopeTwoPoint_iff_gelfondSchneider :
    AlgebraicSlopeTwoPoint ↔ GelfondSchneiderComplexStatement := by
  constructor
  · intro h α β lam hα hβ hβirr hlam hexp
    rcases h 1 β lam (linIndep_one_of_not_rat hβirr) (by simpa using hβ) hlam with h₁ | h₂
    · exact absurd (by simpa [hexp] using hα) h₁
    · exact h₂
  · intro h x₁ x₂ y hx hslope hy
    have hx₁ := ne_zero_left_of_linIndep hx
    by_contra hc
    rw [not_or] at hc
    have hgs := h _ _ _ (of_not_not hc.1) hslope (ratio_not_rat_of_linIndep hx)
      (mul_ne_zero hx₁ hy) rfl
    have heq : x₂ / x₁ * (x₁ * y) = x₂ * y := by field_simp
    rw [heq] at hgs
    exact hgs (of_not_not hc.2)

theorem algebraicSlopeTwoPoint_holds : AlgebraicSlopeTwoPoint :=
  fun _ _ _ hx hs hy => two_point_algebraic_slope hx hs hy

/-! ## Section 4: Waldschmidt's Five Exponentials statement (stated, NOT proved) -/

/-- **Waldschmidt's Five Exponentials Theorem** (Waldschmidt 1988, Cor. 2.2), as a `Prop`.
Not proved in this repository; it enters only as an explicit hypothesis. -/
def FiveExponentialsStatement : Prop :=
  ∀ x₁ x₂ y₁ y₂ γ : ℂ, LinearIndependent ℚ ![x₁, x₂] → LinearIndependent ℚ ![y₁, y₂] →
    IsAlgebraic ℚ γ → γ ≠ 0 →
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁))

/-- **Algebraic-slope case of the Five Exponentials statement** (unconditional): the fifth
number `e^{γ x₂/x₁}` is transcendental by Hermite–Lindemann. -/
theorem fiveExponentials_of_algebraic_slope {x₁ x₂ y₁ y₂ γ : ℂ}
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hslope : IsAlgebraic ℚ (x₂ / x₁))
    (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) := by
  have hx₁ := ne_zero_left_of_linIndep hx
  have hx₂ := ne_zero_right_of_linIndep hx
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  rw [mul_div_assoc]
  exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero (hγ.mul hslope)
    (mul_ne_zero hγ0 (div_ne_zero hx₂ hx₁))

/-- The Five Exponentials statement reduces to its transcendental-slope case: this is the
whole open (in this repository) content of `FiveExponentialsStatement`. -/
theorem fiveExponentialsStatement_iff_transcendental_slope :
    FiveExponentialsStatement ↔
      ∀ x₁ x₂ y₁ y₂ γ : ℂ, LinearIndependent ℚ ![x₁, x₂] → LinearIndependent ℚ ![y₁, y₂] →
        Transcendental ℚ (x₂ / x₁) → IsAlgebraic ℚ γ → γ ≠ 0 →
        Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
          Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨
          Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
          Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) := by
  constructor
  · intro h x₁ x₂ y₁ y₂ γ hx hy _ hγ hγ0
    exact h x₁ x₂ y₁ y₂ γ hx hy hγ hγ0
  · intro h x₁ x₂ y₁ y₂ γ hx hy hγ hγ0
    by_cases hs : IsAlgebraic ℚ (x₂ / x₁)
    · exact fiveExponentials_of_algebraic_slope hx hs hγ hγ0
    · exact h x₁ x₂ y₁ y₂ γ hx hy hs hγ hγ0

/-! ## Section 5: Conditional pure-`π` payoff -/

theorem transcendental_real_of_ofReal {r : ℝ} (h : Transcendental ℚ (r : ℂ)) :
    Transcendental ℚ r :=
  (transcendental_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mp h

theorem exp_ofReal_eq_pi_rpow (e : ℝ) :
    Complex.exp ((Real.log Real.pi * e : ℝ) : ℂ) = ((Real.pi ^ e : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]

/-- **Conditional 3-value pure-`π` disjunction** (`restatement (conditional)`): Waldschmidt's
Five Exponentials Theorem implies that one of `π^π, π^{π²}, π^{π³}` is transcendental.
Take `x = (1, π)`, `y = (π log π, π² log π)`, `γ = i`; then `e^{γ x₂/x₁} = e^{iπ} = -1`. -/
theorem pi_three_value_of_fiveExponentials (h : FiveExponentialsStatement) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) := by
  set L := Real.log Real.pi with hL
  have hL0 : L ≠ 0 := (Real.log_pos (by linarith [Real.pi_gt_three])).ne'
  have hx : LinearIndependent ℚ ![((1 : ℝ) : ℂ), ((Real.pi * 1 : ℝ) : ℂ)] :=
    linIndep_ofReal_mul_of_irrational one_ne_zero irrational_pi
  have hy : LinearIndependent ℚ
      ![((Real.pi * L : ℝ) : ℂ), ((Real.pi * (Real.pi * L) : ℝ) : ℂ)] :=
    linIndep_ofReal_mul_of_irrational (mul_ne_zero Real.pi_pos.ne' hL0) irrational_pi
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.X_pow_add_C_ne_zero (by norm_num) 1
    · simp
  have h5 := h _ _ _ _ Complex.I hx hy hI Complex.I_ne_zero
  have e₁₁ : ((1 : ℝ) : ℂ) * ((Real.pi * L : ℝ) : ℂ) = ((L * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  have e₁₂ : ((1 : ℝ) : ℂ) * ((Real.pi * (Real.pi * L) : ℝ) : ℂ) =
      ((L * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e₂₁ : ((Real.pi * 1 : ℝ) : ℂ) * ((Real.pi * L : ℝ) : ℂ) =
      ((L * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e₂₂ : ((Real.pi * 1 : ℝ) : ℂ) * ((Real.pi * (Real.pi * L) : ℝ) : ℂ) =
      ((L * Real.pi ^ 3 : ℝ) : ℂ) := by push_cast; ring
  have e₅ : Complex.I * ((Real.pi * 1 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [e₁₁, e₁₂, e₂₁, e₂₂, e₅, Complex.exp_pi_mul_I, exp_ofReal_eq_pi_rpow,
    exp_ofReal_eq_pi_rpow, exp_ofReal_eq_pi_rpow] at h5
  rcases h5 with h | h | h | h | h
  · exact Or.inl (transcendental_real_of_ofReal h)
  · exact Or.inr (Or.inl (transcendental_real_of_ofReal h))
  · exact Or.inr (Or.inl (transcendental_real_of_ofReal h))
  · exact Or.inr (Or.inr (transcendental_real_of_ofReal h))
  · exact absurd (isAlgebraic_one.neg) h

/-! ## Section 6: O3 hypothesis-necessity witnesses -/

theorem isAlgebraic_exp_two_mul {y : ℂ} (h : IsAlgebraic ℚ (Complex.exp y)) :
    IsAlgebraic ℚ (Complex.exp (2 * y)) := by
  rw [show (2 : ℂ) * y = y + y by ring, Complex.exp_add]
  exact h.mul h

theorem isAlgebraic_natCast_complex (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (n : ℚ)

/-- **O3: `ℚ`-independence of `x` is necessary.** For `x = (1, 2)` and the `ℚ`-independent
pair `y = (log 2, 2πi)`, the slope and all four exponentials (`2, 1, 4, 1`) are algebraic. -/
theorem o3_x_independence_necessary :
    ¬ LinearIndependent ℚ ![(1 : ℂ), 2] ∧
      LinearIndependent ℚ ![((Real.log 2 : ℝ) : ℂ), 2 * Real.pi * Complex.I] ∧
      IsAlgebraic ℚ ((2 : ℂ) / 1) ∧
      IsAlgebraic ℚ (Complex.exp (1 * ((Real.log 2 : ℝ) : ℂ))) ∧
      IsAlgebraic ℚ (Complex.exp (1 * (2 * Real.pi * Complex.I))) ∧
      IsAlgebraic ℚ (Complex.exp (2 * ((Real.log 2 : ℝ) : ℂ))) ∧
      IsAlgebraic ℚ (Complex.exp (2 * (2 * Real.pi * Complex.I))) := by
  have hexp2 : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp
  have ha2 : IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℝ) : ℂ)) := by
    rw [hexp2]; exact_mod_cast isAlgebraic_natCast_complex 2
  have ha1 : IsAlgebraic ℚ (Complex.exp (2 * Real.pi * Complex.I)) := by
    rw [Complex.exp_two_pi_mul_I]; exact isAlgebraic_one
  refine ⟨?_, ?_, ?_, by simpa using ha2, by simpa using ha1,
    isAlgebraic_exp_two_mul ha2, isAlgebraic_exp_two_mul ha1⟩
  · intro h
    refine (LinearIndependent.pair_iff' one_ne_zero).mp h 2 ?_
    rw [Rat.smul_def]; norm_num
  · have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    refine (LinearIndependent.pair_iff' (Complex.ofReal_ne_zero.mpr hl)).mpr fun a ha => ?_
    have him := congrArg Complex.im ha
    rw [Rat.smul_def, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re] at him
    simp [Real.pi_ne_zero] at him
  · rw [div_one]; exact_mod_cast isAlgebraic_natCast_complex 2

/-- **O3: `y ≠ 0` is necessary** for the two-point form: `x = (1, i)` is `ℚ`-independent with
algebraic slope `i`, and for `y = 0` both exponentials equal `1`. -/
theorem o3_y_nonzero_necessary :
    LinearIndependent ℚ ![(1 : ℂ), Complex.I] ∧ IsAlgebraic ℚ (Complex.I / 1) ∧
      IsAlgebraic ℚ (Complex.exp (1 * 0)) ∧ IsAlgebraic ℚ (Complex.exp (Complex.I * 0)) := by
  refine ⟨linIndep_one_of_not_rat ?_, ?_, by simpa using isAlgebraic_one,
    by simpa using isAlgebraic_one⟩
  · rintro ⟨q, hq⟩
    have := congrArg Complex.im hq
    simp at this
  · rw [div_one]
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.X_pow_add_C_ne_zero (by norm_num) 1, ?_⟩
    simp

theorem isAlgebraic_sqrt_two_complex : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 2, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simp

/-- **O3: `ℚ`-independence of `y` is NOT necessary** for form (A). For `x = (1, √2)` and the
`ℚ`-dependent pair `y = (2πi, 4πi)`, the number `e^{2πi√2}` is still transcendental
(so the candidate witness "`{√2, 1, 1, 1, 1}` all algebraic" is false). -/
theorem o3_y_independence_not_necessary :
    ¬ LinearIndependent ℚ ![2 * Real.pi * Complex.I, 4 * Real.pi * Complex.I] ∧
      Transcendental ℚ
        (Complex.exp (((Real.sqrt 2 : ℝ) : ℂ) * (2 * Real.pi * Complex.I))) := by
  constructor
  · intro h
    refine (LinearIndependent.pair_iff' ?_).mp h 2 ?_
    · simp [Real.pi_ne_zero, Complex.I_ne_zero]
    · rw [Rat.smul_def]; push_cast; ring
  · have hx : LinearIndependent ℚ ![((1 : ℝ) : ℂ), ((Real.sqrt 2 * 1 : ℝ) : ℂ)] :=
      linIndep_ofReal_mul_of_irrational one_ne_zero irrational_sqrt_two
    have hslope : IsAlgebraic ℚ (((Real.sqrt 2 * 1 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) := by
      simpa using isAlgebraic_sqrt_two_complex
    have hy : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rcases two_point_algebraic_slope hx hslope hy with h | h
    · refine absurd ?_ h
      rw [Complex.ofReal_one, one_mul, Complex.exp_two_pi_mul_I]
      exact isAlgebraic_one
    · simpa using h

/-- **O3 honest scope:** the pure-`π` slope `π / 1` is transcendental, so the algebraic-slope
forms (A) give nothing on `x = (1, π)`; the 3-value disjunction
`pi_three_value_of_fiveExponentials` needs the real Five Exponentials Theorem. -/
theorem o3_pure_pi_slope_is_transcendental : Transcendental ℚ ((Real.pi : ℂ) / 1) := by
  rw [div_one]
  exact (transcendental_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mpr
    PiTower.transcendental_pi_of_hermite_lindemann

end PiTower.FiveExponentialsTheorem
