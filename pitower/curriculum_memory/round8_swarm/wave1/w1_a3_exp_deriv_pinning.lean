import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.MoonshotZeroDefectAnalyticRigidity
import PiTower.Verified.FrozenRound4

/-!
# Round 8 Wave 1 (`w1_a3_exp_deriv_pinning`): Holomorphic Rescaling `E_α` & Derivative Pinning

In Round 7 Lens L8, the isotropic holomorphic rescaling
`E_α(z) := Complex.exp (α * z)` (`rescaledExp α`) at `α = π / t_N` is entire on `ℂ`, satisfies the
exponential homomorphism law `E_α(z + w) = E_α(z) * E_α(w)`, has Euler half-period `t_N`
(`E_α(I * t_N) = -1`) and cyclic kernel `2 * I * t_N * ℤ`, and transports the height-`n` power
tower of `t_N` along the rescaled logarithm `ℓ_α = (log t_N) / α` so that `^4_{E_α}(t_N) = N`,
failing **only** the derivative normalization `deriv E_α 0 = 1`.

This module formalizes concrete analytic stepping stones separating `α = 1` from `α ≠ 1`:
1. Holomorphicity, homomorphism law, ODE rigidity (`deriv (E_α) z = α * E_α z`), derivative at `0`
   (`deriv (E_α) 0 = α`, hence `deriv (E_α) 0 = 1 ↔ α = 1`), Euler half-period `E_α(I * (π / α)) = -1`,
   and cyclic kernel characterization for `E_α`.
2. Integral and archimedean interval-pinning identities uniquely pinning `α = 1` and `t = π`:
   - `∫ x in (0 : ℝ)..(π / α), Real.sin (α * x) = 2 / α` (which equals `2` iff `α = 1`);
   - Uniqueness of `E_α` from `deriv (E_α) 0 = 1`;
   - Archimedean interval pinning: if `E_α(I * t) = -1` with `3 < t < 4` and `deriv (E_α) 0 = 1`,
     then `α = 1` and `t = Real.pi`.
3. Exact tower invariance under `E_α` (`towerWith (E_α) (ℓ / α) n = towerWith exp ℓ n`) and
   connection to `T_R4_4d` (`¬ ∃ N : ℤ, tetration Real.pi 4 = N`): any `(E, b, ℓ)` property that
   holds across the holomorphic family `E_α` fails to separate `π` from a super-root `t_N` unless
   it pins `deriv E 0 = 1` (i.e. `α = 1`).
-/

namespace PiTower.Staging.W1A3DerivPinning

open Complex
open PiTower.MoonshotZeroDefectAnalyticRigidity
open PiTower.FrozenRound4

/-! ## 1. Isotropic Holomorphic Rescaling `E_α(z) = exp(α z)` -/

/-- The isotropic holomorphic rescaled exponential `E_α(z) = exp(α * z)`. -/
noncomputable def rescaledExp (α : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (α * z)

@[simp]
theorem rescaledExp_one : rescaledExp 1 = Complex.exp := by
  funext z
  simp [rescaledExp]

@[simp]
theorem rescaledExp_zero_apply (α : ℂ) : rescaledExp α 0 = 1 := by
  simp [rescaledExp]

theorem rescaledExp_add (α z w : ℂ) :
    rescaledExp α (z + w) = rescaledExp α z * rescaledExp α w := by
  simp only [rescaledExp, mul_add, Complex.exp_add]

theorem rescaledExp_ne_zero (α z : ℂ) : rescaledExp α z ≠ 0 := by
  simp [rescaledExp, Complex.exp_ne_zero]

/-- `E_α` is entire (complex differentiable on all of `ℂ`) for every `α : ℂ`. -/
theorem rescaledExp_entire (α : ℂ) : Differentiable ℂ (rescaledExp α) :=
  (differentiable_id.const_mul α).cexp

/-- Exact derivative of `E_α` at any `z : ℂ`: `HasDerivAt (E_α) (α * E_α z) z`. -/
theorem hasDerivAt_rescaledExp (α z : ℂ) :
    HasDerivAt (rescaledExp α) (α * rescaledExp α z) z := by
  unfold rescaledExp
  have h1 : HasDerivAt (fun w : ℂ => α * w) α z := by
    simpa using (hasDerivAt_id z).const_mul α
  have h2 := h1.cexp
  simpa [mul_comm] using h2

/-- ODE rigidity of `E_α`: `E_α'(z) = α * E_α(z)` everywhere on `ℂ`. -/
theorem deriv_rescaledExp (α z : ℂ) :
    deriv (rescaledExp α) z = α * rescaledExp α z :=
  (hasDerivAt_rescaledExp α z).deriv

/-- Derivative of `E_α` at `0` in `HasDerivAt` form. -/
theorem hasDerivAt_rescaledExp_zero (α : ℂ) :
    HasDerivAt (rescaledExp α) α 0 := by
  simpa using hasDerivAt_rescaledExp α 0

/-- Derivative of `E_α` at `0`: `deriv (E_α) 0 = α`. -/
@[simp]
theorem deriv_rescaledExp_zero (α : ℂ) :
    deriv (rescaledExp α) 0 = α := by
  rw [deriv_rescaledExp, rescaledExp_zero_apply, mul_one]

/-- Derivative normalization at `0` uniquely pins the rescaling parameter `α = 1`. -/
theorem deriv_rescaledExp_zero_eq_one_iff (α : ℂ) :
    deriv (rescaledExp α) 0 = 1 ↔ α = 1 := by
  rw [deriv_rescaledExp_zero]

/-- The ODE `E_α' = E_α` holds at `z` if and only if `α = 1`. -/
theorem deriv_rescaledExp_eq_self_iff (α z : ℂ) :
    deriv (rescaledExp α) z = rescaledExp α z ↔ α = 1 := by
  rw [deriv_rescaledExp]
  constructor
  · intro h
    have hne : rescaledExp α z ≠ 0 := rescaledExp_ne_zero α z
    apply mul_right_cancel₀ hne
    rw [h, one_mul]
  · rintro rfl
    rw [one_mul]

/-- `E_α = Complex.exp` as functions on `ℂ` if and only if `α = 1`. -/
theorem rescaledExp_eq_exp_iff (α : ℂ) :
    rescaledExp α = Complex.exp ↔ α = 1 := by
  constructor
  · intro h
    have hd := congrArg (fun f : ℂ → ℂ => deriv f 0) h
    simpa [deriv_rescaledExp_zero, Complex.deriv_exp, Complex.exp_zero] using hd
  · rintro rfl
    exact rescaledExp_one

/-- Euler identity for `E_α` at the rescaled half-period `π / α`: `E_α(I * (π / α)) = -1`. -/
theorem rescaledExp_euler_half_period {α : ℂ} (hα : α ≠ 0) :
    rescaledExp α (Complex.I * ((Real.pi : ℂ) / α)) = -1 := by
  unfold rescaledExp
  have hmul : α * (Complex.I * ((Real.pi : ℂ) / α)) = (Real.pi : ℂ) * Complex.I := by
    calc α * (Complex.I * ((Real.pi : ℂ) / α))
        = (α * ((Real.pi : ℂ) / α)) * Complex.I := by ring
      _ = (Real.pi : ℂ) * Complex.I := by rw [mul_div_cancel₀ _ hα]
  rw [hmul, Complex.exp_pi_mul_I]

/-- Cyclic kernel of `E_α`: for `α ≠ 0`, `E_α(z) = 1 ↔ ∃ n : ℤ, z = n * (2 * (π / α) * I)`. -/
theorem rescaledExp_eq_one_iff {α : ℂ} (hα : α ≠ 0) (z : ℂ) :
    rescaledExp α z = 1 ↔
      ∃ n : ℤ, z = n * (2 * ((Real.pi : ℂ) / α) * Complex.I) := by
  unfold rescaledExp
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ hα
    calc α * z = n * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = α * (n * (2 * ((Real.pi : ℂ) / α) * Complex.I)) := by
        have : α * ((Real.pi : ℂ) / α) = (Real.pi : ℂ) := mul_div_cancel₀ _ hα
        linear_combination -(n : ℂ) * 2 * Complex.I * this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have : α * ((Real.pi : ℂ) / α) = (Real.pi : ℂ) := mul_div_cancel₀ _ hα
    linear_combination (n : ℂ) * 2 * Complex.I * this

/-- At `α = π / t` (`t ≠ 0`), `t` is an exact Euler half-period: `E_{π/t}(I * t) = -1`. -/
theorem rescaledExp_pi_div_half_period {t : ℂ} (ht : t ≠ 0) :
    rescaledExp ((Real.pi : ℂ) / t) (Complex.I * t) = -1 := by
  unfold rescaledExp
  have hmul : ((Real.pi : ℂ) / t) * (Complex.I * t) = (Real.pi : ℂ) * Complex.I := by
    calc ((Real.pi : ℂ) / t) * (Complex.I * t)
        = (((Real.pi : ℂ) / t) * t) * Complex.I := by ring
      _ = (Real.pi : ℂ) * Complex.I := by rw [div_mul_cancel₀ _ ht]
  rw [hmul, Complex.exp_pi_mul_I]

/-- At `α = π / t` (`t ≠ 0`), the cyclic kernel of `E_{π/t}` is `2 * t * I * ℤ`. -/
theorem rescaledExp_pi_div_eq_one_iff {t : ℂ} (ht : t ≠ 0) (z : ℂ) :
    rescaledExp ((Real.pi : ℂ) / t) z = 1 ↔
      ∃ n : ℤ, z = n * (2 * t * Complex.I) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : (Real.pi : ℂ) / t ≠ 0 := div_ne_zero hπ ht
  unfold rescaledExp
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ hα
    calc ((Real.pi : ℂ) / t) * z = n * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = ((Real.pi : ℂ) / t) * (n * (2 * t * Complex.I)) := by
        have : ((Real.pi : ℂ) / t) * t = (Real.pi : ℂ) := div_mul_cancel₀ _ ht
        linear_combination -(n : ℂ) * 2 * Complex.I * this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have : ((Real.pi : ℂ) / t) * t = (Real.pi : ℂ) := div_mul_cancel₀ _ ht
    linear_combination (n : ℂ) * 2 * Complex.I * this

/-! ## 2. Integral & Archimedean Geometric Identities Pinning `α = 1` and `t = π` -/

/-- Antiderivative of `x ↦ Real.sin (α * x)` for `α ≠ 0`. -/
theorem hasDerivAt_neg_cos_mul_div {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ => -Real.cos (α * u) / α) (Real.sin (α * x)) x := by
  have h1 : HasDerivAt (fun u : ℝ => α * u) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have h2 : HasDerivAt (fun u : ℝ => -Real.cos (α * u)) (-(-Real.sin (α * x) * α)) x :=
    HasDerivAt.neg h1.cos
  have h3 := h2.div_const α
  convert h3 using 1
  field_simp [hα]

/-- The half-period sine arch integral scales as `2 / α`:
`∫ x in (0 : ℝ)..(π / α), Real.sin (α * x) = 2 / α`. -/
theorem integral_sin_mul_half_period {α : ℝ} (hα : α ≠ 0) :
    (∫ x in (0 : ℝ)..(Real.pi / α), Real.sin (α * x)) = 2 / α := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / α),
      HasDerivAt (fun u : ℝ => -Real.cos (α * u) / α) (Real.sin (α * x)) x :=
    fun x _ => hasDerivAt_neg_cos_mul_div hα x
  have hint : IntervalIntegrable (fun x : ℝ => Real.sin (α * x)) MeasureTheory.volume
      0 (Real.pi / α) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [mul_zero, mul_div_cancel₀ _ hα, Real.cos_pi, Real.cos_zero]
  ring

/-- The half-period sine arch area equals `2` if and only if `α = 1`. -/
theorem integral_sin_mul_half_period_eq_two_iff {α : ℝ} (hα : α ≠ 0) :
    (∫ x in (0 : ℝ)..(Real.pi / α), Real.sin (α * x)) = 2 ↔ α = 1 := by
  rw [integral_sin_mul_half_period hα]
  constructor
  · intro h
    have h2 : (2 : ℝ) = 2 * α := (div_eq_iff hα).mp h
    linarith
  · rintro rfl
    norm_num

/-- Among all real half-periods `t ∈ (3, 4)` satisfying `exp(I * t) = -1`, `Real.pi` is the unique
solution in `(3, 4)`. -/
theorem eq_pi_of_exp_I_mul_eq_neg_one_of_mem_Ioo {t : ℝ} (ht3 : 3 < t) (ht4 : t < 4)
    (hexp : Complex.exp (Complex.I * (t : ℂ)) = -1) :
    t = Real.pi := by
  have hdiff : Complex.exp (((t - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have hsub : ((t - Real.pi : ℝ) : ℂ) * Complex.I =
        Complex.I * (t : ℂ) - (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.exp_sub, hexp, Complex.exp_pi_mul_I, div_self (by norm_num)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hdiff
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hcast : ((t - Real.pi : ℝ) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hI
    calc ((t - Real.pi : ℝ) : ℂ) * Complex.I
        = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hreal : t - Real.pi = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hcast
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by
    nlinarith
  have hn_lt : (n : ℝ) < 1 := by
    nlinarith
  have hn_gt_Z : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  have hn_lt_Z : n < (1 : ℤ) := by exact_mod_cast hn_lt
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hreal
  exact hreal

/-- **Archimedean + Derivative Pinning Theorem.**
If `E_α(I * t) = -1` for some `t ∈ (3, 4)` and `deriv (E_α) 0 = 1`, then `α = 1` and `t = π`. -/
theorem eq_one_and_eq_pi_of_rescaledExp_euler_of_deriv_zero {α : ℂ} {t : ℝ}
    (ht3 : 3 < t) (ht4 : t < 4)
    (heuler : rescaledExp α (Complex.I * (t : ℂ)) = -1)
    (hderiv : deriv (rescaledExp α) 0 = 1) :
    α = 1 ∧ t = Real.pi := by
  have hα : α = 1 := (deriv_rescaledExp_zero_eq_one_iff α).mp hderiv
  refine ⟨hα, ?_⟩
  rw [hα, rescaledExp_one] at heuler
  exact eq_pi_of_exp_I_mul_eq_neg_one_of_mem_Ioo ht3 ht4 heuler

/-! ## 3. Exact Tower Invariance Under `E_α` & Connection to `^4 π ∉ ℤ` -/

/-- **Tower Rescaling Invariance.**
For every nonzero complex factor `α ≠ 0` and every logarithm `ℓ : ℂ`, the height-`n` power tower
built with `E_α` at the rescaled logarithm `ℓ / α` is identical to the standard `Complex.exp`
tower at `ℓ`. -/
theorem towerWith_rescaledExp_div {α : ℂ} (hα : α ≠ 0) (ℓ : ℂ) (n : ℕ) :
    towerWith (rescaledExp α) (ℓ / α) n = towerWith Complex.exp ℓ n := by
  induction n with
  | zero => simp [towerWith]
  | succ n ih =>
    simp only [towerWith, rescaledExp]
    rw [ih]
    congr 1
    calc α * (towerWith Complex.exp ℓ n * (ℓ / α))
        = towerWith Complex.exp ℓ n * (α * (ℓ / α)) := by ring
      _ = towerWith Complex.exp ℓ n * ℓ := by rw [mul_div_cancel₀ _ hα]

/-- Real tetration of `t > 0` equals the `E_α`-tower at the rescaled logarithm `(log t) / α`. -/
theorem towerWith_rescaledExp_real {α : ℂ} (hα : α ≠ 0) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    towerWith (rescaledExp α) ((Real.log t : ℂ) / α) n =
      (PiTower.FrozenRound4.tetration t n : ℂ) := by
  rw [towerWith_rescaledExp_div hα, towerWith_exp_log t ht n]

/-- At the rescaled logarithm `(log t) / α`, `E_α` maps the logarithm back to the base `t`. -/
theorem rescaledExp_log_div {α : ℂ} (hα : α ≠ 0) {t : ℝ} (ht : 0 < t) :
    rescaledExp α ((Real.log t : ℂ) / α) = (t : ℂ) := by
  unfold rescaledExp
  rw [mul_div_cancel₀ _ hα, ← Complex.ofReal_exp, Real.exp_log ht]

/-- **Lens L8 Holomorphic Super-Root Decoy Package.**
For every real `t > 0` (in particular any fourth super-root `t_N` with `tetration t_N 4 = N`),
setting `α = π / t` and `ℓ_α = (log t) / α` produces an entire exponential homomorphism `E_α` on
`ℂ` such that:
1. `E_α` is entire (`Differentiable ℂ E_α`) and `E_α(z + w) = E_α z * E_α w`;
2. `E_α(I * t) = -1` and `ker E_α = 2 * t * I * ℤ`;
3. `E_α(ℓ_α) = t` and `^n_{E_α}(t) = tetration t n` for all `n` (so `^4_{E_α}(t_N) = N`);
4. `deriv E_α 0 = 1 ↔ t = Real.pi`. -/
theorem l8_holomorphic_rescaling_decoy_package {t : ℝ} (ht : 0 < t) :
    let α : ℂ := (Real.pi : ℂ) / (t : ℂ)
    let ℓ_α : ℂ := (Real.log t : ℂ) / α
    Differentiable ℂ (rescaledExp α) ∧
    (∀ z w : ℂ, rescaledExp α (z + w) = rescaledExp α z * rescaledExp α w) ∧
    rescaledExp α (Complex.I * (t : ℂ)) = -1 ∧
    (∀ z : ℂ, rescaledExp α z = 1 ↔ ∃ k : ℤ, z = k * (2 * (t : ℂ) * Complex.I)) ∧
    rescaledExp α ℓ_α = (t : ℂ) ∧
    (∀ n : ℕ, towerWith (rescaledExp α) ℓ_α n = (PiTower.FrozenRound4.tetration t n : ℂ)) ∧
    (deriv (rescaledExp α) 0 = 1 ↔ t = Real.pi) := by
  intro α ℓ_α
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : α ≠ 0 := div_ne_zero hπC htC
  refine ⟨rescaledExp_entire α, rescaledExp_add α, rescaledExp_pi_div_half_period htC,
    rescaledExp_pi_div_eq_one_iff htC, rescaledExp_log_div hα ht,
    towerWith_rescaledExp_real hα ht, ?_⟩
  rw [deriv_rescaledExp_zero_eq_one_iff]
  change (Real.pi : ℂ) / (t : ℂ) = 1 ↔ t = Real.pi
  rw [div_eq_one_iff_eq htC]
  exact ⟨fun h => by exact_mod_cast h.symm, fun h => by exact_mod_cast h.symm⟩

/-- **Obstacle Theorem (`E_α`-Invariant Predicates Cannot Separate `π` from `t_N`).**
Suppose `P : (ℂ → ℂ) → ℝ → ℂ → Prop` is any complex-analytic predicate on triples `(E, b, ℓ)` that holds
for every entire homomorphism `E_α` (`α = π / b`, `b > 0`) at its Euler half-period `b` and
rescaled logarithm `ℓ_α = (log b) / α`. If `P` excludes `towerWith E ℓ 4 = N` for some integer `N`,
then `P` must also exclude `tetration b 4 = N` for every real `b > 0` (contradicting the existence
of the real fourth super-root `t_N`). Hence any valid proof of `^4 π ≠ N` via `P` must use a
hypothesis that fails for `E_{π/t_N}`—equivalently, a hypothesis that pins `deriv E 0 = 1`. -/
theorem rescaledExp_invariant_predicate_transfers_to_superroot
    (P : (ℂ → ℂ) → ℝ → ℂ → Prop)
    (hP_inv : ∀ b : ℝ, 0 < b →
      P (rescaledExp ((Real.pi : ℂ) / (b : ℂ))) b
        ((Real.log b : ℂ) / ((Real.pi : ℂ) / (b : ℂ))))
    (hP_excl : ∀ (E : ℂ → ℂ) (b : ℝ) (ℓ : ℂ) (N : ℤ),
      P E b ℓ → towerWith E ℓ 4 ≠ (N : ℂ))
    {b : ℝ} (hb : 0 < b) (N : ℤ) :
    PiTower.FrozenRound4.tetration b 4 ≠ (N : ℝ) := by
  intro htet
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : (Real.pi : ℂ) / (b : ℂ) ≠ 0 := div_ne_zero hπC hbC
  have h1 := hP_excl (rescaledExp ((Real.pi : ℂ) / (b : ℂ))) b
    ((Real.log b : ℂ) / ((Real.pi : ℂ) / (b : ℂ))) N (hP_inv b hb)
  rw [towerWith_rescaledExp_real hα hb 4, htet] at h1
  exact h1 (by push_cast; rfl)

/-- **Derivative-Pinned Reduction to `T_R4_4d` (`¬ ∃ N : ℤ, tetration Real.pi 4 = N`).**
If for the holomorphic family `E_α`, the combination of Euler half-period `E_α(I * b) = -1`
(`3 < b < 4`), logarithm `E_α(ℓ) = b`, and derivative normalization `deriv E_α 0 = 1`
excludes `towerWith E_α ℓ 4 = N` for all `N : ℤ`, then `T_R4_4d` (`¬ ∃ N : ℤ, tetration Real.pi 4 = N`)
holds unconditionally. -/
theorem deriv_pinned_rescaledExp_implies_not_exists_int_tet4_pi
    (h_pin : ∀ (α : ℂ) (b : ℝ) (ℓ : ℂ) (N : ℤ),
      3 < b → b < 4 →
      rescaledExp α (Complex.I * (b : ℂ)) = -1 →
      rescaledExp α ℓ = (b : ℂ) →
      deriv (rescaledExp α) 0 = 1 →
      towerWith (rescaledExp α) ℓ 4 ≠ (N : ℂ)) :
    T_R4_4d := by
  rintro ⟨N, hN⟩
  have h1 := h_pin 1 Real.pi (Real.log Real.pi : ℂ) N
    Real.pi_gt_three Real.pi_lt_four
    (by rw [rescaledExp_one, mul_comm, Complex.exp_pi_mul_I])
    (by rw [rescaledExp_one, exp_log_pi_complex])
    (by rw [deriv_rescaledExp_zero])
  rw [rescaledExp_one, towerWith_exp_log Real.pi Real.pi_pos 4, hN] at h1
  exact h1 (by push_cast; rfl)

end PiTower.Staging.W1A3DerivPinning
