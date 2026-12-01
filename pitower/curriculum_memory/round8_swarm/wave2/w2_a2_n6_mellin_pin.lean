import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.MoonshotZeroDefectAnalyticRigidity
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.FrozenRound4

/-!
# Round 8 Wave 2 (`w2_a2_n6_mellin_pin`): Two-Moment Mellin-Gaussian Scale Pinning (N6 Recombination of W1-A3 + W1-A4)

Track A (`tet4_pi`), Niche `N6_recombination` combining:
- **W1-A3 (`w1_a3_exp_deriv_pinning.lean`):** Holomorphic rescaling `E_α(z) = exp(α z)` at
  `α = π / t_N`, which satisfies `E_α(i * t_N) = -1` and transports the height-4 tower
  `^4_{E_α}(t_N) = ^4 t_N = N`, failing only derivative normalization `deriv E_α 0 = α = 1`.
- **W1-A4 (`w1_a4_integral_residue_probe.py`):** Numerical discovery that single-moment
  Gaussian/Mellin reflection `M_α(1/2)^2 = b` (equivalently
  `(2 * ∫ t in Ioi 0, exp(-α * t^2))^2 = b`) is **scale-blind** to the holomorphic super-root decoy
  `(b, α) = (t_N, π / t_N)` because `M_α(1/2)^2 = π / α = t_N = b` holds identically for every
  `t_N > 0`, whereas pairing two distinct Mellin moments
  `M_α(1/2)^2 = b ∧ M_α(1) = 1` uniquely pins `(α, b) = (1, π)` and breaks the `(t_N, π / t_N)`
  scaling symmetry.

## Main Formalized Results (zero `sorry`)
1. `mellinExp` & `mellinExp_eq_one_div_rpow_mul_Gamma`: Exact evaluation of the rescaled Mellin
   transform `M_α(s) = ∫ t in Ioi 0, t^(s-1) * exp(-α * t) = (1 / α)^s * Γ(s)` for `0 < α, 0 < s`.
2. `mellinExp_one` & `gaussian_sq_eq_pi_div`:
   - `∫ t in Ioi (0 : ℝ), Real.exp (-α * t) = 1 / α` (`M_α(1) = 1 / α`);
   - `(2 * ∫ t in Ioi (0 : ℝ), Real.exp (-α * t^2))^2 = Real.pi / α` (`M_α(1/2)^2 = π / α`).
3. `single_moment_mellin_scale_blind_at_superroot`: At `(b, α) = (t_N, π / t_N)` for any fourth
   super-root `t_N = superRoot4 N` (`N ≥ 2`), the single-moment Gaussian-Mellin relation
   `(2 * ∫ t in Ioi 0, exp(-(π / t_N) * t^2))^2 = t_N` holds identically alongside
   `E_α(i * t_N) = -1` and `^4 t_N = N`.
4. `two_moment_mellin_pins_pi_and_one`: For `0 < α` and `0 < b`,
   `(2 * ∫ t in Ioi 0, exp(-α * t^2))^2 = b ∧ (∫ t in Ioi 0, exp(-α * t)) = 1 ↔ α = 1 ∧ b = Real.pi`.
-/

namespace PiTower.Staging.W2A2MellinPin

open Complex MeasureTheory Set
open PiTower.MoonshotZeroDefectAnalyticRigidity
open PiTower.MoonshotSuperRootDichotomyAndBounds
open PiTower.FrozenRound4

/-! ## 1. Rescaled Exponential `E_α` & Rescaled Mellin Transform `M_α(s)` -/

/-- The isotropic holomorphic rescaled exponential `E_α(z) = Complex.exp (α * z)` from W1-A3. -/
noncomputable def rescaledExp (α : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (α * z)

@[simp]
theorem rescaledExp_one : rescaledExp 1 = Complex.exp := by
  funext z
  simp [rescaledExp]

@[simp]
theorem rescaledExp_zero_apply (α : ℂ) : rescaledExp α 0 = 1 := by
  simp [rescaledExp]

/-- Exact derivative of `E_α` at any `z : ℂ`: `HasDerivAt (E_α) (α * E_α z) z`. -/
theorem hasDerivAt_rescaledExp (α z : ℂ) :
    HasDerivAt (rescaledExp α) (α * rescaledExp α z) z := by
  unfold rescaledExp
  have h1 : HasDerivAt (fun w : ℂ => α * w) α z := by
    simpa using (hasDerivAt_id z).const_mul α
  simpa [mul_comm] using h1.cexp

/-- Derivative of `E_α` at `0`: `deriv (E_α) 0 = α`. -/
@[simp]
theorem deriv_rescaledExp_zero (α : ℂ) :
    deriv (rescaledExp α) 0 = α := by
  have h := (hasDerivAt_rescaledExp α 0).deriv
  simpa [rescaledExp_zero_apply] using h

/-- At `α = π / t` (`t ≠ 0`), `t` is an exact Euler half-period of `E_α`: `E_{π/t}(I * t) = -1`. -/
theorem rescaledExp_pi_div_half_period {t : ℂ} (ht : t ≠ 0) :
    rescaledExp ((Real.pi : ℂ) / t) (Complex.I * t) = -1 := by
  unfold rescaledExp
  have hmul : ((Real.pi : ℂ) / t) * (Complex.I * t) = (Real.pi : ℂ) * Complex.I := by
    calc ((Real.pi : ℂ) / t) * (Complex.I * t)
        = (((Real.pi : ℂ) / t) * t) * Complex.I := by ring
      _ = (Real.pi : ℂ) * Complex.I := by rw [div_mul_cancel₀ _ ht]
  rw [hmul, Complex.exp_pi_mul_I]

/-- Tower rescaling invariance under `E_α`: for `α ≠ 0`, the height-`n` power tower built with `E_α`
at the rescaled logarithm `ℓ / α` agrees with the standard `Complex.exp` tower at `ℓ`. -/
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

/-- The Mellin transform of the rescaled real exponential `t ↦ exp(-α * t)` on `(0, ∞)`:
`M_α(s) = ∫ t in Ioi 0, t ^ (s - 1) * exp(-α * t)`. -/
noncomputable def mellinExp (α : ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-α * t)

/-- Closed-form evaluation of `mellinExp α s` for `0 < α` and `0 < s`:
`M_α(s) = (1 / α) ^ s * Γ(s)`. -/
theorem mellinExp_eq_one_div_rpow_mul_Gamma {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    mellinExp α s = (1 / α) ^ s * Real.Gamma s := by
  unfold mellinExp
  simp_rw [neg_mul]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hs hα

/-! ## 2. Exact First and Half-Integer Mellin-Gaussian Moments for `0 < α` -/

/-- At `s = 1`, `mellinExp α 1` simplifies to the Laplace/exponential integral
`∫ t in Ioi 0, exp(-α * t)`. -/
theorem mellinExp_one_eq_integral (α : ℝ) :
    mellinExp α 1 = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) := by
  unfold mellinExp
  simp only [sub_self, Real.rpow_zero, one_mul]

/-- Evaluation of `mellinExp α 1` for `0 < α`: `M_α(1) = 1 / α`. -/
theorem mellinExp_apply_one {α : ℝ} (hα : 0 < α) :
    mellinExp α 1 = 1 / α := by
  rw [mellinExp_eq_one_div_rpow_mul_Gamma hα zero_lt_one, Real.rpow_one, Real.Gamma_one, mul_one]

/-- **First Mellin Moment (`mellinExp_one`).**
For `0 < α`, `∫ t in Ioi 0, exp(-α * t) = 1 / α`. -/
theorem mellinExp_one {α : ℝ} (hα : 0 < α) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t)) = 1 / α := by
  rw [← mellinExp_one_eq_integral, mellinExp_apply_one hα]

/-- Twice the half-line Gaussian integral `2 * ∫ t in Ioi 0, exp(-α * t^2)` equals `√(π / α)`. -/
theorem two_mul_gaussian_Ioi (α : ℝ) :
    2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) = Real.sqrt (Real.pi / α) := by
  rw [integral_gaussian_Ioi, mul_div_cancel₀ _ two_ne_zero]

/-- **Squared Gaussian Half-Line Integral (`gaussian_sq_eq_pi_div`).**
For `0 < α`, `(2 * ∫ t in Ioi 0, exp(-α * t^2))^2 = π / α`. -/
theorem gaussian_sq_eq_pi_div {α : ℝ} (hα : 0 < α) :
    (2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) ^ 2 = Real.pi / α := by
  rw [two_mul_gaussian_Ioi, Real.sq_sqrt (div_pos Real.pi_pos hα).le]

/-- Evaluation of `mellinExp α (1 / 2)` for `0 < α`: `M_α(1/2) = √(π / α)`. -/
theorem mellinExp_one_half {α : ℝ} (hα : 0 < α) :
    mellinExp α (1 / 2) = Real.sqrt (Real.pi / α) := by
  rw [mellinExp_eq_one_div_rpow_mul_Gamma hα (by norm_num : (0 : ℝ) < 1 / 2),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Equivalence between `M_α(1/2)` and twice the half-line Gaussian integral for `0 < α`. -/
theorem mellinExp_one_half_eq_two_mul_gaussian {α : ℝ} (hα : 0 < α) :
    mellinExp α (1 / 2) = 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2) := by
  rw [mellinExp_one_half hα, two_mul_gaussian_Ioi]

/-- Squared half-moment Mellin identity: for `0 < α`, `M_α(1/2)^2 = π / α`. -/
theorem mellinExp_one_half_sq_eq_pi_div {α : ℝ} (hα : 0 < α) :
    (mellinExp α (1 / 2)) ^ 2 = Real.pi / α := by
  rw [mellinExp_one_half hα, Real.sq_sqrt (div_pos Real.pi_pos hα).le]

/-- Homogeneous Mellin ratio `M_α(1/2)^2 / M_α(1) = π` is completely independent of `α > 0`. -/
theorem mellinExp_one_half_sq_div_mellinExp_one {α : ℝ} (hα : 0 < α) :
    (mellinExp α (1 / 2)) ^ 2 / mellinExp α 1 = Real.pi := by
  rw [mellinExp_one_half_sq_eq_pi_div hα, mellinExp_apply_one hα,
    div_div_div_cancel_right₀ hα.ne', div_one]

/-! ## 3. Scale-Blindness of the Single-Moment Gaussian-Mellin Reflection at `(t_N, π / t_N)` -/

/-- For every `t > 0`, at the rescaled parameter `α = π / t`, the single-moment Gaussian-Mellin
square `(2 * ∫ u in Ioi 0, exp(-(π / t) * u^2))^2` equals `t` identically. -/
theorem single_moment_gaussian_scale_blind_of_pos {t : ℝ} (ht : 0 < t) :
    (2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / t) * u ^ 2)) ^ 2 = t := by
  have hα : 0 < Real.pi / t := div_pos Real.pi_pos ht
  rw [gaussian_sq_eq_pi_div hα, div_div_cancel₀ Real.pi_ne_zero]

/-- For every `t > 0`, at `α = π / t`, `M_{π/t}(1/2)^2 = t` holds identically. -/
theorem single_moment_mellinExp_scale_blind_of_pos {t : ℝ} (ht : 0 < t) :
    (mellinExp (Real.pi / t) (1 / 2)) ^ 2 = t := by
  rw [mellinExp_one_half_eq_two_mul_gaussian (div_pos Real.pi_pos ht),
    single_moment_gaussian_scale_blind_of_pos ht]

/-- **Scale-Blindness Theorem (`single_moment_mellin_scale_blind_at_superroot`).**
At `(b, α) = (t_N, π / t_N)` for the fourth super-root `t_N = superRoot4 N` of any integer `N ≥ 2`
(and more generally any `t_N > 0`), the single-moment Gaussian-Mellin reflection identity
`(2 * ∫ t in Ioi 0, exp(-(π / t_N) * t^2))^2 = t_N` (equivalently `M_α(1/2)^2 = t_N`) holds
identically alongside Euler's half-period identity `E_α(i * t_N) = -1` and the height-4 tower
equation `^4 t_N = N` (`^4_{E_α} t_N = N`). -/
theorem single_moment_mellin_scale_blind_at_superroot {N : ℤ} (hN : 2 ≤ N) :
    let t_N : ℝ := superRoot4 (N : ℝ)
    let α : ℝ := Real.pi / t_N
    0 < t_N ∧
    (2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) ^ 2 = t_N ∧
    (mellinExp α (1 / 2)) ^ 2 = t_N ∧
    rescaledExp (α : ℂ) (Complex.I * (t_N : ℂ)) = -1 ∧
    PiTower.FrozenRound4.tetration t_N 4 = (N : ℝ) ∧
    towerWith (rescaledExp (α : ℂ)) ((Real.log t_N : ℂ) / (α : ℂ)) 4 = (N : ℂ) := by
  intro t_N α
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  obtain ⟨ht1, htet⟩ := superRoot4_spec hN1
  have ht_pos : 0 < t_N := lt_trans zero_lt_one ht1
  have htC : (t_N : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hαC_eq : (α : ℂ) = (Real.pi : ℂ) / (t_N : ℂ) := by
    dsimp [α]
    push_cast
    rfl
  have hαC_ne : (α : ℂ) ≠ 0 := by
    rw [hαC_eq]
    exact div_ne_zero hπC htC
  have htet_r4 : PiTower.FrozenRound4.tetration t_N 4 = (N : ℝ) := by
    rw [tetration_r4_eq_defs]
    exact htet
  refine ⟨ht_pos,
    single_moment_gaussian_scale_blind_of_pos ht_pos,
    single_moment_mellinExp_scale_blind_of_pos ht_pos,
    ?_,
    htet_r4,
    ?_⟩
  · rw [hαC_eq]
    exact rescaledExp_pi_div_half_period htC
  · rw [towerWith_rescaledExp_real hαC_ne ht_pos 4, htet_r4]
    norm_cast

/-! ## 4. Two-Moment Mellin Pinning Theorem & Super-Root Decoy Rejection -/

/-- **Two-Moment Pinning Theorem (`two_moment_mellin_pins_pi_and_one`).**
For `0 < α` and `0 < b`, pairing the half-moment Gaussian-Mellin square
`(2 * ∫ t in Ioi 0, exp(-α * t^2))^2 = b` with the first Mellin moment
`(∫ t in Ioi 0, exp(-α * t)) = 1` uniquely pins `α = 1` and `b = Real.pi`. -/
theorem two_moment_mellin_pins_pi_and_one {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ((2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) ^ 2 = b ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t)) = 1) ↔
    α = 1 ∧ b = Real.pi := by
  have _ := hb
  rw [gaussian_sq_eq_pi_div hα, mellinExp_one hα]
  constructor
  · rintro ⟨hb_eq, hα_eq⟩
    have hα1 : α = 1 := ((div_eq_one_iff_eq hα.ne').mp hα_eq).symm
    refine ⟨hα1, ?_⟩
    rw [← hb_eq, hα1, div_one]
  · rintro ⟨rfl, rfl⟩
    simp

/-- Equivalent two-moment pinning theorem phrased directly in terms of `mellinExp α (1/2)`
and `mellinExp α 1`. -/
theorem two_moment_mellinExp_pins_pi_and_one {α b : ℝ} (hα : 0 < α) (hb : 0 < b) :
    ((mellinExp α (1 / 2)) ^ 2 = b ∧ mellinExp α 1 = 1) ↔
    α = 1 ∧ b = Real.pi := by
  rw [mellinExp_one_half_eq_two_mul_gaussian hα, mellinExp_one_eq_integral]
  exact two_moment_mellin_pins_pi_and_one hα hb

/-- Bridge between W1-A4's first Mellin moment `∫ t in Ioi 0, exp(-α * t) = 1` and W1-A3's
derivative normalization `deriv (rescaledExp α) 0 = 1` for `0 < α`. -/
theorem mellinExp_one_eq_one_iff_deriv_rescaledExp_zero {α : ℝ} (hα : 0 < α) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t)) = 1 ↔
      deriv (rescaledExp (α : ℂ)) 0 = 1 := by
  rw [mellinExp_one hα, deriv_rescaledExp_zero, div_eq_one_iff_eq hα.ne', eq_comm]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- At the holomorphic rescaling locus `(b, α) = (t, π / t)` (`t > 0`), the two-moment Mellin
system holds if and only if `t = Real.pi`. -/
theorem two_moment_mellin_at_rescaled_decoy_iff_eq_pi {t : ℝ} (ht : 0 < t) :
    ((2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / t) * u ^ 2)) ^ 2 = t ∧
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(Real.pi / t) * u)) = 1) ↔
    t = Real.pi := by
  have hα : 0 < Real.pi / t := div_pos Real.pi_pos ht
  rw [two_moment_mellin_pins_pi_and_one hα ht]
  constructor
  · rintro ⟨_, h2⟩
    exact h2
  · rintro rfl
    exact ⟨div_self Real.pi_ne_zero, rfl⟩

/-- **O3 Concrete Decoy Rejection at `t_2 = superRoot4 2`.**
At `(b, α) = (superRoot4 2, π / superRoot4 2)`, the single-moment Gaussian-Mellin equation
`(2 * ∫ t in Ioi 0, exp(-α * t^2))^2 = b` is satisfied, whereas the two-moment Mellin system is
refuted because `superRoot4 2 < 2 < 3 < π`. -/
theorem o3_superRoot4_two_survives_single_moment_but_fails_two_moment :
    let t₂ : ℝ := superRoot4 2
    let α : ℝ := Real.pi / t₂
    (2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) ^ 2 = t₂ ∧
    ¬ ((2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) ^ 2 = t₂ ∧
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t)) = 1) := by
  intro t₂ α
  obtain ⟨ht1, _⟩ := superRoot4_spec (y := 2) (by norm_num)
  have ht_pos : 0 < t₂ := lt_trans zero_lt_one ht1
  refine ⟨single_moment_gaussian_scale_blind_of_pos ht_pos, ?_⟩
  rw [two_moment_mellin_at_rescaled_decoy_iff_eq_pi ht_pos]
  obtain ⟨_, hhi⟩ := superRoot4_two_bounds
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  linarith

/-- **Two-Moment Mellin Reduction to `T_R4_4d` (`¬ ∃ N : ℤ, tetration Real.pi 4 = N`).**
If every pair `(α, b)` (`0 < α`, `0 < b`) satisfying the two-moment Mellin system
`(2 * ∫ t in Ioi 0, exp(-α * t^2))^2 = b ∧ (∫ t in Ioi 0, exp(-α * t)) = 1` excludes
`towerWith (rescaledExp α) ((log b) / α) 4 = N` for all `N : ℤ`, then `T_R4_4d` holds. -/
theorem two_moment_mellin_pinned_tower_implies_T_R4_4d
    (h_mellin_excl : ∀ (α b : ℝ) (N : ℤ),
      0 < α → 0 < b →
      (2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t ^ 2)) ^ 2 = b →
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t)) = 1 →
      towerWith (rescaledExp (α : ℂ)) ((Real.log b : ℂ) / (α : ℂ)) 4 ≠ (N : ℂ)) :
    T_R4_4d := by
  rintro ⟨N, hN⟩
  have h_pin : (2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℝ) * t ^ 2)) ^ 2 = Real.pi ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℝ) * t)) = 1 :=
    (two_moment_mellin_pins_pi_and_one zero_lt_one Real.pi_pos).mpr ⟨rfl, rfl⟩
  have h1 := h_mellin_excl 1 Real.pi N zero_lt_one Real.pi_pos h_pin.1 h_pin.2
  rw [Complex.ofReal_one, div_one, rescaledExp_one, towerWith_exp_log Real.pi Real.pi_pos 4, hN] at h1
  exact h1 (by push_cast; rfl)

end PiTower.Staging.W2A2MellinPin
