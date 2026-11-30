import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.Defs
import PiTower.Verified.ConditionalReductions
import PiTower.Verified.MinimalHypotheses

namespace PiTower.Staging.W1A6Equivalences

open scoped Cardinal

/-!
# Round 8 Wave 1: Equivalence & Backward-Reduction Bridges (`w1_a6_flash_equivalences`)

This module builds clean, zero-sorry, kernel-checked bidirectional equivalences (`↔`)
and backward-reduction bridges (`→`) for the primary Moonshot target:
  `¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`

Target Forms:
1. **Form F2 (Kernel / Complex Exponential):**
   `Complex.exp (2 * Real.pi * Complex.I * (PiTower.tetration Real.pi 4 : ℂ)) ≠ 1 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`
2. **Form F4 (Logarithmic Form):**
   `(∀ N : ℕ, 2 ≤ N → PiTower.tetration Real.pi 3 * Real.log Real.pi ≠ Real.log (N : ℝ)) ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`
3. **Form F5 (Fractional Part):**
   `Int.fract (PiTower.tetration Real.pi 4) ≠ 0 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`
4. **Form F3 (Trigonometric Sine):**
   `Real.sin (Real.pi * PiTower.tetration Real.pi 4) ≠ 0 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`
5. **Form F6 (Strict Floor Bound):**
   `(Int.floor (PiTower.tetration Real.pi 4) : ℝ) < PiTower.tetration Real.pi 4 ↔ ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)`
6. **Backward Reduction Bridges:**
   - From Sine non-vanishing
   - From Transcendence
   - From Irrationality
   - From `^3 π` rationality exclusion
-/

/-! ## Form F5: Fractional Part Equivalence -/

/-- Form F5 Equivalence: `PiTower.tetration Real.pi 4` is non-integer if and only if
its fractional part `Int.fract` is non-zero. -/
theorem form_F5_fract_iff :
    Int.fract (PiTower.tetration Real.pi 4) ≠ 0 ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rw [ne_eq, Int.fract_eq_zero_iff, Set.mem_range]
  constructor
  · rintro h ⟨N, hN⟩
    exact h ⟨N, hN.symm⟩
  · rintro h ⟨N, hN⟩
    exact h ⟨N, hN.symm⟩

/-! ## Form F6: Strict Floor Bound Equivalence -/

/-- Form F6 Equivalence: `PiTower.tetration Real.pi 4` is non-integer if and only if
its floor is strictly less than itself. -/
theorem form_F6_floor_lt_iff :
    (Int.floor (PiTower.tetration Real.pi 4) : ℝ) < PiTower.tetration Real.pi 4 ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rw [← form_F5_fract_iff]
  have h_sub : 0 < PiTower.tetration Real.pi 4 - (Int.floor (PiTower.tetration Real.pi 4) : ℝ) ↔
      (Int.floor (PiTower.tetration Real.pi 4) : ℝ) < PiTower.tetration Real.pi 4 := sub_pos
  rw [← h_sub]
  change 0 < Int.fract (PiTower.tetration Real.pi 4) ↔ Int.fract (PiTower.tetration Real.pi 4) ≠ 0
  have hnonneg := Int.fract_nonneg (PiTower.tetration Real.pi 4)
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hnonneg h.symm⟩

/-! ## Form F4: Logarithmic Equivalence -/

/-- Form F4 Equivalence: `PiTower.tetration Real.pi 4` is non-integer if and only if
`(^3 π) * log π` avoids the logarithm of every natural number `N ≥ 2`. -/
theorem form_F4_logarithm_iff :
    (∀ N : ℕ, 2 ≤ N → PiTower.tetration Real.pi 3 * Real.log Real.pi ≠ Real.log (N : ℝ)) ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  constructor
  · intro h ⟨N, hN⟩
    have hN_gt3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
    have hN_nonneg : 0 ≤ N := by omega
    let n : ℕ := N.toNat
    have hn_eq : (n : ℤ) = N := Int.toNat_of_nonneg hN_nonneg
    have hn_ge2 : 2 ≤ n := by
      have : (3 : ℤ) < (n : ℤ) := by rwa [hn_eq]
      omega
    have hn_cast : (N : ℝ) = (n : ℝ) := by
      exact_mod_cast hn_eq.symm
    have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
      (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
    rw [hn_cast] at hlog
    exact h n hn_ge2 hlog
  · intro hnot N hN2 hlog
    apply hnot
    let N_int : ℤ := (N : ℤ)
    have hN_ge1 : 1 ≤ N_int := by omega
    have hN_cast : (N_int : ℝ) = (N : ℝ) := by simp [N_int]
    have hlog' : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N_int : ℝ) := by
      rw [hN_cast, hlog]
    have htet4 : PiTower.tetration Real.pi 4 = (N_int : ℝ) :=
      (PiTower.tet4_pi_eq_int_iff_log N_int hN_ge1).mpr hlog'
    exact ⟨N_int, htet4⟩

/-! ## Form F3: Trigonometric Sine Equivalence -/

/-- Form F3 Equivalence: `PiTower.tetration Real.pi 4` is non-integer if and only if
`sin (π * ^4 π) ≠ 0`. -/
theorem form_F3_sin_pi_mul_iff :
    Real.sin (Real.pi * PiTower.tetration Real.pi 4) ≠ 0 ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rw [ne_eq, Real.sin_eq_zero_iff]
  constructor
  · rintro h ⟨N, hN⟩
    apply h
    refine ⟨N, ?_⟩
    rw [hN, mul_comm]
  · rintro h ⟨n, hn⟩
    apply h
    refine ⟨n, ?_⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : Real.pi * (n : ℝ) = Real.pi * PiTower.tetration Real.pi 4 := by
      calc Real.pi * (n : ℝ) = (n : ℝ) * Real.pi := mul_comm _ _
        _ = Real.pi * PiTower.tetration Real.pi 4 := hn
    exact (mul_right_inj' hpi).mp (by rw [← hn, mul_comm])

/-- Backward reduction: non-vanishing of `sin (π * ^4 π)` implies non-integrality. -/
theorem not_exists_int_tet4_of_sin_pi_mul_ne_zero
    (h : Real.sin (Real.pi * PiTower.tetration Real.pi 4) ≠ 0) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  form_F3_sin_pi_mul_iff.mp h

/-! ## Form F2: Kernel (Complex Exponential) Equivalence -/

/-- Helper: `2 * π * I ≠ 0` in `ℂ`. -/
private theorem two_pi_I_ne_zero' : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ≠ 0 := by norm_num
  have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [mul_eq_zero, h1, h2, h3, false_or] at h

/-- Form F2 Equivalence: `PiTower.tetration Real.pi 4` is non-integer if and only if
`exp (2 * π * I * ^4 π) ≠ 1`. -/
theorem form_F2_kernel_iff :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)) ≠ 1 ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rw [ne_eq, Complex.exp_eq_one_iff]
  constructor
  · rintro h ⟨N, hN⟩
    apply h
    refine ⟨N, ?_⟩
    rw [hN]
    push_cast
    ring
  · rintro h ⟨n, hn⟩
    apply h
    refine ⟨n, ?_⟩
    have hid : 2 * (Real.pi : ℂ) * Complex.I * ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) =
        ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hid] at hn
    have hcancel := mul_right_cancel₀ two_pi_I_ne_zero' hn
    have hcast : ((PiTower.tetration Real.pi 4 : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      push_cast at hcancel ⊢
      exact hcancel
    exact Complex.ofReal_inj.mp hcast

/-! ## Additional Backward Reductions -/

/-- Backward reduction: Transcendence over `ℚ` implies non-integrality. -/
theorem not_exists_int_tet4_of_transcendental
    (h : Transcendental ℚ (PiTower.tetration Real.pi 4)) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply h
  rw [hN]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- Backward reduction: Irrationality implies non-integrality. -/
theorem not_exists_int_tet4_of_irrational
    (h : Irrational (PiTower.tetration Real.pi 4)) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨N, hN⟩
  apply h
  refine ⟨(N : ℚ), ?_⟩
  rw [Rat.cast_intCast, ← hN]

/-- Backward reduction from Rung 4: rationality of `^3 π` would contradict integrality
of `^4 π` (via `tet4_int_implies_irrational_tet3`). -/
theorem not_exists_int_tet4_of_not_irrational_tet3
    (h : ¬ Irrational (PiTower.tetration Real.pi 3)) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  intro h_int
  exact h (PiTower.tet4_int_implies_irrational_tet3 h_int)

/-- Universal quantifier equivalence: `¬ ∃ N : ℤ, P N ↔ ∀ N : ℤ, ¬ P N`. -/
theorem form_F1_universal_not_eq_iff :
    (∀ N : ℤ, PiTower.tetration Real.pi 4 ≠ (N : ℝ)) ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  constructor
  · intro h ⟨N, hN⟩
    exact h N hN
  · intro h N hN
    exact h ⟨N, hN⟩

end PiTower.Staging.W1A6Equivalences
