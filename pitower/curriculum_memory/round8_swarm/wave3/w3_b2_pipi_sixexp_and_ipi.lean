import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.RealSuperRootBarrier
import PiTower.Verified.SixExponentials
import PiTower.Verified.Tet2Tet3NonInt

/-!
# Round 8 Wave 3 (`w3_b2_pipi_sixexp_and_ipi`): Six Exponentials, Four Exponentials, Pure `trdeg ≥ 2`, and Exact `i * π` Necessity for `π^π`

Track B (`pi_pow_pi_irrational`), Niche `N1_backward_reduction`.

## Summary of Formalized Results (`PiTower.Staging.W3B2PiPiSixExp`)

1. **Unconditional Six Exponentials 4-Element Transcendence & Euler Hybrid (Section 1):**
   - Defines the integer-shift family `piPowPiShift (m : ℤ) : ℝ := Real.pi ^ (Real.pi ^ m)`.
   - Evaluates `PiTower.SixExponentials.t1_4a` on `![1, π, π^2] × ![π^m log π, π^(m+1) log π]`,
     whose six exponentials collapse to `{piPowPiShift m, piPowPiShift (m+1), piPowPiShift (m+2),
     piPowPiShift (m+3)}`.
   - Proves `exists_transcendental_piPowPi_quadruple` unconditionally for all `m : ℤ`, characterizes
     exact avoidance of `π = piPowPiShift 0` (`1 ≤ m ∨ m ≤ -4`, vs. O3 containment for `-3 ≤ m ≤ 0`),
     and deduces `exists_transcendental_piPowPi_one_to_four` for `{π^π, π^(π^2), π^(π^3), π^(π^4)}`.
   - Evaluates the complex-Euler `3 × 2` hybrid `{1, π, π^2} × {i π, π log π}` (whose `(0, 0)` entry
     is `-1 ∈ ℚ`) to prove `exists_transcendental_piPowPi_euler_quintuple` unconditionally for
     `{π^π, π^(π^2), π^(π^3), exp(i π^2), exp(i π^3)}` together with its real-cosine form.

2. **Four Exponentials 3-Element Reductions (Section 2):**
   - Proves `fourExp_implies_transcendental_piPowPiShift_triple` uniformly for all `m : ℤ` and
     `fourExp_implies_transcendental_piPowPi_triple` (`m = 1`): under `FourExponentialsConjecture`,
     at least one of `{π^π, π^(π^2), π^(π^3)}` is transcendental over `ℚ`.
   - Proves `fourExp_implies_transcendental_piPowPi_euler_triple`: under `FourExponentialsConjecture`
     on `![1, π] × ![i π, π log π]`, at least one of `{π^π, π^(π^2), exp(i π^2)}` is transcendental.

3. **Unconditional Pure `trdeg ≥ 2` on `{π^(π^k) : k ≥ 1}` Excluding `π` (Section 3):**
   - Formalizes Waldschmidt's pure-exponential `5 × 4` (`𝔾_m⁴`, `20 > 18`) small-transcendence-degree
     engine `gm_trdeg_two_five_four` by combining `PiTower.PiTowerTrdegTwo` (`Rep`, `exists_package`,
     `norm_step`, `EBN`, `gelfond_contradiction`) with `TijdemanZeroEstimate` at degree `L₀ = 0`
     (`S₀ = m^4`, `L₁ = 2 D m^5`, `S₀^5 = m^20`, `T = O(m^9)`), removing the additive `x_i` entries
     from the generated field.
   - Deduces unconditionally `two_le_trdeg_piPowPiShift_window` for every 8-element shifted window
     `{piPowPiShift m, …, piPowPiShift (m + 7)}` and `two_le_trdeg_piPowPi_one_to_eight` /
     `exists_algebraicIndependent_pair_piPowPi_one_to_eight` on `{π^π, π^(π^2), …, π^(π^8)}`,
     strictly excluding `π = π^(π^0)` and proving at least two distinct elements in `{π^π, …, π^(π^8)}`
     are algebraically independent over `ℚ`.

4. **Exact Necessity of `i * π` for Schanuel on `π^π` (Section 4):**
   - Proves `realTwoTuple_zero_defect_of_rpow_int_and_trdeg2`: for every `b > 1` with `b^b = N ∈ ℤ`
     and `trdeg_ℚ ℚ(b, log b) = 2`, `![log b, b * log b]` is `ℚ`-linearly independent and has exact
     zero Schanuel defect (`dim = 2`, `trdeg = 2`, `RealSchanuelAt` satisfied).
   - Proves `realSchanuel2_decoy_r0_pow_r0_eq_36_zero_defect`: there is a unique real decoy
     `r₀ ∈ (3, 4)` with `r₀ ^ r₀ = 36` (`r₀ < π`, `exp(i r₀) ≠ -1`, `Transcendental ℚ r₀`
     unconditionally by Gelfond–Schneider), and under `RealSchanuelProp 2` it satisfies
     `trdeg_ℚ ℚ(r₀, log r₀) = 2` and zero-defect Schanuel (`dim = 2, trdeg = 2`) on `![log r₀, r₀ log r₀]`.
   - Proves `unconditional_model_two_tuple_without_ipi_eq_36_zero_defect`: unconditionally, there is
     an algebraically closed exponential field `(K, E)` with `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`,
     `E ℓ = π_K`, `E(π_K * ℓ) = 36`, `trdeg_ℚ ℚ(π_K, ℓ) = 2`, and zero-defect Schanuel on all `n ≤ 2`
     tuples (`![ℓ, π_K * ℓ]` has `dim = 2, trdeg = 2`), while adjoining `i_K * π_K` raises `dim` to `3`
     with `trdeg = 2`.
-/

namespace PiTower.Staging.W3B2PiPiSixExp

open scoped Cardinal Polynomial

/-! ## Section 1: Power-Shift Family `piPowPiShift` & Unconditional Six Exponentials Theorems -/

/-- Integer power-shift family `piPowPiShift m = π ^ (π ^ m)` (`m : ℤ`). -/
noncomputable def piPowPiShift (m : ℤ) : ℝ :=
  Real.pi ^ (Real.pi ^ m)

/-- Positivity of `piPowPiShift m` for every `m : ℤ`. -/
theorem piPowPiShift_pos (m : ℤ) : 0 < piPowPiShift m :=
  Real.rpow_pos_of_pos Real.pi_pos _

/-- Strict lower bound `1 < piPowPiShift m` for every `m : ℤ`. -/
theorem one_lt_piPowPiShift (m : ℤ) : 1 < piPowPiShift m :=
  Real.one_lt_rpow PiTower.one_lt_pi (zpow_pos Real.pi_pos m)

/-- Natural logarithm `log (piPowPiShift m) = π ^ m * log π`. -/
theorem log_piPowPiShift (m : ℤ) :
    Real.log (piPowPiShift m) = Real.pi ^ m * Real.log Real.pi := by
  unfold piPowPiShift
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.log_exp, mul_comm]

/-- At `m = 0`, `piPowPiShift 0 = π ^ (π ^ 0) = π`. -/
theorem piPowPiShift_zero : piPowPiShift 0 = Real.pi := by
  unfold piPowPiShift
  rw [zpow_zero, Real.rpow_one]

/-- At `m = 1`, `piPowPiShift 1 = π ^ π`. -/
theorem piPowPiShift_one : piPowPiShift 1 = Real.pi ^ Real.pi := by
  unfold piPowPiShift
  rw [zpow_one]

/-- For natural `k : ℕ`, `piPowPiShift (k : ℤ) = π ^ (π ^ k)`. -/
theorem piPowPiShift_natCast (k : ℕ) :
    piPowPiShift (k : ℤ) = Real.pi ^ (Real.pi ^ k) := by
  unfold piPowPiShift
  rw [zpow_natCast]

/-- Step-up power recurrence `piPowPiShift (m + 1) = (piPowPiShift m) ^ π`. -/
theorem piPowPiShift_step (m : ℤ) :
    piPowPiShift (m + 1) = (piPowPiShift m) ^ Real.pi := by
  unfold piPowPiShift
  rw [← Real.rpow_mul Real.pi_pos.le, zpow_add_one₀ Real.pi_ne_zero]

/-- Strict monotonicity of `m ↦ piPowPiShift m` on `ℤ`. -/
theorem piPowPiShift_strictMono : StrictMono piPowPiShift := by
  intro m₁ m₂ hm
  unfold piPowPiShift
  exact Real.rpow_lt_rpow_of_exponent_lt PiTower.one_lt_pi
    (zpow_right_strictMono₀ PiTower.one_lt_pi hm)

/-- `piPowPiShift m = π` holds if and only if `m = 0`. -/
theorem piPowPiShift_eq_pi_iff (m : ℤ) :
    piPowPiShift m = Real.pi ↔ m = 0 := by
  rw [← piPowPiShift_zero]
  exact piPowPiShift_strictMono.injective.eq_iff

/-- `piPowPiShift m ≠ π` holds if and only if `m ≠ 0`. -/
theorem piPowPiShift_ne_pi_iff (m : ℤ) :
    piPowPiShift m ≠ Real.pi ↔ m ≠ 0 :=
  (piPowPiShift_eq_pi_iff m).not

/-- The row triple `![1, π, π^2]` in `ℂ`. -/
noncomputable def rowPiSq : Fin 3 → ℂ :=
  ![(1 : ℂ), (Real.pi : ℂ), ((Real.pi ^ (2 : ℕ) : ℝ) : ℂ)]

/-- The shifted column pair `![π^m * log π, π^(m+1) * log π]` in `ℂ`. -/
noncomputable def colShift (m : ℤ) : Fin 2 → ℂ :=
  ![((Real.pi ^ m * Real.log Real.pi : ℝ) : ℂ),
    ((Real.pi ^ (m + 1) * Real.log Real.pi : ℝ) : ℂ)]

/-- Unconditional `ℚ`-linear independence of `rowPiSq = ![1, π, π^2]`. -/
theorem linIndep_rowPiSq : LinearIndependent ℚ rowPiSq := by
  have h3 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex 3
  convert h3 using 1
  ext j
  fin_cases j
  · simp [rowPiSq]
  · simp [rowPiSq]
  · simp [rowPiSq, Complex.ofReal_pow]

/-- Unconditional `ℚ`-linear independence of `colShift m = ![π^m log π, π^(m+1) log π]` for all `m : ℤ`. -/
theorem linIndep_colShift (m : ℤ) : LinearIndependent ℚ (colShift m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_C : (((g 0 : ℝ) * (Real.pi ^ m * Real.log Real.pi) +
      (g 1 : ℝ) * (Real.pi ^ (m + 1) * Real.log Real.pi) : ℝ) : ℂ) = 0 := by
    simpa [colShift, Fin.sum_univ_two, Rat.smul_def] using hg
  have hsum_R : ((g 0 : ℝ) + (g 1 : ℝ) * Real.pi) * (Real.pi ^ m * Real.log Real.pi) = 0 := by
    have h1 := Complex.ofReal_eq_zero.mp hsum_C
    have hz : Real.pi ^ (m + 1) = Real.pi ^ m * Real.pi := zpow_add_one₀ Real.pi_ne_zero m
    rw [hz] at h1
    linarith
  have hfac_ne : Real.pi ^ m * Real.log Real.pi ≠ 0 :=
    mul_ne_zero (zpow_ne_zero m Real.pi_ne_zero) PiTower.log_pi_ne_zero
  have hlin : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi = 0 :=
    (mul_eq_zero.mp hsum_R).resolve_right hfac_ne
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    apply PiTower.transcendental_pi.irrational
    refine ⟨-(g 0 / g 1), ?_⟩
    have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
    push_cast
    field_simp [hg1_R]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hlin
    exact Rat.cast_eq_zero.mp hlin
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Complex exponential bridge `exp ((log π * t : ℝ) : ℂ) = ((π ^ t : ℝ) : ℂ)`. -/
private theorem cexp_logPi_mul_eq_pi_rpow (t : ℝ) :
    Complex.exp (((Real.log Real.pi * t : ℝ) : ℂ)) = ((Real.pi ^ t : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]

/-- Explicit 6-to-4 collapse on `colShift m × rowPiSq`:
`exp (colShift m i * rowPiSq j) = piPowPiShift (m + i + j)`. -/
theorem cexp_colShift_mul_rowPiSq (m : ℤ) (i : Fin 2) (j : Fin 3) :
    Complex.exp (colShift m i * rowPiSq j) =
      ((piPowPiShift (m + (i : ℤ) + (j : ℤ)) : ℝ) : ℂ) := by
  unfold piPowPiShift
  rw [← cexp_logPi_mul_eq_pi_rpow]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  fin_cases i <;> fin_cases j
  · dsimp only [colShift, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [CharP.cast_eq_zero, add_zero]
    push_cast; ring
  · dsimp only [colShift, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [CharP.cast_eq_zero, Nat.cast_one, add_zero]
    rw [zpow_add_one₀ hpi]
    push_cast; ring
  · dsimp only [colShift, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [CharP.cast_eq_zero, Nat.cast_ofNat, add_zero]
    have hz : Real.pi ^ (m + 2) = Real.pi ^ m * Real.pi ^ (2 : ℕ) := by
      rw [zpow_add₀ hpi, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hz]
    push_cast; ring
  · dsimp only [colShift, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [CharP.cast_eq_zero, Nat.cast_one, add_zero]
    push_cast; ring
  · dsimp only [colShift, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [Nat.cast_one]
    have hz : Real.pi ^ (m + 1 + 1) = Real.pi ^ (m + 1) * Real.pi := zpow_add_one₀ hpi (m + 1)
    rw [hz]
    push_cast; ring
  · dsimp only [colShift, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hz : Real.pi ^ (m + 1 + 2) = Real.pi ^ (m + 1) * Real.pi ^ (2 : ℕ) := by
      rw [zpow_add₀ hpi, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hz]
    push_cast; ring

/-- **Unconditional Six Exponentials 4-Element Transcendence Theorem (`exists_transcendental_piPowPi_quadruple`):**
For every integer shift `m : ℤ`, at least one of the four real numbers
`piPowPiShift m`, `piPowPiShift (m + 1)`, `piPowPiShift (m + 2)`, `piPowPiShift (m + 3)`
is transcendental over `ℚ`. -/
theorem exists_transcendental_piPowPi_quadruple (m : ℤ) :
    Transcendental ℚ (piPowPiShift m) ∨
    Transcendental ℚ (piPowPiShift (m + 1)) ∨
    Transcendental ℚ (piPowPiShift (m + 2)) ∨
    Transcendental ℚ (piPowPiShift (m + 3)) := by
  obtain ⟨i, j, htrans⟩ :=
    PiTower.SixExponentials.t1_4a (colShift m) rowPiSq (linIndep_colShift m) linIndep_rowPiSq
  rw [cexp_colShift_mul_rowPiSq] at htrans
  have hreal := PiTower.transcendental_real_of_ofReal htrans
  fin_cases i <;> fin_cases j
  · left
    simpa using hreal
  · right; left
    simpa using hreal
  · right; right; left
    simpa using hreal
  · right; left
    simpa using hreal
  · right; right; left
    have hidx : m + (1 : ℤ) + (1 : ℤ) = m + 2 := by ring
    simpa [hidx] using hreal
  · right; right; right
    have hidx : m + (1 : ℤ) + (2 : ℤ) = m + 3 := by ring
    simpa [hidx] using hreal

/-- Exact characterization of when all four values in `{piPowPiShift m, …, piPowPiShift (m + 3)}`
strictly avoid `π = piPowPiShift 0`: this holds if and only if `1 ≤ m ∨ m ≤ -4`. -/
theorem quadruple_avoids_pi_iff (m : ℤ) :
    (piPowPiShift m ≠ Real.pi ∧
      piPowPiShift (m + 1) ≠ Real.pi ∧
      piPowPiShift (m + 2) ≠ Real.pi ∧
      piPowPiShift (m + 3) ≠ Real.pi) ↔
    (1 ≤ m ∨ m ≤ -4) := by
  simp only [piPowPiShift_ne_pi_iff]
  omega

/-- O3 regime check (`-3 ≤ m ≤ 0`): for `m ∈ {-3, -2, -1, 0}`, the quadruple contains
`piPowPiShift 0 = π`, so transcendence of at least one member is already witnessed by `π`. -/
theorem o3_quadruple_contains_pi_for_neg_three_to_zero (m : ℤ) (hm1 : -3 ≤ m) (hm2 : m ≤ 0) :
    Real.pi = piPowPiShift m ∨
    Real.pi = piPowPiShift (m + 1) ∨
    Real.pi = piPowPiShift (m + 2) ∨
    Real.pi = piPowPiShift (m + 3) := by
  have hm_cases : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · right; right; right; simpa using piPowPiShift_zero.symm
  · right; right; left; simpa using piPowPiShift_zero.symm
  · right; left; simpa using piPowPiShift_zero.symm
  · left; exact piPowPiShift_zero.symm

/-- **Unconditional Positive-Shift Quadruple (`m = 1`, avoiding `π`):**
At least one of `π^π`, `π^(π^2)`, `π^(π^3)`, `π^(π^4)` is transcendental over `ℚ`. -/
theorem exists_transcendental_piPowPi_one_to_four :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 4)) := by
  have h := exists_transcendental_piPowPi_quadruple 1
  have h1 : piPowPiShift 1 = Real.pi ^ Real.pi := piPowPiShift_one
  have h2 : piPowPiShift (1 + 1) = Real.pi ^ (Real.pi ^ 2) := by
    simpa using piPowPiShift_natCast 2
  have h3 : piPowPiShift (1 + 2) = Real.pi ^ (Real.pi ^ 3) := by
    simpa using piPowPiShift_natCast 3
  have h4 : piPowPiShift (1 + 3) = Real.pi ^ (Real.pi ^ 4) := by
    simpa using piPowPiShift_natCast 4
  rwa [h1, h2, h3, h4] at h

/-- Irrationality corollary for `{π^π, π^(π^2), π^(π^3), π^(π^4)}`. -/
theorem exists_irrational_piPowPi_one_to_four :
    Irrational (Real.pi ^ Real.pi) ∨
    Irrational (Real.pi ^ (Real.pi ^ 2)) ∨
    Irrational (Real.pi ^ (Real.pi ^ 3)) ∨
    Irrational (Real.pi ^ (Real.pi ^ 4)) := by
  rcases exists_transcendental_piPowPi_one_to_four with h | h | h | h
  · exact Or.inl h.irrational
  · exact Or.inr (Or.inl h.irrational)
  · exact Or.inr (Or.inr (Or.inl h.irrational))
  · exact Or.inr (Or.inr (Or.inr h.irrational))

/-- **Unconditional Negative-Shift Quadruple (`m = -4`, avoiding `π`):**
At least one of `piPowPiShift (-4)`, `piPowPiShift (-3)`, `piPowPiShift (-2)`, `piPowPiShift (-1)`
is transcendental over `ℚ`, and none of the four equals `π`. -/
theorem exists_transcendental_piPowPi_neg_four_to_neg_one :
    (Transcendental ℚ (piPowPiShift (-4)) ∨
      Transcendental ℚ (piPowPiShift (-3)) ∨
      Transcendental ℚ (piPowPiShift (-2)) ∨
      Transcendental ℚ (piPowPiShift (-1))) ∧
    (piPowPiShift (-4) ≠ Real.pi ∧
      piPowPiShift (-3) ≠ Real.pi ∧
      piPowPiShift (-2) ≠ Real.pi ∧
      piPowPiShift (-1) ≠ Real.pi) := by
  have h := exists_transcendental_piPowPi_quadruple (-4)
  have havoid := (quadruple_avoids_pi_iff (-4)).mpr (Or.inr le_rfl)
  norm_num at h havoid
  exact ⟨h, havoid⟩

/-- Complex-Euler column pair `![i * π, π * log π]`. -/
noncomputable def colEulerPi : Fin 2 → ℂ :=
  ![Complex.I * (Real.pi : ℂ), ((Real.pi * Real.log Real.pi : ℝ) : ℂ)]

/-- Unconditional `ℚ`-linear independence of `colEulerPi = ![i * π, π * log π]`. -/
theorem linIndep_colEulerPi : LinearIndependent ℚ colEulerPi := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) +
      (g 1 : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ) = 0 := by
    simpa [colEulerPi, Fin.sum_univ_two, Rat.smul_def] using hg
  have him := congrArg Complex.im hsum
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul,
    Complex.zero_im, Complex.zero_re] at him hre
  have hg0 : g 0 = 0 :=
    Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
  have hg1 : g 1 = 0 :=
    Rat.cast_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right
      (mul_ne_zero Real.pi_ne_zero PiTower.log_pi_ne_zero))
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- `-1 : ℂ` is algebraic over `ℚ`, hence not transcendental over `ℚ`. -/
private theorem not_transcendental_neg_one_C : ¬ Transcendental ℚ (-1 : ℂ) := by
  intro htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)))

/-- **Unconditional Complex-Euler Six Exponentials Quintuple (`exists_transcendental_piPowPi_euler_quintuple`):**
Evaluating `PiTower.SixExponentials.t1_4a` on `{i π, π log π} × {1, π, π^2}` produces
`{-1, exp(i π^2), exp(i π^3), π^π, π^(π^2), π^(π^3)}`. Since `-1` is rational, at least one of
`{π^π, π^(π^2), π^(π^3), exp(i π^2), exp(i π^3)}` is unconditionally transcendental over `ℚ`. -/
theorem exists_transcendental_piPowPi_euler_quintuple :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) ∨
    Transcendental ℚ (Complex.exp (Complex.I * Real.pi ^ 2)) ∨
    Transcendental ℚ (Complex.exp (Complex.I * Real.pi ^ 3)) := by
  obtain ⟨i, j, htrans⟩ :=
    PiTower.SixExponentials.t1_4a colEulerPi rowPiSq linIndep_colEulerPi linIndep_rowPiSq
  fin_cases i <;> fin_cases j
  · -- `(0, 0)`: `exp ((i * π) * 1) = -1`
    exfalso
    change Transcendental ℚ (Complex.exp (colEulerPi 0 * rowPiSq 0)) at htrans
    have harg : colEulerPi 0 * rowPiSq 0 = (Real.pi : ℂ) * Complex.I := by
      simp only [colEulerPi, rowPiSq, Matrix.cons_val_zero]; ring
    rw [harg, Complex.exp_pi_mul_I] at htrans
    exact not_transcendental_neg_one_C htrans
  · -- `(0, 1)`: `exp (i * π^2)`
    right; right; right; left
    change Transcendental ℚ (Complex.exp (colEulerPi 0 * rowPiSq 1)) at htrans
    have harg : colEulerPi 0 * rowPiSq 1 = Complex.I * (Real.pi : ℂ) ^ 2 := by
      simp only [colEulerPi, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rwa [harg] at htrans
  · -- `(0, 2)`: `exp (i * π^3)`
    right; right; right; right
    change Transcendental ℚ (Complex.exp (colEulerPi 0 * rowPiSq 2)) at htrans
    have harg : colEulerPi 0 * rowPiSq 2 = Complex.I * (Real.pi : ℂ) ^ 3 := by
      simp only [colEulerPi, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      push_cast; ring
    rwa [harg] at htrans
  · -- `(1, 0)`: `π^π`
    left
    change Transcendental ℚ (Complex.exp (colEulerPi 1 * rowPiSq 0)) at htrans
    have harg : colEulerPi 1 * rowPiSq 0 = ((Real.log Real.pi * Real.pi : ℝ) : ℂ) := by
      simp only [colEulerPi, rowPiSq, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 1)`: `π^(π^2)`
    right; left
    change Transcendental ℚ (Complex.exp (colEulerPi 1 * rowPiSq 1)) at htrans
    have harg : colEulerPi 1 * rowPiSq 1 = ((Real.log Real.pi * Real.pi ^ 2 : ℝ) : ℂ) := by
      simp only [colEulerPi, rowPiSq, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 2)`: `π^(π^3)`
    right; right; left
    change Transcendental ℚ (Complex.exp (colEulerPi 1 * rowPiSq 2)) at htrans
    have harg : colEulerPi 1 * rowPiSq 2 = ((Real.log Real.pi * Real.pi ^ 3 : ℝ) : ℂ) := by
      simp only [colEulerPi, rowPiSq, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Unit-circle equivalence: for every real `θ`, `exp (i * θ)` is transcendental over `ℚ`
if and only if `Real.cos θ` is transcendental over `ℚ`. -/
theorem transcendental_cexp_I_mul_iff_cos (θ : ℝ) :
    Transcendental ℚ (Complex.exp (Complex.I * (θ : ℂ))) ↔
      Transcendental ℚ (Real.cos θ) := by
  have hz_euler : Complex.exp (Complex.I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz_inv : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    have hneg : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
        Complex.exp (-(Complex.I * (θ : ℂ))) := (Complex.exp_neg _).symm
    have harg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  constructor
  · intro htr hc_alg
    apply htr
    have hcC : IsAlgebraic ℚ ((Real.cos θ : ℝ) : ℂ) :=
      PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal hc_alg
    have h1C : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
    have hsq : (Complex.exp (Complex.I * (θ : ℂ)) - ((Real.cos θ : ℝ) : ℂ)) ^ 2 =
        ((Real.cos θ : ℝ) : ℂ) ^ 2 - 1 := by
      rw [hz_euler, add_sub_cancel_left, mul_pow, Complex.I_sq]
      have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hcsC : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
        exact_mod_cast hcs
      linear_combination -hcsC
    have hrhs_alg : IsAlgebraic ℚ (((Real.cos θ : ℝ) : ℂ) ^ 2 - 1) :=
      (((hcC.pow 2).isIntegral).sub h1C.isIntegral).isAlgebraic
    have hdiff_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (θ : ℂ)) - ((Real.cos θ : ℝ) : ℂ)) :=
      IsAlgebraic.of_pow (n := 2) two_pos (by rwa [hsq])
    have hz_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (θ : ℂ))) := by
      have hadd := (hdiff_alg.isIntegral.add hcC.isIntegral).isAlgebraic
      rwa [sub_add_cancel] at hadd
    exact hz_alg
  · intro htr_cos hz_alg
    have hhalf : IsAlgebraic ℚ ((1 / 2 : ℂ)) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 / 2 : ℚ))
    have hcos_eq : ((Real.cos θ : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) +
          (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) := by
      linear_combination -(1 / 2 : ℂ) * hz_euler - (1 / 2 : ℂ) * hz_inv
    have hcosC : IsAlgebraic ℚ ((Real.cos θ : ℝ) : ℂ) := by
      rw [hcos_eq]
      exact (hhalf.isIntegral.mul (hz_alg.isIntegral.add hz_alg.inv.isIntegral)).isAlgebraic
    rcases hcosC with ⟨p, hp, hpeval⟩
    refine htr_cos ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval ((Real.cos θ : ℝ) : ℂ) p =
        ((Polynomial.aeval (Real.cos θ) p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (Real.cos θ) p)
    rw [hcomp] at hpeval
    exact Complex.ofReal_eq_zero.mp hpeval

/-- Real-valued corollary of `exists_transcendental_piPowPi_euler_quintuple`:
at least one of `{π^π, π^(π^2), π^(π^3), cos(π^2), cos(π^3)}` is transcendental over `ℚ`. -/
theorem exists_transcendental_piPowPi_or_cos_pi_pow :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) ∨
    Transcendental ℚ (Real.cos (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.cos (Real.pi ^ 3)) := by
  rcases exists_transcendental_piPowPi_euler_quintuple with h | h | h | h2 | h3
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right; left
    have hcast : (Complex.I * (Real.pi : ℂ) ^ 2) = Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast] at h2
    exact (transcendental_cexp_I_mul_iff_cos (Real.pi ^ 2)).mp h2
  · right; right; right; right
    have hcast : (Complex.I * (Real.pi : ℂ) ^ 3) = Complex.I * ((Real.pi ^ 3 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast] at h3
    exact (transcendental_cexp_I_mul_iff_cos (Real.pi ^ 3)).mp h3

/-! ## Section 2: Four Exponentials 3-Element Reductions -/

/-- Unconditional `ℚ`-linear independence of `![1, π]` in `ℂ`. -/
theorem linIndep_one_pi_C : LinearIndependent ℚ ![(1 : ℂ), (Real.pi : ℂ)] := by
  have h2 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex 2
  convert h2 using 1
  ext i
  fin_cases i <;> simp

/-- **Shift-Uniform Four Exponentials Triple (`fourExp_implies_transcendental_piPowPiShift_triple`):**
Under `PiTower.FourExponentialsConjecture`, for every integer `m : ℤ`, at least one of
`piPowPiShift m`, `piPowPiShift (m + 1)`, `piPowPiShift (m + 2)` is transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_piPowPiShift_triple
    (h4E : PiTower.FourExponentialsConjecture) (m : ℤ) :
    Transcendental ℚ (piPowPiShift m) ∨
    Transcendental ℚ (piPowPiShift (m + 1)) ∨
    Transcendental ℚ (piPowPiShift (m + 2)) := by
  let x : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ)]
  obtain ⟨i, j, htrans⟩ := h4E x (colShift m) linIndep_one_pi_C (linIndep_colShift m)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Complex.exp (x 0 * colShift m 0)) at htrans
    have harg : x 0 * colShift m 0 = ((Real.log Real.pi * Real.pi ^ m : ℝ) : ℂ) := by
      simp only [x, colShift, Matrix.cons_val_zero]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; left
    change Transcendental ℚ (Complex.exp (x 0 * colShift m 1)) at htrans
    have harg : x 0 * colShift m 1 = ((Real.log Real.pi * Real.pi ^ (m + 1) : ℝ) : ℂ) := by
      simp only [x, colShift, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; left
    change Transcendental ℚ (Complex.exp (x 1 * colShift m 0)) at htrans
    have harg : x 1 * colShift m 0 = ((Real.log Real.pi * Real.pi ^ (m + 1) : ℝ) : ℂ) := by
      simp only [x, colShift, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [zpow_add_one₀ hpi]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right
    change Transcendental ℚ (Complex.exp (x 1 * colShift m 1)) at htrans
    have harg : x 1 * colShift m 1 = ((Real.log Real.pi * Real.pi ^ (m + 2) : ℝ) : ℂ) := by
      simp only [x, colShift, Matrix.cons_val_one]
      have hz : Real.pi ^ (m + 2) = Real.pi ^ (m + 1) * Real.pi := by
        have h1 : m + 2 = (m + 1) + 1 := by ring
        rw [h1, zpow_add_one₀ hpi]
      rw [hz]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- **Four Exponentials 3-Element Reduction (`fourExp_implies_transcendental_piPowPi_triple`):**
Under `PiTower.FourExponentialsConjecture`, at least one of
`π^π`, `π^(π^2)`, `π^(π^3)` is transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_piPowPi_triple :
    PiTower.FourExponentialsConjecture →
      Transcendental ℚ (Real.pi ^ Real.pi) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) := by
  intro h4E
  have h := fourExp_implies_transcendental_piPowPiShift_triple h4E 1
  have h1 : piPowPiShift 1 = Real.pi ^ Real.pi := piPowPiShift_one
  have h2 : piPowPiShift (1 + 1) = Real.pi ^ (Real.pi ^ 2) := by
    simpa using piPowPiShift_natCast 2
  have h3 : piPowPiShift (1 + 2) = Real.pi ^ (Real.pi ^ 3) := by
    simpa using piPowPiShift_natCast 3
  rwa [h1, h2, h3] at h

/-- **Euler-Coupled Four Exponentials Triple (`fourExp_implies_transcendental_piPowPi_euler_triple`):**
Applying `PiTower.FourExponentialsConjecture` to `![1, π] × ![i π, π log π]` (whose `(0, 0)` entry
is `exp(i π) = -1`) proves that at least one of `π^π`, `π^(π^2)`, and `exp(i π^2)` is
transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_piPowPi_euler_triple :
    PiTower.FourExponentialsConjecture →
      Transcendental ℚ (Real.pi ^ Real.pi) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Complex.exp (Complex.I * Real.pi ^ 2)) := by
  intro h4E
  let x : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ)]
  obtain ⟨i, j, htrans⟩ := h4E x colEulerPi linIndep_one_pi_C linIndep_colEulerPi
  fin_cases i <;> fin_cases j
  · exfalso
    change Transcendental ℚ (Complex.exp (x 0 * colEulerPi 0)) at htrans
    have harg : x 0 * colEulerPi 0 = (Real.pi : ℂ) * Complex.I := by
      simp only [x, colEulerPi, Matrix.cons_val_zero]; ring
    rw [harg, Complex.exp_pi_mul_I] at htrans
    exact not_transcendental_neg_one_C htrans
  · left
    change Transcendental ℚ (Complex.exp (x 0 * colEulerPi 1)) at htrans
    have harg : x 0 * colEulerPi 1 = ((Real.log Real.pi * Real.pi : ℝ) : ℂ) := by
      simp only [x, colEulerPi, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right
    change Transcendental ℚ (Complex.exp (x 1 * colEulerPi 0)) at htrans
    have harg : x 1 * colEulerPi 0 = Complex.I * (Real.pi : ℂ) ^ 2 := by
      simp only [x, colEulerPi, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rwa [harg] at htrans
  · right; left
    change Transcendental ℚ (Complex.exp (x 1 * colEulerPi 1)) at htrans
    have harg : x 1 * colEulerPi 1 = ((Real.log Real.pi * Real.pi ^ 2 : ℝ) : ℂ) := by
      simp only [x, colEulerPi, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_logPi_mul_eq_pi_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Real-cosine form of `fourExp_implies_transcendental_piPowPi_euler_triple`:
under `PiTower.FourExponentialsConjecture`, at least one of `{π^π, π^(π^2), cos(π^2)}` is
transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_piPowPi_or_cos_pi_sq
    (h4E : PiTower.FourExponentialsConjecture) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.cos (Real.pi ^ 2)) := by
  rcases fourExp_implies_transcendental_piPowPi_euler_triple h4E with h | h | h2
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    have hcast : (Complex.I * (Real.pi : ℂ) ^ 2) = Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast] at h2
    exact (transcendental_cexp_I_mul_iff_cos (Real.pi ^ 2)).mp h2

/-! ## Section 3: Unconditional Pure `trdeg ≥ 2` on `{π^(π^k) : k ≥ 1}` Excluding `π` -/

open IntermediateField

section PureGmFiveFourEngine

open Polynomial PiTower.PiTowerTrdegTwo

/-- Grid point `∑ i : Fin 5, s i * x i`. -/
def gmGridPt (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) : ℂ :=
  ∑ i : Fin 5, (s i : ℂ) * x i

/-- Frequency `∑ j : Fin 4, μ j * y j`. -/
def gmFreq (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) : ℂ :=
  ∑ j : Fin 4, (μ j : ℂ) * y j

/-- Pure exponential generator monomial `∏_{q : Fin 5 × Fin 4} E_{q.1, q.2}^{s_{q.1} μ_{q.2}}`
(no additive `x_i` factor). -/
def gmWord (E : Fin 5 → Fin 4 → ℂ) (s : Fin 5 → ℕ) (μ : Fin 4 → ℕ) : ℂ :=
  ∏ q : Fin 5 × Fin 4, E q.1 q.2 ^ (s q.1 * μ q.2)

/-- Common denominator exponent on `[0, S]^5 × [0, L1]^4` (`5 * 4 = 20`). -/
def gmParamT (S L1 : ℕ) : ℕ := 20 * S * L1

/-- Uniform `ℓ¹`-length bound for multiplication tables of `gmWord`. -/
def gmWordLen (D h S L1 : ℕ) : ℕ :=
  D ^ 20 * (D * h) ^ gmParamT S L1

/-- Multiplication tables for `gmWord` over `ℤ[X]` (using ONLY `hgE`, zero assumption on `x i`). -/
theorem rep_gmWord {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]} {δ h : ℕ}
    {E : Fin 5 → Fin 4 → ℂ}
    (hgE : ∀ i j, Rep θ β b 1 δ h (E i j))
    (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hD : 1 ≤ D) (hh : 1 ≤ h)
    {S L1 : ℕ} (s : Fin 5 → ℕ) (μ : Fin 4 → ℕ)
    (hs : ∀ i, s i ≤ S) (hμ : ∀ j, μ j ≤ L1) :
    Rep θ β b (gmParamT S L1) (δ * gmParamT S L1) (gmWordLen D h S L1) (gmWord E s μ) := by
  have hE : ∀ q ∈ (Finset.univ : Finset (Fin 5 × Fin 4)),
      Rep θ β b (s q.1 * μ q.2) (s q.1 * μ q.2 * δ) ((D * h) ^ (s q.1 * μ q.2))
        (E q.1 q.2 ^ (s q.1 * μ q.2)) := by
    intro q _
    have h1 := (hgE q.1 q.2).pow (s q.1 * μ q.2)
    rw [mul_one] at h1
    exact h1
  have hprod := rep_prod (Finset.univ : Finset (Fin 5 × Fin 4))
    (fun q => E q.1 q.2 ^ (s q.1 * μ q.2)) (fun q => s q.1 * μ q.2) hE
  have hcard : (Finset.univ : Finset (Fin 5 × Fin 4)).card = 20 := by simp
  rw [hcard] at hprod
  have he_le : ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2 ≤ 20 * S * L1 := by
    calc ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2 ≤ ∑ _q : Fin 5 × Fin 4, S * L1 :=
          Finset.sum_le_sum fun q _ => Nat.mul_le_mul (hs q.1) (hμ q.2)
      _ = 20 * S * L1 := by simp [mul_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_le
  have hpad := hprod.pad k
  have hDh : 0 < D * h := Nat.mul_pos hD hh
  unfold gmWordLen gmParamT gmWord
  rw [hk]
  refine hpad.mono ?_ ?_
  · calc k * b.natDegree + (∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) * δ
        ≤ k * δ + (∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) * δ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left k hbδ) _
      _ = δ * ((∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) + k) := by ring
  · have h1 : polyLen b ^ k ≤ (D * h) ^ k :=
      Nat.pow_le_pow_left (hbh.trans (Nat.le_mul_of_pos_left h hD)) k
    calc polyLen b ^ k * (D ^ 20 * (D * h) ^ ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2)
        ≤ (D * h) ^ k * (D ^ 20 * (D * h) ^ ∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) :=
          Nat.mul_le_mul_right _ h1
      _ = D ^ 20 * (D * h) ^ ((∑ q : Fin 5 × Fin 4, s q.1 * μ q.2) + k) := by ring

/-- Siegel's lemma over `ℤ[θ]` for the `5 × 4` pure-exponential grid. -/
theorem gm_siegel_step {θ : ℂ} {D : ℕ} {β : Fin D → ℂ} {b : ℤ[X]}
    {E : Fin 5 → Fin 4 → ℂ} {S L1 T d B : ℕ}
    (hw : ∀ (s : Fin 5 → Fin S) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b T d B (gmWord E (fun i => (s i : ℕ)) (fun j => (μ j : ℕ))))
    (hS : 1 ≤ S) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hcount : 2 * (S ^ 5 * D ^ 2 * (2 * d + 1)) ≤ (L1 + 1) ^ 4 * (d + 1)) :
    ∃ p : (Fin 4 → Fin (L1 + 1)) → ℤ[X],
      (∃ μ, p μ ≠ 0) ∧ (∀ μ, (p μ).natDegree ≤ d) ∧
      (∀ μ, polyLen (p μ) ≤ (d + 1) * ((L1 + 1) ^ 4 * (d + 1) * B)) ∧
      ∀ (s : Fin 5 → Fin S) (j : Fin D),
        (aeval θ b) ^ T * (∑ μ, aeval θ (p μ) *
          gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * β j = 0 := by
  classical
  choose Q hQd hQl hQ using hw
  let A : ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) →
      ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) → ℤ := fun r c =>
    if (c.2 : ℕ) ≤ (r.2.2.2 : ℕ) then
      (Q r.1 c.1 r.2.1 r.2.2.1).coeff ((r.2.2.2 : ℕ) - (c.2 : ℕ))
    else 0
  have hcardι : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) =
      S ^ 5 * D ^ 2 * (2 * d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hcardκ : Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) =
      (L1 + 1) ^ 4 * (d + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hA : ∀ r c, |A r c| ≤ (B : ℤ) := by
    intro r c
    simp only [A]
    split_ifs with hle
    · have h1 := natAbs_coeff_le_polyLen (Q r.1 c.1 r.2.1 r.2.2.1) ((r.2.2.2 : ℕ) - (c.2 : ℕ))
      have h2 := hQl r.1 c.1 r.2.1 r.2.2.1
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · simp
  have hK1 : 1 ≤ Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B := by
    rw [hcardκ]
    exact Nat.mul_pos (by positivity) hB
  have hM0 : Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≠ 0 := by
    rw [hcardι]
    have : 0 < S ^ 5 * D ^ 2 * (2 * d + 1) := by positivity
    omega
  have hMN2 : 2 * Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) ≤
      Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) := by
    rw [hcardι, hcardκ]
    exact hcount
  have hcard :
      (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B *
          (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B) + 1) ^
        Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) <
      (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
        Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) := by
    refine PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hK1 (by omega) ?_
    calc (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))
        < (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
          Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1)) :=
          Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM0
      _ ≤ (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) * B + 1) ^
          (Fintype.card ((Fin 4 → Fin (L1 + 1)) × Fin (d + 1)) -
            Fintype.card ((Fin 5 → Fin S) × Fin D × Fin D × Fin (2 * d + 1))) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  obtain ⟨c, ⟨c0, hc0⟩, hcH, hcz⟩ :=
    PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int A B _ hA hcard
  rw [hcardκ] at hcH
  let p : (Fin 4 → Fin (L1 + 1)) → ℤ[X] := fun μ =>
    ∑ k : Fin (d + 1), C (c (μ, k)) * X ^ (k : ℕ)
  have hpcoeff : ∀ μ (k : Fin (d + 1)), (p μ).coeff (k : ℕ) = c (μ, k) := by
    intro μ k
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : ¬ ((k : ℕ) = (k' : ℕ)) := fun hkk => hk' (Fin.ext hkk.symm)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  refine ⟨p, ⟨c0.1, ?_⟩, ?_, ?_, ?_⟩
  · intro h0
    have h1 := hpcoeff c0.1 c0.2
    rw [h0, Polynomial.coeff_zero] at h1
    exact hc0 h1.symm
  · intro μ
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
  · intro μ
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin (d + 1), polyLen (C (c (μ, k)) * X ^ (k : ℕ))
        ≤ ∑ _k : Fin (d + 1), (L1 + 1) ^ 4 * (d + 1) * B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [polyLen_C_mul_X_pow]
          have h1 := hcH (μ, k)
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
      _ = (d + 1) * ((L1 + 1) ^ 4 * (d + 1) * B) := by simp
  · intro s j
    have hpoly : ∀ i : Fin D,
        ∑ μ : Fin 4 → Fin (L1 + 1), p μ * Q s μ i j = 0 := by
      intro i
      ext n
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
          (p μ * Q s μ i j).coeff n =
            ∑ k : Fin (d + 1), c (μ, k) *
              (if (k : ℕ) ≤ n then (Q s μ i j).coeff (n - (k : ℕ)) else 0) := by
        intro μ
        simp only [p, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp only [hterm]
      by_cases hn : n < 2 * d + 1
      · have h1 := hcz (s, i, j, ⟨n, hn⟩)
        rw [Fintype.sum_prod_type] at h1
        refine Eq.trans
          (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun k _ => ?_) h1
        exact mul_comm _ _
      · refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun k _ => ?_
        have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
        have hdeg : (Q s μ i j).natDegree < n - (k : ℕ) :=
          lt_of_le_of_lt (hQd s μ i j) (by omega)
        have hle : (k : ℕ) ≤ n := by omega
        simp only [hle, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    calc (aeval θ b) ^ T * (∑ μ, aeval θ (p μ) *
          gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ))) * β j
        = ∑ μ : Fin 4 → Fin (L1 + 1), aeval θ (p μ) *
            ((aeval θ b) ^ T * gmWord E (fun i => (s i : ℕ)) (fun k => (μ k : ℕ)) * β j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ μ : Fin 4 → Fin (L1 + 1), aeval θ (p μ) * ∑ i, aeval θ (Q s μ i j) * β i :=
          Finset.sum_congr rfl fun μ _ => by rw [hQ s μ j]
      _ = ∑ i, aeval θ (∑ μ : Fin 4 → Fin (L1 + 1), p μ * Q s μ i j) * β i := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by simp [hpoly]

/-- Pure exponential auxiliary function `F(z) = ∑ μ, p_μ(θ) exp((μ · y) z)`. -/
noncomputable def gmAuxFun (θ : ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : ℂ → ℂ :=
  fun z => ∑ μ : Fin 4 → Fin (L1 + 1),
    aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)

private theorem differentiable_gmAuxFun (θ : ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) : Differentiable ℂ (gmAuxFun θ y p) := by
  unfold gmAuxFun
  refine Differentiable.fun_sum fun μ _ => ?_
  exact (differentiable_const _).mul
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))

private theorem gmAuxFun_gridPt (θ : ℂ) (x : Fin 5 → ℂ) (y : Fin 4 → ℂ) {L1 : ℕ}
    (p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]) (s : Fin 5 → ℕ) :
    gmAuxFun θ y p (gmGridPt x s) =
      ∑ μ : Fin 4 → Fin (L1 + 1),
        aeval θ (p μ) * gmWord (fun i j => Complex.exp (x i * y j)) s (fun j => (μ j : ℕ)) := by
  unfold gmAuxFun gmWord
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  have hsum : gmFreq y (fun j => (μ j : ℕ)) * gmGridPt x s =
      ∑ q : Fin 5 × Fin 4, ((s q.1 * (μ q.2 : ℕ) : ℕ) : ℂ) * (x q.1 * y q.2) := by
    unfold gmFreq gmGridPt
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun q _ => Complex.exp_nat_mul _ _

private theorem norm_gmGridPt_le (x : Fin 5 → ℂ) (s : Fin 5 → ℕ) {S : ℕ} (hs : ∀ i, s i ≤ S)
    {X : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) : ‖gmGridPt x s‖ ≤ S * X := by
  unfold gmGridPt
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(s i : ℂ) * x i‖ ≤ ∑ i, (S : ℝ) * ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (norm_nonneg _)
    _ = S * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ S * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

private theorem norm_gmFreq_le (y : Fin 4 → ℂ) (μ : Fin 4 → ℕ) {L1 : ℕ} (hμ : ∀ j, μ j ≤ L1)
    {Y : ℝ} (hY : ∑ j, ‖y j‖ ≤ Y) : ‖gmFreq y μ‖ ≤ L1 * Y := by
  unfold gmFreq
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(μ j : ℂ) * y j‖ ≤ ∑ j, (L1 : ℝ) * ‖y j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμ j) (norm_nonneg _)
    _ = L1 * ∑ j, ‖y j‖ := by rw [Finset.mul_sum]
    _ ≤ L1 * Y := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)

private theorem gmGridPt_injective {x : Fin 5 → ℂ} (hx : LinearIndependent ℚ x) :
    Function.Injective (gmGridPt x) := by
  intro s s' hEq
  rw [Fintype.linearIndependent_iff] at hx
  have hg := hx (fun i => (s i : ℚ) - (s' i : ℚ)) (by
    simp only [gmGridPt] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (hg i)

private theorem gmFreq_injective {y : Fin 4 → ℂ} (hy : LinearIndependent ℚ y) :
    Function.Injective (gmFreq y) := by
  intro μ μ' hEq
  rw [Fintype.linearIndependent_iff] at hy
  have hg := hy (fun j => (μ j : ℚ) - (μ' j : ℚ)) (by
    simp only [gmFreq] at hEq
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hEq, sub_self])
  funext j
  exact_mod_cast sub_eq_zero.mp (hg j)

private theorem norm_gmAuxFun_le {θ : ℂ} {y : Fin 4 → ℂ} {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} {Pmax : ℝ}
    (hp : ∀ μ, ‖aeval θ (p μ)‖ ≤ Pmax) {Rm Y : ℝ} (_hRm0 : 0 ≤ Rm)
    (hY : ∑ j, ‖y j‖ ≤ Y) {z : ℂ} (hz : ‖z‖ ≤ Rm) :
    ‖gmAuxFun θ y p z‖ ≤ (((L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
  have hterm : ∀ μ : Fin 4 → Fin (L1 + 1),
      ‖aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖ ≤
        Pmax * Real.exp (L1 * Y * Rm) := by
    intro μ
    rw [norm_mul]
    have h2 : ‖Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖ ≤ Real.exp (L1 * Y * Rm) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      have hω := norm_gmFreq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
      exact mul_le_mul hω hz (norm_nonneg _) ((norm_nonneg _).trans hω)
    exact mul_le_mul (hp μ) h2 (norm_nonneg _) ((norm_nonneg _).trans (hp μ))
  unfold gmAuxFun
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ : Fin 4 → Fin (L1 + 1),
        ‖aeval θ (p μ) * Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)‖
      ≤ ∑ _μ : Fin 4 → Fin (L1 + 1), Pmax * Real.exp (L1 * Y * Rm) :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = (((L1 + 1) ^ 4 : ℕ) : ℝ) * Pmax * Real.exp (L1 * Y * Rm) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

private theorem gmAuxFun_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ) {y : Fin 4 → ℂ}
    (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ μ, p μ ≠ 0) :
    ∃ z : ℂ, (∑ μ : Fin 4 → Fin (L1 + 1),
      (Polynomial.C (aeval θ (p μ)) : ℂ[X]).eval z *
        Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * z)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨μ0, hμ0⟩ := hp
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))),
      gmFreq y (fun j => (a j : ℕ)) = gmFreq y (fun j => (b j : ℕ)) → a = b := by
    intro a _ b _ hab
    have h1 := gmFreq_injective hy hab
    funext j
    exact Fin.ext (congrFun h1 j)
  have hzero := PiTower.TijdemanZeroEstimate.expPoly_eq_zero_forall_imp
    (Finset.univ : Finset (Fin 4 → Fin (L1 + 1)))
    (fun μ => (Polynomial.C (aeval θ (p μ)) : ℂ[X]))
    (fun μ => gmFreq y (fun j => (μ j : ℕ))) hinj hall μ0 (Finset.mem_univ _)
  have hc0 := congrArg (fun q : ℂ[X] => q.coeff 0) hzero
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc0
  exact aeval_ne_zero_of_transcendental hθ hμ0 hc0

/-- Tijdeman zero-estimate step on `[0, S1)^5` (`L0 = 0`). -/
theorem gm_exists_grid_ne_zero {θ : ℂ} (hθ : Transcendental ℚ θ)
    {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]} (hp : ∃ μ, p μ ≠ 0)
    {S1 : ℕ} {X Y : ℝ} (hX : ∑ i, ‖x i‖ ≤ X) (hY : ∑ j, ‖y j‖ ≤ Y)
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 : ℕ) : ℝ) + 9 * (S1 * X) * (L1 * Y) < (S1 : ℝ) ^ 5) :
    ∃ s : Fin 5 → Fin S1, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hX0 : 0 ≤ X := (Finset.sum_nonneg fun i _ => norm_nonneg (x i)).trans hX
  have hY0 : 0 ≤ Y := (Finset.sum_nonneg fun j _ => norm_nonneg (y j)).trans hY
  have hinj : Function.Injective (fun s : Fin 5 → Fin S1 => gmGridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gmGridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S1 => gmGridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S1 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gmGridPt_le x _ (fun i => (s i).isLt.le) hX
  have hZzero : ∀ c ∈ Z, (∑ μ : Fin 4 → Fin (L1 + 1),
      (Polynomial.C (aeval θ (p μ)) : ℂ[X]).eval c *
        Complex.exp (gmFreq y (fun j => (μ j : ℕ)) * c)) = 0 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
    simpa [gmAuxFun] using hall s
  have hω : ∀ μ : Fin 4 → Fin (L1 + 1), ‖gmFreq y (fun j => (μ j : ℕ))‖ ≤ (L1 : ℝ) * Y :=
    fun μ => norm_gmFreq_le y _ (fun j => Nat.lt_succ_iff.mp (μ j).isLt) hY
  have hr : (0 : ℝ) ≤ (S1 : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  have hΩ : (0 : ℝ) ≤ (L1 : ℝ) * Y := mul_nonneg (Nat.cast_nonneg _) hY0
  have hbound := PiTower.TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound
    (fun μ : Fin 4 → Fin (L1 + 1) => (Polynomial.C (aeval θ (p μ)) : ℂ[X]))
    (fun μ : Fin 4 → Fin (L1 + 1) => gmFreq y (fun j => (μ j : ℕ)))
    (fun _ => 0) (fun _ => by simp) (gmAuxFun_ne_zero hθ hy hp) hr hω Z hZnorm hZzero
  have hrat := PiTower.TijdemanZeroEstimate.rat_bound_of_log_bound hr hΩ hbound
  have hsum : (∑ _μ : Fin 4 → Fin (L1 + 1), (0 + 1)) = (L1 + 1) ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, zero_add, mul_one]
  rw [hsum, hZcard] at hrat
  push_cast at hrat htij
  linarith

/-- Schwarz interpolation bound on `[0, S0)^5 ⊆ [0, S1)^5`. -/
theorem gm_schwarz_grid_bound {θ : ℂ} {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) {L1 : ℕ}
    {p : (Fin 4 → Fin (L1 + 1)) → ℤ[X]}
    {S0 S1 : ℕ} (hS : S0 ≤ S1) (hS1 : 1 ≤ S1) {X : ℝ} (hX0 : 0 < X) (hX : ∑ i, ‖x i‖ ≤ X)
    (hzero : ∀ s : Fin 5 → Fin S0, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) = 0)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (hcirc : ∀ w : ℂ, ‖w‖ = 5 * (S1 * X) → ‖gmAuxFun θ y p w‖ ≤ Bc)
    (s : Fin 5 → Fin S1) :
    ‖gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5) ≤ Bc := by
  classical
  have hinj : Function.Injective (fun s : Fin 5 → Fin S0 => gmGridPt x (fun i => (s i : ℕ))) := by
    intro s s' hss
    have h1 := gmGridPt_injective hx hss
    funext i
    exact Fin.ext (congrFun h1 i)
  let Z : Finset ℂ := Finset.univ.image (fun s : Fin 5 → Fin S0 => gmGridPt x (fun i => (s i : ℕ)))
  have hZcard : Z.card = S0 ^ 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hr0 : (0 : ℝ) < (S1 : ℝ) * X := mul_pos (by exact_mod_cast hS1) hX0
  have hZnorm : ∀ c ∈ Z, ‖c‖ ≤ (S1 : ℝ) * X := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact norm_gmGridPt_le x _ (fun i => ((t i).isLt.le).trans hS) hX
  have hZzero : ∀ c ∈ Z, gmAuxFun θ y p c = 0 := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    exact hzero t
  have hz0 : ‖gmGridPt x (fun i => (s i : ℕ))‖ ≤ (S1 : ℝ) * X :=
    norm_gmGridPt_le x _ (fun i => (s i).isLt.le) hX
  have hsch := PiTower.SchneiderEngine.schwarz_interpolation_bound
    (differentiable_gmAuxFun θ y p) Z hZzero hr0.le
    (by linarith : (S1 : ℝ) * X < 5 * ((S1 : ℝ) * X)) hBc hZnorm hz0 hcirc
  have hratio : (2 * ((S1 : ℝ) * X)) / (5 * ((S1 : ℝ) * X) - (S1 : ℝ) * X) = 1 / 2 := by
    field_simp; ring
  rw [hratio, hZcard] at hsch
  have h2pos : (0 : ℝ) < 2 ^ (S0 ^ 5) := by positivity
  calc ‖gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ)))‖ * 2 ^ (S0 ^ 5)
      ≤ Bc * (1 / 2) ^ (S0 ^ 5) * 2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right hsch h2pos.le
    _ = Bc := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Unknowns count for the `5 × 4` Siegel system. -/
def gmParamN (δ S L1 : ℕ) : ℕ := (L1 + 1) ^ 4 * (δ * gmParamT S L1 + 1)

/-- Explicit natural-number bound for `‖P(θ)‖ * 2 ^ (S0 ^ 5)` produced by one pure `5 × 4` step. -/
def gmFinalNat (D δ h Θn Xn Yn ρn S L1 : ℕ) : ℕ :=
  (h * Θn ^ δ) ^ gmParamT S L1 *
    (gmParamN δ S L1 ^ 2 * gmWordLen D h S L1 * Θn ^ (δ * gmParamT S L1) *
      3 ^ (5 * S * Xn * L1 * Yn)) *
    (D.factorial * (gmParamN δ S L1 ^ 2 * gmWordLen D h S L1 ^ 2) ^ D *
      Θn ^ (2 * D * δ * gmParamT S L1) * ρn)

private theorem gmParamT_mono {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gmParamT S0 L1 ≤ gmParamT S1 L1 :=
  Nat.mul_le_mul_right L1 (Nat.mul_le_mul_left 20 hS)

private theorem gmParamN_mono (δ : ℕ) {S0 S1 : ℕ} (hS : S0 ≤ S1) (L1 : ℕ) :
    gmParamN δ S0 L1 ≤ gmParamN δ S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gmParamT_mono hS L1)) _)

private theorem gmWordLen_mono {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) {S0 S1 : ℕ} (hS : S0 ≤ S1)
    (L1 : ℕ) : gmWordLen D h S0 L1 ≤ gmWordLen D h S1 L1 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hD hh) (gmParamT_mono hS L1))

private theorem one_le_gmWordLen {D h : ℕ} (hD : 1 ≤ D) (hh : 1 ≤ h) (S L1 : ℕ) :
    1 ≤ gmWordLen D h S L1 := by
  unfold gmWordLen
  exact Nat.succ_le_of_lt (by positivity)

/-- One step of Gel'fond–Waldschmidt's pure-exponential `5 × 4` method (no `hgx` assumption). -/
theorem gm_core_step {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hbδ : b.natDegree ≤ δ) (hbh : polyLen b ≤ h) (hh : 1 ≤ h)
    (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j)))
    {Θn Xn Yn ρn : ℕ} (hΘ1 : 1 ≤ Θn) (hΘ : ‖θ‖ ≤ Θn) (hX1 : 1 ≤ Xn)
    (hX : ∑ i, ‖x i‖ ≤ Xn) (hY : ∑ j, ‖y j‖ ≤ Yn) (k0 : Fin D)
    (hρ : ∑ j, ‖β j‖ ≤ ρn * ‖β k0‖)
    {S0 S1 L1 : ℕ} (hS0 : 1 ≤ S0) (hS01 : S0 ≤ S1)
    (hcount : 2 * (S0 ^ 5 * D ^ 2 * (2 * (δ * gmParamT S0 L1) + 1)) ≤
      (L1 + 1) ^ 4 * (δ * gmParamT S0 L1 + 1))
    (htij : (5 / 2 : ℝ) * (((L1 + 1) ^ 4 : ℕ) : ℝ) + 9 * (S1 * Xn) * (L1 * Yn) < (S1 : ℝ) ^ 5) :
    ∃ P : ℤ[X], P ≠ 0 ∧
      P.natDegree ≤ 2 * D * δ * gmParamT S1 L1 ∧
      polyLen P ≤ D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D ∧
      ‖aeval θ P‖ * 2 ^ (S0 ^ 5) ≤ (gmFinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
  classical
  have hS1 : 1 ≤ S1 := hS0.trans hS01
  have hT01 := gmParamT_mono hS01 L1
  have hN01 := gmParamN_mono δ hS01 L1
  have hB01 := gmWordLen_mono hD hh hS01 L1
  have hB0 := one_le_gmWordLen hD hh S0 L1
  have hB1 := one_le_gmWordLen hD hh S1 L1
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  have hbθ : aeval θ b ≠ 0 := aeval_ne_zero_of_transcendental hθ hb
  have hΘ1' : (1 : ℝ) ≤ (Θn : ℝ) := by exact_mod_cast hΘ1
  have hw0 : ∀ (s : Fin 5 → Fin S0) (μ : Fin 4 → Fin (L1 + 1)),
      Rep θ β b (gmParamT S0 L1) (δ * gmParamT S0 L1) (gmWordLen D h S0 L1)
        (gmWord (fun i j => Complex.exp (x i * y j)) (fun i => (s i : ℕ))
          (fun j => (μ j : ℕ))) :=
    fun s μ => rep_gmWord hgE hbδ hbh hD hh _ _ (fun i => (s i).isLt.le)
      (fun j => Nat.lt_succ_iff.mp (μ j).isLt)
  obtain ⟨p, hpne, hpdeg, hplen, hpzero⟩ := gm_siegel_step hw0 hS0 hD hB0 hcount
  have hzero : ∀ s : Fin 5 → Fin S0, gmAuxFun θ y p (gmGridPt x (fun i => (s i : ℕ))) = 0 := by
    intro s
    rw [gmAuxFun_gridPt]
    have h1 := hpzero s k0
    have h2 := (mul_eq_zero.mp h1).resolve_right hβk
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hbθ)
  obtain ⟨s1, hs1⟩ := gm_exists_grid_ne_zero hθ hx hy hpne (S1 := S1) hX hY htij
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℕ, Lp = (δ * gmParamT S0 L1 + 1) *
      ((L1 + 1) ^ 4 * (δ * gmParamT S0 L1 + 1) * gmWordLen D h S0 L1) := ⟨_, rfl⟩
  rw [← hLp] at hplen
  have hpnorm : ∀ μ, ‖aeval θ (p μ)‖ ≤ (Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1) := by
    intro μ
    refine (norm_aeval_le_polyLen θ (p μ) hΘ1' hΘ (hpdeg μ)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hplen μ) (by positivity)
  have hS1' : (1 : ℝ) ≤ (S1 : ℝ) := by exact_mod_cast hS1
  have hX1' : (1 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (Xn : ℝ) := by linarith
  have hRm0 : (0 : ℝ) ≤ 5 * ((S1 : ℝ) * (Xn : ℝ)) := by positivity
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = (((L1 + 1) ^ 4 : ℕ) : ℝ) *
      ((Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1)) *
      Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hcirc : ∀ w : ℂ, ‖w‖ = 5 * ((S1 : ℝ) * (Xn : ℝ)) → ‖gmAuxFun θ y p w‖ ≤ Bc := by
    intro w hw
    rw [hBc]
    exact norm_gmAuxFun_le hpnorm hRm0 hY (le_of_eq hw)
  have hsch := gm_schwarz_grid_bound hx hS01 hS1 hXpos hX hzero hBc0 hcirc s1
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = gmAuxFun θ y p (gmGridPt x (fun i => (s1 i : ℕ))) := ⟨_, rfl⟩
  rw [← hξdef] at hsch hs1
  have hξrep : Rep θ β b (gmParamT S1 L1) (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
      ((L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1)) ξ := by
    rw [hξdef, gmAuxFun_gridPt]
    have h1 := rep_sum (θ := θ) (β := β) (b := b)
      (Finset.univ : Finset (Fin 4 → Fin (L1 + 1)))
      (fun μ => aeval θ (p μ) * gmWord (fun i j => Complex.exp (x i * y j))
        (fun i => (s1 i : ℕ)) (fun j => (μ j : ℕ)))
      (T := gmParamT S1 L1) (d := δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
      (h := Lp * gmWordLen D h S1 L1)
      (fun μ _ => ((rep_gmWord hgE hbδ hbh hD hh _ _ (fun i => (s1 i).isLt.le)
          (fun j => Nat.lt_succ_iff.mp (μ j).isLt)).poly_mul (p μ)).mono
          (Nat.add_le_add_right (hpdeg μ) _) (Nat.mul_le_mul_right _ (hplen μ)))
    have hcard : (Finset.univ : Finset (Fin 4 → Fin (L1 + 1))).card = (L1 + 1) ^ 4 := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at h1
    exact h1
  have hLp1 : 1 ≤ Lp := by
    rw [hLp]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by positivity) hB0))
  have hhF : 1 ≤ (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hLp1 hB1))
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ :=
    norm_step hθ hb hβ hhF hs1 hξrep hΘ1' hΘ k0
  have hF_le : (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) ≤
      gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2 := by
    have e : (L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1) =
        gmParamN δ S0 L1 ^ 2 * (gmWordLen D h S0 L1 * gmWordLen D h S1 L1) := by
      rw [hLp]; unfold gmParamN; ring
    rw [e]
    calc gmParamN δ S0 L1 ^ 2 * (gmWordLen D h S0 L1 * gmWordLen D h S1 L1)
        ≤ gmParamN δ S1 L1 ^ 2 * (gmWordLen D h S1 L1 * gmWordLen D h S1 L1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) (Nat.mul_le_mul_right _ hB01)
      _ = gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2 := by ring
  have hdM_le : D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1) ≤ 2 * D * δ * gmParamT S1 L1 := by
    calc D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)
        ≤ D * (δ * gmParamT S1 L1 + δ * gmParamT S1 L1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT01) _)
      _ = 2 * D * δ * gmParamT S1 L1 := by ring
  refine ⟨P, hPne, hPdeg.trans hdM_le,
    hPlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D)), ?_⟩
  have hβpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = D.factorial *
      ((L1 + 1) ^ 4 * (Lp * gmWordLen D h S1 L1)) ^ D := ⟨_, rfl⟩
  rw [← hG] at hPnorm
  have h1 : ‖aeval θ P‖ * ‖β k0‖ ≤
      (‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
        (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ))) * ‖β k0‖ := by
    calc ‖aeval θ P‖ * ‖β k0‖
        ≤ ‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * ∑ j, ‖β j‖) := hPnorm
      _ ≤ ‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
            (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) *
            ((ρn : ℝ) * ‖β k0‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ (by positivity)) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hβpos
  have hbnorm : ‖aeval θ b‖ ≤ ((h * Θn ^ δ : ℕ) : ℝ) := by
    refine (norm_aeval_le_polyLen θ b hΘ1' hΘ hbδ).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbh) (by positivity)
  have hexp : Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ)))) ≤
      ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he : (L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))) =
        ((5 * S1 * Xn * L1 * Yn : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [he, Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have hBc_le : Bc ≤ ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 *
      Θn ^ (δ * gmParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) := by
    have hnat : (L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) ≤
        gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) := by
      have e : (L1 + 1) ^ 4 * Lp = gmParamN δ S0 L1 ^ 2 * gmWordLen D h S0 L1 := by
        rw [hLp]; unfold gmParamN; ring
      rw [e]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left hN01 2) hB01)
        (Nat.pow_le_pow_right hΘ1 (Nat.mul_le_mul_left _ hT01))
    have hcast : (((L1 + 1) ^ 4 : ℕ) : ℝ) * ((Lp : ℝ) * (Θn : ℝ) ^ (δ * gmParamT S0 L1)) =
        (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hBc, hcast]
    have hnat' : (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) ≤
        ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (((L1 + 1) ^ 4 * Lp * Θn ^ (δ * gmParamT S0 L1) : ℕ) : ℝ) *
          Real.exp ((L1 : ℝ) * (Yn : ℝ) * (5 * ((S1 : ℝ) * (Xn : ℝ))))
        ≤ ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 * Θn ^ (δ * gmParamT S1 L1) : ℕ) : ℝ) *
          ((3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) :=
          mul_le_mul hnat' hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hG_le : (G : ℝ) * (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ) ≤
      ((D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
        Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn : ℕ) : ℝ) := by
    have hnat : G * Θn ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * ρn ≤
        D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
          Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn := by
      rw [hG]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le D))
        (Nat.pow_le_pow_right hΘ1 hdM_le))
    exact_mod_cast hnat
  calc ‖aeval θ P‖ * 2 ^ (S0 ^ 5)
      ≤ (‖aeval θ b‖ ^ gmParamT S1 L1 * ‖ξ‖ * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ))) *
          2 ^ (S0 ^ 5) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖aeval θ b‖ ^ gmParamT S1 L1 * (‖ξ‖ * 2 ^ (S0 ^ 5)) * ((G : ℝ) *
          (Θn : ℝ) ^ (D * (δ * gmParamT S0 L1 + δ * gmParamT S1 L1)) * (ρn : ℝ)) := by ring
    _ ≤ ((h * Θn ^ δ : ℕ) : ℝ) ^ gmParamT S1 L1 *
          ((gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 *
            Θn ^ (δ * gmParamT S1 L1) * 3 ^ (5 * S1 * Xn * L1 * Yn) : ℕ) : ℝ) *
          ((D.factorial * (gmParamN δ S1 L1 ^ 2 * gmWordLen D h S1 L1 ^ 2) ^ D *
            Θn ^ (2 * D * δ * gmParamT S1 L1) * ρn : ℕ) : ℝ) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbnorm _)
          (hsch.trans hBc_le) (by positivity) (by positivity)) hG_le (by positivity) (by positivity)
    _ = (gmFinalNat D δ h Θn Xn Yn ρn S1 L1 : ℝ) := by
        unfold gmFinalNat; push_cast; ring

/-! ### Parameter choice `S0 = m^4`, `S1 = M0 * m^4`, `L1 = 2 * D * m^5` -/

private theorem gmParamT_le (D M0 : ℕ) {m : ℕ} (_hm : 1 ≤ m) :
    gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) ≤ (40 * D * M0) * m ^ 9 := by
  unfold gmParamT
  exact le_of_eq (by ring)

private theorem gmParamN_le {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5) ≤
      (81 * D ^ 4 * (δ * (40 * D * M0) + 1)) * m ^ 29 := by
  unfold gmParamN
  have h5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  have h9 : 1 ≤ m ^ 9 := Nat.one_le_pow _ _ hm
  have hT := gmParamT_le D M0 hm
  have a1 : (2 * D * m ^ 5 + 1) ^ 4 ≤ 81 * D ^ 4 * m ^ 20 := by
    have h1 : 2 * D * m ^ 5 + 1 ≤ 3 * D * m ^ 5 := by nlinarith
    calc (2 * D * m ^ 5 + 1) ^ 4 ≤ (3 * D * m ^ 5) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 81 * D ^ 4 * m ^ 20 := by ring
  have a2 : δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1 ≤ (δ * (40 * D * M0) + 1) * m ^ 9 := by
    calc δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1
        ≤ δ * ((40 * D * M0) * m ^ 9) + m ^ 9 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hT) h9
      _ = (δ * (40 * D * M0) + 1) * m ^ 9 := by ring
  calc (2 * D * m ^ 5 + 1) ^ 4 * (δ * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) + 1)
      ≤ (81 * D ^ 4 * m ^ 20) * ((δ * (40 * D * M0) + 1) * m ^ 9) := Nat.mul_le_mul a1 a2
    _ = (81 * D ^ 4 * (δ * (40 * D * M0) + 1)) * m ^ 29 := by ring

private theorem ebn_gmParamN {D : ℕ} (hD : 1 ≤ D) (δ M0 : ℕ) :
    EBN (fun m => gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5)) :=
  ebn_poly _ 29 fun _ hm => gmParamN_le hD δ M0 hm

private theorem ebn_gmWordLen (D h M0 : ℕ) :
    EBN (fun m => gmWordLen D h (M0 * m ^ 4) (2 * D * m ^ 5)) :=
  ebn_mul (ebn_const (D ^ 20))
    (ebn_const_pow (D * h) (40 * D * M0) fun _ hm => gmParamT_le D M0 hm)

private theorem ebn_gmTheta_pow (D M0 Θn k : ℕ) :
    EBN (fun m => Θn ^ (k * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5))) := by
  refine ebn_const_pow Θn (k * (40 * D * M0)) fun m hm => ?_
  calc k * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5)
      ≤ k * ((40 * D * M0) * m ^ 9) := Nat.mul_le_mul_left _ (gmParamT_le D M0 hm)
    _ = k * (40 * D * M0) * m ^ 9 := by ring

private theorem ebn_gmLenBound {D : ℕ} (hD : 1 ≤ D) (δ h M0 : ℕ) :
    EBN (fun m => D.factorial *
      (gmParamN δ (M0 * m ^ 4) (2 * D * m ^ 5) ^ 2 *
        gmWordLen D h (M0 * m ^ 4) (2 * D * m ^ 5) ^ 2) ^ D) :=
  ebn_mul (ebn_const _)
    (ebn_pow (ebn_mul (ebn_pow (ebn_gmParamN hD δ M0) 2) (ebn_pow (ebn_gmWordLen D h M0) 2)) D)

private theorem ebn_gmFinalNat {D : ℕ} (hD : 1 ≤ D) (δ h Θn Xn Yn ρn M0 : ℕ) :
    EBN (fun m => gmFinalNat D δ h Θn Xn Yn ρn (M0 * m ^ 4) (2 * D * m ^ 5)) := by
  unfold gmFinalNat
  refine ebn_mul (ebn_mul ?_ ?_) ?_
  · exact ebn_const_pow (h * Θn ^ δ) (40 * D * M0) fun _ hm => gmParamT_le D M0 hm
  · refine ebn_mul (ebn_mul (ebn_mul (ebn_pow (ebn_gmParamN hD δ M0) 2)
      (ebn_gmWordLen D h M0)) (ebn_gmTheta_pow D M0 Θn δ)) ?_
    exact ebn_const_pow 3 (10 * D * M0 * Xn * Yn) fun _ _ => le_of_eq (by ring)
  · exact ebn_mul (ebn_mul (ebn_gmLenBound hD δ h M0) (ebn_gmTheta_pow D M0 Θn (2 * D * δ)))
      (ebn_const ρn)

private theorem gm_count_ok {D : ℕ} (hD : 1 ≤ D) (m t : ℕ) :
    2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1)) ≤
      (2 * D * m ^ 5 + 1) ^ 4 * (t + 1) := by
  have h1 : 2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1)) + 2 * ((m ^ 4) ^ 5 * D ^ 2) =
      4 * D ^ 2 * m ^ 20 * (t + 1) := by ring
  have hD24 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD (by norm_num)
  have h4_16 : 4 * D ^ 2 ≤ 16 * D ^ 4 := by nlinarith
  calc 2 * ((m ^ 4) ^ 5 * D ^ 2 * (2 * t + 1))
      ≤ 4 * D ^ 2 * m ^ 20 * (t + 1) := Nat.le.intro h1
    _ ≤ 16 * D ^ 4 * m ^ 20 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_16)
    _ = (2 * D * m ^ 5) ^ 4 * (t + 1) := by ring
    _ ≤ (2 * D * m ^ 5 + 1) ^ 4 * (t + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 4)

private theorem gm_tijdeman_ok {D : ℕ} (hD : 1 ≤ D) (Xn Yn : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (5 / 2 : ℝ) * (((2 * D * m ^ 5 + 1) ^ 4 : ℕ) : ℝ) +
        9 * (((405 * D ^ 4 + 18 * D * Xn * Yn + 2) * m ^ 4 : ℕ) * (Xn : ℝ)) *
          (((2 * D * m ^ 5 : ℕ) : ℝ) * (Yn : ℝ)) <
      (((405 * D ^ 4 + 18 * D * Xn * Yn + 2) * m ^ 4 : ℕ) : ℝ) ^ 5 := by
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 405 * D ^ 4 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  rw [← hM0]
  have hM1 : 1 ≤ M0 := by omega
  have hconst : 405 * D ^ 4 + 36 * D * M0 * Xn * Yn < 2 * M0 ^ 5 := by
    have h25 : M0 ^ 2 ≤ M0 ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h3 : 405 * D ^ 4 ≤ M0 * (405 * D ^ 4) := Nat.le_mul_of_pos_left _ hM1
    have h4 : M0 ^ 2 = M0 * (405 * D ^ 4) + M0 * (18 * D * Xn * Yn) + 2 * M0 := by
      rw [sq]
      nth_rewrite 2 [hM0]
      ring
    have h5 : 36 * D * M0 * Xn * Yn = 2 * (M0 * (18 * D * Xn * Yn)) := by ring
    omega
  have h5 : 1 ≤ m ^ 5 := Nat.one_le_pow _ _ hm
  have h920 : m ^ 9 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by norm_num)
  have a1 : (2 * D * m ^ 5 + 1) ^ 4 ≤ 81 * D ^ 4 * m ^ 20 := by
    have h1 : 2 * D * m ^ 5 + 1 ≤ 3 * D * m ^ 5 := by nlinarith
    calc (2 * D * m ^ 5 + 1) ^ 4 ≤ (3 * D * m ^ 5) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 81 * D ^ 4 * m ^ 20 := by ring
  have hnat : 5 * (2 * D * m ^ 5 + 1) ^ 4 +
      18 * (M0 * m ^ 4 * Xn) * (2 * D * m ^ 5 * Yn) < 2 * (M0 * m ^ 4) ^ 5 := by
    have e : 18 * (M0 * m ^ 4 * Xn) * (2 * D * m ^ 5 * Yn) =
        36 * D * M0 * Xn * Yn * m ^ 9 := by ring
    rw [e]
    calc 5 * (2 * D * m ^ 5 + 1) ^ 4 + 36 * D * M0 * Xn * Yn * m ^ 9
        ≤ 5 * (81 * D ^ 4 * m ^ 20) + 36 * D * M0 * Xn * Yn * m ^ 20 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ h920)
      _ = (405 * D ^ 4 + 36 * D * M0 * Xn * Yn) * m ^ 20 := by ring
      _ < 2 * M0 ^ 5 * m ^ 20 := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 * (M0 * m ^ 4) ^ 5 := by ring
  have hreal : (5 : ℝ) * (((2 * D * m ^ 5 + 1) ^ 4 : ℕ) : ℝ) +
      18 * (((M0 * m ^ 4 : ℕ) : ℝ) * (Xn : ℝ)) * (((2 * D * m ^ 5 : ℕ) : ℝ) * (Yn : ℝ)) <
      2 * (((M0 * m ^ 4 : ℕ) : ℝ)) ^ 5 := by
    exact_mod_cast hnat
  linarith

/-- Sequence of small polynomial values at `θ` produced by the pure `5 × 4` grid. -/
theorem gm_core_seq {θ : ℂ} (hθ : Transcendental ℚ θ) {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {D : ℕ} (hD : 1 ≤ D) {β : Fin D → ℂ} {b : ℤ[X]} (hb : b ≠ 0)
    (hβ : ∀ q : Fin D → ℤ[X], ∑ i, aeval θ (q i) * β i = 0 → ∀ i, q i = 0)
    {δ h : ℕ} (hgE : ∀ i j, Rep θ β b 1 δ h (Complex.exp (x i * y j))) :
    ∃ c W W' : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ c * m ^ 9 ∧
      polyLen P ≤ W ^ (m ^ 9) ∧ ‖aeval θ P‖ * 2 ^ (m ^ 20) ≤ (W' : ℝ) ^ (m ^ 9) := by
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℕ, δ' = max δ b.natDegree := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℕ, h' = max (max h (polyLen b)) 1 := ⟨_, rfl⟩
  have hbδ : b.natDegree ≤ δ' := by rw [hδ']; exact le_max_right _ _
  have hbh : polyLen b ≤ h' := by rw [hh']; exact (le_max_right _ _).trans (le_max_left _ _)
  have hh1 : 1 ≤ h' := by rw [hh']; exact le_max_right _ _
  have hδδ : δ ≤ δ' := by rw [hδ']; exact le_max_left _ _
  have hhh : h ≤ h' := by rw [hh']; exact (le_max_left _ _).trans (le_max_left _ _)
  have hgE' : ∀ i j, Rep θ β b 1 δ' h' (Complex.exp (x i * y j)) :=
    fun i j => (hgE i j).mono hδδ hhh
  obtain ⟨k0, -⟩ : ∃ k0 : Fin D, True := ⟨⟨0, hD⟩, trivial⟩
  have hβk : β k0 ≠ 0 := beta_ne_zero hβ k0
  obtain ⟨Θn, hΘn⟩ : ∃ Θn : ℕ, Θn = ⌈‖θ‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Xn, hXn⟩ : ∃ Xn : ℕ, Xn = ⌈∑ i, ‖x i‖⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Yn, hYn⟩ : ∃ Yn : ℕ, Yn = ⌈∑ j, ‖y j‖⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρn, hρn⟩ : ∃ ρn : ℕ, ρn = ⌈(∑ j, ‖β j‖) / ‖β k0‖⌉₊ := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θn := by omega
  have hΘ : ‖θ‖ ≤ (Θn : ℝ) := by rw [hΘn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hX1 : 1 ≤ Xn := by omega
  have hX : ∑ i, ‖x i‖ ≤ (Xn : ℝ) := by
    rw [hXn]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hY : ∑ j, ‖y j‖ ≤ (Yn : ℝ) := by rw [hYn]; exact Nat.le_ceil _
  have hρ : ∑ j, ‖β j‖ ≤ (ρn : ℝ) * ‖β k0‖ := by
    have hpos : 0 < ‖β k0‖ := norm_pos_iff.mpr hβk
    exact (div_le_iff₀ hpos).mp (by rw [hρn]; exact Nat.le_ceil _)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 405 * D ^ 4 + 18 * D * Xn * Yn + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M0 := by omega
  obtain ⟨W, hW⟩ := ebn_gmLenBound hD δ' h' M0
  obtain ⟨W', hW'⟩ := ebn_gmFinalNat hD δ' h' Θn Xn Yn ρn M0
  refine ⟨2 * D * δ' * (40 * D * M0), W, W', fun m hm => ?_⟩
  have hS0 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have hS01 : m ^ 4 ≤ M0 * m ^ 4 := Nat.le_mul_of_pos_left _ hM1
  have htij := gm_tijdeman_ok hD Xn Yn hm
  rw [← hM0] at htij
  obtain ⟨P, hPne, hPdeg, hPlen, hPnorm⟩ := gm_core_step hθ hx hy hD hb hβ hbδ hbh hh1 hgE'
    hΘ1 hΘ hX1 hX hY k0 hρ hS0 hS01 (gm_count_ok hD m _) htij
  refine ⟨P, hPne, ?_, hPlen.trans (hW m hm), ?_⟩
  · calc P.natDegree ≤ 2 * D * δ' * gmParamT (M0 * m ^ 4) (2 * D * m ^ 5) := hPdeg
      _ ≤ 2 * D * δ' * ((40 * D * M0) * m ^ 9) :=
          Nat.mul_le_mul_left _ (gmParamT_le D M0 hm)
      _ = 2 * D * δ' * (40 * D * M0) * m ^ 9 := by ring
  · have hm20 : (m ^ 4) ^ 5 = m ^ 20 := by ring
    rw [hm20] at hPnorm
    exact hPnorm.trans (by exact_mod_cast hW' m hm)

/-- **Waldschmidt's Pure-Exponential Small Transcendence Degree Engine (`gm_trdeg_two_five_four`):**
If `x : Fin 5 → ℂ` and `y : Fin 4 → ℂ` are each `ℚ`-linearly independent, then for NO complex
number `θ` are the twenty pure exponentials `Complex.exp (x i * y j)` all algebraic over `ℚ⟮θ⟯`. -/
theorem gm_trdeg_two_five_four {x : Fin 5 → ℂ} {y : Fin 4 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) (θ : ℂ) :
    ¬ ∀ (i : Fin 5) (j : Fin 4), IsAlgebraic ℚ⟮θ⟯ (Complex.exp (x i * y j)) := by
  intro hEa
  by_cases hθ : Transcendental ℚ θ
  · obtain ⟨D, β, b, δ, h, hD, hb, hβ, hrep⟩ :=
      exists_package hθ (fun q : Fin 5 × Fin 4 => Complex.exp (x q.1 * y q.2))
        (fun q => hEa q.1 q.2)
    exact gelfond_contradiction hθ
      (gm_core_seq hθ hx hy hD hb hβ (fun i j => hrep (i, j)))
  · have hθalg : IsAlgebraic ℚ θ := not_not.mp hθ
    have _ : Algebra.IsAlgebraic ℚ ℚ⟮θ⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hθalg.isIntegral
    have hx2 : LinearIndependent ℚ (fun i : Fin 2 => x (Fin.castLE (by decide) i)) :=
      hx.comp _ (Fin.castLE_injective _)
    have hy3 : LinearIndependent ℚ (fun j : Fin 3 => y (Fin.castLE (by decide) j)) :=
      hy.comp _ (Fin.castLE_injective _)
    obtain ⟨i, j, hij⟩ := PiTower.SixExponentials.t1_4a _ _ hx2 hy3
    exact hij ((hEa _ _).restrictScalars ℚ)

end PureGmFiveFourEngine

/-- The 8-element shifted pure `π^π` window `{piPowPiShift m, …, piPowPiShift (m + 7)}`. -/
noncomputable def piPowPiWindow (m : ℤ) : Set ℝ :=
  (fun d : ℕ => piPowPiShift (m + (d : ℤ))) '' (Finset.range 8 : Set ℕ)

/-- Pure `π`-power 5-tuple `x = (1, π, π^2, π^3, π^4)` in `ℂ`. -/
private noncomputable def piX5 : Fin 5 → ℂ :=
  fun i => (Real.pi : ℂ) ^ (i : ℕ)

/-- Shifted `π`-log 4-tuple `y_j = π^(m + j) * log π` (`j : Fin 4`) in `ℂ`. -/
private noncomputable def piY4Shift (m : ℤ) : Fin 4 → ℂ :=
  fun j => ((Real.pi ^ (m + (j : ℤ)) * Real.log Real.pi : ℝ) : ℂ)

private theorem linearIndependent_piX5 : LinearIndependent ℚ piX5 :=
  PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex 5

private theorem linearIndependent_piY4Shift (m : ℤ) :
    LinearIndependent ℚ (piY4Shift m) := by
  have h4 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex 4
  have hfac : ((Real.pi ^ m * Real.log Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (zpow_ne_zero m Real.pi_ne_zero) PiTower.log_pi_ne_zero)
  rw [Fintype.linearIndependent_iff] at h4 ⊢
  intro c hc
  apply h4 c
  have h0 : (∑ j : Fin 4, c j • (Real.pi : ℂ) ^ (j : ℕ)) *
      ((Real.pi ^ m * Real.log Real.pi : ℝ) : ℂ) = 0 := by
    rw [Finset.sum_mul, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc]
    congr 1
    simp only [piY4Shift]
    rw [zpow_add₀ Real.pi_ne_zero, zpow_natCast]
    push_cast; ring
  exact (mul_eq_zero.mp h0).resolve_right hfac

private theorem exp_piX5_mul_piY4Shift (m : ℤ) (i : Fin 5) (j : Fin 4) :
    Complex.exp (piX5 i * piY4Shift m j) =
      ((piPowPiShift (m + (((i : ℕ) + (j : ℕ) : ℕ) : ℤ)) : ℝ) : ℂ) := by
  unfold piPowPiShift
  rw [← cexp_logPi_mul_eq_pi_rpow]
  congr 1
  simp only [piX5, piY4Shift]
  have hz : Real.pi ^ (m + (((i : ℕ) + (j : ℕ) : ℕ) : ℤ)) =
      Real.pi ^ (i : ℕ) * Real.pi ^ (m + (j : ℤ)) := by
    have heq : m + (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) = ((i : ℕ) : ℤ) + (m + (j : ℤ)) := by
      push_cast; ring
    rw [heq, zpow_add₀ Real.pi_ne_zero, zpow_natCast]
  rw [hz]
  push_cast; ring

/-- Over every simple extension `ℚ⟮θ⟯` (`θ : ℂ`), at least one of the 8 real numbers
`piPowPiShift m, …, piPowPiShift (m + 7)` is transcendental over `ℚ⟮θ⟯`. -/
theorem exists_transcendental_over_simple_adjoin_piPowPiWindow (m : ℤ) (θ : ℂ) :
    ∃ d ∈ Finset.range 8,
      Transcendental ℚ⟮θ⟯ ((piPowPiShift (m + (d : ℤ)) : ℝ) : ℂ) := by
  by_contra hcon
  push Not at hcon
  refine gm_trdeg_two_five_four linearIndependent_piX5 (linearIndependent_piY4Shift m) θ
    (fun i j => ?_)
  rw [exp_piX5_mul_piY4Shift]
  have hd : (i : ℕ) + (j : ℕ) ∈ Finset.range 8 := by
    rw [Finset.mem_range]
    have hi := i.isLt
    have hj := j.isLt
    omega
  exact not_not.mp (hcon _ hd)

/-- **Shift-Uniform Pure Algebraic Independence Pair (`exists_algebraicIndependent_pair_piPowPiWindow`):**
For every integer shift `m : ℤ`, there exist two indices `d₁ < d₂` in `{0, …, 7}` such that
`![piPowPiShift (m + d₁), piPowPiShift (m + d₂)]` is algebraically independent over `ℚ`. -/
theorem exists_algebraicIndependent_pair_piPowPiWindow (m : ℤ) :
    ∃ d₁ ∈ Finset.range 8, ∃ d₂ ∈ Finset.range 8,
      d₁ < d₂ ∧
      AlgebraicIndependent ℚ ![piPowPiShift (m + (d₁ : ℤ)), piPowPiShift (m + (d₂ : ℤ))] := by
  obtain ⟨d₀, hd₀, htr₀⟩ := exists_transcendental_over_simple_adjoin_piPowPiWindow m 0
  have htr₀_Q : Transcendental ℚ ((piPowPiShift (m + (d₀ : ℤ)) : ℝ) : ℂ) :=
    Transcendental.of_tower_top ℚ htr₀
  obtain ⟨d₁, hd₁, htr₁⟩ :=
    exists_transcendental_over_simple_adjoin_piPowPiWindow m
      ((piPowPiShift (m + (d₀ : ℤ)) : ℝ) : ℂ)
  have hindC := PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental htr₀_Q htr₁
  let ιR : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hinj : Function.Injective ιR := Complex.ofReal_injective
  have hindR : AlgebraicIndependent ℚ
      ![piPowPiShift (m + (d₀ : ℤ)), piPowPiShift (m + (d₁ : ℤ))] := by
    rw [← AlgHom.algebraicIndependent_iff ιR hinj]
    convert hindC using 1
    funext i
    fin_cases i <;> rfl
  have hne : d₀ ≠ d₁ := by
    intro heq
    subst heq
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
    have hP0 : MvPolynomial.aeval
        ![piPowPiShift (m + (d₀ : ℤ)), piPowPiShift (m + (d₀ : ℤ))] P = 0 := by
      simp [P]
    have hPz := (algebraicIndependent_iff.mp hindR) P hP0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℚ => q.coeff (Finsupp.single 0 1)) hPz
    have h10 : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    simp [P, MvPolynomial.coeff_X, h10] at hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨d₀, hd₀, d₁, hd₁, hlt, hindR⟩
  · refine ⟨d₁, hd₁, d₀, hd₀, hgt, ?_⟩
    let swap : Fin 2 → Fin 2 := ![1, 0]
    have hswap : Function.Injective swap := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | simp [swap] at hab
    have hcomp := hindR.comp swap hswap
    convert hcomp using 1
    funext i
    fin_cases i <;> rfl

/-- **Shift-Uniform Pure `trdeg ≥ 2` Theorem (`two_le_trdeg_piPowPiShift_window`):**
For every `m : ℤ`, both the `ℚ`-subalgebra and the `ℚ`-subfield generated by the 8-element set
`piPowPiWindow m = {piPowPiShift m, …, piPowPiShift (m + 7)}` have transcendence degree `≥ 2`. -/
theorem two_le_trdeg_piPowPiShift_window (m : ℤ) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (piPowPiWindow m)) ∧
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (piPowPiWindow m)) := by
  obtain ⟨d₁, hd₁, d₂, hd₂, _, hind⟩ := exists_algebraicIndependent_pair_piPowPiWindow m
  have hm₁ : piPowPiShift (m + (d₁ : ℤ)) ∈ piPowPiWindow m := ⟨d₁, hd₁, rfl⟩
  have hm₂ : piPowPiShift (m + (d₂ : ℤ)) ∈ piPowPiWindow m := ⟨d₂, hd₂, rfl⟩
  exact ⟨PiTower.PiTowerTrdegTwo.two_le_trdeg_adjoin_of_pair hm₁ hm₂ hind,
    PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hm₁ hm₂ hind⟩

/-- The finite 8-element positive-shift set `{π^π, π^(π^2), …, π^(π^8)}` (excluding `π`). -/
noncomputable def piPowPiSetOneToEight : Set ℝ :=
  (fun k : ℕ => Real.pi ^ (Real.pi ^ k)) '' (Finset.Icc 1 8 : Set ℕ)

/-- The infinite positive-shift family `{π^(π^k) : k ≥ 1}` (excluding `π`). -/
def piPowPiPosFamily : Set ℝ :=
  {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = Real.pi ^ (Real.pi ^ k)}

/-- Explicit exclusion of `π = π^(π^0)`: `π ∉ piPowPiPosFamily` and `π ∉ piPowPiSetOneToEight`. -/
theorem pi_not_mem_piPowPiPosFamily :
    Real.pi ∉ piPowPiPosFamily ∧ Real.pi ∉ piPowPiSetOneToEight := by
  have hnot_pos : Real.pi ∉ piPowPiPosFamily := by
    rintro ⟨k, hk1, hpi_eq⟩
    have hshift : piPowPiShift (k : ℤ) = Real.pi := by
      rw [piPowPiShift_natCast]
      exact hpi_eq.symm
    have hk0 : (k : ℤ) = 0 := (piPowPiShift_eq_pi_iff (k : ℤ)).mp hshift
    omega
  refine ⟨hnot_pos, fun hmem => hnot_pos ?_⟩
  rcases hmem with ⟨k, hk, hk_eq⟩
  exact ⟨k, (Finset.mem_Icc.mp hk).1, hk_eq.symm⟩

/-- **Pure Positive-Shift Algebraic Independence Pair (`exists_algebraicIndependent_pair_piPowPi_one_to_eight`):**
Unconditionally, there exist two distinct indices `1 ≤ j < k ≤ 8` such that
`![π^(π^j), π^(π^k)]` is algebraically independent over `ℚ` (and in particular BOTH `π^(π^j)`
and `π^(π^k)` are transcendental over `ℚ`, with zero contribution from `π` itself). -/
theorem exists_algebraicIndependent_pair_piPowPi_one_to_eight :
    ∃ j ∈ Finset.Icc 1 8, ∃ k ∈ Finset.Icc 1 8,
      j < k ∧
      AlgebraicIndependent ℚ ![Real.pi ^ (Real.pi ^ j), Real.pi ^ (Real.pi ^ k)] ∧
      Transcendental ℚ (Real.pi ^ (Real.pi ^ j)) ∧
      Transcendental ℚ (Real.pi ^ (Real.pi ^ k)) := by
  obtain ⟨d₁, hd₁, d₂, hd₂, hlt, hind⟩ := exists_algebraicIndependent_pair_piPowPiWindow 1
  have h1_mem : d₁ + 1 ∈ Finset.Icc 1 8 := by
    rw [Finset.mem_Icc]; have := Finset.mem_range.mp hd₁; omega
  have h2_mem : d₂ + 1 ∈ Finset.Icc 1 8 := by
    rw [Finset.mem_Icc]; have := Finset.mem_range.mp hd₂; omega
  have heq1 : piPowPiShift (1 + (d₁ : ℤ)) = Real.pi ^ (Real.pi ^ (d₁ + 1)) := by
    have hcast : (1 : ℤ) + (d₁ : ℤ) = ((d₁ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, piPowPiShift_natCast]
  have heq2 : piPowPiShift (1 + (d₂ : ℤ)) = Real.pi ^ (Real.pi ^ (d₂ + 1)) := by
    have hcast : (1 : ℤ) + (d₂ : ℤ) = ((d₂ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, piPowPiShift_natCast]
  rw [heq1, heq2] at hind
  exact ⟨d₁ + 1, h1_mem, d₂ + 1, h2_mem, Nat.add_lt_add_right hlt 1, hind,
    hind.transcendental 0, hind.transcendental 1⟩

/-- **Unconditional Pure `trdeg ≥ 2` on `{π^π, π^(π^2), …, π^(π^8)}` (`two_le_trdeg_piPowPi_one_to_eight`):**
Excluding `π = π^(π^0)`, the 8-element set `{π^π, π^(π^2), …, π^(π^8)}` generates a `ℚ`-algebra
and a `ℚ`-field of transcendence degree at least `2`, and so does `{π^(π^k) : k ≥ 1}`. -/
theorem two_le_trdeg_piPowPi_one_to_eight :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ piPowPiSetOneToEight) ∧
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ piPowPiSetOneToEight) ∧
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ piPowPiPosFamily) := by
  obtain ⟨j, hj, k, hk, _, hind, _, _⟩ := exists_algebraicIndependent_pair_piPowPi_one_to_eight
  have hjS : Real.pi ^ (Real.pi ^ j) ∈ piPowPiSetOneToEight := ⟨j, hj, rfl⟩
  have hkS : Real.pi ^ (Real.pi ^ k) ∈ piPowPiSetOneToEight := ⟨k, hk, rfl⟩
  have hjF : Real.pi ^ (Real.pi ^ j) ∈ piPowPiPosFamily :=
    ⟨j, (Finset.mem_Icc.mp hj).1, rfl⟩
  have hkF : Real.pi ^ (Real.pi ^ k) ∈ piPowPiPosFamily :=
    ⟨k, (Finset.mem_Icc.mp hk).1, rfl⟩
  exact ⟨PiTower.PiTowerTrdegTwo.two_le_trdeg_adjoin_of_pair hjS hkS hind,
    PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hjS hkS hind,
    PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hjF hkF hind⟩

/-! ## Section 4: Exact Necessity of `i * π` for Schanuel on `π^π` -/

section NecessityOfIpi

open PiTower.FrozenRound4
open PiTower.ExponentialFieldBarrier
open PiTower.BarrierModelsSatisfyAil
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.HeightUniformBarrierAndNivenExp

/-- Real 2-tuple `(log b, b * log b)` obtained by omitting `i * π` from the `π^π` Schanuel triple. -/
noncomputable def realTwoTuple (b : ℝ) : Fin 2 → ℝ :=
  ![Real.log b, b * Real.log b]

/-- Real 2-element generator pair `(b, log b)`. -/
noncomputable def realTwoGenerators (b : ℝ) : Fin 2 → ℝ :=
  ![b, Real.log b]

/-- Set equality `{b, Real.log b} = Set.range (realTwoGenerators b)`. -/
private theorem pair_set_eq_range_realTwoGenerators (b : ℝ) :
    ({b, Real.log b} : Set ℝ) = Set.range (realTwoGenerators b) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, realTwoGenerators]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Equivalence between `trdeg_ℚ ℚ(b, log b) = 2` and `AlgebraicIndependent ℚ ![b, log b]`. -/
theorem trdeg_realTwoGenerators_eq_two_iff (b : ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({b, Real.log b} : Set ℝ)) =
        ((2 : ℕ) : Cardinal) ↔
      AlgebraicIndependent ℚ (realTwoGenerators b) := by
  rw [pair_set_eq_range_realTwoGenerators]
  constructor
  · intro htr
    exact PiTower.RealSuperRootBarrier.algIndep_of_card_le_trdeg_adjoin_real
      (realTwoGenerators b) htr.symm.le
  · intro hind
    let K := IntermediateField.adjoin ℚ (Set.range (realTwoGenerators b))
    let fK : Fin 2 → K := fun i =>
      ⟨realTwoGenerators b i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hfK_ind : AlgebraicIndependent ℚ fK := by
      rw [algebraicIndependent_iff] at hind ⊢
      intro P hP
      apply hind P
      have hcomp : K.val.comp (MvPolynomial.aeval fK) =
          MvPolynomial.aeval (realTwoGenerators b) :=
        MvPolynomial.algHom_ext fun i => by simp [fK]
      have h1 := congrArg (fun φ => φ P) hcomp
      change K.val (MvPolynomial.aeval fK P) =
        MvPolynomial.aeval (realTwoGenerators b) P at h1
      rw [← h1, hP, map_zero]
    have hge : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ K := by
      simpa using hfK_ind.cardinalMk_le_trdeg
    have hle : Algebra.trdeg ℚ K ≤ ((2 : ℕ) : Cardinal) :=
      PiTower.RationalTowers.trdeg_adjoin_range_real_le (realTwoGenerators b)
    exact le_antisymm hle hge

/-- **Goal 4A (`realTwoTuple_zero_defect_of_rpow_int_and_trdeg2`):**
Whenever `b > 1`, `b ^ b = N` (`N : ℤ`), and `trdeg_ℚ ℚ(b, log b) = 2`, the real 2-tuple
`realTwoTuple b = ![Real.log b, b * Real.log b]` (without `i * π`) has `dim_ℚ = 2`, generates
`ℚ(b, log b)` of transcendence degree `2` (`dim = 2, trdeg = 2`, zero Zilber defect), and
satisfies `RealSchanuelAt (realTwoTuple b)`. -/
theorem realTwoTuple_zero_defect_of_rpow_int_and_trdeg2 {b : ℝ} {N : ℤ}
    (hb1 : 1 < b) (hbb : b ^ b = (N : ℝ))
    (htr2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({b, Real.log b} : Set ℝ)) =
      ((2 : ℕ) : Cardinal)) :
    LinearIndependent ℚ (realTwoTuple b) ∧
    Module.finrank ℚ (Submodule.span ℚ (Set.range (realTwoTuple b))) = 2 ∧
    IntermediateField.adjoin ℚ
        (Set.range (realTwoTuple b) ∪ Set.range (Real.exp ∘ realTwoTuple b)) =
      IntermediateField.adjoin ℚ ({b, Real.log b} : Set ℝ) ∧
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (realTwoTuple b) ∪ Set.range (Real.exp ∘ realTwoTuple b))) =
      ((2 : ℕ) : Cardinal) ∧
    RealSchanuelAt (realTwoTuple b) := by
  have hb_pos : 0 < b := lt_trans zero_lt_one hb1
  have hlogb_ne : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
  have hind : AlgebraicIndependent ℚ (realTwoGenerators b) :=
    (trdeg_realTwoGenerators_eq_two_iff b).mp htr2
  have hb_irr : Irrational b := (hind.transcendental 0).irrational
  have hlin_base : LinearIndependent ℚ ![(1 : ℝ), b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * b = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hb_irr
      refine ⟨-(g 0 / g 1), ?_⟩
      have hneR : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast; field_simp [hneR]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hlin : LinearIndependent ℚ (realTwoTuple b) := by
    have hmul := PiTower.RealSuperRootBarrier.linearIndependent_mul_right_of_ne_zero
      hlogb_ne hlin_base
    convert hmul using 1
    ext i
    fin_cases i <;> simp [realTwoTuple]
  have hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range (realTwoTuple b))) = 2 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hexp0 : Real.exp (Real.log b) = b := Real.exp_log hb_pos
  have hexp1 : Real.exp (b * Real.log b) = (N : ℝ) := by
    rw [← hbb, Real.rpow_def_of_pos hb_pos, mul_comm]
  let F := IntermediateField.adjoin ℚ
    (Set.range (realTwoTuple b) ∪ Set.range (Real.exp ∘ realTwoTuple b))
  let G := IntermediateField.adjoin ℚ ({b, Real.log b} : Set ℝ)
  have hFG : F = G := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      have hbG : b ∈ G := IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
      have hlogG : Real.log b ∈ G := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact hlogG
        · exact G.mul_mem hbG hlogG
      · simp only [Function.comp_apply]
        fin_cases i
        · change Real.exp (Real.log b) ∈ G
          rw [hexp0]; exact hbG
        · change Real.exp (b * Real.log b) ∈ G
          rw [hexp1]; exact G.intCast_mem N
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨0, hexp0⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
  have htrF : Algebra.trdeg ℚ F = ((2 : ℕ) : Cardinal) := by
    rw [hFG]; exact htr2
  have hRS : RealSchanuelAt (realTwoTuple b) := fun _ => htrF.symm.le
  exact ⟨hlin, hrank, hFG, htrF, hRS⟩

/-- **Specialization to `b = Real.pi` (`piRealTwoTuple_zero_defect_of_piPowPi_int_and_trdeg2`):**
If `π ^ π = N` (`N : ℤ`) and `trdeg_ℚ ℚ(π, log π) = 2`, then `realTwoTuple π = ![log π, π * log π]`
has `dim = 2, trdeg = 2` (zero defect, `RealSchanuelAt` satisfied), whereas adjoining `i * π`
produces `piPowPiExponents = ![i * π, log π, π * log π]` of `ℚ`-dimension `3` with `trdeg = 2`. -/
theorem piRealTwoTuple_zero_defect_of_piPowPi_int_and_trdeg2 {N : ℤ}
    (hN : Real.pi ^ Real.pi = (N : ℝ))
    (htr2 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.pi, Real.log Real.pi} : Set ℝ)) =
      ((2 : ℕ) : Cardinal)) :
    LinearIndependent ℚ (realTwoTuple Real.pi) ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range (realTwoTuple Real.pi) ∪ Set.range (Real.exp ∘ realTwoTuple Real.pi))) =
      ((2 : ℕ) : Cardinal) ∧
    RealSchanuelAt (realTwoTuple Real.pi) ∧
    LinearIndependent ℚ piPowPiExponents ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range piPowPiExponents ∪ Set.range (Complex.exp ∘ piPowPiExponents))) =
      ((2 : ℕ) : Cardinal) := by
  obtain ⟨hlin2, _, _, htrF2, hRS2⟩ :=
    realTwoTuple_zero_defect_of_rpow_int_and_trdeg2 PiTower.one_lt_pi hN htr2
  have halg_pi : IsAlgebraic ℚ (Real.pi ^ Real.pi) := by
    rw [hN]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  have hle2 := trdeg_piPowPi_le_two_of_alg halg_pi
  let FR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ
    (Set.range (realTwoTuple Real.pi) ∪ Set.range (Real.exp ∘ realTwoTuple Real.pi))
  let FC : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
    (Set.range piPowPiExponents ∪ Set.range (Complex.exp ∘ piPowPiExponents))
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hsub : FR ≤ FC.comap ι := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩)
      · exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨2, rfl⟩)
    · simp only [Function.comp_apply]
      fin_cases i
      · refine IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨1, ?_⟩)
        exact (Complex.ofReal_exp (Real.log Real.pi)).symm
      · refine IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨2, ?_⟩)
        exact (Complex.ofReal_exp (Real.pi * Real.log Real.pi)).symm
  let ψ : ↥FR →ₐ[ℚ] ↥FC :=
    { toFun := fun x => ⟨ι x.1, hsub x.2⟩
      map_one' := Subtype.ext ι.map_one
      map_mul' := fun x y => Subtype.ext (ι.map_mul x.1 y.1)
      map_zero' := Subtype.ext ι.map_zero
      map_add' := fun x y => Subtype.ext (ι.map_add x.1 y.1)
      commutes' := fun q => Subtype.ext (ι.commutes q) }
  have hψ_inj : Function.Injective ψ := fun x y hxy =>
    Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val hxy))
  have hge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ FC := by
    calc ((2 : ℕ) : Cardinal) = Algebra.trdeg ℚ FR := htrF2.symm
      _ ≤ Algebra.trdeg ℚ FC := trdeg_le_of_injective ψ hψ_inj
  exact ⟨hlin2, htrF2, hRS2, linIndep_piPowPiExponents, le_antisymm hle2 hge2⟩

/-- **Unconditional Properties of the Real Super-Root Decoy `r₀ ∈ (3, 4)` with `r₀ ^ r₀ = 36`:**
Unconditionally (zero conjectures), there exists a unique `r₀ : ℝ` in `(3, 4)` with `r₀ ^ r₀ = 36`.
Moreover `r₀ < π`, `exp(i * r₀) ≠ -1`, `Transcendental ℚ r₀` (by Gelfond–Schneider), and
`realTwoTuple r₀ = ![log r₀, r₀ * log r₀]` is `ℚ`-linearly independent. -/
theorem existsUnique_decoy_r0_pow_r0_eq_36_unconditional :
    ∃! r₀ : ℝ, 3 < r₀ ∧ r₀ < 4 ∧ r₀ ^ r₀ = (36 : ℝ) ∧
      r₀ < Real.pi ∧
      Complex.exp (Complex.I * (r₀ : ℂ)) ≠ -1 ∧
      Transcendental ℚ r₀ ∧
      LinearIndependent ℚ (realTwoTuple r₀) := by
  have hmono : StrictMonoOn (fun x : ℝ => x ^ x) (Set.Icc 3 4) := by
    have hm := (PiTower.RealSuperRootBarrier.tetration_strictMonoOn_Ici_one 2 (by decide)).mono
      (show Set.Icc (3 : ℝ) 4 ⊆ Set.Ici 1 from fun x hx => le_trans (by norm_num) hx.1)
    intro x hx y hy hxy
    simpa [PiTower.RealSuperRootBarrier.tetration_two] using hm hx hy hxy
  have hcont : ContinuousOn (fun x : ℝ => x ^ x) (Set.Icc 3 4) :=
    ContinuousOn.rpow continuousOn_id continuousOn_id
      (fun x hx => Or.inl (by linarith [hx.1]))
  have h3_eq : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h4_eq : (4 : ℝ) ^ (4 : ℝ) = 256 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hmem : (36 : ℝ) ∈ Set.Icc ((3 : ℝ) ^ (3 : ℝ)) ((4 : ℝ) ^ (4 : ℝ)) := by
    rw [h3_eq, h4_eq]; constructor <;> norm_num
  obtain ⟨r₀, hr₀_icc, hr₀_eq⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont hmem
  dsimp only at hr₀_eq
  have hr₀_gt3 : 3 < r₀ := by
    refine lt_of_le_of_ne hr₀_icc.1 ?_
    intro h; rw [← h, h3_eq] at hr₀_eq; norm_num at hr₀_eq
  have hr₀_lt4 : r₀ < 4 := by
    refine lt_of_le_of_ne hr₀_icc.2 ?_
    intro h; rw [h, h4_eq] at hr₀_eq; norm_num at hr₀_eq
  -- `r₀ < π` because `r₀ ^ r₀ = 36 < π ^ π`.
  have hr₀_lt_pi : r₀ < Real.pi := by
    have hpi_icc : Real.pi ∈ Set.Icc (3 : ℝ) 4 := ⟨Real.pi_gt_three.le, Real.pi_lt_four.le⟩
    have h36_lt : (36 : ℝ) < Real.pi ^ Real.pi := by
      have hb := PiTower.tet2_pi_bounds.1
      rwa [PiTower.tetration_two] at hb
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hlt := hmono hpi_icc hr₀_icc hgt
      linarith
  -- `exp(i * r₀) ≠ -1` by branch-pinning uniqueness on `(3, 4)`.
  have heuler_ne : Complex.exp (Complex.I * (r₀ : ℂ)) ≠ -1 := by
    intro heq
    have hadd0 : Complex.exp (Complex.I * (r₀ : ℂ)) + 1 = 0 := by rw [heq]; ring
    have hr_pi := PiTower.euler_eq_zero_and_branch_pin_eq_pi hr₀_gt3 hr₀_lt4 hadd0
    exact hr₀_lt_pi.ne hr_pi
  -- `Irrational r₀` unconditionally via `t1_1a`.
  have hr₀_irr : Irrational r₀ := by
    rintro ⟨q, rfl⟩
    have hq1 : (1 : ℚ) < q := by exact_mod_cast (show (1 : ℝ) < (q : ℝ) by linarith)
    have hq_pos : (0 : ℚ) < q := lt_trans zero_lt_one hq1
    have hq_nonint : ¬ ∃ m : ℤ, q = (m : ℚ) := by
      rintro ⟨m, rfl⟩
      have hm3 : (3 : ℤ) < m := by exact_mod_cast hr₀_gt3
      have hm4 : m < 4 := by exact_mod_cast hr₀_lt4
      omega
    exact PiTower.GelfondSchneiderCorollaries.t1_1a q hq_pos hq_nonint
      ⟨36, by simpa using hr₀_eq.symm⟩
  -- `Transcendental ℚ r₀` unconditionally via Gelfond–Schneider `gelfond_schneider_real`.
  have hr₀_tr : Transcendental ℚ r₀ := by
    intro halg
    have htr_pow := PiTower.gelfond_schneider_real r₀ r₀ (by linarith) (by linarith)
      halg halg hr₀_irr
    rw [hr₀_eq] at htr_pow
    exact htr_pow (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (36 : ℚ)))
  -- `LinearIndependent ℚ (realTwoTuple r₀)` unconditionally.
  have hlog_ne : Real.log r₀ ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlin_base : LinearIndependent ℚ ![(1 : ℝ), r₀] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * r₀ = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hr₀_irr
      refine ⟨-(g 0 / g 1), ?_⟩
      have hneR : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast; field_simp [hneR]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hlin : LinearIndependent ℚ (realTwoTuple r₀) := by
    have hmul := PiTower.RealSuperRootBarrier.linearIndependent_mul_right_of_ne_zero
      hlog_ne hlin_base
    convert hmul using 1
    ext i; fin_cases i <;> simp [realTwoTuple]
  refine ⟨r₀, ⟨hr₀_gt3, hr₀_lt4, hr₀_eq, hr₀_lt_pi, heuler_ne, hr₀_tr, hlin⟩, ?_⟩
  rintro s ⟨hs3, hs4, hs_eq, _⟩
  exact hmono.injOn ⟨hs3.le, hs4.le⟩ hr₀_icc (hs_eq.trans hr₀_eq.symm)

/-- **Goal 4B (`realSchanuel2_decoy_r0_pow_r0_eq_36_zero_defect`):**
Under 2-tuple Real Schanuel (`RealSchanuelProp 2`), the unique real decoy `r₀ ∈ (3, 4)` with
`r₀ ^ r₀ = 36` satisfies `trdeg_ℚ ℚ(r₀, log r₀) = 2` (`AlgebraicIndependent ℚ ![r₀, log r₀]`),
and `realTwoTuple r₀ = ![log r₀, r₀ * log r₀]` has `dim_ℚ = 2`, `trdeg_ℚ = 2` (zero defect) and
satisfies `RealSchanuelAt (realTwoTuple r₀)`. -/
theorem realSchanuel2_decoy_r0_pow_r0_eq_36_zero_defect
    (hRS2 : RealSchanuelProp 2) :
    ∃! r₀ : ℝ, 3 < r₀ ∧ r₀ < 4 ∧ r₀ ^ r₀ = (36 : ℝ) ∧
      r₀ < Real.pi ∧
      Complex.exp (Complex.I * (r₀ : ℂ)) ≠ -1 ∧
      Transcendental ℚ r₀ ∧
      AlgebraicIndependent ℚ ![r₀, Real.log r₀] ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({r₀, Real.log r₀} : Set ℝ)) =
        ((2 : ℕ) : Cardinal) ∧
      LinearIndependent ℚ (realTwoTuple r₀) ∧
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range (realTwoTuple r₀) ∪ Set.range (Real.exp ∘ realTwoTuple r₀))) =
        ((2 : ℕ) : Cardinal) ∧
      RealSchanuelAt (realTwoTuple r₀) := by
  obtain ⟨r₀, ⟨hr₀_gt3, hr₀_lt4, hr₀_eq, hr₀_lt_pi, heuler_ne, hr₀_tr, hlin⟩, _⟩ :=
    existsUnique_decoy_r0_pow_r0_eq_36_unconditional
  have hr₀_pos : 0 < r₀ := by linarith
  have hexp0 : Real.exp (Real.log r₀) = r₀ := Real.exp_log hr₀_pos
  have hexp1 : Real.exp (r₀ * Real.log r₀) = (36 : ℝ) := by
    rw [← hr₀_eq, Real.rpow_def_of_pos hr₀_pos, mul_comm]
  let F := IntermediateField.adjoin ℚ
    (Set.range (realTwoTuple r₀) ∪ Set.range (Real.exp ∘ realTwoTuple r₀))
  let G := IntermediateField.adjoin ℚ ({r₀, Real.log r₀} : Set ℝ)
  have hFG_le : F ≤ G := by
    rw [IntermediateField.adjoin_le_iff]
    have hbG : r₀ ∈ G := IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)
    have hlogG : Real.log r₀ ∈ G := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hlogG
      · exact G.mul_mem hbG hlogG
    · simp only [Function.comp_apply]
      fin_cases i
      · change Real.exp (Real.log r₀) ∈ G; rw [hexp0]; exact hbG
      · change Real.exp (r₀ * Real.log r₀) ∈ G; rw [hexp1]; exact G.natCast_mem 36
  have hge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ F := hRS2 (realTwoTuple r₀) hlin
  have hFG_mono : Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ G :=
    trdeg_le_of_injective (IntermediateField.inclusion hFG_le)
      (IntermediateField.inclusion_injective hFG_le)
  have hG_le2 : Algebra.trdeg ℚ G ≤ ((2 : ℕ) : Cardinal) := by
    have hle : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({r₀, Real.log r₀} : Set ℝ)) ≤
        ((2 : ℕ) : Cardinal) := by
      rw [pair_set_eq_range_realTwoGenerators r₀]
      exact PiTower.RationalTowers.trdeg_adjoin_range_real_le (realTwoGenerators r₀)
    exact hle
  have htrG : Algebra.trdeg ℚ G = ((2 : ℕ) : Cardinal) :=
    le_antisymm hG_le2 (hge2.trans hFG_mono)
  have halg_ind : AlgebraicIndependent ℚ ![r₀, Real.log r₀] :=
    (trdeg_realTwoGenerators_eq_two_iff r₀).mp htrG
  have hr₀_36Z : r₀ ^ r₀ = ((36 : ℤ) : ℝ) := by simpa using hr₀_eq
  obtain ⟨_, _, _, htrF, hRS_r₀⟩ :=
    realTwoTuple_zero_defect_of_rpow_int_and_trdeg2 (by linarith) hr₀_36Z htrG
  refine ⟨r₀, ⟨hr₀_gt3, hr₀_lt4, hr₀_eq, hr₀_lt_pi, heuler_ne, hr₀_tr,
    halg_ind, htrG, hlin, htrF, hRS_r₀⟩, ?_⟩
  rintro s ⟨hs3, hs4, hs_eq, _⟩
  have hmono : StrictMonoOn (fun x : ℝ => x ^ x) (Set.Icc 3 4) := by
    have hm := (PiTower.RealSuperRootBarrier.tetration_strictMonoOn_Ici_one 2 (by decide)).mono
      (show Set.Icc (3 : ℝ) 4 ⊆ Set.Ici 1 from fun x hx => le_trans (by norm_num) hx.1)
    intro x hx y hy hxy
    simpa [PiTower.RealSuperRootBarrier.tetration_two] using hm hx hy hxy
  exact hmono.injOn ⟨hs3.le, hs4.le⟩ ⟨hr₀_gt3.le, hr₀_lt4.le⟩ (hs_eq.trans hr₀_eq.symm)

/-- **Goal 4C (Uniform Unconditional Height-2 Exponential-Field Witness Without `i * π`):**
Unconditionally, for every integer `N ≥ 2` there exists an algebraically closed characteristic-zero
exponential field `(K, E)` satisfying `E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `E ℓ = π_K`,
`E(π_K * ℓ) = N` (`π_K^{π_K} = N`), `AlgebraicIndependent ℚ ![π_K, ℓ]` (`trdeg_ℚ ℚ(π_K, ℓ) = 2`),
Strong Four Exponentials, Six Exponentials, Defect-1 Schanuel, and **zero-defect Schanuel on ALL
`n`-tuples for `n ≤ 2`**:
- Without `i_K * π_K`, `lam₂ = ![ℓ, π_K * ℓ]` has `dim = 2` and `trdeg = 2` (zero defect);
- With `i_K * π_K`, `lam₃ = ![i_K * π_K, ℓ, π_K * ℓ]` has `dim = 3` while `trdeg = 2`. -/
theorem unconditional_model_two_tuple_without_ipi_zero_defect (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧
      ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      AlgebraicIndependent ℚ ![π_K, ℓ] ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)) =
        ((2 : ℕ) : Cardinal) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesSixExp K E ∧
      SatisfiesSchanuelDefect K E 1 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))) ∧
      (let lam₂ : Fin 2 → K := ![ℓ, π_K * ℓ]
       LinearIndependent ℚ lam₂ ∧
       Algebra.trdeg ℚ
         (IntermediateField.adjoin ℚ
           (Set.range lam₂ ∪ Set.range (fun i => ((E (lam₂ i) : Kˣ) : K)))) =
         ((2 : ℕ) : Cardinal)) ∧
      (let lam₃ : Fin 3 → K := ![i_K * π_K, ℓ, π_K * ℓ]
       LinearIndependent ℚ lam₃ ∧
       Algebra.trdeg ℚ
         (IntermediateField.adjoin ℚ
           (Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)))) =
         ((2 : ℕ) : Cardinal)) := by
  obtain ⟨K, i1, i2, i3, _, E, i_K, g, D₀, h0, hadd, _, hi, hg_ind, hEv, hy_ind, hD, hpred⟩ :=
    tower_barrier_core 0 N (by omega)
  let ℓ : K := g 0
  let π_K : K := g 1
  have hE0 : ((E (i_K * π_K) : Kˣ) : K) = -1 := by
    simpa [towerY, towerEv, towerXn, π_K] using hEv 0
  have hE1 : ((E ℓ : Kˣ) : K) = π_K := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 1
  have hE2 : ((E (π_K * ℓ) : Kˣ) : K) = (N : K) := by
    simpa [towerY, towerEv, towerXn, ℓ, π_K] using hEv 2
  have hπ : Transcendental ℚ π_K := hg_ind.transcendental 1
  let lam₃ : Fin 3 → K := ![i_K * π_K, ℓ, π_K * ℓ]
  have hy_eq : towerY i_K g = lam₃ := by
    ext j; fin_cases j <;> simp [lam₃, towerY, towerXn, ℓ, π_K]
  have hlam3_li : LinearIndependent ℚ lam₃ := hy_eq ▸ hy_ind
  have hrankD : Module.finrank ℚ D₀ = 3 := by
    rw [hD, hy_eq, finrank_span_eq_card hlam3_li, Fintype.card_fin]
  have : FiniteDimensional ℚ D₀ := Module.finite_of_finrank_pos (by omega)
  have hD_ne : D₀ ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨towerY i_K g 0, hD ▸ Submodule.subset_span ⟨0, rfl⟩, hy_ind.ne_zero 0⟩
  have hUp2 : PiTower.AsymmetricGelfondAndBarrierLw.SatisfiesSchanuelPredimUpTo K E 2 :=
    PiTower.AsymmetricGelfondAndBarrierLw.satisfiesSchanuelPredimUpTo_of_predim_avoiding_subspace
      E D₀ (by omega) hpred
  have hTuple2 := schanuelTuple_of_predimUpTo h0 hadd hUp2
  have hS1_sub : SatisfiesSchanuelDefectSubspace K E 1 :=
    satisfiesSchanuelDefectSubspace_one_of_predim_avoiding E D₀ hD_ne hpred
  have hT1 : SatisfiesSchanuelDefect K E 1 :=
    satisfiesSchanuelDefect_of_satisfiesSchanuelDefectSubspace h0 hadd hS1_sub
  have hAIL : SatisfiesAIL K E :=
    satisfiesAIL_of_predim_avoiding_subspace E h0 hadd D₀
      ⟨lam₃ 1, hD ▸ hy_eq ▸ Submodule.subset_span ⟨1, rfl⟩, by simpa [lam₃, hE1] using hπ⟩ hpred
  obtain ⟨-, -, -, -, -, -, h6E⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hS4F : SatisfiesStrongFourExpFull K E := strongFourExpFull_of_ail h0 hadd hAIL
  -- Algebraic independence of `![π_K, ℓ]` and `trdeg ℚ(π_K, ℓ) = 2`.
  let swap : Fin 2 → Fin 2 := ![1, 0]
  have hswap : Function.Injective swap := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [swap] at hab
  have hpi_ell_ind : AlgebraicIndependent ℚ ![π_K, ℓ] := by
    have hc := hg_ind.comp swap hswap
    convert hc using 1
    ext j; fin_cases j <;> rfl
  let G : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g)
  have hset_G : ({π_K, ℓ} : Set K) = Set.range g := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hG_ge2 : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ G := by
    let fG : Fin 2 → G := fun j => ⟨g j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    have hfG : AlgebraicIndependent ℚ fG := by
      rw [algebraicIndependent_iff] at hg_ind ⊢
      intro P hP
      apply hg_ind P
      have hcomp : G.val.comp (MvPolynomial.aeval fG) = MvPolynomial.aeval g :=
        MvPolynomial.algHom_ext fun j => by simp [fG]
      have h1 := congrArg (fun φ => φ P) hcomp
      change G.val (MvPolynomial.aeval fG P) = MvPolynomial.aeval g P at h1
      rw [← h1, hP, map_zero]
    simpa using hfG.cardinalMk_le_trdeg
  have hG_le2 : Algebra.trdeg ℚ G ≤ ((2 : ℕ) : Cardinal) :=
    (trdeg_adjoin_le_card (Set.range g)).trans (by simpa using Cardinal.mk_range_le (f := g))
  have htr_pair : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)) =
      ((2 : ℕ) : Cardinal) := by
    rw [hset_G]
    exact le_antisymm hG_le2 hG_ge2
  -- Compute `trdeg` for `lam₂ = ![ℓ, π_K * ℓ]` and `lam₃ = ![i_K * π_K, ℓ, π_K * ℓ]`.
  let lam₂ : Fin 2 → K := ![ℓ, π_K * ℓ]
  have hlam2_comp : lam₂ = lam₃ ∘ Fin.succ := by
    ext j; fin_cases j <;> rfl
  have hlam2_li : LinearIndependent ℚ lam₂ := by
    rw [hlam2_comp]
    exact hlam3_li.comp Fin.succ (Fin.succ_injective 2)
  have htr2_ge : ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          (Set.range lam₂ ∪ Set.range (fun i => ((E (lam₂ i) : Kˣ) : K)))) :=
    hTuple2 2 le_rfl lam₂ hlam2_li
  have hgG : ∀ r : Fin 2, g r ∈ G := fun r => IntermediateField.subset_adjoin ℚ _ ⟨r, rfl⟩
  have hialg : IsAlgebraic ℚ i_K :=
    IsAlgebraic.of_pow (n := 2) two_pos (by rw [hi]; exact isAlgebraic_one.neg)
  have hialgG : IsAlgebraic ↥G i_K := hialg.tower_top ↥G
  have hmemAlg : ∀ z ∈ G, IsAlgebraic ↥G z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G) (A := K) ⟨z, hz⟩
  have halg3 : ∀ x ∈ Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)),
      IsAlgebraic ↥G x := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact hialgG.mul (hmemAlg _ (hgG 1))
      · exact hmemAlg _ (hgG 0)
      · exact hmemAlg _ (G.mul_mem (hgG 1) (hgG 0))
    · fin_cases j
      · change IsAlgebraic ↥G ((E (i_K * π_K) : Kˣ) : K)
        rw [hE0]; exact hmemAlg _ (G.neg_mem G.one_mem)
      · change IsAlgebraic ↥G ((E ℓ : Kˣ) : K)
        rw [hE1]; exact hmemAlg _ (hgG 1)
      · change IsAlgebraic ↥G ((E (π_K * ℓ) : Kˣ) : K)
        rw [hE2]; exact hmemAlg _ (G.intCast_mem N)
  have htr3_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)))) ≤
      ((2 : ℕ) : Cardinal) := by
    have h := trdeg_tupleSet_le_of_isAlgebraic E lam₃ g halg3
    rwa [trdeg_adjoin_algCl_eq] at h
  have hsub23 : Set.range lam₂ ∪ Set.range (fun i => ((E (lam₂ i) : Kˣ) : K)) ⊆
      Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)) := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨j.succ, by simp [hlam2_comp]⟩
    · exact Or.inr ⟨j.succ, by simp [hlam2_comp]⟩
  have hmono23 := trdeg_adjoin_mono ℚ hsub23
  have htr2_eq : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₂ ∪ Set.range (fun i => ((E (lam₂ i) : Kˣ) : K)))) =
      ((2 : ℕ) : Cardinal) :=
    le_antisymm (hmono23.trans htr3_le) htr2_ge
  have htr3_eq : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ
        (Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)))) =
      ((2 : ℕ) : Cardinal) :=
    le_antisymm htr3_le (htr2_ge.trans hmono23)
  exact ⟨K, i1, i2, i3, E, i_K, π_K, ℓ, h0, hadd, hi, hπ, hE0, hE1, hE2,
    hpi_ell_ind, htr_pair, hS4F, h6E, hT1, hTuple2, ⟨hlam2_li, htr2_eq⟩, ⟨hlam3_li, htr3_eq⟩⟩

/-- **Concrete `N = 36` Exponential-Field Model (`unconditional_model_two_tuple_without_ipi_eq_36_zero_defect`):**
Unconditionally, there exists an algebraically closed exponential field `(K, E)` with
`E(i_K * π_K) = -1`, `Transcendental ℚ π_K`, `E ℓ = π_K`, and `E(π_K * ℓ) = 36` (`π_K^{π_K} = 36`),
satisfying `trdeg_ℚ ℚ(π_K, ℓ) = 2` and zero-defect Schanuel on all `n ≤ 2` tuples (`![ℓ, π_K * ℓ]`
has `dim = 2, trdeg = 2`), while adjoining `i_K * π_K` raises `dim` to `3` with `trdeg = 2`. -/
theorem unconditional_model_two_tuple_without_ipi_eq_36_zero_defect :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (E : K → Kˣ) (i_K π_K ℓ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧
      ((E (π_K * ℓ) : Kˣ) : K) = (36 : K) ∧
      AlgebraicIndependent ℚ ![π_K, ℓ] ∧
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({π_K, ℓ} : Set K)) =
        ((2 : ℕ) : Cardinal) ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesSixExp K E ∧
      SatisfiesSchanuelDefect K E 1 ∧
      (∀ (n : ℕ), n ≤ 2 → ∀ (lam : Fin n → K), LinearIndependent ℚ lam →
        (n : Cardinal) ≤
          Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam ∪ Set.range (fun i => ((E (lam i) : Kˣ) : K))))) ∧
      (let lam₂ : Fin 2 → K := ![ℓ, π_K * ℓ]
       LinearIndependent ℚ lam₂ ∧
       Algebra.trdeg ℚ
         (IntermediateField.adjoin ℚ
           (Set.range lam₂ ∪ Set.range (fun i => ((E (lam₂ i) : Kˣ) : K)))) =
         ((2 : ℕ) : Cardinal)) ∧
      (let lam₃ : Fin 3 → K := ![i_K * π_K, ℓ, π_K * ℓ]
       LinearIndependent ℚ lam₃ ∧
       Algebra.trdeg ℚ
         (IntermediateField.adjoin ℚ
           (Set.range lam₃ ∪ Set.range (fun i => ((E (lam₃ i) : Kˣ) : K)))) =
         ((2 : ℕ) : Cardinal)) := by
  simpa using unconditional_model_two_tuple_without_ipi_zero_defect 36 (by decide)

end NecessityOfIpi

end PiTower.Staging.W3B2PiPiSixExp
