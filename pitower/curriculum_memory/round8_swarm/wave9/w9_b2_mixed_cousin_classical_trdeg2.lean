import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.Defs
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.LogTranscendence
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.RationalTowers
import PiTower.Verified.Round8GaGm2FiveTwo
import PiTower.Verified.Round8GaGm4ThreeFourAndEuler
import PiTower.Verified.Round8Height2SuperRootTranscendence
import PiTower.Verified.Round8PureGmTrdegTwo

/-!
# Round 8 Wave 9 (`w9_b2_mixed_cousin_classical_trdeg2`): Mixed Classical + Track B Cousin `trdeg ≥ 2` Suite

Wave 9 Track B worker W9-B2.

Builds a zero-duplication suite of unconditional **mixed classical + Track B cousin `trdeg ≥ 2`**
theorems directly atop the promoted Verified engines (`CoupledPiTowerTrdegTwo`, `Round8GaGm2FiveTwo`,
`Round8GaGm4ThreeFourAndEuler`, `Round8PureGmTrdegTwo`, and `Round8Height2SuperRootTranscendence`),
zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only:

1. **Part 1 — Mixed `(e, 2^√2, 2^(2^√2))` Minimal Coupled `3 × 2`, Zero-`log` `5 × 2`, `3 × 4`, and `5 × 4`:**
   - `two_le_trdeg_mixed_e_twosqrt2`:
     `2 ≤ trdeg_ℚ ℚ(2^√2, log 2, e, e^(2^√2), e^(4^√2), 2^(2^√2), 2^(4^√2))`
   - `two_le_trdeg_mixed_e_twosqrt2_no_log` (ZERO `log 2` via `Round8GaGm2FiveTwo` `5 × 2`)
   - Uniform `a^(a^(k√d))` generalizations (`∀ a ≥ 2, ¬ IsSquare d`) across `3 × 2`, `5 × 2`, `3 × 4`, and `5 × 4`.

2. **Part 2 — Mixed `(e, s_N, N^(s_N))` & `(π, s_N)` for ALL Transcendental Height-2 Super-Roots `s_N` (`s_N^{s_N} = N`):**
   - `two_le_trdeg_superRoot2_e_four_numbers`:
     `2 ≤ trdeg_ℚ ℚ(s_N, e, e^(s_N), e^(s_N^2), e^(s_N^3))` (5 numbers, ZERO `log`!)
   - Zero-`log` `5 × 2` mixed `(e, N)`, `3 × 2` & `5 × 2` mixed `(π, s_N)`, `3 × 4` prime-log, and `5 × 4` pure powers.
   - Clean specializations to `s_2` (`x^x = 2`) and `s_36` (`x^x = 36`).

3. **Part 3 — Mixed `(π, log 2, e^π, 2^π)` Minimal Theorems (Combining `π` and `2`):**
   - `two_le_trdeg_mixed_euler_log2` (`3 × 2` with `y = ![I * π, log 2]`, dropping `-1` and `2`)
   - `two_le_trdeg_mixed_euler_two_no_log` (`5 × 2`, ZERO `log 2`!)
   - Pure-real `y = ![1, log 2]` (`3 × 2` and `5 × 2` ZERO `log 2`) and `y = ![π, log 2]` (`3 × 2` and `5 × 2` ZERO `e`, ZERO `log 2`!).

4. **Part 4 — Mixed `(e, t_2)` Under `^4 r = 2` (`r ∈ ℚ_{>1}`):**
   - `tet4_eq_two_implies_two_le_trdeg_e_tet3_five_numbers`:
     `2 ≤ trdeg_ℚ ℚ(^3 r, e, e^(^3 r), e^((^3 r)^2), e^((^3 r)^3))` (5 real numbers, ZERO `log r`, ZERO `log 2`!)
   - Zero-`log` `5 × 2` mixed `(e, 2)` and `3 × 2` mixed `(π, ^3 r)` companions plus unconditional non-integer `^3 r`.

5. **Part 5 — O3 Hypothesis-Necessity Controls:**
   - `s = superRoot2 4 = 2` collapses `e`-tower, zero-`log` `(e, 4)` tower, and `(π, s)` tower to `trdeg = 1 ≤ 1`.
   - `d = 4` (`√4 = 2`) breaks `ℚ`-linear independence and collapses zero-`log` `5 × 2` to `ℚ(e)` (`trdeg = 1 ≤ 1`) and coupled `3 × 2` to `ℚ(e, log 2)` (`trdeg ≤ 2`).
-/

namespace PiTower.Staging.W9B2MixedCousinClassical

open scoped Cardinal Polynomial
open IntermediateField
open PiTower.Round8Height2SuperRootTranscendence

/-! ## Section 0: Shared Combinators, Linear-Independence & Master Parametric Engines -/

private theorem isAlgebraic_I_over (θ : ℂ) : IsAlgebraic ℚ⟮θ⟯ Complex.I := by
  have hQ : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
      norm_num at hc
    · simp [Complex.I_sq]
  exact hQ.tower_top _

/-- `![(1 : ℂ), (β : ℂ)]` is `ℚ`-linearly independent for every transcendental `β : ℝ`. -/
theorem linearIndependent_one_and_real {β : ℝ} (hβ : Transcendental ℚ β) :
    LinearIndependent ℚ (![(1 : ℂ), (β : ℂ)]) := by
  have h := PiTower.Round8GaGm2FiveTwo.linearIndependent_scale_one_theta hβ (one_ne_zero : (1 : ℝ) ≠ 0)
  convert h using 1
  funext j
  fin_cases j <;> simp

/-- `![c, (θ : ℂ) * c]` is `ℚ`-linearly independent whenever `Transcendental ℚ θ` and `c ≠ 0` in `ℂ`. -/
theorem linearIndependent_scale_cplx_one_theta {θ : ℝ} (hθ : Transcendental ℚ θ)
    {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℚ (![c, ((θ : ℝ) : ℂ) * c]) := by
  have h2 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (PiTower.Round8GaGm2FiveTwo.transcendental_complex_of_real hθ) 2
  have hscaled := h2.map' (LinearMap.mulRight ℚ c) (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hc))
  convert hscaled using 1
  funext j
  fin_cases j <;> simp [LinearMap.mulRight_apply]

/-- `![(Real.pi : ℂ), (Real.log (a : ℝ) : ℂ)]` is `ℚ`-linearly independent for every `a ≥ 2`,
since otherwise `e^(q * π) = a^m ∈ ℚ`, contradicting Gelfond–Schneider (`PiTower.GelfondSchneiderCorollaries.t1_3`). -/
theorem linearIndependent_pi_and_log_nat {a : ℕ} (ha : 2 ≤ a) :
    LinearIndependent ℚ (![(Real.pi : ℂ), ((Real.log (a : ℝ) : ℝ) : ℂ)]) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha1
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha1
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hsum : (q 0 : ℝ) * Real.pi + (q 1 : ℝ) * Real.log (a : ℝ) = 0 := by
    have hre := congrArg Complex.re hq
    simp only [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  have hq0 : q 0 = 0 := by
    by_contra hq0_ne
    have hq1_ne : q 1 ≠ 0 := by
      intro h10
      rw [h10, Rat.cast_zero, zero_mul, add_zero] at hsum
      have hq0R : (q 0 : ℝ) = 0 := (mul_eq_zero.mp hsum).resolve_right Real.pi_ne_zero
      exact hq0_ne (Rat.cast_eq_zero.mp hq0R)
    let r : ℚ := -(q 0 * (q 1).den)
    have hr_ne : (r : ℝ) ≠ 0 := by
      have hden_ne : ((q 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q 1).pos.ne'
      exact Rat.cast_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hq0_ne hden_ne))
    have hr_alg : IsAlgebraic ℚ (r : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) r)
    have hmul_eq : (r : ℝ) * Real.pi = ((q 1).num : ℝ) * Real.log (a : ℝ) := by
      have hden_mul : ((q 1).den : ℝ) * (q 1 : ℝ) = ((q 1).num : ℝ) := by
        exact_mod_cast Rat.den_mul_eq_num (q 1)
      have h0 : ((q 1).den : ℝ) * ((q 0 : ℝ) * Real.pi + (q 1 : ℝ) * Real.log (a : ℝ)) = 0 := by
        rw [hsum, mul_zero]
      have hr_cast : (r : ℝ) = -((q 0 : ℝ) * ((q 1).den : ℝ)) := by
        dsimp [r]; push_cast; ring
      have hden_log : ((q 1).den : ℝ) * (q 1 : ℝ) * Real.log (a : ℝ) =
          ((q 1).num : ℝ) * Real.log (a : ℝ) := by
        rw [hden_mul]
      rw [hr_cast]
      linarith [h0, hden_log]
    have hexp_eq := congrArg Real.exp hmul_eq
    have hexp_rhs : Real.exp (((q 1).num : ℝ) * Real.log (a : ℝ)) =
        ((((a : ℚ) ^ (q 1).num : ℚ) : ℝ)) := by
      rw [mul_comm, ← Real.rpow_def_of_pos ha_pos, Real.rpow_intCast]
      push_cast; rfl
    rw [hexp_rhs] at hexp_eq
    have htr := PiTower.GelfondSchneiderCorollaries.t1_3 (r : ℝ) hr_ne hr_alg
    rw [hexp_eq] at htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) ((a : ℚ) ^ (q 1).num)))
  have hq1 : q 1 = 0 := by
    rw [hq0, Rat.cast_zero, zero_mul, zero_add] at hsum
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hlog_pos.ne')
  intro j
  fin_cases j
  · exact hq0
  · exact hq1

private theorem trdeg_adjoin_congr_real {S₁ S₂ : Set ℝ}
    (h : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁)) (hS : S₁ = S₂) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) :=
  hS ▸ h

private theorem trdeg_adjoin_congr_complex {S₁ S₂ : Set ℂ}
    (h : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₁)) (hS : S₁ = S₂) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) :=
  hS ▸ h

private theorem exp_pow_mul_pi (k : ℕ) :
    Complex.exp (((Real.pi : ℝ) : ℂ) ^ k * (Real.pi : ℂ)) =
      ((Real.exp (Real.pi ^ (k + 1)) : ℝ) : ℂ) := by
  rw [← pow_succ, ← Complex.ofReal_pow, ← Complex.ofReal_exp]

private theorem exp_pow_mul_log_nat {a : ℕ} (ha : 0 < a) (α : ℝ) (k : ℕ) :
    Complex.exp (((α : ℝ) : ℂ) ^ k * ((Real.log (a : ℝ) : ℝ) : ℂ)) =
      (((a : ℝ) ^ (α ^ k) : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr ha), Complex.ofReal_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]

private theorem nat_rpow_sqrt_pow (a d k : ℕ) :
    ((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ k = (a : ℝ) ^ ((k : ℝ) * Real.sqrt (d : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a), mul_comm]

/-- `a ^ √d` is unconditionally transcendental over `ℚ` for every integer `a ≥ 2` and non-square `d : ℕ`. -/
theorem transcendental_nat_rpow_sqrt {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    Transcendental ℚ ((a : ℝ) ^ Real.sqrt (d : ℝ)) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha_gt1
  have ha_alg : IsAlgebraic ℚ (a : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (a : ℚ))
  have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt (d : ℝ)) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (d : ℚ))
  exact PiTower.gelfond_schneider_real (a : ℝ) (Real.sqrt (d : ℝ))
    ha_pos ha_gt1.ne' ha_alg hsqrt_alg (irrational_sqrt_natCast_iff.mpr hd)

/-- `2 : ℕ` is not a square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℕ) :=
  irrational_sqrt_natCast_iff.mp (by simpa using Nat.prime_two.irrational_sqrt)

/-- **Master Coupled `3 × 2` Real Dropout Combinator:**
Given transcendental `α : ℝ`, `y : Fin 2 → ℂ` `ℚ`-linearly independent, and a finite real family
`f : ι → ℝ` (`k ∈ I`) covering every `y j` and `exp (powGrid3 α i * y j)` outside algebraic
elements over `ℚ⟮(α : ℂ)⟯`, some `f k` (`k ∈ I`) is algebraically independent of `α` over `ℚ`. -/
theorem exists_algIndep_with_base_of_coupled_powGrid3 {ι : Type*}
    {α : ℝ} (hα : Transcendental ℚ α) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℝ) (I : Finset ι)
    (hy_cover : ∀ j : Fin 2,
      (∃ k ∈ I, y j = ((f k : ℝ) : ℂ)) ∨ IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (y j))
    (hexp_cover : ∀ (i : Fin 3) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j) =
        ((f k : ℝ) : ℂ)) ∨
      IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯
        (Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j))) :
    ∃ k ∈ I, AlgebraicIndependent ℚ ![α, f k] := by
  have htr : ∃ k ∈ I, Transcendental ℚ⟮((α : ℝ) : ℂ)⟯ ((f k : ℝ) : ℂ) := by
    by_contra hcon
    push Not at hcon
    refine PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two
      (PiTower.Round8GaGm4ThreeFourAndEuler.linearIndependent_powGrid3 hα) hy ((α : ℝ) : ℂ)
      ⟨PiTower.Round8GaGm4ThreeFourAndEuler.isAlgebraic_powGrid3 α, fun j => ?_, fun i j => ?_⟩
    · rcases hy_cover j with ⟨k, hk, hfk⟩ | halg
      · rw [hfk]; exact not_not.mp (hcon k hk)
      · exact halg
    · rcases hexp_cover i j with ⟨k, hk, hfk⟩ | halg
      · rw [hfk]; exact not_not.mp (hcon k hk)
      · exact halg
  obtain ⟨k, hk, htrk⟩ := htr
  exact ⟨k, hk, PiTower.Round8GaGm2FiveTwo.real_algIndep_with_base_of_transcendental hα htrk⟩

/-- **Master Coupled `3 × 2` Real `trdeg ≥ 2` Wrapper.** -/
theorem two_le_trdeg_adjoin_with_base_of_coupled_powGrid3 {ι : Type*}
    {α : ℝ} (hα : Transcendental ℚ α) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℝ) (I : Finset ι)
    (hy_cover : ∀ j : Fin 2,
      (∃ k ∈ I, y j = ((f k : ℝ) : ℂ)) ∨ IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (y j))
    (hexp_cover : ∀ (i : Fin 3) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j) =
        ((f k : ℝ) : ℂ)) ∨
      IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯
        (Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j)))
    {T : Set ℝ} (hαT : α ∈ T) (hmem : ∀ k ∈ I, f k ∈ T) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_with_base_of_coupled_powGrid3 hα hy f I hy_cover hexp_cover
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hαT (hmem k hk) hind

/-- **Master Coupled `3 × 2` Complex Dropout Combinator.** -/
theorem exists_algIndep_complex_with_base_of_coupled_powGrid3 {ι : Type*}
    {α : ℝ} (hα : Transcendental ℚ α) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℂ) (I : Finset ι)
    (hy_alg : (∀ k ∈ I, IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (f k)) →
      ∀ j : Fin 2, IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (y j))
    (hexp_cover : ∀ (i : Fin 3) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j) = f k) ∨
      IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯
        (Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j))) :
    ∃ k ∈ I, AlgebraicIndependent ℚ ![((α : ℝ) : ℂ), f k] := by
  have htr : ∃ k ∈ I, Transcendental ℚ⟮((α : ℝ) : ℂ)⟯ (f k) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k ∈ I, IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (f k) := fun k hk => not_not.mp (hcon k hk)
    refine PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two
      (PiTower.Round8GaGm4ThreeFourAndEuler.linearIndependent_powGrid3 hα) hy ((α : ℝ) : ℂ)
      ⟨PiTower.Round8GaGm4ThreeFourAndEuler.isAlgebraic_powGrid3 α, hy_alg hall, fun i j => ?_⟩
    rcases hexp_cover i j with ⟨k, hk, hfk⟩ | halg
    · rw [hfk]; exact hall k hk
    · exact halg
  obtain ⟨k, hk, htrk⟩ := htr
  exact ⟨k, hk, PiTower.PiTowerTrdegTwo.algebraicIndependent_pair_of_transcendental
    (PiTower.Round8GaGm2FiveTwo.transcendental_complex_of_real hα) htrk⟩

/-- **Master Coupled `3 × 2` Complex `trdeg ≥ 2` Wrapper.** -/
theorem two_le_trdeg_complex_adjoin_with_base_of_coupled_powGrid3 {ι : Type*}
    {α : ℝ} (hα : Transcendental ℚ α) {y : Fin 2 → ℂ} (hy : LinearIndependent ℚ y)
    (f : ι → ℂ) (I : Finset ι)
    (hy_alg : (∀ k ∈ I, IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (f k)) →
      ∀ j : Fin 2, IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯ (y j))
    (hexp_cover : ∀ (i : Fin 3) (j : Fin 2),
      (∃ k ∈ I, Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j) = f k) ∨
      IsAlgebraic ℚ⟮((α : ℝ) : ℂ)⟯
        (Complex.exp (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 α i * y j)))
    {T : Set ℂ} (hαT : ((α : ℝ) : ℂ) ∈ T) (hmem : ∀ k ∈ I, f k ∈ T) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T) := by
  obtain ⟨k, hk, hind⟩ :=
    exists_algIndep_complex_with_base_of_coupled_powGrid3 hα hy f I hy_alg hexp_cover
  exact PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair hαT (hmem k hk) hind

/-- **Master Engine A (`e`-Tower `3 × 2`, ZERO `log`, `exists_algIndep`):**
For ANY transcendental real `θ`, with `x = ![1, θ, θ^2]` and `y = ![1, θ]`, at least one of
`e, e^θ, e^(θ^2), e^(θ^3)` is algebraically independent of `θ` over `ℚ`. -/
theorem exists_algIndep_e_five_numbers {θ : ℝ} (hθ : Transcendental ℚ θ) :
    ∃ k ∈ ({0, 1, 2, 3} : Finset ℕ), AlgebraicIndependent ℚ ![θ, Real.exp (θ ^ k)] := by
  have hy := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (PiTower.Round8GaGm2FiveTwo.transcendental_complex_of_real hθ) 2
  refine exists_algIndep_with_base_of_coupled_powGrid3 hθ hy
    (fun k : ℕ => Real.exp (θ ^ k)) ({0, 1, 2, 3} : Finset ℕ) (fun j => by
      right
      fin_cases j
      · simpa using isAlgebraic_one
      · simpa using PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen ((θ : ℝ) : ℂ)) (fun i j => by
      left
      fin_cases j
      · refine ⟨(i : ℕ), by fin_cases i <;> simp, ?_⟩
        simp [PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3, ← Complex.ofReal_pow,
          ← Complex.ofReal_exp]
      · refine ⟨(i : ℕ) + 1, by fin_cases i <;> simp, ?_⟩
        dsimp [PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3]
        rw [pow_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← pow_succ])

/-- **Master Engine A (`e`-Tower `3 × 2`, ZERO `log`):**
For ANY transcendental real `θ`, `2 ≤ trdeg_ℚ ℚ(θ, e, e^θ, e^(θ^2), e^(θ^3))` (5 real numbers). -/
theorem two_le_trdeg_e_five_numbers {θ : ℝ} (hθ : Transcendental ℚ θ) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)}) := by
  obtain ⟨k, hk, hind⟩ := exists_algIndep_e_five_numbers hθ
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp

/-- **Master Engine B (`π`-Tower `3 × 2`, ZERO `e`, ZERO `log`, `exists_algIndep`):**
For ANY transcendental real `θ`, with `x = ![1, θ, θ^2]` and `y = ![I * π, θ * (I * π)]`,
`exp(1 * (I * π)) = -1 ∈ ℚ` drops out, so at least one of `{π, e^(I π θ), e^(I π θ^2), e^(I π θ^3)}`
is algebraically independent of `θ` over `ℚ`. -/
theorem exists_algIndep_mixed_pi_five_numbers {θ : ℝ} (hθ : Transcendental ℚ θ) :
    ∃ z ∈ ({(Real.pi : ℂ),
            Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ)),
            Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 2),
            Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 3)} : Finset ℂ),
      AlgebraicIndependent ℚ ![((θ : ℝ) : ℂ), z] := by
  have hIpi_ne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hy := linearIndependent_scale_cplx_one_theta hθ hIpi_ne
  let Iset : Finset ℂ :=
    {(Real.pi : ℂ),
     Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ)),
     Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 3)}
  refine exists_algIndep_complex_with_base_of_coupled_powGrid3 hθ hy id Iset (fun hall j => by
    have hpi : IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (Real.pi : ℂ) :=
      hall (Real.pi : ℂ) (by simp only [Iset, Finset.mem_insert, Finset.mem_singleton, true_or])
    have hIpi : IsAlgebraic ℚ⟮((θ : ℝ) : ℂ)⟯ (Complex.I * (Real.pi : ℂ)) :=
      (isAlgebraic_I_over _).mul hpi
    fin_cases j
    · exact hIpi
    · exact (PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen ((θ : ℝ) : ℂ)).mul hIpi)
    (fun i j => by
      fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3]
      · right
        rw [pow_zero, one_mul, mul_comm, Complex.exp_pi_mul_I]
        simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin (-1)
          ((θ : ℝ) : ℂ)
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ)), by simp [Iset], ?_⟩
        congr 1; ring
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 2), by simp [Iset], ?_⟩
        congr 1; ring
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ)), by simp [Iset], ?_⟩
        congr 1; ring
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 2), by simp [Iset], ?_⟩
        congr 1; ring
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 3), by simp [Iset], ?_⟩
        congr 1; ring)

/-- **Master Engine B (`π`-Tower `3 × 2`, ZERO `e`, ZERO `log`):**
For ANY transcendental real `θ`, `2 ≤ trdeg_ℚ ℚ(θ, π, e^(I π θ), e^(I π θ^2), e^(I π θ^3))`
(5 complex numbers total). -/
theorem two_le_trdeg_mixed_pi_five_numbers {θ : ℝ} (hθ : Transcendental ℚ θ) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(θ : ℂ), (Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 3)} : Set ℂ)) := by
  obtain ⟨z, hz, hind⟩ := exists_algIndep_mixed_pi_five_numbers hθ
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- **Master Engine C (Coupled `3 × 2` Mixed `(e, a^α)`, `exists_algIndep`):**
With `x = ![1, α, α^2]` and `y = ![1, log a]` (`a ≥ 2`), `exp(1 * log a) = a ∈ ℚ` drops out,
leaving at least one of `{log a, e, e^α, e^(α^2), a^α, a^(α^2)}` algebraically independent of `α`. -/
theorem exists_algIndep_mixed_e_nat_coupled32 {α : ℝ} (hα : Transcendental ℚ α)
    {a : ℕ} (ha : 2 ≤ a) :
    ∃ v ∈ ({Real.log (a : ℝ), Real.exp 1, Real.exp α, Real.exp (α ^ 2),
            (a : ℝ) ^ α, (a : ℝ) ^ (α ^ 2)} : Finset ℝ),
      AlgebraicIndependent ℚ ![α, v] := by
  have ha_pos : 0 < a := by omega
  have hy := linearIndependent_one_and_real (PiTower.transcendental_log_nat ha)
  let Iset : Finset ℝ :=
    {Real.log (a : ℝ), Real.exp 1, Real.exp α, Real.exp (α ^ 2),
     (a : ℝ) ^ α, (a : ℝ) ^ (α ^ 2)}
  refine exists_algIndep_with_base_of_coupled_powGrid3 hα hy id Iset (fun j => by
    fin_cases j
    · right; exact isAlgebraic_one
    · left; exact ⟨Real.log (a : ℝ), by simp [Iset], rfl⟩) (fun i j => by
    fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3]
    · left; exact ⟨Real.exp 1, by simp [Iset], by simp⟩
    · left; exact ⟨Real.exp α, by simp [Iset], by simp [← Complex.ofReal_exp]⟩
    · left; exact ⟨Real.exp (α ^ 2), by simp [Iset], by simp [← Complex.ofReal_pow, ← Complex.ofReal_exp]⟩
    · right
      rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr ha_pos)]
      simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin a ((α : ℝ) : ℂ)
    · left
      exact ⟨(a : ℝ) ^ α, by simp [Iset], by simpa [pow_one] using exp_pow_mul_log_nat ha_pos α 1⟩
    · left
      exact ⟨(a : ℝ) ^ (α ^ 2), by simp [Iset], by simpa using exp_pow_mul_log_nat ha_pos α 2⟩)

/-- **Master Engine C (Coupled `3 × 2` Mixed `(e, a^α)`):**
`2 ≤ trdeg_ℚ ℚ(α, log a, e, e^α, e^(α^2), a^α, a^(α^2))`. -/
theorem two_le_trdeg_mixed_e_nat_coupled32 {α : ℝ} (hα : Transcendental ℚ α)
    {a : ℕ} (ha : 2 ≤ a) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {α, Real.log (a : ℝ), Real.exp 1, Real.exp α, Real.exp (α ^ 2),
       (a : ℝ) ^ α, (a : ℝ) ^ (α ^ 2)}) := by
  obtain ⟨v, hv, hind⟩ := exists_algIndep_mixed_e_nat_coupled32 hα ha
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Master Engine D (Zero-`log` `5 × 2` Mixed `(e, a^α)`, `exists_algIndep`):**
With `x = powGrid5 α` and `y = ![1, log a]` (`a ≥ 2`), `exp(1 * log a) = a ∈ ℚ` drops out,
leaving at least one of `{e, e^α, e^(α^2), e^(α^3), e^(α^4), a^α, a^(α^2), a^(α^3), a^(α^4)}`
algebraically independent of `α` over `ℚ` (ZERO `log a`!). -/
theorem exists_algIndep_mixed_e_nat_no_log_52 {α : ℝ} (hα : Transcendental ℚ α)
    {a : ℕ} (ha : 2 ≤ a) :
    ∃ v ∈ ({Real.exp 1, Real.exp α, Real.exp (α ^ 2), Real.exp (α ^ 3), Real.exp (α ^ 4),
            (a : ℝ) ^ α, (a : ℝ) ^ (α ^ 2), (a : ℝ) ^ (α ^ 3), (a : ℝ) ^ (α ^ 4)} : Finset ℝ),
      AlgebraicIndependent ℚ ![α, v] := by
  have ha_pos : 0 < a := by omega
  have hy := linearIndependent_one_and_real (PiTower.transcendental_log_nat ha)
  let Iset : Finset ℝ :=
    {Real.exp 1, Real.exp α, Real.exp (α ^ 2), Real.exp (α ^ 3), Real.exp (α ^ 4),
     (a : ℝ) ^ α, (a : ℝ) ^ (α ^ 2), (a : ℝ) ^ (α ^ 3), (a : ℝ) ^ (α ^ 4)}
  refine PiTower.Round8GaGm2FiveTwo.exists_algIndep_with_base_of_powGrid5 hα hy id Iset ?_
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm2FiveTwo.powGrid5]
  · left; exact ⟨Real.exp 1, by simp [Iset], by simp⟩
  · left; exact ⟨Real.exp α, by simp [Iset], by simp [← Complex.ofReal_exp]⟩
  · left; exact ⟨Real.exp (α ^ 2), by simp [Iset], by simp [← Complex.ofReal_pow, ← Complex.ofReal_exp]⟩
  · left; exact ⟨Real.exp (α ^ 3), by simp [Iset], by simp [← Complex.ofReal_pow, ← Complex.ofReal_exp]⟩
  · left; exact ⟨Real.exp (α ^ 4), by simp [Iset], by simp [← Complex.ofReal_pow, ← Complex.ofReal_exp]⟩
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr ha_pos)]
    simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin a ((α : ℝ) : ℂ)
  · left; exact ⟨(a : ℝ) ^ α, by simp [Iset], by simpa [pow_one] using exp_pow_mul_log_nat ha_pos α 1⟩
  · left; exact ⟨(a : ℝ) ^ (α ^ 2), by simp [Iset], by simpa using exp_pow_mul_log_nat ha_pos α 2⟩
  · left; exact ⟨(a : ℝ) ^ (α ^ 3), by simp [Iset], by simpa using exp_pow_mul_log_nat ha_pos α 3⟩
  · left; exact ⟨(a : ℝ) ^ (α ^ 4), by simp [Iset], by simpa using exp_pow_mul_log_nat ha_pos α 4⟩

/-- **Master Engine D (Zero-`log` `5 × 2` Mixed `(e, a^α)`):**
`2 ≤ trdeg_ℚ ℚ(α, e, e^α, e^(α^2), e^(α^3), e^(α^4), a^α, a^(α^2), a^(α^3), a^(α^4))`
(ZERO `log a`!). -/
theorem two_le_trdeg_mixed_e_nat_no_log_52 {α : ℝ} (hα : Transcendental ℚ α)
    {a : ℕ} (ha : 2 ≤ a) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {α, Real.exp 1, Real.exp α, Real.exp (α ^ 2), Real.exp (α ^ 3), Real.exp (α ^ 4),
       (a : ℝ) ^ α, (a : ℝ) ^ (α ^ 2), (a : ℝ) ^ (α ^ 3), (a : ℝ) ^ (α ^ 4)}) := by
  obtain ⟨v, hv, hind⟩ := exists_algIndep_mixed_e_nat_no_log_52 hα ha
  refine PiTower.PiTowerTrdegTwo.two_le_trdeg_field_adjoin_of_pair (by simp) ?_ hind
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Master Engine E (Zero-`π`, Zero-`log` `5 × 2` Mixed `(e^(I π α^k), a^(α^k))`):**
With `x = powGrid5 α` and `y = ![I * π, log a]` (`a ≥ 2`), BOTH `exp(I π) = -1` and `exp(log a) = a`
drop out, leaving `2 ≤ trdeg_ℚ ℚ(α, e^(I π α)..e^(I π α^4), a^α..a^(α^4))`. -/
theorem two_le_trdeg_mixed_pi_nat_no_log_52 {α : ℝ} (hα : Transcendental ℚ α)
    {a : ℕ} (ha : 2 ≤ a) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(α : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 4),
        (((a : ℝ) ^ α : ℝ) : ℂ),
        (((a : ℝ) ^ (α ^ 2) : ℝ) : ℂ),
        (((a : ℝ) ^ (α ^ 3) : ℝ) : ℂ),
        (((a : ℝ) ^ (α ^ 4) : ℝ) : ℂ)} : Set ℂ)) := by
  have ha_nat : 0 < a := by omega
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha1
  have hloga_ne : Real.log (a : ℝ) ≠ 0 := (Real.log_pos ha1).ne'
  have hy := PiTower.Round8GaGm2FiveTwo.linearIndependent_I_mul_pi_and_real hloga_ne
  let Iset : Finset ℂ :=
    {Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ)),
     Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 3),
     Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 4),
     (((a : ℝ) ^ α : ℝ) : ℂ),
     (((a : ℝ) ^ (α ^ 2) : ℝ) : ℂ),
     (((a : ℝ) ^ (α ^ 3) : ℝ) : ℂ),
     (((a : ℝ) ^ (α ^ 4) : ℝ) : ℂ)}
  refine PiTower.Round8GaGm2FiveTwo.two_le_trdeg_complex_adjoin_with_base_of_powGrid5
    hα hy id Iset ?_ (by simp) (by intro z hz; exact Set.mem_insert_of_mem _ (by simpa [Iset] using hz))
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm2FiveTwo.powGrid5]
  · right
    rw [pow_zero, one_mul, mul_comm, Complex.exp_pi_mul_I]
    simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin (-1) ((α : ℝ) : ℂ)
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ)), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 2), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 3), by simp [Iset], ?_⟩; congr 1; ring
  · left; refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) * (α : ℂ) ^ 4), by simp [Iset], ?_⟩; congr 1; ring
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log ha_pos]
    simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin a ((α : ℝ) : ℂ)
  · left
    exact ⟨(((a : ℝ) ^ α : ℝ) : ℂ), by simp [Iset],
      by simpa [pow_one] using exp_pow_mul_log_nat ha_nat α 1⟩
  · left; exact ⟨(((a : ℝ) ^ (α ^ 2) : ℝ) : ℂ), by simp [Iset], exp_pow_mul_log_nat ha_nat α 2⟩
  · left; exact ⟨(((a : ℝ) ^ (α ^ 3) : ℝ) : ℂ), by simp [Iset], exp_pow_mul_log_nat ha_nat α 3⟩
  · left; exact ⟨(((a : ℝ) ^ (α ^ 4) : ℝ) : ℂ), by simp [Iset], exp_pow_mul_log_nat ha_nat α 4⟩

/-! ## Section 1: Part 1 — Mixed `(e, 2^√2, 2^(2^√2))` & Uniform `a^(a^(k√d))` Theorems -/

/-- **Part 1 Uniform Coupled `3 × 2` (`∀ a ≥ 2, ¬ IsSquare d`):**
`2 ≤ trdeg_ℚ ℚ(a^√d, log a, e, e^(a^√d), e^(a^(2√d)), a^(a^√d), a^(a^(2√d)))`. -/
theorem two_le_trdeg_mixed_e_quad_tower {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(a : ℝ) ^ Real.sqrt (d : ℝ), Real.log (a : ℝ),
       Real.exp 1, Real.exp ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       Real.exp ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ)))}) := by
  have h := two_le_trdeg_mixed_e_nat_coupled32 (transcendental_nat_rpow_sqrt ha hd) ha
  have hsq : ((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 2 = (a : ℝ) ^ (2 * Real.sqrt (d : ℝ)) := by
    simpa using nat_rpow_sqrt_pow a d 2
  refine trdeg_adjoin_congr_real h ?_
  simp only [hsq]

/-- **Part 1 Showcase (`(e, 2^√2, 2^(2^√2))` Minimal Coupled `3 × 2`):**
`2 ≤ trdeg_ℚ ℚ(2^√2, log 2, e, e^(2^√2), e^(4^√2), 2^(2^√2), 2^(4^√2))`. -/
theorem two_le_trdeg_mixed_e_twosqrt2 :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2, Real.log 2,
       Real.exp 1, Real.exp ((2 : ℝ) ^ Real.sqrt 2), Real.exp ((4 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2), (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 2)}) := by
  have h := two_le_trdeg_mixed_e_nat_coupled32 PiTower.transcendental_two_rpow_sqrt_two (a := 2) le_rfl
  have hsq : ((2 : ℝ) ^ Real.sqrt 2) ^ 2 = (4 : ℝ) ^ Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine trdeg_adjoin_congr_real h ?_
  simp only [Nat.cast_ofNat, hsq]

/-- **Part 1 Uniform Zero-`log` `5 × 2` (`∀ a ≥ 2, ¬ IsSquare d`):**
`exp(1 * log a) = a ∈ ℚ` drops out, giving
`2 ≤ trdeg_ℚ ℚ(a^√d, e, e^(a^√d)..e^(a^(4√d)), a^(a^√d)..a^(a^(4√d)))` (ZERO `log a`!). -/
theorem two_le_trdeg_mixed_e_quad_tower_no_log {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(a : ℝ) ^ Real.sqrt (d : ℝ),
       Real.exp 1,
       Real.exp ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       Real.exp ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (3 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (4 * Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (a : ℝ) ^ ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ (3 * Real.sqrt (d : ℝ))),
       (a : ℝ) ^ ((a : ℝ) ^ (4 * Real.sqrt (d : ℝ)))}) := by
  have h := two_le_trdeg_mixed_e_nat_no_log_52 (transcendental_nat_rpow_sqrt ha hd) ha
  have h2 : ((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 2 = (a : ℝ) ^ (2 * Real.sqrt (d : ℝ)) := by
    simpa using nat_rpow_sqrt_pow a d 2
  have h3 : ((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 3 = (a : ℝ) ^ (3 * Real.sqrt (d : ℝ)) := by
    simpa using nat_rpow_sqrt_pow a d 3
  have h4 : ((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 4 = (a : ℝ) ^ (4 * Real.sqrt (d : ℝ)) := by
    simpa using nat_rpow_sqrt_pow a d 4
  refine trdeg_adjoin_congr_real h ?_
  simp only [h2, h3, h4]

/-- **Part 1 Showcase Zero-`log` `5 × 2` (`(e, 2^√2, 2^(2^√2))` with ZERO `log 2`):**
`2 ≤ trdeg_ℚ ℚ(2^√2, e, e^(2^√2), e^(2^(2√2)), e^(2^(3√2)), e^(2^(4√2)), 2^(2^√2), 2^(2^(2√2)), 2^(2^(3√2)), 2^(2^(4√2)))`. -/
theorem two_le_trdeg_mixed_e_twosqrt2_no_log :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(2 : ℝ) ^ Real.sqrt 2,
       Real.exp 1,
       Real.exp ((2 : ℝ) ^ Real.sqrt 2),
       Real.exp ((2 : ℝ) ^ (2 * Real.sqrt 2)),
       Real.exp ((2 : ℝ) ^ (3 * Real.sqrt 2)),
       Real.exp ((2 : ℝ) ^ (4 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (4 * Real.sqrt 2))}) := by
  refine trdeg_adjoin_congr_real
    (two_le_trdeg_mixed_e_quad_tower_no_log (a := 2) (d := 2) le_rfl not_isSquare_two) ?_
  simp only [Nat.cast_ofNat]

/-- **Part 1 Pure `5 × 4` (`Round8PureGmTrdegTwo`) Uniform `e^(a^(k√d))` (Excluding `a^√d`, `e`, `log a`):**
For every `a ≥ 2` and non-square `d : ℕ`:
`2 ≤ trdeg_ℚ ℚ(e^(a^√d), e^(a^(2√d)), ..., e^(a^(8√d)))`. -/
theorem two_le_trdeg_pure_exp_quad_tower_eight {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       Real.exp ((a : ℝ) ^ (2 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (3 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (4 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (5 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (6 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (7 * Real.sqrt (d : ℝ))),
       Real.exp ((a : ℝ) ^ (8 * Real.sqrt (d : ℝ)))}) := by
  have h := PiTower.Round8PureGmTrdegTwo.pure_gm54_exp_powers_eight
    (transcendental_nat_rpow_sqrt ha hd) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hp : ∀ k : ℕ, ((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ k =
      (a : ℝ) ^ ((k : ℝ) * Real.sqrt (d : ℝ)) := nat_rpow_sqrt_pow a d
  refine trdeg_adjoin_congr_real h ?_
  simp only [one_mul, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, Nat.cast_ofNat]

/-- **Part 1 `3 × 4` Prime-Logarithm Uniform `a^√d` Corollary (`Round8GaGm4ThreeFourAndEuler`):**
For every `a ≥ 2` and non-square `d : ℕ`,
`2 ≤ trdeg_ℚ ℚ(a^√d, 2^(a^√d), 3^(a^√d), 5^(a^√d), 7^(a^√d), 2^(a^(2√d)), 3^(a^(2√d)), 5^(a^(2√d)), 7^(a^(2√d)))`. -/
theorem two_le_trdeg_prime_pow_quad_tower {a d : ℕ} (ha : 2 ≤ a) (hd : ¬ IsSquare d) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(a : ℝ) ^ Real.sqrt (d : ℝ),
       (2 : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (3 : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (5 : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (7 : ℝ) ^ ((a : ℝ) ^ Real.sqrt (d : ℝ)),
       (2 : ℝ) ^ (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 2),
       (3 : ℝ) ^ (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 2),
       (5 : ℝ) ^ (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 2),
       (7 : ℝ) ^ (((a : ℝ) ^ Real.sqrt (d : ℝ)) ^ 2)}) :=
  PiTower.Round8GaGm4ThreeFourAndEuler.two_le_trdeg_prime_pow_grid3
    (transcendental_nat_rpow_sqrt ha hd)

/-! ## Section 2: Part 2 — Mixed `(e, s_N, N^(s_N))` & `(π, s_N)` for ALL Transcendental Height-2 Super-Roots -/

/-- **Part 2 General 5-Number `(e, s)` Theorem (Coupled `3 × 2`, ZERO `log`):**
For any `N ≥ 2` not of the form `k ^ k` (`k ≥ 2`) and any `s > 1` with `s ^ s = N`,
`2 ≤ trdeg_ℚ ℚ(s, e, e^s, e^(s^2), e^(s^3))`. -/
theorem two_le_trdeg_height2_superRoot_e_four_numbers {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {s : ℝ} (hs : 1 < s) (heq : s ^ s = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3)}) :=
  two_le_trdeg_e_five_numbers ((height2_superRoot_transcendental_iff hs hN heq).mpr hno)

/-- **Part 2 `superRoot2 N` 5-Number `(e, s_N)` Theorem (Coupled `3 × 2`, ZERO `log`):**
For EVERY `N ≥ 2` not of the form `k ^ k` (`k ≥ 2`), letting `s = superRoot2 N` (`s ^ s = N`):
`2 ≤ trdeg_ℚ ℚ(s, e, e^s, e^(s^2), e^(s^3))`. -/
theorem two_le_trdeg_superRoot2_e_four_numbers {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3)}) :=
  two_le_trdeg_e_five_numbers ((transcendental_superRoot2_iff hN).mpr hno)

/-- **Part 2 Zero-`log` `5 × 2` Mixed `(e, s_N, N^(s_N))` Theorem (`y = ![1, log N]`):**
`exp(1 * log N) = N ∈ ℚ` drops out, giving
`2 ≤ trdeg_ℚ ℚ(s, e, e^s, e^(s^2), e^(s^3), e^(s^4), N^s, N^(s^2), N^(s^3), N^(s^4))`
(ZERO `log N`, ZERO `log s`!). -/
theorem two_le_trdeg_superRoot2_mixed_e_nat_no_log {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3), Real.exp (s ^ 4),
       (N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2), (N : ℝ) ^ (s ^ 3), (N : ℝ) ^ (s ^ 4)}) :=
  two_le_trdeg_mixed_e_nat_no_log_52 ((transcendental_superRoot2_iff hN).mpr hno) hN

/-- **Part 2 Mixed `(π, s_N)` 5-Number Theorem (`3 × 2`, ZERO `e`, ZERO `log`):**
For every `N ≥ 2` not of the form `k ^ k`,
`2 ≤ trdeg_ℚ ℚ(s_N, π, e^(I π s_N), e^(I π s_N^2), e^(I π s_N^3))`. -/
theorem two_le_trdeg_superRoot2_mixed_pi_five_numbers {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(s : ℂ), (Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 3)} : Set ℂ)) :=
  two_le_trdeg_mixed_pi_five_numbers ((transcendental_superRoot2_iff hN).mpr hno)

/-- **Part 2 Mixed `(π, s_N, N^(s_N))` Zero-`π`, Zero-`log` `5 × 2` Theorem:**
Both `exp(I π) = -1` and `exp(log N) = N` drop out. -/
theorem two_le_trdeg_superRoot2_mixed_pi_nat_no_log {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(s : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 4),
        (((N : ℝ) ^ s : ℝ) : ℂ),
        (((N : ℝ) ^ (s ^ 2) : ℝ) : ℂ),
        (((N : ℝ) ^ (s ^ 3) : ℝ) : ℂ),
        (((N : ℝ) ^ (s ^ 4) : ℝ) : ℂ)} : Set ℂ)) :=
  two_le_trdeg_mixed_pi_nat_no_log_52 ((transcendental_superRoot2_iff hN).mpr hno) hN

/-- **Part 2 `3 × 4` Prime-Logarithm Super-Root Theorem (`Round8GaGm4ThreeFourAndEuler`):**
`2 ≤ trdeg_ℚ ℚ(s_N, 2^(s_N), 3^(s_N), 5^(s_N), 7^(s_N), 2^(s_N^2), 3^(s_N^2), 5^(s_N^2), 7^(s_N^2))`. -/
theorem two_le_trdeg_superRoot2_prime_pow_grid3 {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, (2 : ℝ) ^ s, (3 : ℝ) ^ s, (5 : ℝ) ^ s, (7 : ℝ) ^ s,
       (2 : ℝ) ^ (s ^ 2), (3 : ℝ) ^ (s ^ 2), (5 : ℝ) ^ (s ^ 2), (7 : ℝ) ^ (s ^ 2)}) :=
  PiTower.Round8GaGm4ThreeFourAndEuler.two_le_trdeg_prime_pow_grid3
    ((transcendental_superRoot2_iff hN).mpr hno)

/-- **Part 2 Pure `5 × 4` `e^(s_N^k)` Theorem (`Round8PureGmTrdegTwo`, excluding `s_N` and `e`):** -/
theorem two_le_trdeg_superRoot2_pure_exp_eight {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3), Real.exp (s ^ 4),
       Real.exp (s ^ 5), Real.exp (s ^ 6), Real.exp (s ^ 7), Real.exp (s ^ 8)}) := by
  dsimp only
  refine trdeg_adjoin_congr_real
    (PiTower.Round8PureGmTrdegTwo.pure_gm54_exp_powers_eight
      ((transcendental_superRoot2_iff hN).mpr hno) (one_ne_zero : (1 : ℝ) ≠ 0)) ?_
  simp only [one_mul]

/-- **Part 2 Pure `5 × 4` `N^(s_N^k)` Theorem (`Round8PureGmTrdegTwo`, excluding `s_N` and `log N`):** -/
theorem two_le_trdeg_superRoot2_pure_nat_pow_seven {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    let s := superRoot2 N
    2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {(N : ℝ) ^ s, (N : ℝ) ^ (s ^ 2), (N : ℝ) ^ (s ^ 3), (N : ℝ) ^ (s ^ 4),
       (N : ℝ) ^ (s ^ 5), (N : ℝ) ^ (s ^ 6), (N : ℝ) ^ (s ^ 7)}) := by
  dsimp only
  have hN1 : (1 : ℚ) < (N : ℚ) := by exact_mod_cast (show 1 < N by omega)
  refine trdeg_adjoin_congr_real
    (PiTower.Round8PureGmTrdegTwo.pure_gm54_rat_base_powers_seven
      ((transcendental_superRoot2_iff hN).mpr hno) (zero_lt_one.trans hN1) hN1.ne') ?_
  simp only [Rat.cast_natCast]

/-- Specialization to `s_2 = superRoot2 2` (`x^x = 2`): 5-number `e`-tower. -/
theorem two_le_trdeg_s2_e_four_numbers :
    let s := superRoot2 2
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3)}) :=
  two_le_trdeg_e_five_numbers transcendental_superRoot2_two

/-- Specialization to `s_36 = superRoot2 36` (`x^x = 36`): 5-number `e`-tower. -/
theorem two_le_trdeg_s36_e_four_numbers :
    let s := superRoot2 36
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3)}) :=
  two_le_trdeg_e_five_numbers transcendental_superRoot2_thirtySix

/-- Specialization to `s_2 = superRoot2 2` (`x^x = 2`): zero-`log` mixed `(e, 2)` tower (`5 × 2`). -/
theorem two_le_trdeg_s2_mixed_e_two_no_log :
    let s := superRoot2 2
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3), Real.exp (s ^ 4),
       (2 : ℝ) ^ s, (2 : ℝ) ^ (s ^ 2), (2 : ℝ) ^ (s ^ 3), (2 : ℝ) ^ (s ^ 4)}) := by
  simpa using two_le_trdeg_mixed_e_nat_no_log_52 transcendental_superRoot2_two (a := 2) le_rfl

/-- Specialization to `s_36 = superRoot2 36` (`x^x = 36`): zero-`log` mixed `(e, 36)` tower (`5 × 2`). -/
theorem two_le_trdeg_s36_mixed_e_thirtySix_no_log :
    let s := superRoot2 36
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3), Real.exp (s ^ 4),
       (36 : ℝ) ^ s, (36 : ℝ) ^ (s ^ 2), (36 : ℝ) ^ (s ^ 3), (36 : ℝ) ^ (s ^ 4)}) := by
  simpa using two_le_trdeg_mixed_e_nat_no_log_52 transcendental_superRoot2_thirtySix
    (a := 36) (by decide)

/-- Specialization to `s_2 = superRoot2 2`: 5-number mixed `(π, s_2)` tower. -/
theorem two_le_trdeg_s2_mixed_pi_five_numbers :
    let s := superRoot2 2
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(s : ℂ), (Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 3)} : Set ℂ)) :=
  two_le_trdeg_mixed_pi_five_numbers transcendental_superRoot2_two

/-- Specialization to `s_36 = superRoot2 36`: 5-number mixed `(π, s_36)` tower. -/
theorem two_le_trdeg_s36_mixed_pi_five_numbers :
    let s := superRoot2 36
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(s : ℂ), (Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 3)} : Set ℂ)) :=
  two_le_trdeg_mixed_pi_five_numbers transcendental_superRoot2_thirtySix

/-! ## Section 3: Part 3 — Mixed `(π, log 2, e^π, 2^π)` Minimal Theorems -/

/-- **Part 3 Uniform Coupled `3 × 2` Euler-Log Hybrid (`∀ N ≥ 2`):**
With `x = ![1, π, π^2]` and `y = ![I * π, log N]`, BOTH `exp(1 * I * π) = -1` and
`exp(1 * log N) = N` drop out, leaving 6 complex numbers with `trdeg_ℚ ≥ 2`. -/
theorem two_le_trdeg_mixed_euler_log_nat {N : ℕ} (hN : 2 ≤ N) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ), ((Real.log (N : ℝ) : ℝ) : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
        (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ)} : Set ℂ)) := by
  have hN_nat : 0 < N := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  have hy := PiTower.Round8GaGm2FiveTwo.linearIndependent_I_mul_pi_and_real hlogN_ne
  let Iset : Finset ℂ :=
    {((Real.log (N : ℝ) : ℝ) : ℂ),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
     (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
     (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ)}
  have hmemI : ∀ z ∈ Iset,
      z ∈ ({(Real.pi : ℂ), ((Real.log (N : ℝ) : ℝ) : ℂ),
            Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
            Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
            (((N : ℝ) ^ Real.pi : ℝ) : ℂ),
            (((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ)} : Set ℂ) := by
    intro z hz
    simp only [Iset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
  refine two_le_trdeg_complex_adjoin_with_base_of_coupled_powGrid3 PiTower.transcendental_pi
    hy id Iset (fun hall j => by
      fin_cases j
      · exact (isAlgebraic_I_over _).mul
          (PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen (Real.pi : ℂ))
      · exact hall ((Real.log (N : ℝ) : ℝ) : ℂ)
          (by simp only [Iset, Finset.mem_insert, Finset.mem_singleton, true_or]))
    (fun i j => by
      fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3]
      · right
        rw [pow_zero, one_mul, mul_comm, Complex.exp_pi_mul_I]
        simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin (-1)
          ((Real.pi : ℝ) : ℂ)
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
          by simp only [Iset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true], ?_⟩
        congr 1; ring
      · left
        refine ⟨Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
          by simp only [Iset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true], ?_⟩
        congr 1; ring
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log hN_pos]
        simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin N
          ((Real.pi : ℝ) : ℂ)
      · left
        exact ⟨(((N : ℝ) ^ Real.pi : ℝ) : ℂ),
          by simp only [Iset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
          by simpa [pow_one] using exp_pow_mul_log_nat hN_nat Real.pi 1⟩
      · left
        exact ⟨(((N : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
          by simp only [Iset, Finset.mem_insert, Finset.mem_singleton]; tauto,
          exp_pow_mul_log_nat hN_nat Real.pi 2⟩)
    (by simp) hmemI

/-- **Part 3 Minimal Coupled `3 × 2` (`(π, log 2, e^(I π^2), e^(I π^3), 2^π, 2^(π^2))`):**
Both `exp(I π) = -1` and `exp(log 2) = 2` drop out! -/
theorem two_le_trdeg_mixed_euler_log2 :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ), ((Real.log 2 : ℝ) : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        (((2 : ℝ) ^ Real.pi : ℝ) : ℂ),
        (((2 : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ)} : Set ℂ)) := by
  refine trdeg_adjoin_congr_complex (two_le_trdeg_mixed_euler_log_nat (N := 2) le_rfl) ?_
  simp only [Nat.cast_ofNat]

/-- **Part 3 Zero-`log 2` `5 × 2` Complex Hybrid (`(π, e^(I π^2)..e^(I π^5), 2^π..2^(π^4))`):**
Direct specialization of `Round8GaGm2FiveTwo.two_le_trdeg_int_hybrid_two_col`: BOTH `-1` and `2`
drop out, leaving ZERO `log 2`! -/
theorem two_le_trdeg_mixed_euler_two_no_log :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 4),
        Complex.exp (Complex.I * (Real.pi : ℂ) ^ 5),
        (((2 : ℝ) ^ Real.pi : ℝ) : ℂ),
        (((2 : ℝ) ^ (Real.pi ^ 2) : ℝ) : ℂ),
        (((2 : ℝ) ^ (Real.pi ^ 3) : ℝ) : ℂ),
        (((2 : ℝ) ^ (Real.pi ^ 4) : ℝ) : ℂ)} : Set ℂ)) := by
  refine trdeg_adjoin_congr_complex
    (PiTower.Round8GaGm2FiveTwo.two_le_trdeg_int_hybrid_two_col (N := 2) (by decide)) ?_
  simp only [Int.cast_ofNat]

/-- **Part 3 Pure-Real Coupled `3 × 2` (`y = ![1, log 2]`):**
`2 ≤ trdeg_ℚ ℚ(π, log 2, e, e^π, e^(π^2), 2^π, 2^(π^2))`. -/
theorem two_le_trdeg_mixed_e_pi_log2_coupled :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.log 2, Real.exp 1, Real.exp Real.pi, Real.exp (Real.pi ^ 2),
       (2 : ℝ) ^ Real.pi, (2 : ℝ) ^ (Real.pi ^ 2)}) := by
  simpa using two_le_trdeg_mixed_e_nat_coupled32 PiTower.transcendental_pi (a := 2) le_rfl

/-- **Part 3 Pure-Real Zero-`log 2` `5 × 2` (`y = ![1, log 2]`):**
`2 ≤ trdeg_ℚ ℚ(π, e, e^π, e^(π^2), e^(π^3), e^(π^4), 2^π, 2^(π^2), 2^(π^3), 2^(π^4))`. -/
theorem two_le_trdeg_mixed_e_pi_two_no_log :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.exp 1, Real.exp Real.pi, Real.exp (Real.pi ^ 2),
       Real.exp (Real.pi ^ 3), Real.exp (Real.pi ^ 4),
       (2 : ℝ) ^ Real.pi, (2 : ℝ) ^ (Real.pi ^ 2),
       (2 : ℝ) ^ (Real.pi ^ 3), (2 : ℝ) ^ (Real.pi ^ 4)}) := by
  simpa using two_le_trdeg_mixed_e_nat_no_log_52 PiTower.transcendental_pi (a := 2) le_rfl

/-- **Part 3 Pure-Real Coupled `3 × 2` (`y = ![π, log 2]`, ZERO `e`):**
Directly combines `π`, `log 2`, `e^π`, `e^(π^2)`, `e^(π^3)`, `2^π`, `2^(π^2)` (no `e`!). -/
theorem two_le_trdeg_mixed_pi_log2_exppi_twopi :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi, Real.log 2, Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
       (2 : ℝ) ^ Real.pi, (2 : ℝ) ^ (Real.pi ^ 2)}) := by
  have hy := linearIndependent_pi_and_log_nat (a := 2) le_rfl
  let Iset : Finset ℝ :=
    {Real.log 2, Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
     (2 : ℝ) ^ Real.pi, (2 : ℝ) ^ (Real.pi ^ 2)}
  refine two_le_trdeg_adjoin_with_base_of_coupled_powGrid3 PiTower.transcendental_pi hy id Iset
    (fun j => by
      fin_cases j
      · right; exact PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen (Real.pi : ℂ)
      · left; exact ⟨Real.log 2, by simp [Iset], rfl⟩)
    (fun i j => by
      fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3]
      · left; exact ⟨Real.exp Real.pi, by simp [Iset], by simp [← Complex.ofReal_exp]⟩
      · left; exact ⟨Real.exp (Real.pi ^ 2), by simp [Iset], by simpa [pow_one] using exp_pow_mul_pi 1⟩
      · left; exact ⟨Real.exp (Real.pi ^ 3), by simp [Iset], exp_pow_mul_pi 2⟩
      · right
        rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin 2 ((Real.pi : ℝ) : ℂ)
      · left
        exact ⟨(2 : ℝ) ^ Real.pi, by simp [Iset],
          by simpa [pow_one] using exp_pow_mul_log_nat (by norm_num : 0 < 2) Real.pi 1⟩
      · left
        exact ⟨(2 : ℝ) ^ (Real.pi ^ 2), by simp [Iset],
          by simpa using exp_pow_mul_log_nat (by norm_num : 0 < 2) Real.pi 2⟩)
    (by simp) (by
      intro v hv
      simp only [Iset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

/-- **Part 3 Pure-Real Zero-`e`, Zero-`log 2` `5 × 2` (`y = ![π, log 2]`):**
`2 ≤ trdeg_ℚ ℚ(π, e^π, e^(π^2), e^(π^3), e^(π^4), e^(π^5), 2^π, 2^(π^2), 2^(π^3), 2^(π^4))`
(neither `e` nor `log 2` in the field!). -/
theorem two_le_trdeg_mixed_pi_exppi_twopi_no_log :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {Real.pi,
       Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
       Real.exp (Real.pi ^ 4), Real.exp (Real.pi ^ 5),
       (2 : ℝ) ^ Real.pi, (2 : ℝ) ^ (Real.pi ^ 2),
       (2 : ℝ) ^ (Real.pi ^ 3), (2 : ℝ) ^ (Real.pi ^ 4)}) := by
  have hy := linearIndependent_pi_and_log_nat (a := 2) le_rfl
  let Iset : Finset ℝ :=
    {Real.exp Real.pi, Real.exp (Real.pi ^ 2), Real.exp (Real.pi ^ 3),
     Real.exp (Real.pi ^ 4), Real.exp (Real.pi ^ 5),
     (2 : ℝ) ^ Real.pi, (2 : ℝ) ^ (Real.pi ^ 2),
     (2 : ℝ) ^ (Real.pi ^ 3), (2 : ℝ) ^ (Real.pi ^ 4)}
  refine PiTower.Round8GaGm2FiveTwo.two_le_trdeg_adjoin_with_base_of_powGrid5
    PiTower.transcendental_pi hy id Iset ?_ (by simp) (by
      intro v hv
      simp only [Iset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  intro i j
  fin_cases j <;> fin_cases i <;> dsimp [PiTower.Round8GaGm2FiveTwo.powGrid5]
  · left; exact ⟨Real.exp Real.pi, by simp [Iset], by simp [← Complex.ofReal_exp]⟩
  · left; exact ⟨Real.exp (Real.pi ^ 2), by simp [Iset], by simpa [pow_one] using exp_pow_mul_pi 1⟩
  · left; exact ⟨Real.exp (Real.pi ^ 3), by simp [Iset], exp_pow_mul_pi 2⟩
  · left; exact ⟨Real.exp (Real.pi ^ 4), by simp [Iset], exp_pow_mul_pi 3⟩
  · left; exact ⟨Real.exp (Real.pi ^ 5), by simp [Iset], exp_pow_mul_pi 4⟩
  · right
    rw [pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simpa using PiTower.Round8GaGm2FiveTwo.isAlgebraic_ratCast_over_simple_adjoin 2 ((Real.pi : ℝ) : ℂ)
  · left
    exact ⟨(2 : ℝ) ^ Real.pi, by simp [Iset],
      by simpa [pow_one] using exp_pow_mul_log_nat (by norm_num : 0 < 2) Real.pi 1⟩
  · left
    exact ⟨(2 : ℝ) ^ (Real.pi ^ 2), by simp [Iset],
      by simpa using exp_pow_mul_log_nat (by norm_num : 0 < 2) Real.pi 2⟩
  · left
    exact ⟨(2 : ℝ) ^ (Real.pi ^ 3), by simp [Iset],
      by simpa using exp_pow_mul_log_nat (by norm_num : 0 < 2) Real.pi 3⟩
  · left
    exact ⟨(2 : ℝ) ^ (Real.pi ^ 4), by simp [Iset],
      by simpa using exp_pow_mul_log_nat (by norm_num : 0 < 2) Real.pi 4⟩

/-! ## Section 4: Part 4 — Mixed `(e, t_2)` Under `^4 r = 2` (`r ∈ ℚ_{>1}`) -/

private theorem tet4_rat_eq_two_props {r : ℚ} (hr : 1 < r)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    r.den ≠ 1 ∧ PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) ∧
      Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0R : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlogr : Real.log (r : ℝ) ≠ 0 := (Real.log_pos hrR).ne'
  have hden : r.den ≠ 1 := by
    intro hden1
    have hq_eq : r = (r.num : ℚ) := by
      rw [← Rat.num_div_den r, hden1]
      simp
    have hnum2 : (2 : ℝ) ≤ (r : ℝ) := by
      have h1 : (1 : ℤ) < r.num := by
        rw [hq_eq] at hr
        exact_mod_cast hr
      have h2 : (2 : ℤ) ≤ r.num := by omega
      have h2Q : (2 : ℚ) ≤ r := by
        rw [hq_eq]
        exact_mod_cast h2
      exact_mod_cast h2Q
    have hlt : (r : ℝ) < PiTower.tetration (r : ℝ) 4 := by
      simpa [PiTower.tetration_one] using
        PiTower.tetration_strictMono_nat hrR (by decide : 1 < 4)
    linarith
  have hθ_eq : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) := by
    have h4 : Real.exp (PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ)) = 2 := by
      rw [← PiTower.tetration_exp_log hr0R 3]
      exact htet
    have hlog := congrArg Real.log h4
    rw [Real.log_exp] at hlog
    exact eq_div_of_mul_eq hlogr hlog
  have hθ_tr : Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
    rw [hθ_eq]
    exact PiTower.Round8GaGm2FiveTwo.transcendental_log_two_div_log_rat hr hden
  exact ⟨hden, hθ_eq, hθ_tr⟩

/-- **Part 4 Primary (`tet4_eq_two_implies_two_le_trdeg_e_tet3_five_numbers`):**
If `^4 r = 2` (`r ∈ ℚ`, `r > 1`), then `θ = ^3 r = log 2 / log r` is transcendental and
`2 ≤ trdeg_ℚ ℚ(θ, e, e^θ, e^(θ^2), e^(θ^3))` (5 real numbers, ZERO `log r`, ZERO `log 2`!). -/
theorem tet4_eq_two_implies_two_le_trdeg_e_tet3_five_numbers {r : ℚ} (hr : 1 < r)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    let θ : ℝ := PiTower.tetration (r : ℝ) 3
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)}) :=
  two_le_trdeg_e_five_numbers (tet4_rat_eq_two_props hr htet).2.2

/-- **Part 4 Companion (Zero-`log` `5 × 2` Mixed `(e, 2)` at `θ = ^3 r` Under `^4 r = 2`):** -/
theorem tet4_eq_two_implies_two_le_trdeg_mixed_e_two_tet3_no_log {r : ℚ} (hr : 1 < r)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    let θ : ℝ := PiTower.tetration (r : ℝ) 3
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3), Real.exp (θ ^ 4),
       (2 : ℝ) ^ θ, (2 : ℝ) ^ (θ ^ 2), (2 : ℝ) ^ (θ ^ 3), (2 : ℝ) ^ (θ ^ 4)}) := by
  simpa using two_le_trdeg_mixed_e_nat_no_log_52 (tet4_rat_eq_two_props hr htet).2.2
    (a := 2) le_rfl

/-- **Part 4 Companion (5-Number Mixed `(π, ^3 r)` Under `^4 r = 2`):** -/
theorem tet4_eq_two_implies_two_le_trdeg_pi_tet3_five_numbers {r : ℚ} (hr : 1 < r)
    (htet : PiTower.tetration (r : ℝ) 4 = 2) :
    let θ : ℝ := PiTower.tetration (r : ℝ) 3
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({(θ : ℂ), (Real.pi : ℂ),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ)),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 2),
        Complex.exp (Complex.I * (Real.pi : ℂ) * (θ : ℂ) ^ 3)} : Set ℂ)) :=
  two_le_trdeg_mixed_pi_five_numbers (tet4_rat_eq_two_props hr htet).2.2

/-- **Part 4 Unconditional Ratio Theorem:** For every non-integer rational `r > 1`,
`θ = log 2 / log r` satisfies `2 ≤ trdeg_ℚ ℚ(θ, e, e^θ, e^(θ^2), e^(θ^3))` (5 numbers, ZERO `log`). -/
theorem two_le_trdeg_e_log_ratio_five_numbers {r : ℚ} (hr : 1 < r) (hden : r.den ≠ 1) :
    let θ : ℝ := Real.log 2 / Real.log (r : ℝ)
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)}) :=
  two_le_trdeg_e_five_numbers (PiTower.Round8GaGm2FiveTwo.transcendental_log_two_div_log_rat hr hden)

/-- **Part 4 Unconditional Non-Integer Height-3 Theorem:** For every positive non-integer rational `r`,
`θ = ^3 r` satisfies `2 ≤ trdeg_ℚ ℚ(θ, e, e^θ, e^(θ^2), e^(θ^3))` (5 numbers, ZERO `log`). -/
theorem two_le_trdeg_e_tet3_nonint_rat_five_numbers {r : ℚ} (hr : 0 < r)
    (hnonint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    let θ : ℝ := PiTower.tetration (r : ℝ) 3
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)}) := by
  dsimp only
  rw [PiTower.tetration_three]
  exact two_le_trdeg_e_five_numbers (PiTower.GelfondSchneiderCorollaries.t1_1b r hr hnonint)

/-! ## Section 5: Part 5 — O3 Hypothesis-Necessity Controls -/

private theorem trdeg_adjoin_singleton_real_eq_one {t : ℝ} (ht : Transcendental ℚ t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) = 1 := by
  let f : Fin 1 → ℝ := ![t]
  have hrange : Set.range f = ({t} : Set ℝ) := by
    ext x; simp [f]
  have hle1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) ≤ 1 := by
    rw [← hrange]
    simpa using PiTower.RationalTowers.trdeg_adjoin_range_real_le f
  let K := IntermediateField.adjoin ℚ ({t} : Set ℝ)
  have hind1 : AlgebraicIndependent ℚ
      (fun _ : Fin 1 => (⟨t, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K)) := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr ht
  have hge1 : (1 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hind1.cardinalMk_le_trdeg
  exact le_antisymm hle1 hge1

private theorem trdeg_adjoin_singleton_complex_eq_one {t : ℂ} (ht : Transcendental ℚ t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℂ)) = 1 := by
  let f : Fin 1 → ℂ := ![t]
  have hrange : Set.range f = ({t} : Set ℂ) := by
    ext x; simp [f]
  have hle1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({t} : Set ℂ)) ≤ 1 := by
    rw [← hrange]
    simpa using PiTower.trdeg_adjoin_range_le f
  let K := IntermediateField.adjoin ℚ ({t} : Set ℂ)
  have hind1 : AlgebraicIndependent ℚ
      (fun _ : Fin 1 => (⟨t, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K)) := by
    rw [← AlgHom.algebraicIndependent_iff K.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr ht
  have hge1 : (1 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    simpa using hind1.cardinalMk_le_trdeg
  exact le_antisymm hle1 hge1

private theorem trdeg_adjoin_pair_real_le_two (a b : ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({a, b} : Set ℝ)) ≤ 2 := by
  let f : Fin 2 → ℝ := ![a, b]
  have hrange : Set.range f = ({a, b} : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange]
  simpa using PiTower.RationalTowers.trdeg_adjoin_range_real_le f

private theorem exp_nat_mem_adjoin_e (k : ℕ) :
    Real.exp (k : ℝ) ∈ IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) := by
  have heq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]
    simp
  rw [heq]
  exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) k

private theorem nat_rpow_nat_mem_adjoin (K : IntermediateField ℚ ℝ) (a n : ℕ) :
    (a : ℝ) ^ (n : ℝ) ∈ K := by
  rw [Real.rpow_natCast]
  exact pow_mem (by simp) n

/-- **O3 Control 1 (`N = 4`, `s = superRoot2 4 = 2`):**
At `N = 4 = 2^2`, `superRoot2 4 = 2 ∈ ℚ`, so:
- The 5-number `e`-tower `{s, e, e^s, e^(s^2), e^(s^3)}` collapses to `ℚ(e)` (`trdeg = 1 ≤ 1`);
- The 10-number zero-`log` mixed `(e, 4)` tower `{s, e, e^s..e^(s^4), 4^s..4^(s^4)}` ALSO
  collapses to `ℚ(e)` (`trdeg = 1 ≤ 1`);
- The 5-number mixed `(π, s)` tower `{(s:ℂ), π, e^(I π s), e^(I π s^2), e^(I π s^3)}`
  collapses to `ℚ(π)` (`trdeg = 1 ≤ 1`). -/
theorem o3_superRoot2_four_e_and_mixed_collapse :
    superRoot2 4 = 2 ∧
    ¬ Transcendental ℚ (superRoot2 4) ∧
    let s := superRoot2 4
    let S_e : Set ℝ := {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3)}
    let S_mix : Set ℝ :=
      {s, Real.exp 1, Real.exp s, Real.exp (s ^ 2), Real.exp (s ^ 3), Real.exp (s ^ 4),
       (4 : ℝ) ^ s, (4 : ℝ) ^ (s ^ 2), (4 : ℝ) ^ (s ^ 3), (4 : ℝ) ^ (s ^ 4)}
    let S_pi : Set ℂ :=
      {(s : ℂ), (Real.pi : ℂ),
       Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ)),
       Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 2),
       Complex.exp (Complex.I * (Real.pi : ℂ) * (s : ℂ) ^ 3)}
    IntermediateField.adjoin ℚ S_e = IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_e) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_e)) ∧
    IntermediateField.adjoin ℚ S_mix = IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_mix) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_mix)) ∧
    IntermediateField.adjoin ℚ S_pi = IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pi) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pi)) := by
  have hs4 : superRoot2 4 = 2 :=
    (superRoot2_unique (N := 4) (by decide) (x := 2) (by norm_num) (by norm_num)).symm
  have hnot_tr : ¬ Transcendental ℚ (superRoot2 4) := by
    rw [hs4]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  let Ke := IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)
  let Kpi := IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)
  let S_e : Set ℝ :=
    {(2 : ℝ), Real.exp 1, Real.exp 2, Real.exp ((2 : ℝ) ^ 2), Real.exp ((2 : ℝ) ^ 3)}
  let S_mix : Set ℝ :=
    {(2 : ℝ), Real.exp 1, Real.exp 2, Real.exp ((2 : ℝ) ^ 2), Real.exp ((2 : ℝ) ^ 3),
     Real.exp ((2 : ℝ) ^ 4),
     (4 : ℝ) ^ (2 : ℝ), (4 : ℝ) ^ ((2 : ℝ) ^ 2), (4 : ℝ) ^ ((2 : ℝ) ^ 3),
     (4 : ℝ) ^ ((2 : ℝ) ^ 4)}
  let S_pi : Set ℂ :=
    {((2 : ℝ) : ℂ), (Real.pi : ℂ),
     Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ)),
     Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) ^ 2),
     Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) ^ 3)}
  have hS_e : IntermediateField.adjoin ℚ S_e = Ke := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S_e, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Ke.algebraMap_mem 2
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · simpa using exp_nat_mem_adjoin_e 2
      · simpa [show ((2 : ℝ) ^ 2) = ((4 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 4
      · simpa [show ((2 : ℝ) ^ 3) = ((8 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 8
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S_e])
  have hS_mix : IntermediateField.adjoin ℚ S_mix = Ke := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S_mix, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Ke.algebraMap_mem 2
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · simpa using exp_nat_mem_adjoin_e 2
      · simpa [show ((2 : ℝ) ^ 2) = ((4 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 4
      · simpa [show ((2 : ℝ) ^ 3) = ((8 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 8
      · simpa [show ((2 : ℝ) ^ 4) = ((16 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 16
      · simpa using nat_rpow_nat_mem_adjoin Ke 4 2
      · simpa [show ((2 : ℝ) ^ 2) = ((4 : ℕ) : ℝ) by norm_num] using nat_rpow_nat_mem_adjoin Ke 4 4
      · simpa [show ((2 : ℝ) ^ 3) = ((8 : ℕ) : ℝ) by norm_num] using nat_rpow_nat_mem_adjoin Ke 4 8
      · simpa [show ((2 : ℝ) ^ 4) = ((16 : ℕ) : ℝ) by norm_num] using nat_rpow_nat_mem_adjoin Ke 4 16
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S_mix])
  have hexp_even_pi : ∀ m : ℕ,
      Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 * m : ℕ) : ℂ)) = 1 := by
    intro m
    have harg : Complex.I * (Real.pi : ℂ) * ((2 * m : ℕ) : ℂ) =
        ((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hS_pi : IntermediateField.adjoin ℚ S_pi = Kpi := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [S_pi, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact Kpi.algebraMap_mem 2
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · have h1 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ)) = 1 := by
          simpa using hexp_even_pi 1
        rw [h1]; exact Kpi.one_mem
      · have h2 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) ^ 2) = 1 := by
          calc Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) ^ 2)
              = Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 * 2 : ℕ) : ℂ)) := by norm_num
            _ = 1 := hexp_even_pi 2
        rw [h2]; exact Kpi.one_mem
      · have h4 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) ^ 3) = 1 := by
          calc Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) ^ 3)
              = Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 * 4 : ℕ) : ℂ)) := by norm_num
            _ = 1 := hexp_even_pi 4
        rw [h4]; exact Kpi.one_mem
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S_pi])
  have htr_e : Algebra.trdeg ℚ Ke = 1 := trdeg_adjoin_singleton_real_eq_one PiTower.transcendental_exp_one
  have htr_pi : Algebra.trdeg ℚ Kpi = 1 :=
    trdeg_adjoin_singleton_complex_eq_one PiTower.PiTowerTrdegTwo.transcendental_pi_complex
  have htr_Se : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_e) = 1 := by rw [hS_e, htr_e]
  have htr_Smix : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_mix) = 1 := by rw [hS_mix, htr_e]
  have htr_Spi : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_pi) = 1 := by rw [hS_pi, htr_pi]
  refine ⟨hs4, hnot_tr, ?_⟩
  dsimp only
  rw [hs4]
  refine ⟨hS_e, htr_Se, ?_, hS_mix, htr_Smix, ?_, hS_pi, htr_Spi, ?_⟩
  · rw [htr_Se]; norm_num
  · rw [htr_Smix]; norm_num
  · rw [htr_Spi]; norm_num

/-- **O3 Control 2 (`d = 4`, `IsSquare 4`, `√4 = 2` Collapse of Mixed `(e, 2^√d)` Theorems):**
At `d = 4`, `(2 : ℝ) ^ Real.sqrt 4 = 4 ∈ ℚ`:
- `powGrid3 (2^√4)` and `powGrid5 (2^√4)` both fail `ℚ`-linear independence;
- The zero-`log` `5 × 2` field `ℚ(2^√4, e, e^(2^√4)..e^(2^(4√4)), 2^(2^√4)..2^(2^(4√4)))`
  collapses to `ℚ(e)` (`trdeg = 1 ≤ 1`);
- The coupled `3 × 2` field `ℚ(2^√4, log 2, e, e^(2^√4), e^(4^√4), 2^(2^√4), 2^(4^√4))`
  collapses to `ℚ(e, log 2)` (`trdeg ≤ 2`). -/
theorem o3_square_d4_mixed_e_twosqrt2_collapse :
    IsSquare (4 : ℕ) ∧
    Real.sqrt 4 = 2 ∧
    (2 : ℝ) ^ Real.sqrt 4 = 4 ∧
    ¬ Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 4) ∧
    ¬ LinearIndependent ℚ
      (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 ((2 : ℝ) ^ Real.sqrt 4)) ∧
    ¬ LinearIndependent ℚ
      (PiTower.Round8GaGm2FiveTwo.powGrid5 ((2 : ℝ) ^ Real.sqrt 4)) ∧
    let S_nolog : Set ℝ :=
      {(2 : ℝ) ^ Real.sqrt 4, Real.exp 1,
       Real.exp ((2 : ℝ) ^ Real.sqrt 4), Real.exp ((2 : ℝ) ^ (2 * Real.sqrt 4)),
       Real.exp ((2 : ℝ) ^ (3 * Real.sqrt 4)), Real.exp ((2 : ℝ) ^ (4 * Real.sqrt 4)),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4), (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 4)), (2 : ℝ) ^ ((2 : ℝ) ^ (4 * Real.sqrt 4))}
    let S_coupled : Set ℝ :=
      {(2 : ℝ) ^ Real.sqrt 4, Real.log 2, Real.exp 1,
       Real.exp ((2 : ℝ) ^ Real.sqrt 4), Real.exp ((4 : ℝ) ^ Real.sqrt 4),
       (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4), (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 4)}
    IntermediateField.adjoin ℚ S_nolog = IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_nolog) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_nolog)) ∧
    IntermediateField.adjoin ℚ S_coupled =
      IntermediateField.adjoin ℚ ({Real.exp 1, Real.log 2} : Set ℝ) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_coupled) ≤ 2 := by
  have hsq4 : IsSquare (4 : ℕ) := ⟨2, by norm_num⟩
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase4 : (2 : ℝ) ^ Real.sqrt 4 = 4 := by
    rw [hsqrt4]; norm_num
  have hnot_tr : ¬ Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 4) := by
    rw [hbase4]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ)))
  have hnot_li3 :
      ¬ LinearIndependent ℚ
        (PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 ((2 : ℝ) ^ Real.sqrt 4)) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 3 → ℚ := ![-4, 1, 0]
    have hsum : ∑ i : Fin 3,
        c i • PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3 ((2 : ℝ) ^ Real.sqrt 4) i = 0 := by
      simp only [Fin.sum_univ_three, PiTower.Round8GaGm4ThreeFourAndEuler.powGrid3, hbase4, c,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Rat.smul_def]
      norm_num
    have hc1 : c 1 = 0 := hli c hsum 1
    simp [c] at hc1
  have hnot_li5 :
      ¬ LinearIndependent ℚ
        (PiTower.Round8GaGm2FiveTwo.powGrid5 ((2 : ℝ) ^ Real.sqrt 4)) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 5 → ℚ := ![-4, 1, 0, 0, 0]
    have hsum : ∑ i : Fin 5,
        c i • PiTower.Round8GaGm2FiveTwo.powGrid5 ((2 : ℝ) ^ Real.sqrt 4) i = 0 := by
      simp only [Fin.sum_univ_five, PiTower.Round8GaGm2FiveTwo.powGrid5, hbase4, c,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Rat.smul_def]
      norm_num
    have hc1 : c 1 = 0 := hli c hsum 1
    simp [c] at hc1
  dsimp only
  let Ke := IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)
  let Kelog2 := IntermediateField.adjoin ℚ ({Real.exp 1, Real.log 2} : Set ℝ)
  let S_nolog : Set ℝ :=
    {(2 : ℝ) ^ Real.sqrt 4, Real.exp 1,
     Real.exp ((2 : ℝ) ^ Real.sqrt 4), Real.exp ((2 : ℝ) ^ (2 * Real.sqrt 4)),
     Real.exp ((2 : ℝ) ^ (3 * Real.sqrt 4)), Real.exp ((2 : ℝ) ^ (4 * Real.sqrt 4)),
     (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4), (2 : ℝ) ^ ((2 : ℝ) ^ (2 * Real.sqrt 4)),
     (2 : ℝ) ^ ((2 : ℝ) ^ (3 * Real.sqrt 4)), (2 : ℝ) ^ ((2 : ℝ) ^ (4 * Real.sqrt 4))}
  let S_coupled : Set ℝ :=
    {(2 : ℝ) ^ Real.sqrt 4, Real.log 2, Real.exp 1,
     Real.exp ((2 : ℝ) ^ Real.sqrt 4), Real.exp ((4 : ℝ) ^ Real.sqrt 4),
     (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4), (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 4)}
  have hS_nolog : IntermediateField.adjoin ℚ S_nolog = Ke := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S_nolog, hsqrt4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℚ) : ℝ) by norm_num]; exact Ke.algebraMap_mem 4
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · simpa [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 4
      · simpa [show (2 : ℝ) ^ (2 * (2 : ℝ)) = ((16 : ℕ) : ℝ) by norm_num] using
          exp_nat_mem_adjoin_e 16
      · simpa [show (2 : ℝ) ^ (3 * (2 : ℝ)) = ((64 : ℕ) : ℝ) by norm_num] using
          exp_nat_mem_adjoin_e 64
      · simpa [show (2 : ℝ) ^ (4 * (2 : ℝ)) = ((256 : ℕ) : ℝ) by norm_num] using
          exp_nat_mem_adjoin_e 256
      · simpa [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num] using
          nat_rpow_nat_mem_adjoin Ke 2 4
      · simpa [show (2 : ℝ) ^ (2 * (2 : ℝ)) = ((16 : ℕ) : ℝ) by norm_num] using
          nat_rpow_nat_mem_adjoin Ke 2 16
      · simpa [show (2 : ℝ) ^ (3 * (2 : ℝ)) = ((64 : ℕ) : ℝ) by norm_num] using
          nat_rpow_nat_mem_adjoin Ke 2 64
      · simpa [show (2 : ℝ) ^ (4 * (2 : ℝ)) = ((256 : ℕ) : ℝ) by norm_num] using
          nat_rpow_nat_mem_adjoin Ke 2 256
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S_nolog])
  have hS_coupled : IntermediateField.adjoin ℚ S_coupled = Kelog2 := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S_coupled, hsqrt4, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have he_mem : ∀ k : ℕ, Real.exp (k : ℝ) ∈ Kelog2 := by
        intro k
        have hle : Ke ≤ Kelog2 :=
          IntermediateField.adjoin_le_iff.mpr fun y hy =>
            IntermediateField.subset_adjoin ℚ _ (by simp [Set.mem_singleton_iff.mp hy])
        exact hle (exp_nat_mem_adjoin_e k)
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℚ) : ℝ) by norm_num]; exact Kelog2.algebraMap_mem 4
      · exact IntermediateField.subset_adjoin ℚ _ (by simp)
      · exact IntermediateField.subset_adjoin ℚ _ (by simp)
      · simpa [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num] using he_mem 4
      · simpa [show (4 : ℝ) ^ (2 : ℝ) = ((16 : ℕ) : ℝ) by norm_num] using he_mem 16
      · simpa [show (2 : ℝ) ^ (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num] using
          nat_rpow_nat_mem_adjoin Kelog2 2 4
      · simpa [show (4 : ℝ) ^ (2 : ℝ) = ((16 : ℕ) : ℝ) by norm_num] using
          nat_rpow_nat_mem_adjoin Kelog2 2 16
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> exact IntermediateField.subset_adjoin ℚ _ (by simp [S_coupled])
  have htr_nolog : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_nolog) = 1 := by
    rw [hS_nolog]
    exact trdeg_adjoin_singleton_real_eq_one PiTower.transcendental_exp_one
  have htr_coupled : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S_coupled) ≤ 2 := by
    rw [hS_coupled]
    exact trdeg_adjoin_pair_real_le_two (Real.exp 1) (Real.log 2)
  refine ⟨hsq4, hsqrt4, hbase4, hnot_tr, hnot_li3, hnot_li5, hS_nolog, htr_nolog, ?_,
    hS_coupled, htr_coupled⟩
  rw [htr_nolog]
  norm_num

/-- **O3 Control 3 (Replacing `π` by Rational `2` in Part 3's Zero-`log 2` `5 × 2` Theorem):**
`ℚ(2, e, e^2, e^(2^2), e^(2^3), e^(2^4), 2^2, 2^(2^2), 2^(2^3), 2^(2^4))` collapses to `ℚ(e)`
with `trdeg = 1 ≤ 1`. -/
theorem o3_rational_decoy_mixed_e_two_no_log_collapse :
    let S : Set ℝ :=
      {(2 : ℝ), Real.exp 1, Real.exp 2, Real.exp ((2 : ℝ) ^ 2),
       Real.exp ((2 : ℝ) ^ 3), Real.exp ((2 : ℝ) ^ 4),
       (2 : ℝ) ^ (2 : ℝ), (2 : ℝ) ^ ((2 : ℝ) ^ 2),
       (2 : ℝ) ^ ((2 : ℝ) ^ 3), (2 : ℝ) ^ ((2 : ℝ) ^ 4)}
    IntermediateField.adjoin ℚ S = IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) ∧
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S)) := by
  dsimp only
  let Ke := IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)
  let S : Set ℝ :=
    {(2 : ℝ), Real.exp 1, Real.exp 2, Real.exp ((2 : ℝ) ^ 2),
     Real.exp ((2 : ℝ) ^ 3), Real.exp ((2 : ℝ) ^ 4),
     (2 : ℝ) ^ (2 : ℝ), (2 : ℝ) ^ ((2 : ℝ) ^ 2),
     (2 : ℝ) ^ ((2 : ℝ) ^ 3), (2 : ℝ) ^ ((2 : ℝ) ^ 4)}
  have hS : IntermediateField.adjoin ℚ S = Ke := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Ke.algebraMap_mem 2
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · simpa using exp_nat_mem_adjoin_e 2
      · simpa [show ((2 : ℝ) ^ 2) = ((4 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 4
      · simpa [show ((2 : ℝ) ^ 3) = ((8 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 8
      · simpa [show ((2 : ℝ) ^ 4) = ((16 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 16
      · simpa using nat_rpow_nat_mem_adjoin Ke 2 2
      · simpa [show ((2 : ℝ) ^ 2) = ((4 : ℕ) : ℝ) by norm_num] using nat_rpow_nat_mem_adjoin Ke 2 4
      · simpa [show ((2 : ℝ) ^ 3) = ((8 : ℕ) : ℝ) by norm_num] using nat_rpow_nat_mem_adjoin Ke 2 8
      · simpa [show ((2 : ℝ) ^ 4) = ((16 : ℕ) : ℝ) by norm_num] using nat_rpow_nat_mem_adjoin Ke 2 16
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S])
  have htr : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 1 := by
    rw [hS]
    exact trdeg_adjoin_singleton_real_eq_one PiTower.transcendental_exp_one
  refine ⟨hS, htr, ?_⟩
  rw [htr]
  norm_num

/-- **O3 Control 4 (Integer `r = 2` Collapse of Part 4's `^3 r` 5-Number `e`-Tower):**
At `r = 2`, `^3 2 = 16 ∈ ℚ`, so `{^3 2, e, e^(^3 2), e^((^3 2)^2), e^((^3 2)^3)}` collapses
to `ℚ(e)` (`trdeg = 1 ≤ 1`). -/
theorem o3_int_tet3_two_e_five_numbers_collapse :
    let θ : ℝ := PiTower.tetration (2 : ℝ) 3
    θ = 16 ∧
    IntermediateField.adjoin ℚ {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)} =
      IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ) ∧
    Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)}) = 1 ∧
    ¬ ((2 : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ {θ, Real.exp 1, Real.exp θ, Real.exp (θ ^ 2), Real.exp (θ ^ 3)})) := by
  have htet3 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    rw [PiTower.tetration_three]
    norm_num
  dsimp only
  rw [htet3]
  let Ke := IntermediateField.adjoin ℚ ({Real.exp 1} : Set ℝ)
  let S : Set ℝ :=
    {(16 : ℝ), Real.exp 1, Real.exp 16, Real.exp ((16 : ℝ) ^ 2), Real.exp ((16 : ℝ) ^ 3)}
  have hS : IntermediateField.adjoin ℚ S = Ke := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Ke.algebraMap_mem 16
      · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · simpa using exp_nat_mem_adjoin_e 16
      · simpa [show ((16 : ℝ) ^ 2) = ((256 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 256
      · simpa [show ((16 : ℝ) ^ 3) = ((4096 : ℕ) : ℝ) by norm_num] using exp_nat_mem_adjoin_e 4096
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.subset_adjoin ℚ _ (by simp [S])
  have htr : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) = 1 := by
    rw [hS]
    exact trdeg_adjoin_singleton_real_eq_one PiTower.transcendental_exp_one
  refine ⟨rfl, hS, htr, ?_⟩
  rw [htr]
  norm_num

end PiTower.Staging.W9B2MixedCousinClassical
