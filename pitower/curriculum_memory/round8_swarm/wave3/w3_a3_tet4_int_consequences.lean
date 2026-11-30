import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.ConditionalReductions
import PiTower.Verified.ConsecutiveExclusion
import PiTower.Verified.CoupledPiTowerTrdegTwo
import PiTower.Verified.Defs
import PiTower.Verified.DisjunctiveAndNesterenkoTowers
import PiTower.Verified.FiveExponentialsTheorem
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.LogTranscendence
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.NesterenkoModular
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 3 (`w3_a3_tet4_int_consequences`): Sharp Unconditional, `trdeg ≥ 2`, Six-Exponentials, and Nesterenko-Coupled Consequences of `^4 π = N`

Track A (`tet4_pi`), Niche `N5_hybrid_transcendence`.

## Summary of Main Results

1. **Exact Logarithmic, Reciprocal-Power & `ℚ`-Linear Independence Package (`Section 1`):**
   Assuming only `hN : PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`):
   - `tet4_int_gt_three_and_ge_two`: `3 < N ∧ 2 ≤ N`.
   - `tet3_eq_log_div_log_pi` & `inv_tet3_eq_log_pi_div_log`:
     `^3 π = log N / log π` and `1 / ^3 π = log π / log N`.
   - `rpow_inv_tet3_eq_pi` & full tower-in-base-`N` duality (`int_rpow_div_tet3_eq_pi_rpow`,
     `pi_rpow_mul_tet3_eq_int_rpow`, `int_rpow_pi_div_tet3_eq_tet2`,
     `int_rpow_tet2_div_tet3_eq_tet3`):
     `(N : ℝ) ^ (1 / ^3 π) = π`, `(N : ℝ) ^ (π / ^3 π) = ^2 π`, `(N : ℝ) ^ (^2 π / ^3 π) = ^3 π`,
     and `π ^ (t * ^3 π) = (N : ℝ) ^ t` for all `t : ℝ`.
   - `irrational_tet3_of_tet4_int`, `irrational_inv_tet3_of_tet4_int`, and the unconditional binary
     transcendence disjunction `transcendental_tet3_or_log_pi_of_tet4_int`:
     `Transcendental ℚ (^3 π) ∨ Transcendental ℚ (log π)`.
   - `linIndep_log_pi_log_int_of_tet4_int`, `linIndep_log_pi_log_int_I_pi_of_tet4_int`, and
     `linIndep_pi_log_int_of_tet4_int`.

2. **Sharp Unconditional Six-Exponentials & Gelfond–Schneider 3-Value Collapses (`Section 2`):**
   Under `hN` alone (zero unproven conjectures):
   - `tet4_int_implies_three_value_N_rpow_tet3_transcendence` &
     `tet4_int_implies_three_value_pi_rpow_tet3_pow_transcendence`:
     at least one of the **three** numbers `N ^ (^3 π) = π ^ ((^3 π)^2)`,
     `N ^ ((^3 π)^2) = π ^ ((^3 π)^3)`, `N ^ ((^3 π)^3) = π ^ ((^3 π)^4)` is transcendental over `ℚ`
     (quadratic-vs-cubic case split combining `SixExponentials` integer-entry collapse `(0,0) = N`
     with Gelfond–Schneider).
   - `tet4_int_implies_three_value_tet2_tet3_N_rpow_tet2` &
     `tet4_int_implies_three_value_tet2_tet3_pi_rpow_tet2_mul_tet3`:
     at least one of the **three** pure-tower numbers `π^π`, `^3 π`, `N ^ (π^π) = π ^ (^2 π * ^3 π)`
     is transcendental over `ℚ` (shrinking the unconditional 5-value theorem down to 3 values).
   - `tet4_int_implies_three_value_N_rpow_pi_powers` &
     `tet4_int_implies_three_value_pi_rpow_pi_mul_tet3`:
     at least one of the **three** numbers `N^π = π^(π * ^3 π)`, `N^(π^2) = π^(π^2 * ^3 π)`,
     `N^(π^3) = π^(π^3 * ^3 π)` is transcendental over `ℚ`.
   - `tet4_int_implies_tet3_sq_rat_or_three_value_inv_tet3_transcendence` (and its 2-value
     `FourExponentialsConjecture` refinement): either `(^3 π)^2 ∈ ℚ`, or at least one of
     `π ^ (1 / ^3 π)`, `N ^ ((^3 π)^2)`, `N ^ ((^3 π)^4)` is transcendental over `ℚ`
     (double integer collapse `(0,0) = (1,1) = N`).

3. **Unconditional `trdeg ≥ 2` & Honest Analysis of `IsAlgebraic ℚ (^3 π)` (`Section 3`):**
   - `tet4_int_coupled_pi_base_N_algIndep` & `tet4_int_coupled_logN_base_N_algIndep` &
     `tet4_int_two_le_trdeg_coupled_N_tower`: `CoupledPiTowerTrdegTwo` on `a = N, c = π` yields
     both `θ = π` and `θ = ^3 π * log π = log N` algebraic-independence 4-tuples (since `N ∈ ℤ`
     and `log N` is unconditionally transcendental), plus a 3-value collapse if `π` and
     `^3 π * log π` are algebraically dependent.
   - `tet4_int_and_alg_tet3_unconditional_package`: under `hN` + `IsAlgebraic ℚ (^3 π)`, proves
     `Irrational (π^π)`, `Transcendental ℚ (log π)`, `Transcendental ℚ (N ^ (^3 π))`, and
     `Transcendental ℚ (exp (I * π * ^3 π))`.
   - `tet4_int_and_alg_tet3_implies_transcendental_tet2_or_rat_power`: under `hN` + `^3 π ∈ ℚ̄`,
     either `Transcendental ℚ (π^π)` or `∃ q : ℚ, 0 < q ∧ q < 1 ∧ π^π = q * ^3 π ∧ ^3 π = N^q`
     (and `StrongFourExponentialsFullProp` eliminates the rational-power exception completely!).
   - `tet4_int_and_alg_tet3_coupled_algIndep_over_pi` &
     `tet4_int_and_quad_tet3_three_value_algIndep_over_pi`: `CoupledPiTowerTrdegTwo` on
     `x = (1, ^3 π, π)`, `y = (log π, log N)` forces one of `{log π, π^π, N^π, N^(^3 π)}` to be
     algebraically independent of `π`, collapsing to the **three** values `{log π, π^π, N^π}` when
     `^3 π` is quadratic over `ℚ`, and to `{log π, N^(^3 π), N^((^3 π)^2)}` when `deg_ℚ(^3 π) ≥ 3`.

4. **Nesterenko-Style Conditional Coupling & Lock-1 Barrier Proof (`Section 4`):**
   - Defines `NesterenkoTriplePi` and proves `nesterenko_and_tet4_int_linIndep_log_pi_log_int_pi`,
     6-value and 4-value mixed `(^3 π, π^π, e^(π * ^3 π), ...)` disjunctions, and a two-part
     formal proof (`nesterenko_field_collapse_under_tet4_int` and
     `nesterenko_alone_insufficient_in_lock1`) of why `NesterenkoTriplePi` alone cannot refute `hN`.

5. **`O3` Negative Controls (`Section 5`):**
   - Verifies that `b = 2, N = 65536` satisfies `tetration 2 4 = 65536` while violating every
     `ℚ`-linear independence hypothesis and every transcendence conclusion, and that the fake-`π`
     decoy `b = 2 ^ (1 / √2), w = √2, N = 2` witnesses the necessity of `Irrational ((^3 π)^2)`.
-/

namespace PiTower.Staging.W3A3Tet4IntConsequences

open scoped Cardinal Polynomial
open IntermediateField

/-! ## Section 1: Exact Logarithmic, Power-Duality & `ℚ`-Linear Independence Consequences of `^4 π = N` -/

/-- Any integer `N` with `tetration Real.pi 4 = N` satisfies `3 < N` and `2 ≤ N`. -/
theorem tet4_int_gt_three_and_ge_two {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (3 : ℤ) < N ∧ (2 : ℤ) ≤ N := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  exact ⟨h3, by omega⟩

/-- Under `^4 π = N`, `^3 π = log N / log π`. -/
theorem tet3_eq_log_div_log_pi {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    PiTower.tetration Real.pi 3 = Real.log (N : ℝ) / Real.log Real.pi := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  exact eq_div_of_mul_eq PiTower.log_pi_ne_zero hlog

/-- Under `^4 π = N`, `1 / ^3 π = log π / log N`. -/
theorem inv_tet3_eq_log_pi_div_log {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    1 / PiTower.tetration Real.pi 3 = Real.log Real.pi / Real.log (N : ℝ) := by
  rw [tet3_eq_log_div_log_pi hN, one_div_div]

/-- Under `^4 π = N`, `(N : ℝ) ^ (1 / ^3 π) = π`. -/
theorem rpow_inv_tet3_eq_pi {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (N : ℝ) ^ (1 / PiTower.tetration Real.pi 3) = Real.pi := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have ht3_ne : PiTower.tetration Real.pi 3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
  have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  rw [Real.rpow_def_of_pos hN_pos, ← hlog]
  have hexp :
      PiTower.tetration Real.pi 3 * Real.log Real.pi * (1 / PiTower.tetration Real.pi 3) =
        Real.log Real.pi := by
    field_simp [ht3_ne]
  rw [hexp, Real.exp_log Real.pi_pos]

/-- Under `^4 π = N`, `(N : ℝ) ^ (t / ^3 π) = π ^ t` for every real `t`. -/
theorem int_rpow_div_tet3_eq_pi_rpow {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) (t : ℝ) :
    (N : ℝ) ^ (t / PiTower.tetration Real.pi 3) = Real.pi ^ t := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  conv_rhs => rw [← rpow_inv_tet3_eq_pi hN]
  rw [← Real.rpow_mul hN_pos.le, one_div_mul_eq_div]

/-- Under `^4 π = N`, `π ^ (t * ^3 π) = (N : ℝ) ^ t` for every real `t`. -/
theorem pi_rpow_mul_tet3_eq_int_rpow {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) (t : ℝ) :
    Real.pi ^ (t * PiTower.tetration Real.pi 3) = (N : ℝ) ^ t := by
  rw [mul_comm, Real.rpow_mul Real.pi_pos.le, ← PiTower.tetration_succ, hN]

/-- Under `^4 π = N`, `(N : ℝ) ^ (π / ^3 π) = ^2 π = π ^ π`. -/
theorem int_rpow_pi_div_tet3_eq_tet2 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (N : ℝ) ^ (Real.pi / PiTower.tetration Real.pi 3) = PiTower.tetration Real.pi 2 := by
  rw [int_rpow_div_tet3_eq_pi_rpow hN, PiTower.tetration_two]

/-- Under `^4 π = N`, `(N : ℝ) ^ (^2 π / ^3 π) = ^3 π`. -/
theorem int_rpow_tet2_div_tet3_eq_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (N : ℝ) ^ (PiTower.tetration Real.pi 2 / PiTower.tetration Real.pi 3) =
      PiTower.tetration Real.pi 3 := by
  rw [int_rpow_div_tet3_eq_pi_rpow hN, ← PiTower.tetration_succ]

/-- Unconditional irrationality of `^3 π` under `^4 π = N`. -/
theorem irrational_tet3_of_tet4_int {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Irrational (PiTower.tetration Real.pi 3) :=
  PiTower.tet4_int_implies_irrational_tet3 ⟨N, hN⟩

/-- Unconditional irrationality of `1 / ^3 π` under `^4 π = N`. -/
theorem irrational_inv_tet3_of_tet4_int {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Irrational (1 / PiTower.tetration Real.pi 3) := by
  rintro ⟨q, hq⟩
  have ht3_ne : PiTower.tetration Real.pi 3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
  have hq_ne : (q : ℝ) ≠ 0 := by
    rw [hq]
    exact one_div_ne_zero ht3_ne
  apply irrational_tet3_of_tet4_int hN
  refine ⟨q⁻¹, ?_⟩
  push_cast
  have hmul : (q : ℝ) * PiTower.tetration Real.pi 3 = 1 := by
    rw [hq, one_div_mul_cancel ht3_ne]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- **Unconditional Binary Transcendence Disjunction under `^4 π = N`:**
since `^3 π * log π = log N` is unconditionally transcendental over `ℚ` (Hermite–Lindemann for
`N ≥ 4`), at least one of `^3 π` and `log π` is transcendental over `ℚ`. -/
theorem transcendental_tet3_or_log_pi_of_tet4_int {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (PiTower.tetration Real.pi 3) ∨
      Transcendental ℚ (Real.log Real.pi) := by
  by_contra h
  rw [not_or] at h
  rcases h with ⟨h1, h2⟩
  exact PiTower.tet4_int_implies_transcendental_tet3_mul_log_pi N hN
    ((of_not_not h1).mul (of_not_not h2))

/-- Under `^4 π = N`, `log π` and `log N` are `ℚ`-linearly independent. -/
theorem linIndep_log_pi_log_int_of_tet4_int {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    LinearIndependent ℚ ![Real.log Real.pi, Real.log (N : ℝ)] := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  have hirr : Irrational (PiTower.tetration Real.pi 3) := irrational_tet3_of_tet4_int hN
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.log Real.pi + (g 1 : ℝ) * Real.log (N : ℝ) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  rw [← hlog] at hsum
  have hfac : ((g 0 : ℝ) + (g 1 : ℝ) * PiTower.tetration Real.pi 3) * Real.log Real.pi = 0 := by
    linarith
  have hlin : (g 0 : ℝ) + (g 1 : ℝ) * PiTower.tetration Real.pi 3 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right PiTower.log_pi_ne_zero
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
    apply hirr
    refine ⟨-(g 0 / g 1), ?_⟩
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

/-- Under `^4 π = N`, the complex 3-tuple `![log π, log N, I * π]` is `ℚ`-linearly independent. -/
theorem linIndep_log_pi_log_int_I_pi_of_tet4_int {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    LinearIndependent ℚ
      ![((Real.log Real.pi : ℝ) : ℂ), ((Real.log (N : ℝ) : ℝ) : ℂ), Complex.I * (Real.pi : ℂ)] := by
  have h2 := linIndep_log_pi_log_int_of_tet4_int hN
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) +
      (g 1 : ℂ) * ((Real.log (N : ℝ) : ℝ) : ℂ) +
      (g 2 : ℂ) * (Complex.I * (Real.pi : ℂ)) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero, mul_zero,
    one_mul, Complex.zero_im] at him
  have hg2 : g 2 = 0 := by
    have h1 : (g 2 : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_right Real.pi_ne_zero
    exact_mod_cast h1
  have hre := congrArg Complex.re hsum
  simp only [hg2, Rat.cast_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re] at hre
  have h01 := Fintype.linearIndependent_iff.mp h2 ![g 0, g 1] (by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hre)
  intro i
  fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hg2

/-- Under `^4 π = N`, `π` and `log N` are unconditionally `ℚ`-linearly independent
(via Gelfond's constant `Transcendental ℚ (exp π)`). -/
theorem linIndep_pi_log_int_of_tet4_int {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    LinearIndependent ℚ ![Real.pi, Real.log (N : ℝ)] := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.pi + (g 1 : ℝ) * Real.log (N : ℝ) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  have hg0 : g 0 = 0 := by
    by_contra hg0_ne
    let d0 : ℕ := (g 0).den
    let d1 : ℕ := (g 1).den
    have hd0_ne : (d0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 0).pos.ne'
    have hd1_ne : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 1).pos.ne'
    let m : ℤ := (g 0).num * (d1 : ℤ)
    let k : ℤ := (g 1).num * (d0 : ℤ)
    have hm_ne : m ≠ 0 :=
      mul_ne_zero (Rat.num_ne_zero.mpr hg0_ne) (Int.natCast_ne_zero.mpr (g 1).pos.ne')
    have hint : (m : ℝ) * Real.pi + (k : ℝ) * Real.log (N : ℝ) = 0 := by
      have hm_eq : (m : ℝ) = ((d0 : ℝ) * (d1 : ℝ)) * (g 0 : ℝ) := by
        dsimp only [m, d0, d1]; rw [Rat.cast_def]; push_cast; field_simp [hd0_ne]
      have hk_eq : (k : ℝ) = ((d0 : ℝ) * (d1 : ℝ)) * (g 1 : ℝ) := by
        dsimp only [k, d0, d1]; rw [Rat.cast_def]; push_cast; field_simp [hd1_ne]
      rw [hm_eq, hk_eq]
      linear_combination ((d0 : ℝ) * (d1 : ℝ)) * hsum
    have hexp_eq : (Real.exp Real.pi) ^ m.natAbs =
        (((N : ℚ) ^ (if 0 ≤ m then -k else k) : ℚ) : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      by_cases hm_nonneg : 0 ≤ m
      · have hm_abs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
        have h1 : (m.natAbs : ℝ) * Real.pi = ((-k : ℤ) : ℝ) * Real.log (N : ℝ) := by
          have hm_cast : (m.natAbs : ℝ) = (m : ℝ) := by
            rw [← Int.cast_natCast m.natAbs, hm_abs]
          rw [hm_cast, Int.cast_neg]
          linarith
        have h2 := congrArg Real.exp h1
        rw [Real.exp_nat_mul, mul_comm, ← Real.rpow_def_of_pos hN_pos, Real.rpow_intCast] at h2
        simp only [hm_nonneg, ↓reduceIte, Rat.cast_zpow, Rat.cast_intCast]
        exact h2
      · have hm_neg : m < 0 := not_le.mp hm_nonneg
        have hm_abs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
        have h1 : (m.natAbs : ℝ) * Real.pi = (k : ℝ) * Real.log (N : ℝ) := by
          have hm_cast : (m.natAbs : ℝ) = -(m : ℝ) := by
            rw [← Int.cast_natCast m.natAbs, hm_abs, Int.cast_neg]
          rw [hm_cast]
          linarith
        have h2 := congrArg Real.exp h1
        rw [Real.exp_nat_mul, mul_comm, ← Real.rpow_def_of_pos hN_pos, Real.rpow_intCast] at h2
        simp only [hm_nonneg, ↓reduceIte, Rat.cast_zpow, Rat.cast_intCast]
        exact h2
    apply PiTower.transcendental_exp_pi
    have halg_pow : IsAlgebraic ℚ ((Real.exp Real.pi) ^ m.natAbs) := by
      rw [hexp_eq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _)
    exact IsAlgebraic.of_pow (Int.natAbs_pos.mpr hm_ne) halg_pow
  have hg1 : g 1 = 0 := by
    rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hlogN_ne)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-! ## Section 2: Sharp Unconditional Six-Exponentials & Gelfond–Schneider 3-Value Collapses under `^4 π = N` -/

/-- Helper: if `w : ℝ` is irrational and `![1, w, w ^ 2]` is `ℚ`-linearly dependent, then `w`
satisfies an explicit rational quadratic equation `w ^ 2 = q₀ + q₁ * w` with `q₀ ≠ 0`, and is
therefore algebraic over `ℚ`. -/
theorem exists_rat_quad_and_isAlgebraic_of_not_linIndep_sq {w : ℝ}
    (hirr : Irrational w)
    (hdep : ¬ LinearIndependent ℚ ![(1 : ℝ), w, w ^ 2]) :
    (∃ q₀ q₁ : ℚ, q₀ ≠ 0 ∧ w ^ 2 = (q₀ : ℝ) + (q₁ : ℝ) * w) ∧ IsAlgebraic ℚ w := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, idx, hidx⟩ := hdep
  have hsum : (g 0 : ℝ) + (g 1 : ℝ) * w + (g 2 : ℝ) * w ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have hg2_ne : g 2 ≠ 0 := by
    intro hg2
    have h01 : (g 0 : ℝ) + (g 1 : ℝ) * w = 0 := by
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact hsum
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
      apply hirr
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast
      field_simp [hg1_R]
      linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at h01
      exact Rat.cast_eq_zero.mp h01
    fin_cases idx
    · exact hidx hg0
    · exact hidx hg1
    · exact hidx hg2
  have hg2_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
  let q₀ : ℚ := -(g 0 / g 2)
  let q₁ : ℚ := -(g 1 / g 2)
  have hw2 : w ^ 2 = (q₀ : ℝ) + (q₁ : ℝ) * w := by
    dsimp only [q₀, q₁]
    push_cast
    field_simp [hg2_R]
    linarith
  have hq₀_ne : q₀ ≠ 0 := by
    intro hq0
    have hw_fac : w * (w - (q₁ : ℝ)) = 0 := by
      rw [hq0, Rat.cast_zero, zero_add] at hw2
      linarith
    rcases mul_eq_zero.mp hw_fac with hw0 | hwq1
    · exact hirr ⟨0, by simpa using hw0.symm⟩
    · exact hirr ⟨q₁, (sub_eq_zero.mp hwq1).symm⟩
  have halg : IsAlgebraic ℚ w := by
    let P : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C q₁ * Polynomial.X - Polynomial.C q₀
    refine ⟨P, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) h0
      simp [P, Polynomial.coeff_X_pow] at hc
    · simp only [P, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
      linarith
  exact ⟨⟨q₀, q₁, hq₀_ne, hw2⟩, halg⟩

/-- **Unconditional 3-Value Six-Exponentials / Gelfond–Schneider Collapse (`N ^ ((^3 π)^k)`):**
Assuming only `hN : PiTower.tetration Real.pi 4 = (N : ℝ)`, at least one of the **three** real
numbers `(N : ℝ) ^ (^3 π)`, `(N : ℝ) ^ ((^3 π) ^ 2)`, `(N : ℝ) ^ ((^3 π) ^ 3)` is transcendental
over `ℚ`.

*Proof:* If `1, ^3 π, (^3 π)^2` are `ℚ`-linearly independent, apply `SixExponentials` to
`![log π, log N] × ![^3 π, (^3 π)^2, (^3 π)^3]`; entry `(0,0)` collapses to `π ^ (^3 π) = N ∈ ℤ`,
while `(0,1) = (1,0)` and `(0,2) = (1,1)`. Otherwise `^3 π` is quadratic irrational over `ℚ`, so
`(N : ℝ) ^ (^3 π)` is transcendental by Gelfond–Schneider. -/
theorem tet4_int_implies_three_value_N_rpow_tet3_transcendence {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ ((N : ℝ) ^ PiTower.tetration Real.pi 3) ∨
    Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2)) ∨
    Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 3)) := by
  set w3 := PiTower.tetration Real.pi 3
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_ne1 : (N : ℝ) ≠ 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
    exact this.ne'
  have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  have hirr : Irrational w3 := irrational_tet3_of_tet4_int hN
  have hw3_ne : w3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
  have hlog : w3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  by_cases hli : LinearIndependent ℚ ![(1 : ℝ), w3, w3 ^ 2]
  · have hx : LinearIndependent ℚ ![Real.log Real.pi, Real.log (N : ℝ)] :=
      linIndep_log_pi_log_int_of_tet4_int hN
    have hy : LinearIndependent ℚ ![w3, w3 ^ 2, w3 ^ 3] := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg
      apply hli g
      have hmul : (∑ i : Fin 3, g i • ![(1 : ℝ), w3, w3 ^ 2] i) * w3 = 0 := by
        have h1 : (g 0 : ℝ) * w3 + (g 1 : ℝ) * w3 ^ 2 + (g 2 : ℝ) * w3 ^ 3 = 0 := by
          simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
        simpa [Fin.sum_univ_three, Rat.smul_def] using
          (show ((g 0 : ℝ) * 1 + (g 1 : ℝ) * w3 + (g 2 : ℝ) * w3 ^ 2) * w3 = 0 by linarith)
      exact (mul_eq_zero.mp hmul).resolve_right hw3_ne
    obtain ⟨i, j, htrans⟩ := PiTower.DisjunctiveAndNesterenkoTowers.six_exponentials_real hx hy
    fin_cases i <;> fin_cases j
    · -- `(0, 0)`: `exp (log π * w3) = π ^ w3 = ^4 π = N`, impossible since `N` is algebraic!
      change Transcendental ℚ (Real.exp (Real.log Real.pi * w3)) at htrans
      rw [← Real.rpow_def_of_pos Real.pi_pos, show Real.pi ^ w3 = PiTower.tetration Real.pi 4 from rfl,
        hN] at htrans
      exact False.elim (htrans hN_alg)
    · -- `(0, 1)`: `exp (log π * w3^2) = N ^ w3`
      left
      change Transcendental ℚ (Real.exp (Real.log Real.pi * w3 ^ 2)) at htrans
      have harg : Real.log Real.pi * w3 ^ 2 = Real.log (N : ℝ) * w3 := by
        rw [← hlog]; ring
      rwa [harg, ← Real.rpow_def_of_pos hN_pos] at htrans
    · -- `(0, 2)`: `exp (log π * w3^3) = N ^ (w3^2)`
      right; left
      change Transcendental ℚ (Real.exp (Real.log Real.pi * w3 ^ 3)) at htrans
      have harg : Real.log Real.pi * w3 ^ 3 = Real.log (N : ℝ) * w3 ^ 2 := by
        rw [← hlog]; ring
      rwa [harg, ← Real.rpow_def_of_pos hN_pos] at htrans
    · -- `(1, 0)`: `exp (log N * w3) = N ^ w3`
      left
      change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * w3)) at htrans
      rwa [← Real.rpow_def_of_pos hN_pos] at htrans
    · -- `(1, 1)`: `exp (log N * w3^2) = N ^ (w3^2)`
      right; left
      change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * w3 ^ 2)) at htrans
      rwa [← Real.rpow_def_of_pos hN_pos] at htrans
    · -- `(1, 2)`: `exp (log N * w3^3) = N ^ (w3^3)`
      right; right
      change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * w3 ^ 3)) at htrans
      rwa [← Real.rpow_def_of_pos hN_pos] at htrans
  · left
    have halg3 : IsAlgebraic ℚ w3 :=
      (exists_rat_quad_and_isAlgebraic_of_not_linIndep_sq hirr hli).2
    exact PiTower.gelfond_schneider_real (N : ℝ) w3 hN_pos hN_ne1 hN_alg halg3 hirr

/-- Equivalent pure `π`-base formulation of `tet4_int_implies_three_value_N_rpow_tet3_transcendence`:
under `^4 π = N`, at least one of the **three** pure `π`-powers
`π ^ ((^3 π) ^ 2)`, `π ^ ((^3 π) ^ 3)`, `π ^ ((^3 π) ^ 4)` is transcendental over `ℚ`. -/
theorem tet4_int_implies_three_value_pi_rpow_tet3_pow_transcendence {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (Real.pi ^ (PiTower.tetration Real.pi 3 ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (PiTower.tetration Real.pi 3 ^ 3)) ∨
    Transcendental ℚ (Real.pi ^ (PiTower.tetration Real.pi 3 ^ 4)) := by
  have e2 : PiTower.tetration Real.pi 3 ^ 2 =
      PiTower.tetration Real.pi 3 * PiTower.tetration Real.pi 3 := by ring
  have e3 : PiTower.tetration Real.pi 3 ^ 3 =
      (PiTower.tetration Real.pi 3 ^ 2) * PiTower.tetration Real.pi 3 := by ring
  have e4 : PiTower.tetration Real.pi 3 ^ 4 =
      (PiTower.tetration Real.pi 3 ^ 3) * PiTower.tetration Real.pi 3 := by ring
  rw [e2, e3, e4, pi_rpow_mul_tet3_eq_int_rpow hN, pi_rpow_mul_tet3_eq_int_rpow hN,
    pi_rpow_mul_tet3_eq_int_rpow hN]
  exact tet4_int_implies_three_value_N_rpow_tet3_transcendence hN

/-- **Unconditional 3-Value `(π^π, ^3 π, N^(π^π))` Collapse under `^4 π = N`:**
At least one of the **three** numbers `π ^ π`, `^3 π`, `(N : ℝ) ^ (π ^ π)` is transcendental over `ℚ`
(shrinking `DisjunctiveAndNesterenkoTowers.five_value_pi_tower_transcendence` from 5 values to 3). -/
theorem tet4_int_implies_three_value_tet2_tet3_N_rpow_tet2 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (PiTower.tetration Real.pi 3) ∨
    Transcendental ℚ ((N : ℝ) ^ (Real.pi ^ Real.pi)) := by
  by_cases htrans2 : Transcendental ℚ (Real.pi ^ Real.pi)
  · exact Or.inl htrans2
  · have halg2 : IsAlgebraic ℚ (Real.pi ^ Real.pi) := of_not_not htrans2
    by_cases hrat2 : ∃ q : ℚ, PiTower.tetration Real.pi 2 = (q : ℝ)
    · rcases hrat2 with ⟨q, hq⟩
      exact Or.inr (Or.inl (PiTower.tetration_pi_succ_transcendental_of_rat hq))
    · right; right
      have hirr2 : Irrational (Real.pi ^ Real.pi) := by
        rintro ⟨q, hq⟩
        exact hrat2 ⟨q, by rw [PiTower.tetration_two, ← hq]⟩
      have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
      have hN_ne1 : (N : ℝ) ≠ 1 := by
        have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
        exact this.ne'
      have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
      exact PiTower.gelfond_schneider_real (N : ℝ) (Real.pi ^ Real.pi)
        hN_pos hN_ne1 hN_alg halg2 hirr2

/-- Pure `π`-tower formulation of `tet4_int_implies_three_value_tet2_tet3_N_rpow_tet2`:
under `^4 π = N`, at least one of `^2 π`, `^3 π`, `π ^ (^2 π * ^3 π)` is transcendental over `ℚ`. -/
theorem tet4_int_implies_three_value_tet2_tet3_pi_rpow_tet2_mul_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (PiTower.tetration Real.pi 2) ∨
    Transcendental ℚ (PiTower.tetration Real.pi 3) ∨
    Transcendental ℚ (Real.pi ^ (PiTower.tetration Real.pi 2 * PiTower.tetration Real.pi 3)) := by
  rw [PiTower.tetration_two, pi_rpow_mul_tet3_eq_int_rpow hN]
  exact tet4_int_implies_three_value_tet2_tet3_N_rpow_tet2 hN

/-- **Unconditional 3-Value `N^(π^k)` Six-Exponentials Collapse (`k = 1, 2, 3`) under `^4 π = N`:**
applying `SixExponentials` to `![log N, π * log N] × ![1, π, π ^ 2]` eliminates `(0, 0) = N ∈ ℤ`
and merges duplicate off-diagonals to yield a **3-value** disjunction on `N ^ π`, `N ^ (π ^ 2)`,
`N ^ (π ^ 3)`. -/
theorem tet4_int_implies_three_value_N_rpow_pi_powers {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ ((N : ℝ) ^ Real.pi) ∨
    Transcendental ℚ ((N : ℝ) ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ ((N : ℝ) ^ (Real.pi ^ 3)) := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  have hx : LinearIndependent ℚ ![Real.log (N : ℝ), Real.pi * Real.log (N : ℝ)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ((g 0 : ℝ) + (g 1 : ℝ) * Real.pi) * Real.log (N : ℝ) = 0 := by
      have h1 : (g 0 : ℝ) * Real.log (N : ℝ) + (g 1 : ℝ) * (Real.pi * Real.log (N : ℝ)) = 0 := by
        simpa [Fin.sum_univ_two, Rat.smul_def] using hg
      linarith
    have hlin : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi = 0 :=
      (mul_eq_zero.mp hsum).resolve_right hlogN_ne
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
      apply irrational_pi
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [hg1_R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hy : LinearIndependent ℚ ![(1 : ℝ), Real.pi, Real.pi ^ 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hC := Fintype.linearIndependent_iff.mp
      PiTower.CoupledPiTowerTrdegTwo.linearIndependent_cplX_pi g (by
        have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.pi ^ 2 = 0 := by
          simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
        have hsumC : (((g 0 : ℝ) + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) = 0 := by
          rw [hsum, Complex.ofReal_zero]
        simpa [PiTower.CoupledPiTowerTrdegTwo.cplX, Fin.sum_univ_three, Rat.smul_def,
          add_assoc] using hsumC)
    exact hC
  obtain ⟨i, j, htrans⟩ := PiTower.DisjunctiveAndNesterenkoTowers.six_exponentials_real hx hy
  fin_cases i <;> fin_cases j
  · change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * 1)) at htrans
    rw [mul_one, Real.exp_log hN_pos] at htrans
    exact False.elim (htrans hN_alg)
  · left
    change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * Real.pi)) at htrans
    rwa [← Real.rpow_def_of_pos hN_pos] at htrans
  · right; left
    change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * Real.pi ^ 2)) at htrans
    rwa [← Real.rpow_def_of_pos hN_pos] at htrans
  · left
    change Transcendental ℚ (Real.exp ((Real.pi * Real.log (N : ℝ)) * 1)) at htrans
    have harg : (Real.pi * Real.log (N : ℝ)) * 1 = Real.log (N : ℝ) * Real.pi := by ring
    rwa [harg, ← Real.rpow_def_of_pos hN_pos] at htrans
  · right; left
    change Transcendental ℚ (Real.exp ((Real.pi * Real.log (N : ℝ)) * Real.pi)) at htrans
    have harg : (Real.pi * Real.log (N : ℝ)) * Real.pi = Real.log (N : ℝ) * Real.pi ^ 2 := by ring
    rwa [harg, ← Real.rpow_def_of_pos hN_pos] at htrans
  · right; right
    change Transcendental ℚ (Real.exp ((Real.pi * Real.log (N : ℝ)) * Real.pi ^ 2)) at htrans
    have harg : (Real.pi * Real.log (N : ℝ)) * Real.pi ^ 2 = Real.log (N : ℝ) * Real.pi ^ 3 := by ring
    rwa [harg, ← Real.rpow_def_of_pos hN_pos] at htrans

/-- Pure `π`-power formulation of `tet4_int_implies_three_value_N_rpow_pi_powers` under `^4 π = N`:
at least one of `π ^ (π * ^3 π)`, `π ^ (π ^ 2 * ^3 π)`, `π ^ (π ^ 3 * ^3 π)` is transcendental
over `ℚ`. -/
theorem tet4_int_implies_three_value_pi_rpow_pi_mul_tet3 {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (Real.pi ^ (Real.pi * PiTower.tetration Real.pi 3)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2 * PiTower.tetration Real.pi 3)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 3 * PiTower.tetration Real.pi 3)) := by
  rw [pi_rpow_mul_tet3_eq_int_rpow hN, pi_rpow_mul_tet3_eq_int_rpow hN,
    pi_rpow_mul_tet3_eq_int_rpow hN]
  exact tet4_int_implies_three_value_N_rpow_pi_powers hN

/-- **Reciprocal Double-Integer Collapse on `π ^ (1 / ^3 π)` (`SixExponentials`):**
Under `^4 π = N`, evaluating `SixExponentials` on `![log N, (1 / ^3 π) * log π] × ![1, (^3 π)^2, (^3 π)^4]`
collapses **both** `(0, 0)` and `(1, 1)` to `N ∈ ℤ` and identifies `(0, 1) = (1, 2) = N ^ ((^3 π)^2)`.
Hence either `(^3 π)^2 ∈ ℚ` (pure square-root case, shown sharp by an `O3` fake-`π` witness in
Section 5), or at least one of the **three** numbers `π ^ (1 / ^3 π)`, `N ^ ((^3 π)^2)`,
`N ^ ((^3 π)^4)` is transcendental over `ℚ`. -/
theorem tet4_int_implies_tet3_sq_rat_or_three_value_inv_tet3_transcendence {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (∃ r : ℚ, 0 < r ∧ PiTower.tetration Real.pi 3 ^ 2 = (r : ℝ)) ∨
    Transcendental ℚ (Real.pi ^ (1 / PiTower.tetration Real.pi 3)) ∨
    Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2)) ∨
    Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 4)) := by
  set w3 := PiTower.tetration Real.pi 3
  by_cases hrat_sq : ∃ r : ℚ, w3 ^ 2 = (r : ℝ)
  · left
    rcases hrat_sq with ⟨r, hr⟩
    have hw3_sq_pos : 0 < w3 ^ 2 := pow_pos (PiTower.tetration_pi_pos 3) 2
    have hr_pos : 0 < r := Rat.cast_pos.mp (hr ▸ hw3_sq_pos)
    exact ⟨r, hr_pos, hr⟩
  · right
    have hirr_sq : Irrational (w3 ^ 2) := by
      rintro ⟨r, hr⟩
      exact hrat_sq ⟨r, hr.symm⟩
    have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
    have hN_ne1 : (N : ℝ) ≠ 1 := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
      exact this.ne'
    have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
    have hw3_ne : w3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
    have hlog : w3 * Real.log Real.pi = Real.log (N : ℝ) :=
      (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
    by_cases hli : LinearIndependent ℚ ![(1 : ℝ), w3 ^ 2, (w3 ^ 2) ^ 2]
    · have hx : LinearIndependent ℚ ![Real.log (N : ℝ), (1 / w3) * Real.log Real.pi] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : (g 0 : ℝ) * Real.log (N : ℝ) + (g 1 : ℝ) * ((1 / w3) * Real.log Real.pi) = 0 := by
          simpa [Fin.sum_univ_two, Rat.smul_def] using hg
        rw [← hlog] at hsum
        have hmul : ((g 0 : ℝ) * w3 ^ 2 + (g 1 : ℝ)) * Real.log Real.pi = 0 := by
          have h1 : (g 0 : ℝ) * (w3 * Real.log Real.pi) * w3 +
              (g 1 : ℝ) * ((1 / w3) * Real.log Real.pi) * w3 = 0 := by
            linear_combination w3 * hsum
          have h2 : (1 / w3) * Real.log Real.pi * w3 = Real.log Real.pi := by
            field_simp [hw3_ne]
          rw [mul_assoc (g 1 : ℝ), h2] at h1
          linear_combination h1
        have hlin : (g 0 : ℝ) * w3 ^ 2 + (g 1 : ℝ) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right PiTower.log_pi_ne_zero
        have hg0 : g 0 = 0 := by
          by_contra hg0_ne
          have hg0_R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg0_ne
          apply hirr_sq
          refine ⟨-(g 1 / g 0), ?_⟩
          push_cast; field_simp [hg0_R]; linarith
        have hg1 : g 1 = 0 := by
          rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hlin
          exact Rat.cast_eq_zero.mp hlin
        intro i; fin_cases i
        · exact hg0
        · exact hg1
      have hy : LinearIndependent ℚ ![(1 : ℝ), w3 ^ 2, w3 ^ 4] := by
        have heq : ![(1 : ℝ), w3 ^ 2, (w3 ^ 2) ^ 2] = ![(1 : ℝ), w3 ^ 2, w3 ^ 4] := by
          ext i; fin_cases i
          · rfl
          · rfl
          · dsimp; ring
        rwa [heq] at hli
      obtain ⟨i, j, htrans⟩ := PiTower.DisjunctiveAndNesterenkoTowers.six_exponentials_real hx hy
      fin_cases i <;> fin_cases j
      · -- `(0, 0) = exp (log N * 1) = N`
        change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * 1)) at htrans
        rw [mul_one, Real.exp_log hN_pos] at htrans
        exact False.elim (htrans hN_alg)
      · -- `(0, 1) = N ^ (w3^2)`
        right; left
        change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * w3 ^ 2)) at htrans
        rwa [← Real.rpow_def_of_pos hN_pos] at htrans
      · -- `(0, 2) = N ^ (w3^4)`
        right; right
        change Transcendental ℚ (Real.exp (Real.log (N : ℝ) * w3 ^ 4)) at htrans
        rwa [← Real.rpow_def_of_pos hN_pos] at htrans
      · -- `(1, 0) = π ^ (1 / w3)`
        left
        change Transcendental ℚ (Real.exp (((1 / w3) * Real.log Real.pi) * 1)) at htrans
        have harg : ((1 / w3) * Real.log Real.pi) * 1 = Real.log Real.pi * (1 / w3) := by ring
        rwa [harg, ← Real.rpow_def_of_pos Real.pi_pos] at htrans
      · -- `(1, 1) = exp ((1 / w3) * log π * w3^2) = exp (log N) = N`
        change Transcendental ℚ (Real.exp (((1 / w3) * Real.log Real.pi) * w3 ^ 2)) at htrans
        have harg : ((1 / w3) * Real.log Real.pi) * w3 ^ 2 = Real.log (N : ℝ) := by
          rw [← hlog]; field_simp [hw3_ne]
        rw [harg, Real.exp_log hN_pos] at htrans
        exact False.elim (htrans hN_alg)
      · -- `(1, 2) = exp ((1 / w3) * log π * w3^4) = N ^ (w3^2)`
        right; left
        change Transcendental ℚ (Real.exp (((1 / w3) * Real.log Real.pi) * w3 ^ 4)) at htrans
        have harg : ((1 / w3) * Real.log Real.pi) * w3 ^ 4 = Real.log (N : ℝ) * w3 ^ 2 := by
          rw [← hlog]; field_simp [hw3_ne]
        rwa [harg, ← Real.rpow_def_of_pos hN_pos] at htrans
    · -- `w3^2` is quadratic irrational over `ℚ`, so `N ^ (w3^2)` is transcendental by GS.
      right; left
      have halg_sq : IsAlgebraic ℚ (w3 ^ 2) :=
        (exists_rat_quad_and_isAlgebraic_of_not_linIndep_sq hirr_sq hli).2
      exact PiTower.gelfond_schneider_real (N : ℝ) (w3 ^ 2) hN_pos hN_ne1 hN_alg halg_sq hirr_sq

/-- Conditional `FourExponentialsConjecture` 2-value refinement on the reciprocal `2 × 2` grid
`![log N, (1 / ^3 π) * log π] × ![1, (^3 π)^2]`. -/
theorem fourExp_and_tet4_int_implies_tet3_sq_rat_or_two_value_transcendence
    (h4E : PiTower.FourExponentialsConjecture) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (∃ r : ℚ, 0 < r ∧ PiTower.tetration Real.pi 3 ^ 2 = (r : ℝ)) ∨
    Transcendental ℚ (Real.pi ^ (1 / PiTower.tetration Real.pi 3)) ∨
    Transcendental ℚ ((N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2)) := by
  set w3 := PiTower.tetration Real.pi 3
  by_cases hrat_sq : ∃ r : ℚ, w3 ^ 2 = (r : ℝ)
  · left
    rcases hrat_sq with ⟨r, hr⟩
    have hw3_sq_pos : 0 < w3 ^ 2 := pow_pos (PiTower.tetration_pi_pos 3) 2
    exact ⟨r, Rat.cast_pos.mp (hr ▸ hw3_sq_pos), hr⟩
  · right
    have hirr_sq : Irrational (w3 ^ 2) := fun ⟨r, hr⟩ => hrat_sq ⟨r, hr.symm⟩
    have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
    have hN_alg_C : IsAlgebraic ℚ ((N : ℝ) : ℂ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (N : ℚ))
    have hw3_ne : w3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
    have hlog : w3 * Real.log Real.pi = Real.log (N : ℝ) :=
      (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
    let x : Fin 2 → ℂ := ![((Real.log (N : ℝ) : ℝ) : ℂ), (((1 / w3) * Real.log Real.pi : ℝ) : ℂ)]
    let y : Fin 2 → ℂ := ![(1 : ℂ), ((w3 ^ 2 : ℝ) : ℂ)]
    have hx : LinearIndependent ℚ x := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_C : (((g 0 : ℝ) * Real.log (N : ℝ) +
          (g 1 : ℝ) * ((1 / w3) * Real.log Real.pi) : ℝ) : ℂ) = 0 := by
        simpa [x, Fin.sum_univ_two, Rat.smul_def] using hg
      have hsum := Complex.ofReal_eq_zero.mp hsum_C
      rw [← hlog] at hsum
      have hmul : ((g 0 : ℝ) * w3 ^ 2 + (g 1 : ℝ)) * Real.log Real.pi = 0 := by
        have h1 : (g 0 : ℝ) * (w3 * Real.log Real.pi) * w3 +
            (g 1 : ℝ) * ((1 / w3) * Real.log Real.pi) * w3 = 0 := by
          linear_combination w3 * hsum
        have h2 : (1 / w3) * Real.log Real.pi * w3 = Real.log Real.pi := by field_simp [hw3_ne]
        rw [mul_assoc (g 1 : ℝ), h2] at h1
        linear_combination h1
      have hlin : (g 0 : ℝ) * w3 ^ 2 + (g 1 : ℝ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right PiTower.log_pi_ne_zero
      have hg0 : g 0 = 0 := by
        by_contra hg0_ne
        have hg0_R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg0_ne
        apply hirr_sq
        refine ⟨-(g 1 / g 0), ?_⟩
        push_cast; field_simp [hg0_R]; linarith
      have hg1 : g 1 = 0 := by
        rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hlin
        exact Rat.cast_eq_zero.mp hlin
      intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hy : LinearIndependent ℚ y :=
      PiTower.FiveExponentialsTheorem.linIndep_one_of_not_rat fun ⟨q, hq⟩ =>
        hirr_sq ⟨q, by exact_mod_cast hq.symm⟩
    obtain ⟨i, j, htrans⟩ := h4E x y hx hy
    fin_cases i <;> fin_cases j
    · change Transcendental ℚ (Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * 1)) at htrans
      rw [mul_one, ← Complex.ofReal_exp, Real.exp_log hN_pos] at htrans
      exact False.elim (htrans hN_alg_C)
    · right
      change Transcendental ℚ
        (Complex.exp (((Real.log (N : ℝ) : ℝ) : ℂ) * ((w3 ^ 2 : ℝ) : ℂ))) at htrans
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hN_pos] at htrans
      exact PiTower.transcendental_real_of_ofReal htrans
    · left
      change Transcendental ℚ
        (Complex.exp ((((1 / w3) * Real.log Real.pi : ℝ) : ℂ) * 1)) at htrans
      have harg : (((1 / w3) * Real.log Real.pi : ℝ) : ℂ) * 1 =
          ((Real.log Real.pi * (1 / w3) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos] at htrans
      exact PiTower.transcendental_real_of_ofReal htrans
    · change Transcendental ℚ
        (Complex.exp ((((1 / w3) * Real.log Real.pi : ℝ) : ℂ) * ((w3 ^ 2 : ℝ) : ℂ))) at htrans
      have harg : (((1 / w3) * Real.log Real.pi : ℝ) : ℂ) * ((w3 ^ 2 : ℝ) : ℂ) =
          ((Real.log (N : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [← hlog]; field_simp [hw3_ne]
      rw [harg, ← Complex.ofReal_exp, Real.exp_log hN_pos] at htrans
      exact False.elim (htrans hN_alg_C)

/-! ## Section 3: Unconditional `trdeg ≥ 2` (`CoupledPiTowerTrdegTwo`) & Algebraic-`^3 π` Collapse -/

/-- Under `^4 π = N`, applying `CoupledPiTowerTrdegTwo.coupled_real_tower` to `a = N, c = π` with
`θ = π` shows that at least one of `{^3 π * log π, N ^ π, N ^ (π ^ 2), N ^ (π ^ 3)}` is
algebraically independent of `π` over `ℚ` (since `a = N ∈ ℤ` collapses into `ℚ`). -/
theorem tet4_int_coupled_pi_base_N_algIndep {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    ∃ u ∈ ({PiTower.tetration Real.pi 3 * Real.log Real.pi,
        (N : ℝ) ^ Real.pi, (N : ℝ) ^ (Real.pi ^ 2), (N : ℝ) ^ (Real.pi ^ 3)} : Finset ℝ),
      AlgebraicIndependent ℚ ![Real.pi, u] := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hlog_eq : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  refine PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex ?_
  intro hall
  have hA := hall (PiTower.tetration Real.pi 3 * Real.log Real.pi) (by simp)
  rw [hlog_eq] at hA
  have hB := hall ((N : ℝ) ^ Real.pi) (by simp)
  have hC := hall ((N : ℝ) ^ (Real.pi ^ 2)) (by simp)
  have hD := hall ((N : ℝ) ^ (Real.pi ^ 3)) (by simp)
  have hN_alg : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ ((N : ℝ) : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ⟮(Real.pi : ℂ)⟯) (A := ℂ) (N : ℚ⟮(Real.pi : ℂ)⟯))
  exact PiTower.CoupledPiTowerTrdegTwo.coupled_real_tower hN_pos hlogN_ne
    PiTower.CoupledPiTowerTrdegTwo.linearIndependent_cplX_pi (Real.pi : ℂ)
    ⟨PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen _, hA, hN_alg, hB, hC, hD⟩

/-- **Dual `θ = ^3 π * log π` Algebraic-Independence Theorem (`tet4_int_coupled_logN_base_N_algIndep`):**
Unlike the pure `π` tower over `ℚ(log π)` (where `Transcendental ℚ (log π)` is open and `π` is not
known to lie in `ℚ̄(log π)`), under `^4 π = N` the number `^3 π * log π = log N` IS unconditionally
transcendental over `ℚ` and `a = N ∈ ℤ` is rational, so at least one of
`{π, N ^ π, N ^ (π ^ 2), N ^ (π ^ 3)}` is algebraically independent of `^3 π * log π` over `ℚ`! -/
theorem tet4_int_coupled_logN_base_N_algIndep {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    ∃ u ∈ ({Real.pi, (N : ℝ) ^ Real.pi, (N : ℝ) ^ (Real.pi ^ 2),
        (N : ℝ) ^ (Real.pi ^ 3)} : Finset ℝ),
      AlgebraicIndependent ℚ ![PiTower.tetration Real.pi 3 * Real.log Real.pi, u] := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hlog_eq : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  have htrans_R : Transcendental ℚ (PiTower.tetration Real.pi 3 * Real.log Real.pi) :=
    PiTower.tet4_int_implies_transcendental_tet3_mul_log_pi N hN
  have htrans_C : Transcendental ℚ ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr
      htrans_R
  refine PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall htrans_C ?_
  intro hall
  let θ : ℂ := ((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ)
  have hA := hall Real.pi (by simp)
  have hB := hall ((N : ℝ) ^ Real.pi) (by simp)
  have hC := hall ((N : ℝ) ^ (Real.pi ^ 2)) (by simp)
  have hD := hall ((N : ℝ) ^ (Real.pi ^ 3)) (by simp)
  have hN_alg : IsAlgebraic ℚ⟮θ⟯ ((N : ℝ) : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ⟮θ⟯) (A := ℂ) (N : ℚ⟮θ⟯))
  have hlog_alg : IsAlgebraic ℚ⟮θ⟯ ((Real.log (N : ℝ) : ℝ) : ℂ) := by
    rw [← hlog_eq]
    exact PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen θ
  exact PiTower.CoupledPiTowerTrdegTwo.coupled_real_tower hN_pos hlogN_ne
    PiTower.CoupledPiTowerTrdegTwo.linearIndependent_cplX_pi θ
    ⟨hA, hlog_alg, hN_alg, hB, hC, hD⟩

/-- Field transcendence-degree bound `2 ≤ trdeg_ℚ ℚ(π, ^3 π * log π, N^π, N^(π^2), N^(π^3))`
under `^4 π = N`. -/
theorem tet4_int_two_le_trdeg_coupled_N_tower {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.pi, PiTower.tetration Real.pi 3 * Real.log Real.pi,
        (N : ℝ) ^ Real.pi, (N : ℝ) ^ (Real.pi ^ 2), (N : ℝ) ^ (Real.pi ^ 3)} : Set ℝ)) := by
  refine (PiTower.CoupledPiTowerTrdegTwo.two_le_trdeg_of_finset_pair (by simp) ?_
    (tet4_int_coupled_pi_base_N_algIndep hN)).2
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp

/-- **Unconditional Consequence Package of `^4 π = N` + `IsAlgebraic ℚ (^3 π)`:**
If `^4 π = N` and `^3 π` is algebraic over `ℚ`, then ALL FOUR hold unconditionally:
1. `Irrational (Real.pi ^ Real.pi)` (`π^π ∉ ℚ`);
2. `Transcendental ℚ (Real.log Real.pi)`;
3. `Transcendental ℚ ((N : ℝ) ^ PiTower.tetration Real.pi 3)` (`= π ^ ((^3 π)^2)`);
4. `Transcendental ℚ (Complex.exp (Complex.I * (Real.pi : ℂ) * (PiTower.tetration Real.pi 3 : ℂ)))`. -/
theorem tet4_int_and_alg_tet3_unconditional_package {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (halg3 : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)) :
    Irrational (Real.pi ^ Real.pi) ∧
    Transcendental ℚ (Real.log Real.pi) ∧
    Transcendental ℚ ((N : ℝ) ^ PiTower.tetration Real.pi 3) ∧
    Transcendental ℚ
      (Complex.exp (Complex.I * (Real.pi : ℂ) * ((PiTower.tetration Real.pi 3 : ℝ) : ℂ))) := by
  have hirr2 : Irrational (Real.pi ^ Real.pi) := by
    rintro ⟨q, hq⟩
    exact PiTower.tetration_pi_succ_transcendental_of_rat
      (by rw [PiTower.tetration_two, ← hq]) halg3
  have hlog_tr : Transcendental ℚ (Real.log Real.pi) :=
    (transcendental_tet3_or_log_pi_of_tet4_int hN).resolve_left (not_not.mpr halg3)
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_ne1 : (N : ℝ) ≠ 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
    exact this.ne'
  have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
  have hirr3 : Irrational (PiTower.tetration Real.pi 3) := irrational_tet3_of_tet4_int hN
  have hNw3_tr : Transcendental ℚ ((N : ℝ) ^ PiTower.tetration Real.pi 3) :=
    PiTower.gelfond_schneider_real (N : ℝ) (PiTower.tetration Real.pi 3)
      hN_pos hN_ne1 hN_alg halg3 hirr3
  have hexp_tr : Transcendental ℚ
      (Complex.exp (Complex.I * (Real.pi : ℂ) * ((PiTower.tetration Real.pi 3 : ℝ) : ℂ))) := by
    have hneg1_alg : IsAlgebraic ℚ (-1 : ℂ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))
    have halg3_C : IsAlgebraic ℚ ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) :=
      PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg3
    have hirr3_C : ¬ ∃ q : ℚ, ((PiTower.tetration Real.pi 3 : ℝ) : ℂ) = (q : ℂ) :=
      fun ⟨q, hq⟩ => hirr3 ⟨q, by exact_mod_cast hq.symm⟩
    have hIpi_ne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hexp_Ipi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hgs := PiTower.gelfond_schneider_complex hneg1_alg halg3_C hirr3_C hIpi_ne hexp_Ipi
    rwa [mul_comm ((PiTower.tetration Real.pi 3 : ℝ) : ℂ)] at hgs
  exact ⟨hirr2, hlog_tr, hNw3_tr, hexp_tr⟩

/-- **Gelfond–Schneider Dichotomy on `π^π` under `^4 π = N` + `IsAlgebraic ℚ (^3 π)`:**
Either `π ^ π` is transcendental over `ℚ`, OR there exists a unique rational `q ∈ (0, 1)` such that
`π ^ π = q * ^3 π` and `^3 π = (N : ℝ) ^ q` (so `π^π / ^3 π` cannot be algebraic irrational!). -/
theorem tet4_int_and_alg_tet3_implies_transcendental_tet2_or_rat_power {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (halg3 : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
      ∃ q : ℚ, 0 < q ∧ q < 1 ∧
        Real.pi ^ Real.pi = (q : ℝ) * PiTower.tetration Real.pi 3 ∧
        PiTower.tetration Real.pi 3 = (N : ℝ) ^ (q : ℝ) := by
  by_cases htr2 : Transcendental ℚ (Real.pi ^ Real.pi)
  · exact Or.inl htr2
  · right
    set w2 := PiTower.tetration Real.pi 2
    set w3 := PiTower.tetration Real.pi 3
    have halg2 : IsAlgebraic ℚ w2 := by
      change IsAlgebraic ℚ (PiTower.tetration Real.pi 2)
      rw [PiTower.tetration_two]
      exact of_not_not htr2
    have hw2_pos : 0 < w2 := PiTower.tetration_pi_pos 2
    have hw3_pos : 0 < w3 := PiTower.tetration_pi_pos 3
    have hw2_lt_w3 : w2 < w3 := PiTower.tetration_lt_succ PiTower.one_lt_pi 2
    have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
    have hN_ne1 : (N : ℝ) ≠ 1 := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
      exact this.ne'
    have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
    have hratio_alg : IsAlgebraic ℚ (w2 / w3) := halg2.mul halg3.inv
    have hN_rpow_eq : (N : ℝ) ^ (w2 / w3) = w3 := by
      rw [int_rpow_div_tet3_eq_pi_rpow hN, ← PiTower.tetration_succ]
    have hnot_irr : ¬ Irrational (w2 / w3) := by
      intro hirr_rat
      have htr_w3 := PiTower.gelfond_schneider_real (N : ℝ) (w2 / w3)
        hN_pos hN_ne1 hN_alg hratio_alg hirr_rat
      rw [hN_rpow_eq] at htr_w3
      exact htr_w3 halg3
    rw [Irrational, not_not] at hnot_irr
    rcases hnot_irr with ⟨q, hq⟩
    have hq_pos : 0 < q := Rat.cast_pos.mp (hq.symm ▸ div_pos hw2_pos hw3_pos)
    have hq_lt1 : q < 1 := by
      have h1 : (q : ℝ) < 1 := by
        rw [hq]
        exact (div_lt_one hw3_pos).mpr hw2_lt_w3
      exact_mod_cast h1
    refine ⟨q, hq_pos, hq_lt1, ?_, ?_⟩
    · rw [← PiTower.tetration_two]
      exact (div_eq_iff hw3_pos.ne').mp hq.symm
    · rw [← hN_rpow_eq, hq]

/-- Under Waldschmidt–Roy's Full Strong Four Exponentials (`StrongFourExponentialsFullProp`),
`^4 π = N` and `IsAlgebraic ℚ (^3 π)` eliminate even the rational-power exception and force
`Transcendental ℚ (Real.pi ^ Real.pi)`. -/
theorem tet4_int_and_alg_tet3_and_strongFourExp_implies_transcendental_tet2
    (hS4 : PiTower.MoonshotFourExpAndTowerReductions.StrongFourExponentialsFullProp) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (halg3 : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)) :
    Transcendental ℚ (Real.pi ^ Real.pi) := by
  by_contra hnot
  have halg2 : IsAlgebraic ℚ (Real.pi ^ Real.pi) := of_not_not hnot
  set w3 := PiTower.tetration Real.pi 3
  have hw3_ne : (w3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (PiTower.tetration_pi_pos 3).ne'
  have halg3_C : IsAlgebraic ℚ (w3 : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg3
  have halg2_C : IsAlgebraic ℚ ((Real.pi ^ Real.pi : ℝ) : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg2
  have hN_alg_C : IsAlgebraic ℚ ((N : ℝ) : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (N : ℚ))
  have hI_alg : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.X_pow_add_C_ne_zero (by norm_num) 1, by simp⟩
  let x : Fin 2 → ℂ := ![(1 : ℂ), (Real.pi : ℂ) / (w3 : ℂ)]
  let y : Fin 2 → ℂ := ![Complex.I * (w3 : ℂ), ((w3 * Real.log Real.pi : ℝ) : ℂ)]
  have hxQb : LinearIndependent ↥(algebraicClosure ℚ ℂ) x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) + (g 1 : ℂ) * ((Real.pi : ℂ) / (w3 : ℂ)) = 0 := by
      simpa [x, Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_C : (g 1 : ℂ) ≠ 0 := fun h => hg1_ne (Subtype.ext h)
      apply PiTower.PiTowerTrdegTwo.transcendental_pi_complex
      have hpi_eq : (Real.pi : ℂ) = -((g 0 : ℂ) * (w3 : ℂ)) * (g 1 : ℂ)⁻¹ := by
        field_simp [hg1_C, hw3_ne] at hsum ⊢
        linear_combination hsum
      rw [hpi_eq]
      have hg0_alg : IsAlgebraic ℚ (g 0 : ℂ) := mem_algebraicClosure_iff.mp (g 0).2
      have hg1_alg : IsAlgebraic ℚ (g 1 : ℂ) := mem_algebraicClosure_iff.mp (g 1).2
      exact ((hg0_alg.mul halg3_C).neg).mul hg1_alg.inv
    have hg0 : g 0 = 0 := by
      rw [hg1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hsum
      exact Subtype.ext hsum
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  have hyQb : LinearIndependent ↥(algebraicClosure ℚ ℂ) y := by
    have hlog_tr : Transcendental ℚ ((Real.log Real.pi : ℝ) : ℂ) :=
      (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr
        (tet4_int_and_alg_tet3_unconditional_package hN halg3).2.1
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) * (Complex.I * (w3 : ℂ)) +
        (g 1 : ℂ) * ((w3 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)) = 0 := by
      simpa [y, Fin.sum_univ_two, Algebra.smul_def] using hg
    have hdiv : (g 0 : ℂ) * Complex.I + (g 1 : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) = 0 :=
      mul_right_cancel₀ hw3_ne (by linear_combination hsum)
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_C : (g 1 : ℂ) ≠ 0 := fun h => hg1_ne (Subtype.ext h)
      apply hlog_tr
      have hlog_eq : ((Real.log Real.pi : ℝ) : ℂ) = -((g 0 : ℂ) * Complex.I) * (g 1 : ℂ)⁻¹ := by
        field_simp [hg1_C]
        linear_combination hdiv
      rw [hlog_eq]
      have hg0_alg : IsAlgebraic ℚ (g 0 : ℂ) := mem_algebraicClosure_iff.mp (g 0).2
      have hg1_alg : IsAlgebraic ℚ (g 1 : ℂ) := mem_algebraicClosure_iff.mp (g 1).2
      exact ((hg0_alg.mul hI_alg).neg).mul hg1_alg.inv
    have hg0 : g 0 = 0 := by
      rw [hg1, ZeroMemClass.coe_zero, zero_mul, add_zero] at hdiv
      exact Subtype.ext ((mul_eq_zero.mp hdiv).resolve_right Complex.I_ne_zero)
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  obtain ⟨i, j, hnot_mem⟩ := hS4 x y hxQb hyQb
  apply hnot_mem
  let S := PiTower.MoonshotFourExpAndTowerReductions.qbarSpanLogs ℂ
    PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit
  have h1_mem : (1 : ℂ) ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  fin_cases i <;> fin_cases j <;>
    dsimp only [x, y, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · -- `(0, 0) = I * w3 ∈ ℚ̄ · 1`
    rw [one_mul]
    let c : ↥(algebraicClosure ℚ ℂ) :=
      ⟨Complex.I * (w3 : ℂ), mem_algebraicClosure_iff.mpr (hI_alg.mul halg3_C)⟩
    have hsmul : c • (1 : ℂ) = Complex.I * (w3 : ℂ) := mul_one _
    rw [← hsmul]
    exact Submodule.smul_mem S c h1_mem
  · -- `(0, 1) = w3 * log π`, `exp = ^4 π = N ∈ ℤ`
    rw [one_mul]
    refine Submodule.subset_span (Set.mem_insert_of_mem _ ?_)
    change IsAlgebraic ℚ (Complex.exp ((w3 * Real.log Real.pi : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, ← PiTower.tetration_exp_log Real.pi_pos 3, hN]
    exact hN_alg_C
  · -- `(1, 0) = (π / w3) * (I * w3) = I * π`, `exp = -1`
    have heq : ((Real.pi : ℂ) / (w3 : ℂ)) * (Complex.I * (w3 : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by field_simp [hw3_ne]
    rw [heq]
    refine Submodule.subset_span (Set.mem_insert_of_mem _ ?_)
    change IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I))
    rw [Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  · -- `(1, 1) = (π / w3) * (w3 * log π) = π * log π`, `exp = π ^ π`
    have heq : ((Real.pi : ℂ) / (w3 : ℂ)) * ((w3 * Real.log Real.pi : ℝ) : ℂ) =
        ((Real.log Real.pi * Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp [hw3_ne]
    rw [heq]
    refine Submodule.subset_span (Set.mem_insert_of_mem _ ?_)
    change IsAlgebraic ℚ (Complex.exp ((Real.log Real.pi * Real.pi : ℝ) : ℂ))
    rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]
    exact halg2_C

/-- Helper (`ℚ(π)` non-algebraicity form): under `^4 π = N` and `IsAlgebraic ℚ (^3 π)`, the four
numbers `log π`, `π^π`, `N^π`, `N^(^3 π)` cannot all be algebraic over `ℚ(π)`. -/
theorem tet4_int_and_alg_tet3_not_all_alg_over_pi {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (halg3 : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)) :
    ¬ (IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ ((Real.log Real.pi : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ ((Real.pi ^ Real.pi : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (((N : ℝ) ^ Real.pi : ℝ) : ℂ) ∧
       IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (((N : ℝ) ^ PiTower.tetration Real.pi 3 : ℝ) : ℂ)) := by
  rintro ⟨hlogpi_K, hpipi_K, hNpi_K, hNw3_K⟩
  set w3 := PiTower.tetration Real.pi 3
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hirr3 : Irrational w3 := irrational_tet3_of_tet4_int hN
  have hlog_eq : w3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  let x : Fin 3 → ℂ := ![(1 : ℂ), ((w3 : ℝ) : ℂ), (Real.pi : ℂ)]
  let y : Fin 2 → ℂ := ![((Real.log Real.pi : ℝ) : ℂ), ((Real.log (N : ℝ) : ℝ) : ℂ)]
  have hx : LinearIndependent ℚ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_C : (((g 0 : ℝ) + (g 1 : ℝ) * w3 + (g 2 : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
      simpa [x, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hsum := Complex.ofReal_eq_zero.mp hsum_C
    have hg2 : g 2 = 0 := by
      by_contra hg2_ne
      have hg2_R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg2_ne
      apply PiTower.transcendental_pi
      have hpi_eq : Real.pi = -((g 0 : ℝ) + (g 1 : ℝ) * w3) * (g 2 : ℝ)⁻¹ := by
        field_simp [hg2_R]; linarith
      rw [hpi_eq]
      have hg0_alg : IsAlgebraic ℚ (g 0 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 0))
      have hg1_alg : IsAlgebraic ℚ (g 1 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 1))
      have hg2_alg : IsAlgebraic ℚ (g 2 : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (g 2))
      exact ((hg0_alg.add (hg1_alg.mul halg3)).neg).mul hg2_alg.inv
    have h01 : (g 0 : ℝ) + (g 1 : ℝ) * w3 = 0 := by
      rw [hg2, Rat.cast_zero, zero_mul, add_zero] at hsum; exact hsum
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
      apply hirr3
      refine ⟨-(g 0 / g 1), ?_⟩
      push_cast; field_simp [hg1_R]; linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at h01
      exact Rat.cast_eq_zero.mp h01
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hy : LinearIndependent ℚ y := by
    have h2 := linIndep_log_pi_log_int_of_tet4_int hN
    rw [Fintype.linearIndependent_iff] at h2 ⊢
    intro g hg
    apply h2 g
    have hre : (((g 0 : ℝ) * Real.log Real.pi + (g 1 : ℝ) * Real.log (N : ℝ) : ℝ) : ℂ) = 0 := by
      simpa [y, Fin.sum_univ_two, Rat.smul_def] using hg
    simpa [Fin.sum_univ_two, Rat.smul_def] using Complex.ofReal_eq_zero.mp hre
  let K := ℚ⟮(Real.pi : ℂ)⟯
  have hw3_K : IsAlgebraic K ((w3 : ℝ) : ℂ) :=
    (PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg3).tower_top K
  have hN_K : IsAlgebraic K ((N : ℝ) : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := K) (A := ℂ) (N : K))
  refine PiTower.CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two hx hy (Real.pi : ℂ)
    ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · fin_cases i
    · exact isAlgebraic_one
    · exact hw3_K
    · exact PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen _
  · fin_cases j
    · exact hlogpi_K
    · change IsAlgebraic K ((Real.log (N : ℝ) : ℝ) : ℂ)
      rw [← hlog_eq, Complex.ofReal_mul]
      exact hw3_K.mul hlogpi_K
  · fin_cases i <;> fin_cases j
    · change IsAlgebraic K (Complex.exp (1 * ((Real.log Real.pi : ℝ) : ℂ)))
      rw [one_mul, ← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
      exact PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen _
    · change IsAlgebraic K (Complex.exp (1 * ((Real.log (N : ℝ) : ℝ) : ℂ)))
      rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hN_pos]
      exact hN_K
    · change IsAlgebraic K (Complex.exp (((w3 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)))
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← PiTower.tetration_exp_log Real.pi_pos 3, hN]
      exact hN_K
    · change IsAlgebraic K (Complex.exp (((w3 : ℝ) : ℂ) * ((Real.log (N : ℝ) : ℝ) : ℂ)))
      have harg : ((w3 : ℝ) : ℂ) * ((Real.log (N : ℝ) : ℝ) : ℂ) =
          ((Real.log (N : ℝ) * w3 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hN_pos]
      exact hNw3_K
    · change IsAlgebraic K (Complex.exp ((Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ)))
      have harg : (Real.pi : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) =
          ((Real.log Real.pi * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]
      exact hpipi_K
    · change IsAlgebraic K (Complex.exp ((Real.pi : ℂ) * ((Real.log (N : ℝ) : ℝ) : ℂ)))
      have harg : (Real.pi : ℂ) * ((Real.log (N : ℝ) : ℝ) : ℂ) =
          ((Real.log (N : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hN_pos]
      exact hNpi_K

/-- **Coupled `trdeg ≥ 2` Collapse under `^4 π = N` + `IsAlgebraic ℚ (^3 π)`:**
Applying `CoupledPiTowerTrdegTwo.ga2_gm2_trdeg_two_three_two` to `x = ![1, ^3 π, π]`,
`y = ![log π, log N]`, and `θ = π` shows unconditionally that at least one of the four numbers
`{log π, π^π, N^π, N^(^3 π)}` is algebraically independent of `π` over `ℚ`. -/
theorem tet4_int_and_alg_tet3_coupled_algIndep_over_pi {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (halg3 : IsAlgebraic ℚ (PiTower.tetration Real.pi 3)) :
    ∃ u ∈ ({Real.log Real.pi, Real.pi ^ Real.pi, (N : ℝ) ^ Real.pi,
        (N : ℝ) ^ PiTower.tetration Real.pi 3} : Finset ℝ),
      AlgebraicIndependent ℚ ![Real.pi, u] := by
  refine PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex ?_
  intro hall
  exact tet4_int_and_alg_tet3_not_all_alg_over_pi hN halg3
    ⟨hall (Real.log Real.pi) (by simp), hall (Real.pi ^ Real.pi) (by simp),
     hall ((N : ℝ) ^ Real.pi) (by simp), hall ((N : ℝ) ^ PiTower.tetration Real.pi 3) (by simp)⟩

/-- **Quadratic-`^3 π` 3-Value Algebraic-Independence Collapse:**
If `^4 π = N` and `^3 π` is quadratic over `ℚ` (`¬ LinearIndependent ℚ ![1, ^3 π, (^3 π)^2]`),
then `(N : ℝ) ^ (^3 π) = π ^ q₀ * N ^ q₁` becomes algebraic over `ℚ(π)` and drops out of
`tet4_int_and_alg_tet3_coupled_algIndep_over_pi`, leaving only the **three** numbers
`{log π, π^π, N^π}`! -/
theorem tet4_int_and_quad_tet3_three_value_algIndep_over_pi {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (hdep : ¬ LinearIndependent ℚ
      ![(1 : ℝ), PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 3 ^ 2]) :
    ∃ u ∈ ({Real.log Real.pi, Real.pi ^ Real.pi, (N : ℝ) ^ Real.pi} : Finset ℝ),
      AlgebraicIndependent ℚ ![Real.pi, u] := by
  set w3 := PiTower.tetration Real.pi 3
  have hirr3 : Irrational w3 := irrational_tet3_of_tet4_int hN
  obtain ⟨⟨q₀, q₁, _, hw2⟩, halg3⟩ :=
    exists_rat_quad_and_isAlgebraic_of_not_linIndep_sq hirr3 hdep
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hlog_eq : w3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  let d : ℕ := q₀.den * q₁.den
  have hd_pos : 0 < d := Nat.mul_pos q₀.pos q₁.pos
  let a : ℤ := q₀.num * (q₁.den : ℤ)
  let b : ℤ := q₁.num * (q₀.den : ℤ)
  have ha_eq : (d : ℝ) * (q₀ : ℝ) = (a : ℝ) := by
    dsimp only [d, a]; rw [Rat.cast_def]
    have hq0d : (q₀.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₀.pos.ne'
    push_cast; field_simp [hq0d]
  have hb_eq : (d : ℝ) * (q₁ : ℝ) = (b : ℝ) := by
    dsimp only [d, b]; rw [Rat.cast_def]
    have hq1d : (q₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    push_cast; field_simp [hq1d]
  have hpow_id : ((N : ℝ) ^ w3) ^ d = Real.pi ^ a * (N : ℝ) ^ b := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ w3) d, ← Real.rpow_mul hN_pos.le,
      Real.rpow_def_of_pos hN_pos]
    have hexp_arg : Real.log (N : ℝ) * (w3 * (d : ℝ)) =
        (a : ℝ) * Real.log Real.pi + (b : ℝ) * Real.log (N : ℝ) := by
      have h1 : Real.log (N : ℝ) * w3 =
          (q₀ : ℝ) * Real.log Real.pi + (q₁ : ℝ) * Real.log (N : ℝ) := by
        calc Real.log (N : ℝ) * w3
            = w3 ^ 2 * Real.log Real.pi := by rw [← hlog_eq]; ring
          _ = ((q₀ : ℝ) + (q₁ : ℝ) * w3) * Real.log Real.pi := by rw [hw2]
          _ = (q₀ : ℝ) * Real.log Real.pi + (q₁ : ℝ) * Real.log (N : ℝ) := by rw [← hlog_eq]; ring
      calc Real.log (N : ℝ) * (w3 * (d : ℝ))
          = (d : ℝ) * (Real.log (N : ℝ) * w3) := by ring
        _ = ((d : ℝ) * (q₀ : ℝ)) * Real.log Real.pi +
              ((d : ℝ) * (q₁ : ℝ)) * Real.log (N : ℝ) := by
            rw [h1]; ring
        _ = (a : ℝ) * Real.log Real.pi + (b : ℝ) * Real.log (N : ℝ) := by rw [ha_eq, hb_eq]
    rw [hexp_arg, Real.exp_add, mul_comm (a : ℝ), ← Real.rpow_def_of_pos Real.pi_pos,
      Real.rpow_intCast, mul_comm (b : ℝ), ← Real.rpow_def_of_pos hN_pos, Real.rpow_intCast]
  have hNw3_alg_pi : IsAlgebraic ℚ⟮(Real.pi : ℂ)⟯ (((N : ℝ) ^ w3 : ℝ) : ℂ) := by
    let K := ℚ⟮(Real.pi : ℂ)⟯
    refine IsAlgebraic.of_pow hd_pos ?_
    have hpow_C : ((((N : ℝ) ^ w3 : ℝ) : ℂ)) ^ d = ((Real.pi : ℂ) ^ a) * (((N : ℝ) : ℂ) ^ b) := by
      exact_mod_cast hpow_id
    rw [hpow_C]
    let πK : K := ⟨(Real.pi : ℂ), IntermediateField.mem_adjoin_simple_self ℚ _⟩
    have hmem : (Real.pi : ℂ) ^ a * ((N : ℝ) : ℂ) ^ b =
        algebraMap K ℂ (πK ^ a * (N : K) ^ b) := by
      simp only [map_mul, map_zpow₀, map_intCast, Complex.ofReal_intCast]
      rfl
    rw [hmem]
    exact isAlgebraic_algebraMap (R := K) (A := ℂ) _
  refine PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall
    PiTower.PiTowerTrdegTwo.transcendental_pi_complex ?_
  intro hall
  exact tet4_int_and_alg_tet3_not_all_alg_over_pi hN halg3
    ⟨hall (Real.log Real.pi) (by simp), hall (Real.pi ^ Real.pi) (by simp),
     hall ((N : ℝ) ^ Real.pi) (by simp), hNw3_alg_pi⟩

/-- **Higher-Degree (`deg_ℚ(^3 π) ≥ 3`) Coupled `trdeg ≥ 2` Collapse:**
If `^4 π = N`, `IsAlgebraic ℚ (^3 π)`, and `1, ^3 π, (^3 π)^2` are `ℚ`-linearly independent, then
at least one of `{π, N ^ (^3 π), N ^ ((^3 π)^2)}` is algebraically independent of `^3 π * log π`
(`= log N`) over `ℚ`, and at least one of `{log π, N ^ (^3 π), N ^ ((^3 π)^2)}` is algebraically
independent of `π` over `ℚ`. -/
theorem tet4_int_and_deg_ge3_tet3_three_value_algIndep {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    (halg3 : IsAlgebraic ℚ (PiTower.tetration Real.pi 3))
    (hli : LinearIndependent ℚ
      ![(1 : ℝ), PiTower.tetration Real.pi 3, PiTower.tetration Real.pi 3 ^ 2]) :
    (∃ u ∈ ({Real.pi, (N : ℝ) ^ PiTower.tetration Real.pi 3,
        (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2)} : Finset ℝ),
      AlgebraicIndependent ℚ ![PiTower.tetration Real.pi 3 * Real.log Real.pi, u]) ∧
    (∃ u ∈ ({Real.log Real.pi, (N : ℝ) ^ PiTower.tetration Real.pi 3,
        (N : ℝ) ^ (PiTower.tetration Real.pi 3 ^ 2)} : Finset ℝ),
      AlgebraicIndependent ℚ ![Real.pi, u]) := by
  set w3 := PiTower.tetration Real.pi 3
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hlog_eq : w3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  have hcplX : LinearIndependent ℚ (PiTower.CoupledPiTowerTrdegTwo.cplX w3) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    apply hli g
    have hC : (((g 0 : ℝ) + (g 1 : ℝ) * w3 + (g 2 : ℝ) * w3 ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [PiTower.CoupledPiTowerTrdegTwo.cplX, Fin.sum_univ_three, Rat.smul_def,
        add_assoc] using hg
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using Complex.ofReal_eq_zero.mp hC
  have hw3_C : IsAlgebraic ℚ ((w3 : ℝ) : ℂ) :=
    PiTower.GelfondSchneiderCorollaries.isAlgebraic_ofReal halg3
  have hw3_ne_C : ((w3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (PiTower.tetration_pi_pos 3).ne'
  have he1 : w3 ^ 2 = w3 * w3 := by ring
  have he2 : w3 ^ 3 = (w3 ^ 2) * w3 := by ring
  constructor
  · have htrans_C : Transcendental ℚ ((w3 * Real.log Real.pi : ℝ) : ℂ) :=
      (transcendental_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr
        (PiTower.tet4_int_implies_transcendental_tet3_mul_log_pi N hN)
    refine PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall htrans_C ?_
    intro hall
    let θ : ℂ := ((w3 * Real.log Real.pi : ℝ) : ℂ)
    have hlogpi_θ : IsAlgebraic ℚ⟮θ⟯ ((Real.log Real.pi : ℝ) : ℂ) := by
      have heq : ((Real.log Real.pi : ℝ) : ℂ) = θ * ((w3 : ℝ) : ℂ)⁻¹ := by
        dsimp only [θ]; push_cast; field_simp [hw3_ne_C]
      rw [heq]
      exact (PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen θ).mul (hw3_C.inv.tower_top _)
    have hN_θ : IsAlgebraic ℚ⟮θ⟯ ((N : ℝ) : ℂ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ⟮θ⟯) (A := ℂ) (N : ℚ⟮θ⟯))
    have hpi_θ := hall Real.pi (by simp)
    have hNw3_θ := hall ((N : ℝ) ^ w3) (by simp)
    have hNw32_θ := hall ((N : ℝ) ^ (w3 ^ 2)) (by simp)
    refine PiTower.CoupledPiTowerTrdegTwo.coupled_real_tower Real.pi_pos PiTower.log_pi_ne_zero
      hcplX θ ⟨hw3_C.tower_top _, hlogpi_θ, hpi_θ, ?_, ?_, ?_⟩
    · change IsAlgebraic ℚ⟮θ⟯ ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)
      rw [hN]; exact hN_θ
    · rw [he1, pi_rpow_mul_tet3_eq_int_rpow hN]; exact hNw3_θ
    · rw [he2, pi_rpow_mul_tet3_eq_int_rpow hN]; exact hNw32_θ
  · refine PiTower.CoupledPiTowerTrdegTwo.exists_algebraicIndependent_of_not_forall
      PiTower.PiTowerTrdegTwo.transcendental_pi_complex ?_
    intro hall
    let θ : ℂ := (Real.pi : ℂ)
    have hN_θ : IsAlgebraic ℚ⟮θ⟯ ((N : ℝ) : ℂ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ⟮θ⟯) (A := ℂ) (N : ℚ⟮θ⟯))
    have hlogpi_θ := hall (Real.log Real.pi) (by simp)
    have hNw3_θ := hall ((N : ℝ) ^ w3) (by simp)
    have hNw32_θ := hall ((N : ℝ) ^ (w3 ^ 2)) (by simp)
    refine PiTower.CoupledPiTowerTrdegTwo.coupled_real_tower Real.pi_pos PiTower.log_pi_ne_zero
      hcplX θ ⟨hw3_C.tower_top _, hlogpi_θ, PiTower.CoupledPiTowerTrdegTwo.isAlgebraic_gen _,
      ?_, ?_, ?_⟩
    · change IsAlgebraic ℚ⟮θ⟯ ((PiTower.tetration Real.pi 4 : ℝ) : ℂ)
      rw [hN]; exact hN_θ
    · rw [he1, pi_rpow_mul_tet3_eq_int_rpow hN]; exact hNw3_θ
    · rw [he2, pi_rpow_mul_tet3_eq_int_rpow hN]; exact hNw32_θ

/-! ## Section 4: Nesterenko-Style Conditional Coupling (`NesterenkoTriplePi`) & Lock-1 Barrier Proof -/

/-- Explicit statement of Nesterenko's 1996 modular algebraic-independence theorem at `τ = i`
(strictly stated as an explicit `Prop` hypothesis, zero custom axioms):
`π`, `e ^ π`, and `Γ(1 / 4)` are algebraically independent over `ℚ`. -/
def NesterenkoTriplePi : Prop :=
  AlgebraicIndependent ℚ ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)]

/-- Definitional bridge to `PiTower.NesterenkoTheoremProp`. -/
theorem nesterenkoTriplePi_iff_nesterenkoTheoremProp :
    NesterenkoTriplePi ↔ PiTower.NesterenkoTheoremProp :=
  Iff.rfl

/-- Unconditional baseline (`GelfondSchneiderCorollaries.t1_3`): even without `^4 π = N` or
`NesterenkoTriplePi`, Euler's identity + Gelfond–Schneider gives
`Transcendental ℚ (^3 π) ∨ Transcendental ℚ (exp (π * ^3 π))`. Recorded explicitly here so our
Nesterenko + `hN` theorems below isolate genuinely stronger multi-exponential relations! -/
theorem unconditional_tet3_or_exp_pi_mul_tet3 :
    Transcendental ℚ (PiTower.tetration Real.pi 3) ∨
      Transcendental ℚ (Real.exp (Real.pi * PiTower.tetration Real.pi 3)) := by
  by_cases h : Transcendental ℚ (PiTower.tetration Real.pi 3)
  · exact Or.inl h
  · right
    have halg : IsAlgebraic ℚ (PiTower.tetration Real.pi 3) := of_not_not h
    have hne : PiTower.tetration Real.pi 3 ≠ 0 := (PiTower.tetration_pi_pos 3).ne'
    have ht := PiTower.GelfondSchneiderCorollaries.t1_3 (PiTower.tetration Real.pi 3) hne halg
    rwa [mul_comm] at ht

/-- **Nesterenko + `hN` 3-Logarithm Linear Independence (`nesterenko_and_tet4_int_linIndep_log_pi_log_int_pi`):**
Under `NesterenkoTriplePi` and `^4 π = N`, the three real numbers `log π`, `log N` (`= ^3 π * log π`),
and `π` are `ℚ`-linearly independent. -/
theorem nesterenko_and_tet4_int_linIndep_log_pi_log_int_pi
    (hNest : NesterenkoTriplePi) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    LinearIndependent ℚ ![Real.log Real.pi, Real.log (N : ℝ), Real.pi] := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hN_Q_ne : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.log Real.pi + (g 1 : ℝ) * Real.log (N : ℝ) +
      (g 2 : ℝ) * Real.pi = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  let d0 : ℕ := (g 0).den
  let d1 : ℕ := (g 1).den
  let d2 : ℕ := (g 2).den
  have hd0_ne : (d0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 0).pos.ne'
  have hd1_ne : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 1).pos.ne'
  have hd2_ne : (d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 2).pos.ne'
  let m0 : ℤ := (g 0).num * (d1 : ℤ) * (d2 : ℤ)
  let m1 : ℤ := (g 1).num * (d0 : ℤ) * (d2 : ℤ)
  let m2 : ℤ := (g 2).num * (d0 : ℤ) * (d1 : ℤ)
  have hint : (m0 : ℝ) * Real.log Real.pi + (m1 : ℝ) * Real.log (N : ℝ) +
      (m2 : ℝ) * Real.pi = 0 := by
    have e0 : (m0 : ℝ) = ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * (g 0 : ℝ) := by
      dsimp only [m0, d0, d1, d2]; rw [Rat.cast_def]; push_cast; field_simp [hd0_ne]
    have e1 : (m1 : ℝ) = ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * (g 1 : ℝ) := by
      dsimp only [m1, d0, d1, d2]; rw [Rat.cast_def]; push_cast; field_simp [hd1_ne]
    have e2 : (m2 : ℝ) = ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * (g 2 : ℝ) := by
      dsimp only [m2, d0, d1, d2]; rw [Rat.cast_def]; push_cast; field_simp [hd2_ne]
    rw [e0, e1, e2]
    linear_combination ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * hsum
  have hexp : ((N : ℚ) ^ m1 : ℝ) * Real.pi ^ m0 * (Real.exp Real.pi) ^ m2 = 1 := by
    have h1 := congrArg Real.exp hint
    rw [Real.exp_zero, Real.exp_add, Real.exp_add] at h1
    have hp0 : Real.exp ((m0 : ℝ) * Real.log Real.pi) = Real.pi ^ m0 := by
      rw [mul_comm, ← Real.rpow_def_of_pos Real.pi_pos, Real.rpow_intCast]
    have hp1 : Real.exp ((m1 : ℝ) * Real.log (N : ℝ)) = ((N : ℚ) ^ m1 : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hN_pos, Real.rpow_intCast]
      push_cast; rfl
    have hp2 : Real.exp ((m2 : ℝ) * Real.pi) = (Real.exp Real.pi) ^ m2 := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (Real.exp_pos Real.pi), Real.log_exp, mul_comm]
    rw [hp0, hp1, hp2] at h1
    linarith
  let ap : ℕ := m0.toNat
  let am : ℕ := (-m0).toNat
  let bp : ℕ := m2.toNat
  let bm : ℕ := (-m2).toNat
  have hm0_split : m0 = (ap : ℤ) - (am : ℤ) := by dsimp only [ap, am]; omega
  have hm2_split : m2 = (bp : ℤ) - (bm : ℤ) := by dsimp only [bp, bm]; omega
  let c : ℚ := (N : ℚ) ^ m1
  have hpoly_R :
      (c : ℝ) * Real.pi ^ ap * (Real.exp Real.pi) ^ bp -
        Real.pi ^ am * (Real.exp Real.pi) ^ bm = 0 := by
    have hz0 : Real.pi ^ m0 = Real.pi ^ ap / Real.pi ^ am := by
      rw [hm0_split, zpow_sub₀ Real.pi_ne_zero, zpow_natCast, zpow_natCast]
    have hz2 : (Real.exp Real.pi) ^ m2 = (Real.exp Real.pi) ^ bp / (Real.exp Real.pi) ^ bm := by
      rw [hm2_split, zpow_sub₀ (Real.exp_pos Real.pi).ne', zpow_natCast, zpow_natCast]
    have hc_eq : ((N : ℚ) ^ m1 : ℝ) = (c : ℝ) := by dsimp only [c]; push_cast; rfl
    rw [hz0, hz2, hc_eq] at hexp
    have hd_pi : Real.pi ^ am ≠ 0 := pow_ne_zero am Real.pi_ne_zero
    have hd_ep : (Real.exp Real.pi) ^ bm ≠ 0 := pow_ne_zero bm (Real.exp_pos Real.pi).ne'
    have hmul := congrArg (fun x => x * (Real.pi ^ am * (Real.exp Real.pi) ^ bm)) hexp
    field_simp [hd_pi, hd_ep] at hmul
    linarith
  let s₁ : Fin 3 →₀ ℕ := Finsupp.single (0 : Fin 3) ap + Finsupp.single (1 : Fin 3) bp
  let s₂ : Fin 3 →₀ ℕ := Finsupp.single (0 : Fin 3) am + Finsupp.single (1 : Fin 3) bm
  let P : MvPolynomial (Fin 3) ℚ := MvPolynomial.monomial s₁ c - MvPolynomial.monomial s₂ 1
  have hP_eval : MvPolynomial.aeval ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)] P = 0 := by
    have hP_rw : P = MvPolynomial.C c * MvPolynomial.X (0 : Fin 3) ^ ap *
        MvPolynomial.X (1 : Fin 3) ^ bp -
        MvPolynomial.X (0 : Fin 3) ^ am * MvPolynomial.X (1 : Fin 3) ^ bm := by
      dsimp only [P, s₁, s₂]
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hP_rw]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
    exact hpoly_R
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hNest) P hP_eval
  have hmon_eq : MvPolynomial.monomial s₁ c = MvPolynomial.monomial s₂ (1 : ℚ) :=
    sub_eq_zero.mp hP_zero
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have hc2 := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff s₂) hmon_eq
    simp [MvPolynomial.coeff_monomial, hne] at hc2
  have hap : ap = am := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f (0 : Fin 3)) hs_eq
    simpa [s₁, s₂] using this
  have hbp : bp = bm := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f (1 : Fin 3)) hs_eq
    simpa [s₁, s₂] using this
  have hm0_zero : m0 = 0 := by omega
  have hm2_zero : m2 = 0 := by omega
  have hm1_zero : m1 = 0 := by
    rw [hm0_zero, hm2_zero] at hint
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero] at hint
    have : (m1 : ℝ) = 0 := (mul_eq_zero.mp hint).resolve_right hlogN_ne
    exact_mod_cast this
  have hd0_Z : (d0 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (g 0).pos.ne'
  have hd1_Z : (d1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (g 1).pos.ne'
  have hd2_Z : (d2 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (g 2).pos.ne'
  have hg0 : g 0 = 0 := Rat.num_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hm0_zero).resolve_right hd2_Z)).resolve_right hd1_Z)
  have hg1 : g 1 = 0 := Rat.num_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hm1_zero).resolve_right hd2_Z)).resolve_right hd0_Z)
  have hg2 : g 2 = 0 := Rat.num_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hm2_zero).resolve_right hd1_Z)).resolve_right hd0_Z)
  intro i; fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- Tower-exponent form of `nesterenko_and_tet4_int_linIndep_log_pi_log_int_pi`:
under `NesterenkoTriplePi` and `^4 π = N`, `![log π, ^3 π * log π, π]` is `ℚ`-linearly independent. -/
theorem nesterenko_and_tet4_int_linIndep_log_pi_tet3_mul_log_pi_pi
    (hNest : NesterenkoTriplePi) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    LinearIndependent ℚ
      ![Real.log Real.pi, PiTower.tetration Real.pi 3 * Real.log Real.pi, Real.pi] := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hlog : PiTower.tetration Real.pi 3 * Real.log Real.pi = Real.log (N : ℝ) :=
    (PiTower.tet4_pi_eq_int_iff_log N (by omega)).mp hN
  rw [hlog]
  exact nesterenko_and_tet4_int_linIndep_log_pi_log_int_pi hNest hN

/-- **Nesterenko + `hN` Six-Value Hybrid `(π, N, e^π)` Disjunction (Unconditional `SixExponentials`):**
Evaluating `SixExponentials` on `![π, e^π] × ![log π, ^3 π * log π, π]` under `NesterenkoTriplePi`
and `^4 π = N` proves that at least one of `{π^π, N^π, e^(π^2), π^(e^π), N^(e^π), e^(π * e^π)}`
is transcendental over `ℚ` (with zero extra linear-independence hypotheses). -/
theorem nesterenko_and_tet4_int_six_exp_hybrid_disjunction
    (hNest : NesterenkoTriplePi) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ ((N : ℝ) ^ Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ ((N : ℝ) ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi * Real.exp Real.pi)) := by
  have h3 : (3 : ℤ) < N := PiTower.tet4_pi_eq_int_gt_three N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show (0 : ℤ) < N by omega)
  have hx : LinearIndependent ℚ ![Real.pi, Real.exp Real.pi] := by
    let ι : Fin 2 → Fin 3 := ![0, 2]
    have hι : Function.Injective ι := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
    have hcomp :=
      (PiTower.DisjunctiveAndNesterenkoTowers.nesterenko_implies_linIndep_pi_pi_sq_exp_pi hNest).comp
        ι hι
    have heq : (![Real.pi, Real.pi ^ 2, Real.exp Real.pi] ∘ ι) = ![Real.pi, Real.exp Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hy := nesterenko_and_tet4_int_linIndep_log_pi_log_int_pi hNest hN
  obtain ⟨i, j, htrans⟩ := PiTower.DisjunctiveAndNesterenkoTowers.six_exponentials_real hx hy
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Real.exp (Real.pi * Real.log Real.pi)) at htrans
    rwa [mul_comm, ← Real.rpow_def_of_pos Real.pi_pos] at htrans
  · right; left
    change Transcendental ℚ (Real.exp (Real.pi * Real.log (N : ℝ))) at htrans
    rwa [mul_comm, ← Real.rpow_def_of_pos hN_pos] at htrans
  · right; right; left
    change Transcendental ℚ (Real.exp (Real.pi * Real.pi)) at htrans
    have harg : Real.pi * Real.pi = Real.pi ^ 2 := by ring
    rwa [harg] at htrans
  · right; right; right; left
    change Transcendental ℚ (Real.exp (Real.exp Real.pi * Real.log Real.pi)) at htrans
    rwa [mul_comm, ← Real.rpow_def_of_pos Real.pi_pos] at htrans
  · right; right; right; right; left
    change Transcendental ℚ (Real.exp (Real.exp Real.pi * Real.log (N : ℝ))) at htrans
    rwa [mul_comm, ← Real.rpow_def_of_pos hN_pos] at htrans
  · right; right; right; right; right
    change Transcendental ℚ (Real.exp (Real.exp Real.pi * Real.pi)) at htrans
    rwa [mul_comm] at htrans

/-- **Nesterenko + `hN` Integer-Collapsed Six-Exponentials Disjunction on `e^(π * ^3 π)`:**
Evaluating `SixExponentials` on `![log π, π] × ![^3 π, π, e^π]` collapses `(0, 0) = ^4 π = N ∈ ℤ`!
Hence under `NesterenkoTriplePi` and `^4 π = N`, either `^3 π` is a nonzero `ℚ`-linear combination
`r₁ * π + r₂ * e^π` (which itself forces `Transcendental ℚ (^3 π)`), or at least one of the **five**
exponentials `π^π`, `π^(e^π)`, `e^(π * ^3 π)`, `e^(π^2)`, `e^(π * e^π)` is transcendental over `ℚ`
(notice `Transcendental ℚ (^3 π)` is NOT in the 5-exponential disjunct, so `t1_3` cannot make it vacuous!). -/
theorem nesterenko_and_tet4_int_five_exp_or_rat_linComb
    (hNest : NesterenkoTriplePi) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (∃ r₁ r₂ : ℚ, (r₁ ≠ 0 ∨ r₂ ≠ 0) ∧
      PiTower.tetration Real.pi 3 = (r₁ : ℝ) * Real.pi + (r₂ : ℝ) * Real.exp Real.pi) ∨
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi * PiTower.tetration Real.pi 3)) ∨
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.exp (Real.pi * Real.exp Real.pi)) := by
  set w3 := PiTower.tetration Real.pi 3
  have hx_pi_epi : LinearIndependent ℚ ![Real.pi, Real.exp Real.pi] := by
    let ι : Fin 2 → Fin 3 := ![0, 2]
    have hι : Function.Injective ι := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
    have hcomp :=
      (PiTower.DisjunctiveAndNesterenkoTowers.nesterenko_implies_linIndep_pi_pi_sq_exp_pi hNest).comp
        ι hι
    have heq : (![Real.pi, Real.pi ^ 2, Real.exp Real.pi] ∘ ι) = ![Real.pi, Real.exp Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  by_cases hy : LinearIndependent ℚ ![w3, Real.pi, Real.exp Real.pi]
  · right
    have hx := PiTower.DisjunctiveAndNesterenkoTowers.nesterenko_implies_linIndep_log_pi_pi hNest
    have hN_alg : IsAlgebraic ℚ (N : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))
    obtain ⟨i, j, htrans⟩ := PiTower.DisjunctiveAndNesterenkoTowers.six_exponentials_real hx hy
    fin_cases i <;> fin_cases j
    · -- `(0, 0) = exp (log π * w3) = ^4 π = N ∈ ℤ`
      change Transcendental ℚ (Real.exp (Real.log Real.pi * w3)) at htrans
      rw [← Real.rpow_def_of_pos Real.pi_pos, show Real.pi ^ w3 = PiTower.tetration Real.pi 4 from rfl,
        hN] at htrans
      exact False.elim (htrans hN_alg)
    · left
      change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.pi)) at htrans
      rwa [← Real.rpow_def_of_pos Real.pi_pos] at htrans
    · right; left
      change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.exp Real.pi)) at htrans
      rwa [← Real.rpow_def_of_pos Real.pi_pos] at htrans
    · right; right; left
      exact htrans
    · right; right; right; left
      change Transcendental ℚ (Real.exp (Real.pi * Real.pi)) at htrans
      have harg : Real.pi * Real.pi = Real.pi ^ 2 := by ring
      rwa [harg] at htrans
    · right; right; right; right
      exact htrans
  · left
    rw [Fintype.not_linearIndependent_iff] at hy
    obtain ⟨g, hg, idx, hidx⟩ := hy
    have hsum : (g 0 : ℝ) * w3 + (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.exp Real.pi = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hg0_ne : g 0 ≠ 0 := by
      intro hg0
      have h12 : (g 1 : ℝ) * Real.pi + (g 2 : ℝ) * Real.exp Real.pi = 0 := by
        rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum; exact hsum
      have hdep := Fintype.linearIndependent_iff.mp hx_pi_epi ![g 1, g 2] (by
        simpa [Fin.sum_univ_two, Rat.smul_def] using h12)
      have hg1 : g 1 = 0 := hdep 0
      have hg2 : g 2 = 0 := hdep 1
      fin_cases idx
      · exact hidx hg0
      · exact hidx hg1
      · exact hidx hg2
    have hg0_R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg0_ne
    let r₁ : ℚ := -(g 1 / g 0)
    let r₂ : ℚ := -(g 2 / g 0)
    have hw3_eq : w3 = (r₁ : ℝ) * Real.pi + (r₂ : ℝ) * Real.exp Real.pi := by
      dsimp only [r₁, r₂]; push_cast; field_simp [hg0_R]; linarith
    have hnot_both : r₁ ≠ 0 ∨ r₂ ≠ 0 := by
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      rcases hboth with ⟨hr1, hr2⟩
      rw [hr1, hr2] at hw3_eq
      simp only [Rat.cast_zero, zero_mul, add_zero] at hw3_eq
      exact (PiTower.tetration_pi_pos 3).ne' hw3_eq
    exact ⟨r₁, r₂, hnot_both, hw3_eq⟩

/-- **Nesterenko + `FourExponentialsConjecture` + `hN` Three-Exponential Collapse:**
Evaluating `FourExponentialsConjecture` on `![log π, π] × ![^3 π, π]` collapses `(0, 0) = N ∈ ℤ`!
Hence either `^3 π = q * π` for some rational `q > 0` (which forces BOTH `Transcendental ℚ (^3 π)`
and `IsAlgebraic ℚ (π^π)` with `(π^π)^(q.num) = N^(q.den)`), OR at least one of the **three**
numbers `π^π`, `e^(π * ^3 π)`, `e^(π^2)` is transcendental over `ℚ`. -/
theorem nesterenko_and_fourExp_and_tet4_int_three_exp_or_rat_pi
    (hNest : NesterenkoTriplePi) (h4E : PiTower.FourExponentialsConjecture) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    (∃ q : ℚ, 0 < q ∧ PiTower.tetration Real.pi 3 = (q : ℝ) * Real.pi ∧
      Transcendental ℚ (PiTower.tetration Real.pi 3) ∧ IsAlgebraic ℚ (Real.pi ^ Real.pi)) ∨
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi * PiTower.tetration Real.pi 3)) ∨
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) := by
  set w3 := PiTower.tetration Real.pi 3
  by_cases hrat : ∃ q : ℚ, w3 = (q : ℝ) * Real.pi
  · left
    rcases hrat with ⟨q, hq⟩
    have hw3_pos : 0 < w3 := PiTower.tetration_pi_pos 3
    have hq_R_pos : (0 : ℝ) < (q : ℝ) :=
      pos_of_mul_pos_left (hq ▸ hw3_pos) Real.pi_pos.le
    have hq_pos : 0 < q := Rat.cast_pos.mp hq_R_pos
    have hq_ne : (q : ℝ) ≠ 0 := hq_R_pos.ne'
    have htr3 : Transcendental ℚ w3 := by
      intro halg3
      apply PiTower.transcendental_pi
      have hpi_eq : Real.pi = w3 * (q : ℝ)⁻¹ := by rw [hq]; field_simp [hq_ne]
      rw [hpi_eq]
      have hq_alg : IsAlgebraic ℚ (q : ℝ) := by
        simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)
      exact halg3.mul hq_alg.inv
    have halg_pipi : IsAlgebraic ℚ (Real.pi ^ Real.pi) := by
      have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
      let a : ℕ := q.num.toNat
      let b : ℕ := q.den
      have ha_pos : 0 < a := by omega
      have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hq_cast : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
        rw [Rat.cast_def]
        have : (q.num : ℝ) = (a : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
        rw [this]
      have hpow_eq : (Real.pi ^ Real.pi) ^ a = ((N ^ b : ℤ) : ℝ) := by
        rw [← Real.rpow_natCast (Real.pi ^ Real.pi) a, ← Real.rpow_mul Real.pi_pos.le]
        have heq_exp : Real.pi * (a : ℝ) = (b : ℝ) * w3 := by
          rw [hq, hq_cast]; field_simp [hb_ne]
        rw [heq_exp, mul_comm (b : ℝ), Real.rpow_mul Real.pi_pos.le,
          show Real.pi ^ w3 = PiTower.tetration Real.pi 4 from rfl, hN, Real.rpow_natCast,
          Int.cast_pow]
      refine IsAlgebraic.of_pow ha_pos ?_
      rw [hpow_eq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) ((N ^ b : ℤ) : ℚ))
    exact ⟨q, hq_pos, hq, htr3, halg_pipi⟩
  · right
    have hx_R := PiTower.DisjunctiveAndNesterenkoTowers.nesterenko_implies_linIndep_log_pi_pi hNest
    let x : Fin 2 → ℂ := ![((Real.log Real.pi : ℝ) : ℂ), (Real.pi : ℂ)]
    let y : Fin 2 → ℂ := ![((w3 : ℝ) : ℂ), (Real.pi : ℂ)]
    have hx : LinearIndependent ℚ x := by
      rw [Fintype.linearIndependent_iff] at hx_R ⊢
      intro g hg
      apply hx_R g
      have hC : (((g 0 : ℝ) * Real.log Real.pi + (g 1 : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
        simpa [x, Fin.sum_univ_two, Rat.smul_def] using hg
      simpa [Fin.sum_univ_two, Rat.smul_def] using Complex.ofReal_eq_zero.mp hC
    have hy : LinearIndependent ℚ y := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hC : (((g 0 : ℝ) * w3 + (g 1 : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
        simpa [y, Fin.sum_univ_two, Rat.smul_def] using hg
      have hsum := Complex.ofReal_eq_zero.mp hC
      have hg0 : g 0 = 0 := by
        by_contra hg0_ne
        have hg0_R : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg0_ne
        apply hrat
        refine ⟨-(g 1 / g 0), ?_⟩
        push_cast; field_simp [hg0_R]; linarith
      have hg1 : g 1 = 0 := by
        rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
        exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right Real.pi_ne_zero)
      intro i; fin_cases i
      · exact hg0
      · exact hg1
    have hN_alg_C : IsAlgebraic ℚ ((N : ℝ) : ℂ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (N : ℚ))
    obtain ⟨i, j, htrans⟩ := h4E x y hx hy
    fin_cases i <;> fin_cases j
    · change Transcendental ℚ
        (Complex.exp (((Real.log Real.pi : ℝ) : ℂ) * ((w3 : ℝ) : ℂ))) at htrans
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos,
        show Real.pi ^ w3 = PiTower.tetration Real.pi 4 from rfl, hN] at htrans
      exact False.elim (htrans hN_alg_C)
    · left
      change Transcendental ℚ
        (Complex.exp (((Real.log Real.pi : ℝ) : ℂ) * (Real.pi : ℂ))) at htrans
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos] at htrans
      exact PiTower.transcendental_real_of_ofReal htrans
    · right; left
      change Transcendental ℚ (Complex.exp ((Real.pi : ℂ) * ((w3 : ℝ) : ℂ))) at htrans
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp] at htrans
      exact PiTower.transcendental_real_of_ofReal htrans
    · right; right
      change Transcendental ℚ (Complex.exp ((Real.pi : ℂ) * (Real.pi : ℂ))) at htrans
      have harg : (Real.pi : ℂ) * (Real.pi : ℂ) = ((Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp] at htrans
      exact PiTower.transcendental_real_of_ofReal htrans

/-- **Part 1 of Lock-1 / Field-Rank Explanation (`nesterenko_field_collapse_under_tet4_int`):**
Over `ℝ`, under `NesterenkoTriplePi` and `^4 π = N`, adjoining `^4 π` to the Nesterenko field
`ℚ(π, e^π, Γ(1/4))` leaves the field identical with exact transcendence degree `3 < 4`
(zero rank excess to force a contradiction). -/
theorem nesterenko_field_collapse_under_tet4_int
    (hNest : NesterenkoTriplePi) {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    IntermediateField.adjoin ℚ
        ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), PiTower.tetration Real.pi 4} : Set ℝ) =
      IntermediateField.adjoin ℚ ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)} : Set ℝ) ∧
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ
          ({Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4), PiTower.tetration Real.pi 4} : Set ℝ)) =
      ((3 : ℕ) : Cardinal) := by
  have heq := PiTower.nesterenko_field_unchanged_of_tet4_int hN
  refine ⟨heq, ?_⟩
  rw [heq]
  exact PiTower.trdeg_nesterenkoField_eq_three_of_nesterenko hNest

/-- Helper over an arbitrary characteristic-zero field `K`: if `#(Fin m) ≤ trdeg_ℚ ℚ(range f)`,
then `f : Fin m → K` is algebraically independent over `ℚ`. -/
private theorem algIndep_of_card_le_trdeg_adjoin_field {K : Type} [Field K] [CharZero K]
    {m : ℕ} (f : Fin m → K)
    (hle : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f))) :
    AlgebraicIndependent ℚ f := by
  let L := IntermediateField.adjoin ℚ (Set.range f)
  let fL : Fin m → L := fun i => ⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin ℚ (Set.range fL) : IntermediateField ℚ L) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : L ≤ (IntermediateField.adjoin ℚ (Set.range fL)).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fL i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : L) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fL)) L := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin ℚ (Set.range fL) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fL)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range fL)) (A := L) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fL)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ (Set.range fL)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle' : #(Fin m) ≤ Algebra.trdeg ℚ L := by simpa using hle
  have hbasis : IsTranscendenceBasis ℚ fL :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ fL hle'
  exact hbasis.1.map' (f := L.val) L.val.injective

/-- Helper over an arbitrary characteristic-zero field `K`: adjoining `i_K` with `i_K ^ 2 = -1`
does not increase transcendence degree over `ℚ`. -/
private theorem trdeg_adjoin_insert_sq_neg_one_le {K : Type} [Field K] [CharZero K]
    {i_K : K} (hi : i_K ^ (2 : ℕ) = -1) (s : Set K) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert i_K s)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let F := IntermediateField.adjoin ℚ s
  let L := IntermediateField.adjoin ℚ (insert i_K s)
  have hFL : F ≤ L := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert i_K s)
  let ι : F →ₐ[ℚ] L := IntermediateField.inclusion hFL
  let _ : Algebra F L := ι.toAlgebra
  have _ : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FaithfulSMul F L := (faithfulSMul_iff_algebraMap_injective F L).mpr
    (IntermediateField.inclusion_injective hFL)
  have htr_add := trdeg_add_eq (A := L) ℚ F
  have halg_FL : Algebra.IsAlgebraic F L := by
    have hi_mem : i_K ∈ L := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert i_K s)
    have hi_alg : IsAlgebraic F (⟨i_K, hi_mem⟩ : L) := by
      refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (fun p : Polynomial F => p.eval 0) h0
        simp at this
      · apply Subtype.ext
        simp [hi]
    have hsub : L ≤ ((IntermediateField.adjoin F {(⟨i_K, hi_mem⟩ : L)}).restrictScalars ℚ).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rcases hy with hy_eq | hys
      · subst hy_eq
        exact ⟨⟨y, hi_mem⟩, IntermediateField.subset_adjoin F _ (Set.mem_singleton _), rfl⟩
      · refine ⟨ι ⟨y, IntermediateField.subset_adjoin ℚ s hys⟩, ?_, rfl⟩
        exact IntermediateField.algebraMap_mem _ (⟨y, IntermediateField.subset_adjoin ℚ s hys⟩ : F)
    have htop : IntermediateField.adjoin F {(⟨i_K, hi_mem⟩ : L)} = ⊤ := by
      ext ⟨y, hy⟩
      simp only [IntermediateField.mem_top, iff_true]
      obtain ⟨z, hz, hzy⟩ := hsub hy
      have : z = ⟨y, hy⟩ := Subtype.ext hzy
      rwa [← this]
    have halg_adj : Algebra.IsAlgebraic F (IntermediateField.adjoin F {(⟨i_K, hi_mem⟩ : L)}) :=
      IntermediateField.isAlgebraic_adjoin_simple hi_alg.isIntegral
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin F {(⟨i_K, hi_mem⟩ : L)} := by rw [htop]; trivial
    rcases halg_adj.isAlgebraic ⟨x, hx⟩ with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin F {(⟨i_K, hi_mem⟩ : L)})) ⟨x, hx⟩ p
    simpa [hpeval] using hmap
  have htr_zero : Algebra.trdeg F L = 0 := trdeg_eq_zero
  rw [htr_zero, add_zero] at htr_add
  exact htr_add.symm.le

/-- **Part 2 of Lock-1 Barrier Proof (`nesterenko_alone_insufficient_in_lock1`):**
For every integer `N ≥ 2`, the cyclic-kernel Lock-1 exponential field `(K, E)` from
`MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel`
simultaneously satisfies:
- `^4 π_K = N` (`E(ℓ) = π_K`, `E(π_K * ℓ) = w₂`, `E(w₂ * ℓ) = w₃`, `E(w₃ * ℓ) = N`) with
  `ker E = 2 i_K π_K ℤ`;
- `Strong4EFull + Strong4E + 4E + 5E + 6E + LW + AIL` and 4-tuple zero-defect Schanuel; AND
- **An explicit Nesterenko triple `AlgebraicIndependent ℚ ![π_K, E(π_K), γ_K]`** (taking
  `γ_K = E(E(π_K))`), derived from `n = 2` and `n = 3` zero-defect Schanuel inside `(K, E)`!

Thus `NesterenkoTriplePi` (+ `Strong4E` + `4E` + `5E` + `6E` + `4`-tuple Schanuel) is provably
consistent with `^4 π_K = N` in cyclic-kernel exponential fields. -/
theorem nesterenko_alone_insufficient_in_lock1 :
    ∀ N : ℤ, 2 ≤ N →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ γ_K : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      PiTower.MoonshotFourExpAndTowerReductions.SatisfiesStrongFourExpFull K E ∧
      PiTower.FrozenRound4.SatisfiesFourExp K E ∧
      PiTower.FrozenRound4.SatisfiesSixExp K E ∧
      AlgebraicIndependent ℚ ![π_K, ((E π_K : Kˣ) : K), γ_K] := by
  intro N hN
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hsurj, hi, hπ, hEiπ,
    hEℓ, hE2, hE3, hE4, hker, hS4F, _, h4, _, h6, _, _, _, _, _, hUp4⟩ :=
    PiTower.MoonshotFourExpAndTowerReductions.lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel
      N hN
  let eπ : K := ((E π_K : Kˣ) : K)
  let γ_K : K := ((E eπ : Kˣ) : K)
  have hπ_ne : π_K ≠ 0 := by rintro rfl; exact hπ isAlgebraic_zero
  -- Step A: `n = 2 ≤ 4` zero-defect Schanuel on `![i_K * π_K, π_K]` gives `AlgebraicIndependent ℚ ![π_K, eπ]`.
  let lam2 : Fin 2 → K := ![i_K * π_K, π_K]
  have hli2 : LinearIndependent ℚ lam2 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ((g 0 : K) * i_K + (g 1 : K)) * π_K = 0 := by
      have h1 : (g 0 : K) * (i_K * π_K) + (g 1 : K) * π_K = 0 := by
        simpa [lam2, Fin.sum_univ_two, Rat.smul_def] using hg
      linear_combination h1
    have hgi : (g 0 : K) * i_K = -(g 1 : K) := by
      have := (mul_eq_zero.mp hsum).resolve_right hπ_ne
      linear_combination this
    have hsq_K : (((g 0) ^ 2 + (g 1) ^ 2 : ℚ) : K) = 0 := by
      have hsq := congrArg (fun z : K => z ^ (2 : ℕ)) hgi
      have hi2 : ((g 0 : K) * i_K) ^ (2 : ℕ) = -((g 0 : K) ^ (2 : ℕ)) := by
        calc ((g 0 : K) * i_K) ^ (2 : ℕ) = (g 0 : K) ^ (2 : ℕ) * (i_K ^ (2 : ℕ)) := by ring
          _ = (g 0 : K) ^ (2 : ℕ) * (-1) := by rw [hi]
          _ = -((g 0 : K) ^ (2 : ℕ)) := by ring
      rw [hi2] at hsq
      push_cast
      linear_combination -hsq
    have hsq_Q : (g 0) ^ 2 + (g 1) ^ 2 = 0 := Rat.cast_eq_zero.mp hsq_K
    have hg0 : g 0 = 0 := by nlinarith
    have hg1 : g 1 = 0 := by nlinarith
    intro j; fin_cases j
    · exact hg0
    · exact hg1
  have hind2 : AlgebraicIndependent ℚ ![π_K, eπ] := by
    have htr2 := hUp4 2 (by decide) lam2 hli2
    let f2 : Fin 2 → K := ![π_K, eπ]
    let L2 := IntermediateField.adjoin ℚ (insert i_K (Set.range f2))
    have hi_L2 : i_K ∈ L2 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hπ_L2 : π_K ∈ L2 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have heπ_L2 : eπ ∈ L2 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    have hsub2 :
        IntermediateField.adjoin ℚ
            (Set.range lam2 ∪ Set.range (fun i => ((E (lam2 i) : Kˣ) : K))) ≤ L2 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact L2.mul_mem hi_L2 hπ_L2
        · exact hπ_L2
      · fin_cases i
        · change ((E (i_K * π_K) : Kˣ) : K) ∈ L2
          rw [hEiπ]; exact L2.neg_mem L2.one_mem
        · exact heπ_L2
    have hmono2 :
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam2 ∪ Set.range (fun i => ((E (lam2 i) : Kˣ) : K)))) ≤
          Algebra.trdeg ℚ L2 :=
      trdeg_le_of_injective (IntermediateField.inclusion hsub2) (IntermediateField.inclusion_injective _)
    exact algIndep_of_card_le_trdeg_adjoin_field f2
      (htr2.trans (hmono2.trans (trdeg_adjoin_insert_sq_neg_one_le hi _)))
  -- Step B: `n = 3 ≤ 4` zero-defect Schanuel on `![i_K * π_K, π_K, eπ]` gives `AlgebraicIndependent ℚ ![π_K, eπ, γ_K]`.
  let lam3 : Fin 3 → K := ![i_K * π_K, π_K, eπ]
  have hli3 : LinearIndependent ℚ lam3 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : K) * (i_K * π_K) + (g 1 : K) * π_K + (g 2 : K) * eπ = 0 := by
      simpa [lam3, Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have hiso : (g 0 : K) * (i_K * π_K) = -((g 1 : K) * π_K + (g 2 : K) * eπ) := by
      linear_combination hsum
    have hquad : (((g 0) ^ 2 + (g 1) ^ 2 : ℚ) : K) * π_K ^ 2 +
        ((2 * g 1 * g 2 : ℚ) : K) * π_K * eπ + (((g 2) ^ 2 : ℚ) : K) * eπ ^ 2 = 0 := by
      have hsq := congrArg (fun z : K => z ^ (2 : ℕ)) hiso
      have hlhs : ((g 0 : K) * (i_K * π_K)) ^ (2 : ℕ) = -((g 0 : K) ^ 2 * π_K ^ 2) := by
        calc ((g 0 : K) * (i_K * π_K)) ^ (2 : ℕ)
            = (g 0 : K) ^ 2 * π_K ^ 2 * (i_K ^ (2 : ℕ)) := by ring
          _ = (g 0 : K) ^ 2 * π_K ^ 2 * (-1) := by rw [hi]
          _ = -((g 0 : K) ^ 2 * π_K ^ 2) := by ring
      rw [hlhs] at hsq
      push_cast
      linear_combination -hsq
    let Q : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.monomial (Finsupp.single 0 2) ((g 0) ^ 2 + (g 1) ^ 2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 * g 1 * g 2) +
      MvPolynomial.monomial (Finsupp.single 1 2) ((g 2) ^ 2)
    have hQ_eval : MvPolynomial.aeval ![π_K, eπ] Q = 0 := by
      simp only [Q, map_add, MvPolynomial.aeval_monomial,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index, pow_zero, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        eq_ratCast]
      push_cast at hquad ⊢
      linear_combination hquad
    have hQ_zero : Q = 0 := (algebraicIndependent_iff.mp hind2) Q hQ_eval
    have hs1 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    have hs2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 2 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    have hs3 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 2 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
    have hg2_sq : (g 2) ^ 2 = 0 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ => p.coeff (Finsupp.single 1 2)) hQ_zero
      simpa [Q, MvPolynomial.coeff_monomial, hs1, hs2] using hc
    have hg01_sq : (g 0) ^ 2 + (g 1) ^ 2 = 0 := by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ => p.coeff (Finsupp.single 0 2)) hQ_zero
      simpa [Q, MvPolynomial.coeff_monomial, hs1.symm, hs3] using hc
    have hg0 : g 0 = 0 := by nlinarith
    have hg1 : g 1 = 0 := by nlinarith
    have hg2 : g 2 = 0 := by nlinarith
    intro j; fin_cases j
    · exact hg0
    · exact hg1
    · exact hg2
  have hind3 : AlgebraicIndependent ℚ ![π_K, eπ, γ_K] := by
    have htr3 := hUp4 3 (by decide) lam3 hli3
    let f3 : Fin 3 → K := ![π_K, eπ, γ_K]
    let L3 := IntermediateField.adjoin ℚ (insert i_K (Set.range f3))
    have hi_L3 : i_K ∈ L3 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hπ_L3 : π_K ∈ L3 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    have heπ_L3 : eπ ∈ L3 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
    have hγ_L3 : γ_K ∈ L3 := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
    have hsub3 :
        IntermediateField.adjoin ℚ
            (Set.range lam3 ∪ Set.range (fun i => ((E (lam3 i) : Kˣ) : K))) ≤ L3 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · fin_cases i
        · exact L3.mul_mem hi_L3 hπ_L3
        · exact hπ_L3
        · exact heπ_L3
      · fin_cases i
        · change ((E (i_K * π_K) : Kˣ) : K) ∈ L3
          rw [hEiπ]; exact L3.neg_mem L3.one_mem
        · exact heπ_L3
        · exact hγ_L3
    have hmono3 :
        Algebra.trdeg ℚ
            (IntermediateField.adjoin ℚ
              (Set.range lam3 ∪ Set.range (fun i => ((E (lam3 i) : Kˣ) : K)))) ≤
          Algebra.trdeg ℚ L3 :=
      trdeg_le_of_injective (IntermediateField.inclusion hsub3) (IntermediateField.inclusion_injective _)
    exact algIndep_of_card_le_trdeg_adjoin_field f3
      (htr3.trans (hmono3.trans (trdeg_adjoin_insert_sq_neg_one_le hi _)))
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, γ_K, h0, hadd, hsurj, hi, hπ, hEiπ,
    hEℓ, hE2, hE3, hE4, hker, hS4F, h4, h6, hind3⟩

/-! ## Section 5: `O3` Negative Controls (`b = 2, N = 65536` and Fake-`π` Quadratic Super-Root) -/

/-- **`O3` True-Negative Tower Evaluation (`b = 2, N = 65536`):**
`^1 2 = 2`, `^2 2 = 4`, `^3 2 = 16`, and `^4 2 = 65536`. -/
theorem o3_base2_tetration_values :
    PiTower.tetration (2 : ℝ) 1 = 2 ∧
    PiTower.tetration (2 : ℝ) 2 = 4 ∧
    PiTower.tetration (2 : ℝ) 3 = 16 ∧
    PiTower.tetration (2 : ℝ) 4 = 65536 := by
  norm_num [PiTower.tetration_one, PiTower.tetration_two, PiTower.tetration_three,
    PiTower.tetration_four]

/-- **`O3` Failure of `Irrational (^3 b)` at `b = 2, N = 65536`:**
`^3 2 = 16` is rational, so `Irrational (^3 b)` fails without `Transcendental ℚ b`. -/
theorem o3_base2_tet3_not_irrational :
    ¬ Irrational (PiTower.tetration (2 : ℝ) 3) := by
  intro h
  exact h ⟨16, by norm_num [PiTower.tetration_three]⟩

/-- **`O3` Failure of Logarithm `ℚ`-Linear Independence at `b = 2, N = 65536`:**
`![log 2, log 65536]` fails `LinearIndependent ℚ` because `16 * log 2 - log 65536 = 0`. -/
theorem o3_base2_logs_not_linIndep :
    ¬ LinearIndependent ℚ ![Real.log (2 : ℝ), Real.log (65536 : ℝ)] := by
  intro hli
  have hlog : Real.log (65536 : ℝ) = 16 * Real.log (2 : ℝ) := by
    have hpow : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have h0 := Fintype.linearIndependent_iff.mp hli ![16, -1] (by
    simp only [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one, hlog]
    push_cast
    ring) 1
  norm_num at h0

/-- **`O3` Failure of Power-Grid `ℚ`-Linear Independence at `b = 2, N = 65536`:**
`![1, ^3 2, (^3 2)^2] = ![1, 16, 256]` fails `LinearIndependent ℚ`. -/
theorem o3_base2_powers_not_linIndep :
    ¬ LinearIndependent ℚ
      ![(1 : ℝ), PiTower.tetration (2 : ℝ) 3, PiTower.tetration (2 : ℝ) 3 ^ 2] := by
  intro hli
  have h0 := Fintype.linearIndependent_iff.mp hli ![16, -1, 0] (by
    norm_num [Fin.sum_univ_three, Rat.smul_def, PiTower.tetration_three]) 1
  norm_num at h0

/-- **`O3` Failure of 3-Tuple Schanuel Exponent Independence at `b = 2, N = 65536`:**
`![I * 2, log 2, (^3 2) * log 2]` fails `LinearIndependent ℚ`. -/
theorem o3_base2_schanuel_triple_not_linIndep :
    ¬ LinearIndependent ℚ
      ![Complex.I * (2 : ℂ), ((Real.log (2 : ℝ) : ℝ) : ℂ),
        ((PiTower.tetration (2 : ℝ) 3 * Real.log (2 : ℝ) : ℝ) : ℂ)] := by
  intro hli
  have ht3 : PiTower.tetration (2 : ℝ) 3 = 16 := o3_base2_tetration_values.2.2.1
  have h0 := Fintype.linearIndependent_iff.mp hli ![0, 16, -1] (by
    simp only [Fin.sum_univ_three, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ht3]
    push_cast
    ring) 2
  norm_num at h0

/-- **`O3` Conclusion-Level Negative Control at `b = 2, N = 65536`:**
Every exponential in our unconditional 3-value disjunctions (`65536 ^ (^3 2)`, `65536 ^ ((^3 2)^2)`,
`65536 ^ ((^3 2)^3)`, `65536 ^ (^2 2)`, and `2 ^ (1 / ^3 2)`) is algebraic over `ℚ` (not
transcendental), proving `Transcendental ℚ b` (true for `π`, false for `2`) is necessary. -/
theorem o3_base2_conclusions_all_algebraic :
    IsAlgebraic ℚ ((65536 : ℝ) ^ PiTower.tetration (2 : ℝ) 3) ∧
    IsAlgebraic ℚ ((65536 : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 2)) ∧
    IsAlgebraic ℚ ((65536 : ℝ) ^ (PiTower.tetration (2 : ℝ) 3 ^ 3)) ∧
    IsAlgebraic ℚ ((65536 : ℝ) ^ PiTower.tetration (2 : ℝ) 2) ∧
    IsAlgebraic ℚ ((2 : ℝ) ^ (1 / PiTower.tetration (2 : ℝ) 3)) := by
  have ht2 : PiTower.tetration (2 : ℝ) 2 = ((4 : ℕ) : ℝ) := by
    norm_num [PiTower.tetration_two]
  have ht3 : PiTower.tetration (2 : ℝ) 3 = ((16 : ℕ) : ℝ) := by
    norm_num [PiTower.tetration_three]
  have ht3_2 : PiTower.tetration (2 : ℝ) 3 ^ 2 = ((256 : ℕ) : ℝ) := by
    rw [ht3]; norm_num
  have ht3_3 : PiTower.tetration (2 : ℝ) 3 ^ 3 = ((4096 : ℕ) : ℝ) := by
    rw [ht3]; norm_num
  have h65536 : IsAlgebraic ℚ (65536 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (65536 : ℚ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ht3, Real.rpow_natCast]; exact h65536.pow 16
  · rw [ht3_2, Real.rpow_natCast]; exact h65536.pow 256
  · rw [ht3_3, Real.rpow_natCast]; exact h65536.pow 4096
  · rw [ht2, Real.rpow_natCast]; exact h65536.pow 4
  · rw [ht3]
    refine IsAlgebraic.of_pow (n := 16) (by decide) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / ((16 : ℕ) : ℝ))) 16,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

/-- **`O3` Necessity of `Irrational ((^3 π)^2)` in the Reciprocal Six-Exponentials Theorem:**
For the transcendental fake-`π` base `b = 2 ^ (1 / √2)` and irrational exponent `w = √2`, we have
`Transcendental ℚ b`, `Irrational w`, and `b ^ w = 2 ∈ ℤ`, yet `w ^ 2 = 2 ∈ ℚ` (`¬ Irrational (w^2)`)
causes `![log 2, (1 / w) * log b]` to lose `ℚ`-linear independence (`(1 / w) * log b = (1/2) * log 2`)
and makes all three numbers `b ^ (1 / w) = √2`, `2 ^ (w ^ 2) = 4`, `2 ^ (w ^ 4) = 16` algebraic! -/
theorem o3_fake_pi_quadratic_exponent_necessity :
    let b : ℝ := (2 : ℝ) ^ (1 / Real.sqrt 2)
    let w : ℝ := Real.sqrt 2
    Transcendental ℚ b ∧ Irrational w ∧ b ^ w = (2 : ℝ) ∧
      ¬ Irrational (w ^ 2) ∧
      ¬ LinearIndependent ℚ ![Real.log (2 : ℝ), (1 / w) * Real.log b] ∧
      IsAlgebraic ℚ (b ^ (1 / w)) ∧
      IsAlgebraic ℚ ((2 : ℝ) ^ (w ^ 2)) ∧
      IsAlgebraic ℚ ((2 : ℝ) ^ (w ^ 4)) := by
  dsimp only
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_alg : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2,
      Polynomial.X_pow_sub_C_ne_zero (by norm_num) 2, ?_⟩
    simp [hsqrt2_sq]
  have hinv_irr : Irrational (1 / Real.sqrt 2) := by
    rintro ⟨q, hq⟩
    have hq_ne : (q : ℝ) ≠ 0 := by rw [hq]; exact one_div_ne_zero hsqrt2_ne
    apply irrational_sqrt_two
    refine ⟨q⁻¹, ?_⟩
    push_cast
    have hmul : (q : ℝ) * Real.sqrt 2 = 1 := by rw [hq, one_div_mul_cancel hsqrt2_ne]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hb_tr : Transcendental ℚ ((2 : ℝ) ^ (1 / Real.sqrt 2)) :=
    PiTower.gelfond_schneider_real (2 : ℝ) (1 / Real.sqrt 2)
      (by norm_num) (by norm_num)
      (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
      (isAlgebraic_one.mul hsqrt2_alg.inv) hinv_irr
  have hbw : ((2 : ℝ) ^ (1 / Real.sqrt 2)) ^ Real.sqrt 2 = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hsqrt2_ne, Real.rpow_one]
  have hw2_not_irr : ¬ Irrational (Real.sqrt 2 ^ 2) := by
    intro h
    exact h ⟨2, by rw [hsqrt2_sq]; norm_num⟩
  have hdep : ¬ LinearIndependent ℚ
      ![Real.log (2 : ℝ), (1 / Real.sqrt 2) * Real.log ((2 : ℝ) ^ (1 / Real.sqrt 2))] := by
    intro hli
    have hlogb : Real.log ((2 : ℝ) ^ (1 / Real.sqrt 2)) = (1 / Real.sqrt 2) * Real.log (2 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, mul_comm]
    have hrel : (1 / Real.sqrt 2) * Real.log ((2 : ℝ) ^ (1 / Real.sqrt 2)) =
        (1 / 2 : ℝ) * Real.log (2 : ℝ) := by
      rw [hlogb]
      have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        field_simp [hsqrt2_ne]
        exact hsqrt2_sq.symm
      linear_combination Real.log (2 : ℝ) * this
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, -2] (by
      simp only [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one, hrel]
      push_cast; ring) 0
    norm_num at h0
  have hb_inv_alg : IsAlgebraic ℚ (((2 : ℝ) ^ (1 / Real.sqrt 2)) ^ (1 / Real.sqrt 2)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have heq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      field_simp [hsqrt2_ne]; exact hsqrt2_sq.symm
    rw [heq, ← Real.sqrt_eq_rpow]
    exact hsqrt2_alg
  have h2w2 : IsAlgebraic ℚ ((2 : ℝ) ^ (Real.sqrt 2 ^ 2)) := by
    rw [hsqrt2_sq]
    norm_num
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (4 : ℚ))
  have h2w4 : IsAlgebraic ℚ ((2 : ℝ) ^ (Real.sqrt 2 ^ 4)) := by
    have hw4 : Real.sqrt 2 ^ 4 = (4 : ℝ) := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hsqrt2_sq]; norm_num
    rw [hw4]
    norm_num
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (16 : ℚ))
  exact ⟨hb_tr, irrational_sqrt_two, hbw, hw2_not_irr, hdep, hb_inv_alg, h2w2, h2w4⟩

end PiTower.Staging.W3A3Tet4IntConsequences
