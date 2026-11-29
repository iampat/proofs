import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.ConsecutiveExclusion
import PiTower.Verified.SixExponentials
import PiTower.Verified.NesterenkoModular

/-!
# Unconditional & Nesterenko-Powered Power-Tower Transcendence Theorems
(`PiTower.Verified.DisjunctiveAndNesterenkoTowers`)

Proves brand-new unconditional and Nesterenko-powered power-tower transcendence results by
combining Lang–Ramachandra's Six Exponentials Theorem (`PiTower.SixExponentials.t1_4a`),
unconditional transcendence of `π` (`PiTower.transcendental_pi`), consecutive rational-tower
exclusion (`PiTower.tetration_pi_succ_transcendental_of_rat`), Gelfond–Schneider transcendence
of `e ^ π` (`PiTower.transcendental_exp_pi`), and Nesterenko's 1996 modular independence
statement (`PiTower.NesterenkoTheoremProp`):

1. **100% Unconditional Five-Value Pure `π`-Tower Transcendence (`five_value_pi_tower_transcendence`):**
   At least one of `^2 π`, `^3 π`, `π ^ (π ^ 2)`, `π ^ (π * ^2 π) = π ^ (π ^ (π + 1))`,
   `π ^ ((^2 π) ^ 2) = π ^ (π ^ (2 * π))` is transcendental over `ℚ`.
   In fact (`four_value_pi_tower_transcendence_of_alg_tet2`), whenever `^2 π` is algebraic over `ℚ`,
   at least one of the remaining four values is transcendental over `ℚ`.
2. **100% Unconditional Four-Value `π^(e^(kπ))` Tower Transcendence
   (`four_value_pi_exp_pi_tower_transcendence`):**
   At least one of `π ^ (e ^ π)`, `π ^ (e ^ (2 * π))`, `π ^ (e ^ (3 * π))`, `π ^ (e ^ (4 * π))`
   is transcendental over `ℚ`.
3. **Nesterenko-Powered Logarithm Independence & Pure-`π`-Base Disjunctions:**
   Under `PiTower.NesterenkoTheoremProp`:
   - `nesterenko_implies_linIndep_log_pi_log_gamma_pi`:
     `LinearIndependent ℚ ![Real.log Real.pi, Real.log (Real.Gamma (1 / 4)), Real.pi]`.
   - `nesterenko_implies_linIndep_log_pi_pi` & `nesterenko_implies_log_pi_div_pi_irrational`:
     `LinearIndependent ℚ ![Real.log Real.pi, Real.pi]` and `Irrational (Real.log Real.pi / Real.pi)`.
   - `nesterenko_implies_six_mixed_pi_epi_transcendence`:
     at least one of `{π ^ π, π ^ (π ^ 2), π ^ (e ^ π), e ^ (π ^ 2), e ^ (π ^ 3), e ^ (π * e ^ π)}`
     is transcendental over `ℚ`.
   - `nesterenko_implies_five_pure_pi_base_transcendence`:
     at least one of the five pure `π`-base values
     `{π ^ π, π ^ (e ^ π), π ^ (π * e ^ π), π ^ (e ^ (2 * π)), π ^ (e ^ (3 * π))}`
     is transcendental over `ℚ`.
   - `nesterenko_implies_six_pi_gamma_epi_transcendence`:
     at least one of
     `{π ^ π, Γ(1/4) ^ π, e ^ (π ^ 2), π ^ (e ^ π), Γ(1/4) ^ (e ^ π), e ^ (π * e ^ π)}`
     is transcendental over `ℚ`.
-/

namespace PiTower.DisjunctiveAndNesterenkoTowers

open scoped Polynomial

/-! ## Section 1: Real Six-Exponentials Bridge & Linear-Independence Helpers -/

/-- Lifting a `ℚ`-linearly independent real family along `((· : ℝ) : ℂ)` preserves
`ℚ`-linear independence. -/
private theorem linearIndependent_ofReal {n : ℕ} {v : Fin n → ℝ}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (fun i : Fin n => ((v i : ℝ) : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  apply hv g
  have hre : ((∑ i : Fin n, g i • v i : ℝ) : ℂ) = 0 := by
    simpa [Rat.smul_def] using hg
  exact Complex.ofReal_eq_zero.mp hre

/-- Scaling a `ℚ`-linearly independent real family by a nonzero real constant preserves
`ℚ`-linear independence. -/
private theorem linearIndependent_mul_right {n : ℕ} {v : Fin n → ℝ}
    (hv : LinearIndependent ℚ v) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (fun i => v i * c) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  apply hv g
  have hmul : (∑ i : Fin n, g i • v i) * c = 0 := by
    rw [Finset.sum_mul]
    simpa [Rat.smul_def, mul_assoc] using hg
  exact (mul_eq_zero.mp hmul).resolve_right hc

/-- Real-valued Six Exponentials Theorem: if `x : Fin 2 → ℝ` and `y : Fin 3 → ℝ` are each
`ℚ`-linearly independent, then at least one of the six real numbers `Real.exp (x i * y j)` is
transcendental over `ℚ`. -/
theorem six_exponentials_real {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Real.exp (x i * y j)) := by
  obtain ⟨i, j, htrans⟩ := PiTower.SixExponentials.t1_4a
    (fun i => ((x i : ℝ) : ℂ)) (fun j => ((y j : ℝ) : ℂ))
    (linearIndependent_ofReal hx) (linearIndependent_ofReal hy)
  refine ⟨i, j, PiTower.transcendental_real_of_ofReal ?_⟩
  simpa [Complex.ofReal_exp, Complex.ofReal_mul] using htrans

/-- Rewrite `Real.exp (t * Real.log b)` as `b ^ t` for positive `b : ℝ`. -/
private theorem exp_mul_log_eq_rpow {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Real.exp (t * Real.log b) = b ^ t := by
  rw [Real.rpow_def_of_pos hb, mul_comm]

/-! ## Section 2: 100% Unconditional Five-Value Pure `π`-Tower Transcendence -/

/-- If `^2 π = π ^ π` is algebraic over `ℚ` and irrational, then `1`, `π`, and `^2 π` are
`ℚ`-linearly independent. -/
theorem linIndep_one_pi_tet2_of_alg_irrational
    (halg : IsAlgebraic ℚ (tetration Real.pi 2))
    (hirr : Irrational (tetration Real.pi 2)) :
    LinearIndependent ℚ ![(1 : ℝ), Real.pi, tetration Real.pi 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (c 0 : ℝ) + (c 1 : ℝ) * Real.pi + (c 2 : ℝ) * tetration Real.pi 2 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hc
  have hc1 : c 1 = 0 := by
    by_contra hc1_ne
    have hc1_R : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
    have hpi_eq : Real.pi = -((c 0 : ℝ) + (c 2 : ℝ) * tetration Real.pi 2) * (c 1 : ℝ)⁻¹ := by
      field_simp [hc1_R]
      linarith
    have halg_c0 : IsAlgebraic ℚ (c 0 : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (c 0))
    have halg_c1 : IsAlgebraic ℚ (c 1 : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (c 1))
    have halg_c2 : IsAlgebraic ℚ (c 2 : ℝ) := by
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (c 2))
    have halg_pi : IsAlgebraic ℚ Real.pi := by
      rw [hpi_eq]
      exact ((halg_c0.add (halg_c2.mul halg)).neg).mul halg_c1.inv
    exact PiTower.transcendental_pi halg_pi
  have hsum02 : (c 0 : ℝ) + (c 2 : ℝ) * tetration Real.pi 2 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have hc2 : c 2 = 0 := by
    by_contra hc2_ne
    have hc2_R : (c 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc2_ne
    have htet2_eq : tetration Real.pi 2 = ((-(c 0 / c 2) : ℚ) : ℝ) := by
      push_cast
      field_simp [hc2_R]
      linarith
    exact hirr.ne_rat (-(c 0 / c 2)) htet2_eq
  have hc0 : c 0 = 0 := by
    rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hsum02
    exact Rat.cast_eq_zero.mp hsum02
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

/-- Sub-family corollary: if `^2 π` is algebraic and irrational, then `π` and `^2 π` are
`ℚ`-linearly independent. -/
theorem linIndep_pi_tet2_of_alg_irrational
    (halg : IsAlgebraic ℚ (tetration Real.pi 2))
    (hirr : Irrational (tetration Real.pi 2)) :
    LinearIndependent ℚ ![Real.pi, tetration Real.pi 2] := by
  have hcomp := (linIndep_one_pi_tet2_of_alg_irrational halg hirr).comp
    (Fin.succ : Fin 2 → Fin 3) (Fin.succ_injective 2)
  have heq : (![(1 : ℝ), Real.pi, tetration Real.pi 2] ∘ (Fin.succ : Fin 2 → Fin 3)) =
      ![Real.pi, tetration Real.pi 2] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- Scaled corollary: if `^2 π` is algebraic and irrational, then
`log π`, `π * log π`, and `^2 π * log π` are `ℚ`-linearly independent. -/
theorem linIndep_log_pi_scaled_of_alg_irrational
    (halg : IsAlgebraic ℚ (tetration Real.pi 2))
    (hirr : Irrational (tetration Real.pi 2)) :
    LinearIndependent ℚ
      ![Real.log Real.pi, Real.pi * Real.log Real.pi, tetration Real.pi 2 * Real.log Real.pi] := by
  have hlog_ne : Real.log Real.pi ≠ 0 := (Real.log_pos PiTower.one_lt_pi).ne'
  have hmul := linearIndependent_mul_right (linIndep_one_pi_tet2_of_alg_irrational halg hirr) hlog_ne
  have heq : (fun i : Fin 3 => ![(1 : ℝ), Real.pi, tetration Real.pi 2] i * Real.log Real.pi) =
      ![Real.log Real.pi, Real.pi * Real.log Real.pi, tetration Real.pi 2 * Real.log Real.pi] := by
    ext i
    fin_cases i <;> simp
  rwa [heq] at hmul

/-- Sharp 4-value dichotomy: if `^2 π = π ^ π` is algebraic over `ℚ`, then at least one of the
four higher pure `π`-tower values `^3 π`, `π ^ (π ^ 2)`, `π ^ (π * ^2 π)`, `π ^ ((^2 π) ^ 2)`
is transcendental over `ℚ`. -/
theorem four_value_pi_tower_transcendence_of_alg_tet2
    (halg : IsAlgebraic ℚ (tetration Real.pi 2)) :
    Transcendental ℚ (tetration Real.pi 3) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi * tetration Real.pi 2)) ∨
    Transcendental ℚ (Real.pi ^ ((tetration Real.pi 2) ^ 2)) := by
  by_cases hrat : ∃ q : ℚ, tetration Real.pi 2 = (q : ℝ)
  · rcases hrat with ⟨q, hq⟩
    left
    exact PiTower.tetration_pi_succ_transcendental_of_rat hq
  · have hirr : Irrational (tetration Real.pi 2) := by
      rintro ⟨q, hq⟩
      exact hrat ⟨q, hq.symm⟩
    have hx := linIndep_pi_tet2_of_alg_irrational halg hirr
    have hy := linIndep_log_pi_scaled_of_alg_irrational halg hirr
    obtain ⟨i, j, htrans⟩ := six_exponentials_real hx hy
    fin_cases i <;> fin_cases j
    · -- `(0, 0)`: `exp (π * log π) = π ^ π = ^2 π`, contradicting `halg`.
      change Transcendental ℚ (Real.exp (Real.pi * Real.log Real.pi)) at htrans
      rw [exp_mul_log_eq_rpow Real.pi_pos, ← tetration_two] at htrans
      exact False.elim (htrans halg)
    · -- `(0, 1)`: `exp (π * (π * log π)) = π ^ (π ^ 2)`.
      right; left
      change Transcendental ℚ (Real.exp (Real.pi * (Real.pi * Real.log Real.pi))) at htrans
      have harg : Real.pi * (Real.pi * Real.log Real.pi) = Real.pi ^ 2 * Real.log Real.pi := by ring
      rw [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
      exact htrans
    · -- `(0, 2)`: `exp (π * (^2 π * log π)) = π ^ (π * ^2 π)`.
      right; right; left
      change Transcendental ℚ
        (Real.exp (Real.pi * (tetration Real.pi 2 * Real.log Real.pi))) at htrans
      have harg : Real.pi * (tetration Real.pi 2 * Real.log Real.pi) =
          (Real.pi * tetration Real.pi 2) * Real.log Real.pi := by ring
      rw [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
      exact htrans
    · -- `(1, 0)`: `exp (^2 π * log π) = π ^ (^2 π) = ^3 π`.
      left
      change Transcendental ℚ (Real.exp (tetration Real.pi 2 * Real.log Real.pi)) at htrans
      rw [exp_mul_log_eq_rpow Real.pi_pos, ← tetration_succ] at htrans
      exact htrans
    · -- `(1, 1)`: `exp (^2 π * (π * log π)) = π ^ (π * ^2 π)` (coincides with `(0, 2)`).
      right; right; left
      change Transcendental ℚ
        (Real.exp (tetration Real.pi 2 * (Real.pi * Real.log Real.pi))) at htrans
      have harg : tetration Real.pi 2 * (Real.pi * Real.log Real.pi) =
          (Real.pi * tetration Real.pi 2) * Real.log Real.pi := by ring
      rw [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
      exact htrans
    · -- `(1, 2)`: `exp (^2 π * (^2 π * log π)) = π ^ ((^2 π) ^ 2)`.
      right; right; right
      change Transcendental ℚ
        (Real.exp (tetration Real.pi 2 * (tetration Real.pi 2 * Real.log Real.pi))) at htrans
      have harg : tetration Real.pi 2 * (tetration Real.pi 2 * Real.log Real.pi) =
          (tetration Real.pi 2) ^ 2 * Real.log Real.pi := by ring
      rw [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
      exact htrans

/-- **100% Unconditional Five-Value Pure `π`-Tower Transcendence Theorem:**
With zero unproven hypotheses, at least one of the five pure `π`-tower real numbers
`^2 π` (`π ^ π`), `^3 π` (`π ^ (π ^ π)`), `π ^ (π ^ 2)`, `π ^ (π * ^2 π)` (`π ^ (π ^ (π + 1))`),
and `π ^ ((^2 π) ^ 2)` (`π ^ (π ^ (2 * π))`) is transcendental over `ℚ`. -/
theorem five_value_pi_tower_transcendence :
    Transcendental ℚ (tetration Real.pi 2) ∨
    Transcendental ℚ (tetration Real.pi 3) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi * tetration Real.pi 2)) ∨
    Transcendental ℚ (Real.pi ^ ((tetration Real.pi 2) ^ 2)) := by
  by_cases h : Transcendental ℚ (tetration Real.pi 2)
  · left; exact h
  · right
    exact four_value_pi_tower_transcendence_of_alg_tet2 (not_not.mp h)

/-- Equivalent pure-tower `rpow` formulation of `five_value_pi_tower_transcendence`, writing
`π * ^2 π = π ^ (π + 1)` and `(^2 π) ^ 2 = π ^ (2 * π)`. -/
theorem five_value_pi_tower_transcendence_rpow_form :
    Transcendental ℚ (tetration Real.pi 2) ∨
    Transcendental ℚ (tetration Real.pi 3) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (Real.pi + 1))) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (2 * Real.pi))) := by
  have h1 : Real.pi * tetration Real.pi 2 = Real.pi ^ (Real.pi + 1) := by
    rw [tetration_two, Real.rpow_add Real.pi_pos, Real.rpow_one, mul_comm]
  have h2 : (tetration Real.pi 2) ^ 2 = Real.pi ^ (2 * Real.pi) := by
    rw [tetration_two, ← Real.rpow_natCast (Real.pi ^ Real.pi) 2,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    push_cast
    ring
  simpa only [h1, h2] using five_value_pi_tower_transcendence

/-- Unconditional `ℚ`-linear independence of `log π` and `e ^ π * log π` (from Gelfond's
constant `PiTower.transcendental_exp_pi`). -/
theorem linIndep_log_pi_exp_pi_mul_log_pi :
    LinearIndependent ℚ ![Real.log Real.pi, Real.exp Real.pi * Real.log Real.pi] := by
  have hlog_ne : Real.log Real.pi ≠ 0 := (Real.log_pos PiTower.one_lt_pi).ne'
  have hbase : LinearIndependent ℚ ![(1 : ℝ), Real.exp Real.pi] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.exp Real.pi = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
      apply PiTower.transcendental_exp_pi
      have heq : Real.exp Real.pi = ((-(g 0 / g 1) : ℚ) : ℝ) := by
        push_cast
        field_simp [hg1_R]
        linarith
      rw [heq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-(g 0 / g 1)))
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact Rat.cast_eq_zero.mp hsum
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hmul := linearIndependent_mul_right hbase hlog_ne
  have heq : (fun i : Fin 2 => ![(1 : ℝ), Real.exp Real.pi] i * Real.log Real.pi) =
      ![Real.log Real.pi, Real.exp Real.pi * Real.log Real.pi] := by
    ext i
    fin_cases i <;> simp
  rwa [heq] at hmul

/-- **100% Unconditional Four-Value `π^(e^(kπ))` Tower Transcendence Theorem:**
With zero unproven hypotheses, at least one of the four real numbers
`π ^ (e ^ π)`, `π ^ (e ^ (2 * π))`, `π ^ (e ^ (3 * π))`, `π ^ (e ^ (4 * π))`
is transcendental over `ℚ`. -/
theorem four_value_pi_exp_pi_tower_transcendence :
    Transcendental ℚ (Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.pi ^ Real.exp (2 * Real.pi)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp (3 * Real.pi)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp (4 * Real.pi)) := by
  have hy : LinearIndependent ℚ
      ![Real.exp Real.pi, Real.exp (2 * Real.pi), Real.exp (3 * Real.pi)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) * Real.exp Real.pi + (g 1 : ℝ) * Real.exp (2 * Real.pi) +
        (g 2 : ℝ) * Real.exp (3 * Real.pi) = 0 := by
      simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
    have he2 : Real.exp (2 * Real.pi) = (Real.exp Real.pi) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he3 : Real.exp (3 * Real.pi) = (Real.exp Real.pi) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he2, he3] at hsum
    have hfac : ((g 0 : ℝ) + (g 1 : ℝ) * Real.exp Real.pi +
        (g 2 : ℝ) * (Real.exp Real.pi) ^ 2) * Real.exp Real.pi = 0 := by
      linarith
    have hquad : (g 0 : ℝ) + (g 1 : ℝ) * Real.exp Real.pi +
        (g 2 : ℝ) * (Real.exp Real.pi) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (Real.exp_pos Real.pi).ne'
    let P : ℚ[X] := Polynomial.C (g 0) + Polynomial.C (g 1) * Polynomial.X +
      Polynomial.C (g 2) * Polynomial.X ^ 2
    have hP_eval : Polynomial.aeval (Real.exp Real.pi) P = 0 := by
      simpa [P, eq_ratCast] using hquad
    have hP_zero : P = 0 := by
      by_contra hP_ne
      exact PiTower.transcendental_exp_pi ⟨P, hP_ne, hP_eval⟩
    have hg0 : g 0 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hP_zero
      simp [P, Polynomial.coeff_X_pow] at hc
      exact hc
    have hg1 : g 1 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hP_zero
      simp [P, Polynomial.coeff_X_pow] at hc
      exact hc
    have hg2 : g 2 = 0 := by
      have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hP_zero
      simp [P, Polynomial.coeff_X_pow] at hc
      exact hc
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  obtain ⟨i, j, htrans⟩ := six_exponentials_real linIndep_log_pi_exp_pi_mul_log_pi hy
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.exp Real.pi)) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.exp (2 * Real.pi))) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; right; left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.exp (3 * Real.pi))) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; left
    change Transcendental ℚ
      (Real.exp ((Real.exp Real.pi * Real.log Real.pi) * Real.exp Real.pi)) at htrans
    have harg : (Real.exp Real.pi * Real.log Real.pi) * Real.exp Real.pi =
        Real.exp (2 * Real.pi) * Real.log Real.pi := by
      have he : Real.exp Real.pi * Real.exp Real.pi = Real.exp (2 * Real.pi) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination Real.log Real.pi * he
    rwa [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; right; left
    change Transcendental ℚ
      (Real.exp ((Real.exp Real.pi * Real.log Real.pi) * Real.exp (2 * Real.pi))) at htrans
    have harg : (Real.exp Real.pi * Real.log Real.pi) * Real.exp (2 * Real.pi) =
        Real.exp (3 * Real.pi) * Real.log Real.pi := by
      have he : Real.exp Real.pi * Real.exp (2 * Real.pi) = Real.exp (3 * Real.pi) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination Real.log Real.pi * he
    rwa [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; right; right
    change Transcendental ℚ
      (Real.exp ((Real.exp Real.pi * Real.log Real.pi) * Real.exp (3 * Real.pi))) at htrans
    have harg : (Real.exp Real.pi * Real.log Real.pi) * Real.exp (3 * Real.pi) =
        Real.exp (4 * Real.pi) * Real.log Real.pi := by
      have he : Real.exp Real.pi * Real.exp (3 * Real.pi) = Real.exp (4 * Real.pi) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination Real.log Real.pi * he
    rwa [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans

/-! ## Section 3: Nesterenko-Powered Logarithm Independence & Pure-`π`-Base Disjunctions -/

/-- Integer multiplicative-independence core of Nesterenko's theorem:
under `PiTower.NesterenkoTheoremProp`, if integers `m, k, n : ℤ` satisfy
`m * log π + k * log Γ(1/4) + n * π = 0`, then `m = 0 ∧ k = 0 ∧ n = 0`. -/
private theorem nesterenko_int_linComb_log_pi_log_gamma_pi_zero
    (hN : PiTower.NesterenkoTheoremProp) {m k n : ℤ}
    (hsum : (m : ℝ) * Real.log Real.pi + (k : ℝ) * Real.log (Real.Gamma (1 / 4)) +
      (n : ℝ) * Real.pi = 0) :
    m = 0 ∧ k = 0 ∧ n = 0 := by
  have hGamma_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hexp_eq : Real.pi ^ m * (Real.exp Real.pi) ^ n * (Real.Gamma (1 / 4 : ℝ)) ^ k = 1 := by
    have h1 := congrArg Real.exp hsum
    rw [Real.exp_zero, Real.exp_add, Real.exp_add] at h1
    have hpi : Real.exp ((m : ℝ) * Real.log Real.pi) = Real.pi ^ m := by
      rw [exp_mul_log_eq_rpow Real.pi_pos, Real.rpow_intCast]
    have hgam : Real.exp ((k : ℝ) * Real.log (Real.Gamma (1 / 4 : ℝ))) =
        (Real.Gamma (1 / 4 : ℝ)) ^ k := by
      rw [exp_mul_log_eq_rpow hGamma_pos, Real.rpow_intCast]
    have hepi : Real.exp ((n : ℝ) * Real.pi) = (Real.exp Real.pi) ^ n := by
      conv_lhs => rw [← Real.log_exp Real.pi]
      rw [exp_mul_log_eq_rpow (Real.exp_pos Real.pi), Real.rpow_intCast]
    rw [hpi, hgam, hepi] at h1
    linarith
  let mp : ℕ := m.toNat
  let mm : ℕ := (-m).toNat
  let np : ℕ := n.toNat
  let nm : ℕ := (-n).toNat
  let kp : ℕ := k.toNat
  let km : ℕ := (-k).toNat
  have hm_split : m = (mp : ℤ) - (mm : ℤ) := by dsimp only [mp, mm]; omega
  have hn_split : n = (np : ℤ) - (nm : ℤ) := by dsimp only [np, nm]; omega
  have hk_split : k = (kp : ℤ) - (km : ℤ) := by dsimp only [kp, km]; omega
  have hpi_zpow : Real.pi ^ m = Real.pi ^ mp / Real.pi ^ mm := by
    rw [hm_split, zpow_sub₀ Real.pi_ne_zero, zpow_natCast, zpow_natCast]
  have hepi_zpow : (Real.exp Real.pi) ^ n = (Real.exp Real.pi) ^ np / (Real.exp Real.pi) ^ nm := by
    rw [hn_split, zpow_sub₀ (Real.exp_pos Real.pi).ne', zpow_natCast, zpow_natCast]
  have hgam_zpow : (Real.Gamma (1 / 4 : ℝ)) ^ k =
      (Real.Gamma (1 / 4 : ℝ)) ^ kp / (Real.Gamma (1 / 4 : ℝ)) ^ km := by
    rw [hk_split, zpow_sub₀ hGamma_pos.ne', zpow_natCast, zpow_natCast]
  have hpoly_zero_R :
      Real.pi ^ mp * (Real.exp Real.pi) ^ np * (Real.Gamma (1 / 4 : ℝ)) ^ kp -
      Real.pi ^ mm * (Real.exp Real.pi) ^ nm * (Real.Gamma (1 / 4 : ℝ)) ^ km = 0 := by
    rw [hpi_zpow, hepi_zpow, hgam_zpow] at hexp_eq
    have hd1 : Real.pi ^ mm ≠ 0 := pow_ne_zero mm Real.pi_ne_zero
    have hd2 : (Real.exp Real.pi) ^ nm ≠ 0 := pow_ne_zero nm (Real.exp_pos Real.pi).ne'
    have hd3 : (Real.Gamma (1 / 4 : ℝ)) ^ km ≠ 0 := pow_ne_zero km hGamma_pos.ne'
    have hmul := congrArg (fun x => x * (Real.pi ^ mm * (Real.exp Real.pi) ^ nm *
      (Real.Gamma (1 / 4 : ℝ)) ^ km)) hexp_eq
    field_simp [hd1, hd2, hd3] at hmul
    linarith
  let P : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.X (0 : Fin 3) ^ mp * MvPolynomial.X (1 : Fin 3) ^ np *
      MvPolynomial.X (2 : Fin 3) ^ kp -
    MvPolynomial.X (0 : Fin 3) ^ mm * MvPolynomial.X (1 : Fin 3) ^ nm *
      MvPolynomial.X (2 : Fin 3) ^ km
  have hP_eval : MvPolynomial.aeval ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)] P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact hpoly_zero_R
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hN) P hP_eval
  let s₁ : Fin 3 →₀ ℕ :=
    Finsupp.single (0 : Fin 3) mp + Finsupp.single (1 : Fin 3) np + Finsupp.single (2 : Fin 3) kp
  let s₂ : Fin 3 →₀ ℕ :=
    Finsupp.single (0 : Fin 3) mm + Finsupp.single (1 : Fin 3) nm + Finsupp.single (2 : Fin 3) km
  have hmon_eq : MvPolynomial.monomial s₁ (1 : ℚ) = MvPolynomial.monomial s₂ (1 : ℚ) := by
    have hP_mon : P = MvPolynomial.monomial s₁ (1 : ℚ) - MvPolynomial.monomial s₂ (1 : ℚ) := by
      dsimp only [P, s₁, s₂]
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hP_mon] at hP_zero
    exact sub_eq_zero.mp hP_zero
  have hs_eq : s₂ = s₁ := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff s₁) hmon_eq
    simp only [MvPolynomial.coeff_monomial, ite_true] at hc
    by_contra hne
    simp [hne] at hc
  have h0 : mm = mp := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f (0 : Fin 3)) hs_eq
    simpa [s₁, s₂] using this
  have h1 : nm = np := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f (1 : Fin 3)) hs_eq
    simpa [s₁, s₂] using this
  have h2 : km = kp := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f (2 : Fin 3)) hs_eq
    simpa [s₁, s₂] using this
  exact ⟨by omega, by omega, by omega⟩

/-- Under `PiTower.NesterenkoTheoremProp`, the three real logarithms
`Real.log Real.pi`, `Real.log (Real.Gamma (1 / 4))`, and `Real.pi = Real.log (Real.exp Real.pi)`
are `ℚ`-linearly independent. -/
theorem nesterenko_implies_linIndep_log_pi_log_gamma_pi
    (hN : PiTower.NesterenkoTheoremProp) :
    LinearIndependent ℚ ![Real.log Real.pi, Real.log (Real.Gamma (1 / 4)), Real.pi] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.log Real.pi + (g 1 : ℝ) * Real.log (Real.Gamma (1 / 4)) +
      (g 2 : ℝ) * Real.pi = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  let d0 : ℕ := (g 0).den
  let d1 : ℕ := (g 1).den
  let d2 : ℕ := (g 2).den
  have hd0_ne : (d0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 0).pos.ne'
  have hd1_ne : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 1).pos.ne'
  have hd2_ne : (d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 2).pos.ne'
  let m : ℤ := (g 0).num * (d1 : ℤ) * (d2 : ℤ)
  let k : ℤ := (g 1).num * (d0 : ℤ) * (d2 : ℤ)
  let n : ℤ := (g 2).num * (d0 : ℤ) * (d1 : ℤ)
  have hm_eq : (m : ℝ) = ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * (g 0 : ℝ) := by
    dsimp only [m, d0, d1, d2]
    rw [Rat.cast_def]
    push_cast
    field_simp [hd0_ne]
  have hk_eq : (k : ℝ) = ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * (g 1 : ℝ) := by
    dsimp only [k, d0, d1, d2]
    rw [Rat.cast_def]
    push_cast
    field_simp [hd1_ne]
  have hn_eq : (n : ℝ) = ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * (g 2 : ℝ) := by
    dsimp only [n, d0, d1, d2]
    rw [Rat.cast_def]
    push_cast
    field_simp [hd2_ne]
  have hint_sum : (m : ℝ) * Real.log Real.pi + (k : ℝ) * Real.log (Real.Gamma (1 / 4)) +
      (n : ℝ) * Real.pi = 0 := by
    rw [hm_eq, hk_eq, hn_eq]
    linear_combination ((d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) * hsum
  obtain ⟨hm0, hk0, hn0⟩ := nesterenko_int_linComb_log_pi_log_gamma_pi_zero hN hint_sum
  have hd0_Z : (d0 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (g 0).pos.ne'
  have hd1_Z : (d1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (g 1).pos.ne'
  have hd2_Z : (d2 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (g 2).pos.ne'
  have hg0 : g 0 = 0 := Rat.num_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_right hd2_Z)).resolve_right hd1_Z)
  have hg1 : g 1 = 0 := Rat.num_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right hd2_Z)).resolve_right hd0_Z)
  have hg2 : g 2 = 0 := Rat.num_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_right hd1_Z)).resolve_right hd0_Z)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- **Nesterenko Logarithm Linear Independence (`2(a)`):**
Under `PiTower.NesterenkoTheoremProp`, `Real.log Real.pi` and `Real.pi` are `ℚ`-linearly
independent. -/
theorem nesterenko_implies_linIndep_log_pi_pi (hN : PiTower.NesterenkoTheoremProp) :
    LinearIndependent ℚ ![Real.log Real.pi, Real.pi] := by
  let ι : Fin 2 → Fin 3 := ![0, 2]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
  have hcomp := (nesterenko_implies_linIndep_log_pi_log_gamma_pi hN).comp ι hι
  have heq : (![Real.log Real.pi, Real.log (Real.Gamma (1 / 4)), Real.pi] ∘ ι) =
      ![Real.log Real.pi, Real.pi] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- **Nesterenko Irrationality of `log π / π` (`2(a)`):**
Under `PiTower.NesterenkoTheoremProp`, `Real.log Real.pi / Real.pi` is irrational. -/
theorem nesterenko_implies_log_pi_div_pi_irrational (hN : PiTower.NesterenkoTheoremProp) :
    Irrational (Real.log Real.pi / Real.pi) := by
  rintro ⟨q, hq⟩
  have hlin := Fintype.linearIndependent_iff.mp (nesterenko_implies_linIndep_log_pi_pi hN)
  have h0 := hlin ![1, -q] (by
    simp only [Fin.sum_univ_two, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Rat.cast_one, one_mul, Rat.cast_neg]
    have hmul : (q : ℝ) * Real.pi = Real.log Real.pi := by
      rw [hq, div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith) 0
  simp at h0

/-- Bonus Nesterenko irrationality corollary: `Real.log (Real.Gamma (1 / 4)) / Real.pi` is
irrational under `PiTower.NesterenkoTheoremProp`. -/
theorem nesterenko_implies_log_gamma_div_pi_irrational (hN : PiTower.NesterenkoTheoremProp) :
    Irrational (Real.log (Real.Gamma (1 / 4)) / Real.pi) := by
  rintro ⟨q, hq⟩
  have hlin := Fintype.linearIndependent_iff.mp
    (nesterenko_implies_linIndep_log_pi_log_gamma_pi hN)
  have h1 := hlin ![0, 1, -q] (by
    simp only [Fin.sum_univ_three, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.cast_zero, zero_mul, zero_add,
      Rat.cast_one, one_mul, Rat.cast_neg]
    have hmul : (q : ℝ) * Real.pi = Real.log (Real.Gamma (1 / 4)) := by
      rw [hq, div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith) 1
  simp at h1

/-- Helper: under `PiTower.NesterenkoTheoremProp`, `![π, π ^ 2, e ^ π]` is `ℚ`-linearly
independent. -/
theorem nesterenko_implies_linIndep_pi_pi_sq_exp_pi (hN : PiTower.NesterenkoTheoremProp) :
    LinearIndependent ℚ ![Real.pi, Real.pi ^ 2, Real.exp Real.pi] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.pi + (g 1 : ℝ) * Real.pi ^ 2 +
      (g 2 : ℝ) * Real.exp Real.pi = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  let P : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1) (g 0) +
    MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2) (g 1) +
    MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1) (g 2)
  have hP_eval : MvPolynomial.aeval ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)] P = 0 := by
    simp only [P, map_add, MvPolynomial.aeval_monomial, Finsupp.prod_single_index, pow_zero,
      pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
    exact hsum
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hN) P hP_eval
  have hs01 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 2 := by
    intro h; have := congrArg (fun f => f (0 : Fin 3)) h; simp at this
  have hs02 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single (1 : Fin 3) 1 := by
    intro h; have := congrArg (fun f => f (0 : Fin 3)) h; simp at this
  have hs12 : Finsupp.single (0 : Fin 3) 2 ≠ Finsupp.single (1 : Fin 3) 1 := by
    intro h; have := congrArg (fun f => f (0 : Fin 3)) h; simp at this
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single 0 1)) hP_zero
    simpa [P, MvPolynomial.coeff_monomial, hs01.symm, hs02.symm] using hc
  have hg1 : g 1 = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single 0 2)) hP_zero
    simpa [P, MvPolynomial.coeff_monomial, hs01, hs12.symm] using hc
  have hg2 : g 2 = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single 1 1)) hP_zero
    simpa [P, MvPolynomial.coeff_monomial, hs02, hs12] using hc
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- **Nesterenko Six-Value Mixed `(π, e^π)` Transcendence Disjunction (`2(b)`):**
Under `PiTower.NesterenkoTheoremProp`, at least one of the six numbers
`π ^ π`, `π ^ (π ^ 2)`, `π ^ (e ^ π)`, `e ^ (π ^ 2)`, `e ^ (π ^ 3)`, `e ^ (π * e ^ π)`
is transcendental over `ℚ`. -/
theorem nesterenko_implies_six_mixed_pi_epi_transcendence
    (hN : PiTower.NesterenkoTheoremProp) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.exp (Real.pi ^ 3)) ∨
    Transcendental ℚ (Real.exp (Real.pi * Real.exp Real.pi)) := by
  have hx := nesterenko_implies_linIndep_log_pi_pi hN
  have hy := nesterenko_implies_linIndep_pi_pi_sq_exp_pi hN
  obtain ⟨i, j, htrans⟩ := six_exponentials_real hx hy
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.pi)) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.pi ^ 2)) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; right; left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.exp Real.pi)) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; right; right; left
    change Transcendental ℚ (Real.exp (Real.pi * Real.pi)) at htrans
    have harg : Real.pi * Real.pi = Real.pi ^ 2 := by ring
    rwa [harg] at htrans
  · right; right; right; right; left
    change Transcendental ℚ (Real.exp (Real.pi * Real.pi ^ 2)) at htrans
    have harg : Real.pi * Real.pi ^ 2 = Real.pi ^ 3 := by ring
    rwa [harg] at htrans
  · right; right; right; right; right
    exact htrans

/-- Helper: under `PiTower.NesterenkoTheoremProp`, `![π, e ^ π, (e ^ π) ^ 2]` is `ℚ`-linearly
independent. -/
theorem nesterenko_implies_linIndep_pi_exp_pi_exp_pi_sq (hN : PiTower.NesterenkoTheoremProp) :
    LinearIndependent ℚ ![Real.pi, Real.exp Real.pi, (Real.exp Real.pi) ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℝ) * Real.pi + (g 1 : ℝ) * Real.exp Real.pi +
      (g 2 : ℝ) * (Real.exp Real.pi) ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  let P : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1) (g 0) +
    MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1) (g 1) +
    MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 2) (g 2)
  have hP_eval : MvPolynomial.aeval ![Real.pi, Real.exp Real.pi, Real.Gamma (1 / 4)] P = 0 := by
    simp only [P, map_add, MvPolynomial.aeval_monomial, Finsupp.prod_single_index, pow_zero,
      pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
    exact hsum
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hN) P hP_eval
  have hs01 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single (1 : Fin 3) 1 := by
    intro h; have := congrArg (fun f => f (0 : Fin 3)) h; simp at this
  have hs02 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single (1 : Fin 3) 2 := by
    intro h; have := congrArg (fun f => f (0 : Fin 3)) h; simp at this
  have hs12 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single (1 : Fin 3) 2 := by
    intro h; have := congrArg (fun f => f (1 : Fin 3)) h; simp at this
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single 0 1)) hP_zero
    simpa [P, MvPolynomial.coeff_monomial, hs01.symm, hs02.symm] using hc
  have hg1 : g 1 = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single 1 1)) hP_zero
    simpa [P, MvPolynomial.coeff_monomial, hs01, hs12.symm] using hc
  have hg2 : g 2 = 0 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single 1 2)) hP_zero
    simpa [P, MvPolynomial.coeff_monomial, hs02, hs12] using hc
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- **Nesterenko Pure-`π`-Base Five-Tower Transcendence Theorem (`2(c)`):**
Under `PiTower.NesterenkoTheoremProp`, at least one of the five pure `π`-base numbers
`π ^ π`, `π ^ (e ^ π)`, `π ^ (π * e ^ π)`, `π ^ (e ^ (2 * π))`, `π ^ (e ^ (3 * π))`
is transcendental over `ℚ`. (Entries `(0, 2)` and `(1, 1)` of the Six Exponentials matrix
both collapse to `π ^ (e ^ (2 * π))`.) -/
theorem nesterenko_implies_five_pure_pi_base_transcendence
    (hN : PiTower.NesterenkoTheoremProp) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi * Real.exp Real.pi)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp (2 * Real.pi)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp (3 * Real.pi)) := by
  have hx := linIndep_log_pi_exp_pi_mul_log_pi
  have hy := nesterenko_implies_linIndep_pi_exp_pi_exp_pi_sq hN
  have he2 : (Real.exp Real.pi) ^ 2 = Real.exp (2 * Real.pi) := by
    rw [← Real.exp_nat_mul]; norm_num
  have he3 : Real.exp Real.pi * (Real.exp Real.pi) ^ 2 = Real.exp (3 * Real.pi) := by
    rw [he2, ← Real.exp_add]; congr 1; ring
  obtain ⟨i, j, htrans⟩ := six_exponentials_real hx hy
  fin_cases i <;> fin_cases j
  · -- `(0, 0)`: `π ^ π`
    left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.pi)) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · -- `(0, 1)`: `π ^ (e ^ π)`
    right; left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * Real.exp Real.pi)) at htrans
    rwa [mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · -- `(0, 2)`: `π ^ (e ^ (2 * π))`
    right; right; right; left
    change Transcendental ℚ (Real.exp (Real.log Real.pi * (Real.exp Real.pi) ^ 2)) at htrans
    rwa [he2, mul_comm, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · -- `(1, 0)`: `π ^ (π * e ^ π)`
    right; right; left
    change Transcendental ℚ
      (Real.exp ((Real.exp Real.pi * Real.log Real.pi) * Real.pi)) at htrans
    have harg : (Real.exp Real.pi * Real.log Real.pi) * Real.pi =
        (Real.pi * Real.exp Real.pi) * Real.log Real.pi := by ring
    rwa [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · -- `(1, 1)`: `π ^ (e ^ (2 * π))` (coincides with `(0, 2)`)
    right; right; right; left
    change Transcendental ℚ
      (Real.exp ((Real.exp Real.pi * Real.log Real.pi) * Real.exp Real.pi)) at htrans
    have harg : (Real.exp Real.pi * Real.log Real.pi) * Real.exp Real.pi =
        Real.exp (2 * Real.pi) * Real.log Real.pi := by
      rw [← he2]; ring
    rwa [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · -- `(1, 2)`: `π ^ (e ^ (3 * π))`
    right; right; right; right
    change Transcendental ℚ
      (Real.exp ((Real.exp Real.pi * Real.log Real.pi) * (Real.exp Real.pi) ^ 2)) at htrans
    have harg : (Real.exp Real.pi * Real.log Real.pi) * (Real.exp Real.pi) ^ 2 =
        Real.exp (3 * Real.pi) * Real.log Real.pi := by
      rw [← he3]; ring
    rwa [harg, exp_mul_log_eq_rpow Real.pi_pos] at htrans

/-- Bonus Nesterenko Six-Value `(π, Γ(1/4), e^π)` Transcendence Disjunction:
applying `six_exponentials_real` to `x = ![π, e ^ π]` and `y = ![log π, log Γ(1/4), π]`
shows that under `PiTower.NesterenkoTheoremProp`, at least one of
`π ^ π`, `Γ(1/4) ^ π`, `e ^ (π ^ 2)`, `π ^ (e ^ π)`, `Γ(1/4) ^ (e ^ π)`, `e ^ (π * e ^ π)`
is transcendental over `ℚ`. -/
theorem nesterenko_implies_six_pi_gamma_epi_transcendence
    (hN : PiTower.NesterenkoTheoremProp) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.Gamma (1 / 4) ^ Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) ∨
    Transcendental ℚ (Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.Gamma (1 / 4) ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.exp (Real.pi * Real.exp Real.pi)) := by
  have hGamma_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hx : LinearIndependent ℚ ![Real.pi, Real.exp Real.pi] := by
    let ι : Fin 2 → Fin 3 := ![0, 2]
    have hι : Function.Injective ι := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [ι] at hab ⊢
    have hcomp := (nesterenko_implies_linIndep_pi_pi_sq_exp_pi hN).comp ι hι
    have heq : (![Real.pi, Real.pi ^ 2, Real.exp Real.pi] ∘ ι) = ![Real.pi, Real.exp Real.pi] := by
      ext i
      fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hy := nesterenko_implies_linIndep_log_pi_log_gamma_pi hN
  obtain ⟨i, j, htrans⟩ := six_exponentials_real hx hy
  fin_cases i <;> fin_cases j
  · left
    change Transcendental ℚ (Real.exp (Real.pi * Real.log Real.pi)) at htrans
    rwa [exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; left
    change Transcendental ℚ (Real.exp (Real.pi * Real.log (Real.Gamma (1 / 4)))) at htrans
    rwa [exp_mul_log_eq_rpow hGamma_pos] at htrans
  · right; right; left
    change Transcendental ℚ (Real.exp (Real.pi * Real.pi)) at htrans
    have harg : Real.pi * Real.pi = Real.pi ^ 2 := by ring
    rwa [harg] at htrans
  · right; right; right; left
    change Transcendental ℚ (Real.exp (Real.exp Real.pi * Real.log Real.pi)) at htrans
    rwa [exp_mul_log_eq_rpow Real.pi_pos] at htrans
  · right; right; right; right; left
    change Transcendental ℚ
      (Real.exp (Real.exp Real.pi * Real.log (Real.Gamma (1 / 4)))) at htrans
    rwa [exp_mul_log_eq_rpow hGamma_pos] at htrans
  · right; right; right; right; right
    change Transcendental ℚ (Real.exp (Real.exp Real.pi * Real.pi)) at htrans
    rwa [mul_comm] at htrans

end PiTower.DisjunctiveAndNesterenkoTowers
