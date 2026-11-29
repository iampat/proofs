import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import PiTower.Verified.FrozenRound4

/-!
# Round 4 O3 Hypothesis-Necessity Witnesses (`PiTower.Verified.O3WitnessesRound4`)

Proves all three Round 4 O3 hypothesis-necessity witness specifications from
`PiTower.FrozenRound4`:
- `o3_W_R4_1a_ail_needed`
- `o3_W_R4_1b_nonint`
- `o3_W_R4_3b_integrality_needed`
-/

namespace PiTower.O3WitnessesRound4

private theorem not_transcendental_one_complex : ¬ Transcendental ℚ (1 : ℂ) := by
  intro h
  exact h (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 : ℚ)))

private theorem linearIndependent_one_I :
    LinearIndependent ℚ (![(1 : ℂ), Complex.I]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  have him := congrArg Complex.im hsum
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.zero_im,
    mul_zero, mul_one, add_zero, zero_add] at him
  have hg1 : g 1 = 0 := Rat.cast_eq_zero.mp him
  have hre := congrArg Complex.re hsum
  simp only [hg1, Rat.cast_zero, zero_mul, add_zero, Complex.ratCast_re, Complex.zero_re] at hre
  have hg0 : g 0 = 0 := Rat.cast_eq_zero.mp hre
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

theorem o3_W_R4_1a_ail_needed : PiTower.FrozenRound4.W_R4_1a_ail_needed := by
  refine ⟨fun _ => (1 : ℂˣ), ?_, ?_⟩
  · intro _ _
    simp
  · intro h4E
    obtain ⟨i, j, htr⟩ := h4E ![(1 : ℂ), Complex.I] ![(1 : ℂ), Complex.I]
      linearIndependent_one_I linearIndependent_one_I
    exact not_transcendental_one_complex (by simpa using htr)

theorem o3_W_R4_1b_nonint : PiTower.FrozenRound4.W_R4_1b_nonint := by
  refine ⟨2, by norm_num, 4, ?_⟩
  have h2 : ((2 : ℚ) : ℝ) = (2 : ℝ) := by norm_num
  have h4 : ((4 : ℚ) : ℝ) = (4 : ℝ) := by norm_num
  rw [h2, h4, Real.rpow_two]
  norm_num

private theorem iteratedDeriv_complex_exp (n : ℕ) :
    iteratedDeriv n Complex.exp = Complex.exp := by
  induction n with
  | zero =>
    funext z
    simp [iteratedDeriv_zero]
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

theorem o3_W_R4_3b_integrality_needed : PiTower.FrozenRound4.W_R4_3b_integrality_needed := by
  refine ⟨Complex.exp, (2 : ℝ), Real.exp 2, Complex.differentiable_exp, by norm_num,
    Real.exp_pos 2, ?_, ?_, ?_⟩
  · intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm z) hz)
  · intro n
    refine ⟨((n.factorial : ℚ)⁻¹), ?_⟩
    rw [iteratedDeriv_complex_exp n, Complex.exp_zero]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    exact (mul_inv_cancel₀ hfac).symm
  · intro B
    refine ⟨B, le_rfl, ?_⟩
    rw [iteratedDeriv_complex_exp B, Complex.exp_zero]
    exact one_ne_zero

end PiTower.O3WitnessesRound4
