import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8EffectivePiAndLogTwoMeasures
import PiTower.Verified.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.TijdemanZeroEstimate

/-!
# Unconditional Zero-Threshold Effective Transcendence Measure for `e^π` (`A_d = 1, A_H = 2, B = 2`)
# & First Zero-`e`, Zero-`π` `3 ≤ Algebra.trdeg ℚ K` Theorems for `e^π` Towers
(`PiTower.Staging.W12A2EffectiveExpPiMeasure`)

## Main Formalized Results

1. **Pure-`ℤ[X]` Re/Im Conjugate Pigeonhole + Separated Gaussian Grid (`e^π`):**
   - `expPiC := Complex.exp (Real.pi : ℂ)` (`= (Real.exp Real.pi : ℂ)` is real!),
   - Auxiliary function `auxFn K L d c z = ∑_{k<K, l<L} (∑_{j<d} c_{k,l,j} (e^π)^j) exp(π (l + k i) z)`,
   - Exact cleared derivative identity at Gaussian grid points `gaussPt r s = r + s i` (`δ_sep = 1`):
     `expPiC^(K*s) * iteratedDeriv t (auxFn K L d c) (r + s i) = π^t * (aeval expPiC V + i * aeval expPiC W)`
     with `V, W ∈ ℤ[X]` of degree `≤ K * s + L * r + d`,
   - `K * L = 6 * R₀^2 * T` Re/Im Dirichlet pigeonhole forcing `Q ∣ V_{r,s,t}` and `Q ∣ W_{r,s,t}`,
   - One-line real-component lower bound `‖aeval expPiC V‖, ‖aeval expPiC W‖ ≤ ‖aeval expPiC V + i * aeval expPiC W‖`,
   - Separated-point Schwarz (`approx_schwarz_interpolation_bound_mult_sep`, `δ = 1`) + `diffList` +
     resultant + Mahler-size reduction yielding:
     - `effective_exp_pi_measure_exp : HasPolyTranscendenceMeasureGenExp (Complex.exp (Real.pi : ℂ)) 1 2 2`
     - `effective_exp_pi_measure_real` (real-valued form).

2. **First Zero-`e`, Zero-`π` `3 ≤ Algebra.trdeg ℚ K` Theorems (`e^π` Towers):**
   - `three_le_trdeg_zero_e_zero_pi_exp_pi_tower`:
     `(3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.exp Real.pi} ∪ {Real.exp (Real.pi * (Real.exp Real.pi)^k) | 1 ≤ k ≤ 23}))`
   - `three_le_trdeg_zero_e_zero_pi_zero_log2_two_pow_exp_pi`:
     `(3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.exp Real.pi} ∪ {(2 : ℝ) ^ ((Real.exp Real.pi)^k) | 1 ≤ k ≤ 23}))`
   - `three_le_trdeg_zero_e_zero_pi_exp_pi_self_powers`:
     `(3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.exp Real.pi} ∪ {(Real.exp Real.pi) ^ ((Real.exp Real.pi)^k) | 1 ≤ k ≤ 23}))`.

3. **O3 Controls:**
   - `o3_exp_pi_measure_concrete_23` (`X - 23` explicit measure & nonzero witness),
   - `o3_exp_pi_grid_collapses_at_theta_two` (rational exponent collapse to `trdeg ≤ 1`).
-/

namespace PiTower.Staging.W12A2EffectiveExpPiMeasure

open scoped Cardinal Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8PureGmTrdegTwo
open PiTower.SylvesterResultantAndGelfond
open PiTower.TijdemanZeroEstimate

noncomputable section

/-! ## Part 1: `expPiC`, Real-Component Bounds, `gaussPow`, Gaussian Grid, and Derivative Polynomials -/

section ExpPiAuxInfra

/-- Complex `e^π`. -/
def expPiC : ℂ := Complex.exp (Real.pi : ℂ)

theorem expPiC_eq_ofReal : expPiC = ((Real.exp Real.pi : ℝ) : ℂ) := by
  unfold expPiC
  exact (Complex.ofReal_exp Real.pi).symm

theorem one_le_norm_expPiC : (1 : ℝ) ≤ ‖expPiC‖ := by
  rw [expPiC_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.one_le_exp Real.pi_pos.le

theorem norm_expPiC_le_exp_four : ‖expPiC‖ ≤ Real.exp 4 := by
  rw [expPiC_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr Real.pi_lt_four.le

theorem max_one_norm_expPiC_le : max 1 ‖expPiC‖ ≤ Real.exp 4 :=
  max_le (Real.one_le_exp (by norm_num)) norm_expPiC_le_exp_four

theorem twenty_three_lt_exp_pi : (23 : ℝ) < Real.exp Real.pi := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have he1 : (2.7182818 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he3 : (2.7182818 : ℝ) ^ 3 < Real.exp 3 := by
    calc (2.7182818 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
      _ = Real.exp 3 := by norm_num
  have hrem_lo : (1.151 : ℝ) < Real.exp (Real.pi - 3) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.141592) 3
    have hval : (1.151 : ℝ) < ∑ i ∈ Finset.range 3, (0.141592 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ]
      norm_num
    have hmono : Real.exp 0.141592 ≤ Real.exp (Real.pi - 3) :=
      Real.exp_le_exp.mpr (by linarith only [hpi])
    exact (hval.trans_le hsum).trans_le hmono
  have hsplit : Real.exp Real.pi = Real.exp 3 * Real.exp (Real.pi - 3) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  calc (23 : ℝ) < (2.7182818 : ℝ) ^ 3 * 1.151 := by norm_num
    _ < Real.exp 3 * Real.exp (Real.pi - 3) :=
        mul_lt_mul he3 hrem_lo.le (by norm_num) (Real.exp_pos 3).le

theorem aeval_expPiC_eq_ofReal (P : ℤ[X]) :
    Polynomial.aeval expPiC P = ((Polynomial.aeval (Real.exp Real.pi) P : ℝ) : ℂ) := by
  rw [expPiC_eq_ofReal]
  simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) (Real.exp Real.pi) P)

theorem norm_aeval_le_norm_re_add_I_im (V W : ℤ[X]) :
    ‖Polynomial.aeval expPiC V‖ ≤
      ‖Polynomial.aeval expPiC V + Complex.I * Polynomial.aeval expPiC W‖ := by
  rw [aeval_expPiC_eq_ofReal V, aeval_expPiC_eq_ofReal W]
  have hre : ((((Polynomial.aeval (Real.exp Real.pi) V : ℝ) : ℂ) +
      Complex.I * ((Polynomial.aeval (Real.exp Real.pi) W : ℝ) : ℂ))).re =
      Polynomial.aeval (Real.exp Real.pi) V := by
    simp
  have h := Complex.abs_re_le_norm
    (((Polynomial.aeval (Real.exp Real.pi) V : ℝ) : ℂ) +
      Complex.I * ((Polynomial.aeval (Real.exp Real.pi) W : ℝ) : ℂ))
  rw [hre] at h
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h

theorem norm_aeval_im_le_norm_re_add_I_im (V W : ℤ[X]) :
    ‖Polynomial.aeval expPiC W‖ ≤
      ‖Polynomial.aeval expPiC V + Complex.I * Polynomial.aeval expPiC W‖ := by
  rw [aeval_expPiC_eq_ofReal V, aeval_expPiC_eq_ofReal W]
  have him : ((((Polynomial.aeval (Real.exp Real.pi) V : ℝ) : ℂ) +
      Complex.I * ((Polynomial.aeval (Real.exp Real.pi) W : ℝ) : ℂ))).im =
      Polynomial.aeval (Real.exp Real.pi) W := by
    simp
  have h := Complex.abs_im_le_norm
    (((Polynomial.aeval (Real.exp Real.pi) V : ℝ) : ℂ) +
      Complex.I * ((Polynomial.aeval (Real.exp Real.pi) W : ℝ) : ℂ))
  rw [him] at h
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- Exact integer recursion for `(l + k * I) ^ t = gaussPow.1 + I * gaussPow.2`. -/
def gaussPow (l k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | t + 1 =>
    let p := gaussPow l k t
    ((l : ℤ) * p.1 - (k : ℤ) * p.2, (l : ℤ) * p.2 + (k : ℤ) * p.1)

theorem gaussPow_eq (l k t : ℕ) :
    ((l : ℂ) + (k : ℂ) * Complex.I) ^ t =
      ((gaussPow l k t).1 : ℂ) + Complex.I * ((gaussPow l k t).2 : ℂ) := by
  induction t with
  | zero => simp [gaussPow]
  | succ t ih =>
    rw [pow_succ, ih]
    simp only [gaussPow, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    calc (((gaussPow l k t).1 : ℂ) + Complex.I * ((gaussPow l k t).2 : ℂ)) *
          ((l : ℂ) + (k : ℂ) * Complex.I)
        = (l : ℂ) * ((gaussPow l k t).1 : ℂ) + (k : ℂ) * ((gaussPow l k t).2 : ℂ) * Complex.I ^ 2 +
          Complex.I * ((l : ℂ) * ((gaussPow l k t).2 : ℂ) + (k : ℂ) * ((gaussPow l k t).1 : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring

theorem natAbs_gaussPow_le (l k t : ℕ) :
    (gaussPow l k t).1.natAbs ≤ (l + k) ^ t ∧ (gaussPow l k t).2.natAbs ≤ (l + k) ^ t := by
  induction t with
  | zero => simp [gaussPow]
  | succ t ih =>
    simp only [gaussPow]
    have h1 : ((l : ℤ) * (gaussPow l k t).1 - (k : ℤ) * (gaussPow l k t).2).natAbs ≤
        (l + k) ^ (t + 1) := by
      calc ((l : ℤ) * (gaussPow l k t).1 - (k : ℤ) * (gaussPow l k t).2).natAbs
          ≤ ((l : ℤ) * (gaussPow l k t).1).natAbs + ((k : ℤ) * (gaussPow l k t).2).natAbs :=
            Int.natAbs_sub_le _ _
        _ = l * (gaussPow l k t).1.natAbs + k * (gaussPow l k t).2.natAbs := by
            simp [Int.natAbs_mul]
        _ ≤ l * (l + k) ^ t + k * (l + k) ^ t := by gcongr; exact ih.1; exact ih.2
        _ = (l + k) ^ (t + 1) := by rw [pow_succ']; ring
    have h2 : ((l : ℤ) * (gaussPow l k t).2 + (k : ℤ) * (gaussPow l k t).1).natAbs ≤
        (l + k) ^ (t + 1) := by
      calc ((l : ℤ) * (gaussPow l k t).2 + (k : ℤ) * (gaussPow l k t).1).natAbs
          ≤ ((l : ℤ) * (gaussPow l k t).2).natAbs + ((k : ℤ) * (gaussPow l k t).1).natAbs :=
            Int.natAbs_add_le _ _
        _ = l * (gaussPow l k t).2.natAbs + k * (gaussPow l k t).1.natAbs := by
            simp [Int.natAbs_mul]
        _ ≤ l * (l + k) ^ t + k * (l + k) ^ t := by gcongr; exact ih.2; exact ih.1
        _ = (l + k) ^ (t + 1) := by rw [pow_succ']; ring
    exact ⟨h1, h2⟩

/-- Gaussian grid point `r + s * I`. -/
def gaussPt (r s : ℕ) : ℂ := (r : ℂ) + (s : ℂ) * Complex.I

/-- Finite `R × R` Gaussian grid in `ℂ`. -/
def gaussSet (R : ℕ) : Finset ℂ :=
  (Finset.range R ×ˢ Finset.range R).image (fun p => gaussPt p.1 p.2)

theorem gaussPt_injective : Function.Injective (fun p : ℕ × ℕ => gaussPt p.1 p.2) := by
  intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [gaussPt, Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im,
    Complex.I_re, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, Complex.I_im,
    mul_one, zero_add] at hre him
  ext
  · exact Nat.cast_injective hre
  · exact Nat.cast_injective him

theorem gaussSet_card (R : ℕ) : (gaussSet R).card = R * R := by
  unfold gaussSet
  rw [Finset.card_image_of_injective _ gaussPt_injective, Finset.card_product, Finset.card_range]

theorem gaussSet_nonempty {R : ℕ} (hR : 1 ≤ R) : (gaussSet R).Nonempty := by
  refine ⟨gaussPt 0 0, Finset.mem_image.mpr ⟨(0, 0), ?_, rfl⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨hR, hR⟩

theorem norm_gaussPt_le (r s R : ℕ) (hr : r ≤ R) (hs : s ≤ R) :
    ‖gaussPt r s‖ ≤ 2 * (R : ℝ) := by
  unfold gaussPt
  have hrR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
  have hsR : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs
  calc ‖(r : ℂ) + (s : ℂ) * Complex.I‖
      ≤ ‖(r : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = (r : ℝ) + (s : ℝ) := by simp
    _ ≤ (R : ℝ) + (R : ℝ) := add_le_add hrR hsR
    _ = 2 * (R : ℝ) := by ring

theorem gaussSet_sep {R : ℕ} :
    ∀ a ∈ gaussSet R, ∀ b ∈ gaussSet R, a ≠ b → (1 : ℝ) ≤ ‖a - b‖ := by
  intro a ha b hb hab
  obtain ⟨⟨r₁, s₁⟩, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨r₂, s₂⟩, _, rfl⟩ := Finset.mem_image.mp hb
  have hne : r₁ ≠ r₂ ∨ s₁ ≠ s₂ := by
    by_contra hcon
    push Not at hcon
    apply hab
    rw [hcon.1, hcon.2]
  rcases hne with hr | hs
  · have hre : (gaussPt r₁ s₁ - gaussPt r₂ s₂).re = ((r₁ : ℤ) - (r₂ : ℤ) : ℤ) := by
      simp [gaussPt]
    have h1 : (1 : ℝ) ≤ |(gaussPt r₁ s₁ - gaussPt r₂ s₂).re| := by
      rw [hre]
      exact_mod_cast Int.one_le_abs (show (r₁ : ℤ) - (r₂ : ℤ) ≠ 0 by omega)
    exact h1.trans (Complex.abs_re_le_norm _)
  · have him : (gaussPt r₁ s₁ - gaussPt r₂ s₂).im = ((s₁ : ℤ) - (s₂ : ℤ) : ℤ) := by
      simp [gaussPt]
    have h1 : (1 : ℝ) ≤ |(gaussPt r₁ s₁ - gaussPt r₂ s₂).im| := by
      rw [him]
      exact_mod_cast Int.one_le_abs (show (s₁ : ℤ) - (s₂ : ℤ) ≠ 0 by omega)
    exact h1.trans (Complex.abs_im_le_norm _)

/-- Exponential polynomial auxiliary function for `e^π`:
`F(z) = ∑_{k < K, l < L} (∑_{j < d} c_{k,l,j} (e^π)^j) exp(π (l + k i) z)`. -/
def auxFn (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (z : ℂ) : ℂ :=
  ∑ k : Fin K, ∑ l : Fin L,
    (∑ j : Fin d, (c k l j : ℂ) * expPiC ^ (j : ℕ)) *
      Complex.exp ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * z)

/-- Real-part polynomial `V_{r,s,t} ∈ ℤ[X]` encoding `e^{π K s} F^{(t)}(r + s i)`. -/
def derivPolyRe (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) : ℤ[X] :=
  ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d,
    Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).1) *
      Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)

/-- Imaginary-part polynomial `W_{r,s,t} ∈ ℤ[X]` encoding `e^{π K s} F^{(t)}(r + s i)`. -/
def derivPolyIm (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) : ℤ[X] :=
  ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d,
    Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).2) *
      Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)

theorem differentiable_auxFn (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) :
    Differentiable ℂ (auxFn K L d c) := by
  unfold auxFn
  refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ => ?_
  exact differentiable_const _ |>.mul (Complex.differentiable_exp.comp
    (differentiable_const _ |>.mul differentiable_id))

theorem derivPolyRe_sub (K L d : ℕ) (c₁ c₂ : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) :
    derivPolyRe K L d (fun k l j => c₁ k l j - c₂ k l j) r s t =
      derivPolyRe K L d c₁ r s t - derivPolyRe K L d c₂ r s t := by
  dsimp only [derivPolyRe]
  simp only [sub_mul, map_sub, ← Finset.sum_sub_distrib]

theorem derivPolyIm_sub (K L d : ℕ) (c₁ c₂ : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) :
    derivPolyIm K L d (fun k l j => c₁ k l j - c₂ k l j) r s t =
      derivPolyIm K L d c₁ r s t - derivPolyIm K L d c₂ r s t := by
  dsimp only [derivPolyIm]
  simp only [sub_mul, map_sub, ← Finset.sum_sub_distrib]

theorem natDegree_derivPolyRe_le (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) :
    (derivPolyRe K L d c r s t).natDegree ≤ K * s + L * r + d := by
  dsimp only [derivPolyRe]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hk : K - k.1 ≤ K := Nat.sub_le K k.1
  have hl : l.1 ≤ L := l.isLt.le
  have hj : j.1 ≤ d := j.isLt.le
  nlinarith

theorem natDegree_derivPolyIm_le (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) :
    (derivPolyIm K L d c r s t).natDegree ≤ K * s + L * r + d := by
  dsimp only [derivPolyIm]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hk : K - k.1 ≤ K := Nat.sub_le K k.1
  have hl : l.1 ≤ L := l.isLt.le
  have hj : j.1 ≤ d := j.isLt.le
  nlinarith

theorem polyLen_derivPolyRe_le {K L d B_c : ℕ} (c : Fin K → Fin L → Fin d → ℤ)
    (hc : ∀ k l j, (c k l j).natAbs ≤ B_c) (r s t : ℕ) :
    PiTower.PiTowerTrdegTwo.polyLen (derivPolyRe K L d c r s t) ≤
      K * L * d * (K + L) ^ t * B_c := by
  dsimp only [derivPolyRe]
  refine (PiTower.PiTowerTrdegTwo.polyLen_sum_le _ _).trans ?_
  have hk_bd : ∀ k : Fin K,
      PiTower.PiTowerTrdegTwo.polyLen (∑ l : Fin L, ∑ j : Fin d,
        Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).1) *
          Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)) ≤
        L * d * (K + L) ^ t * B_c := by
    intro k
    refine (PiTower.PiTowerTrdegTwo.polyLen_sum_le _ _).trans ?_
    have hl_bd : ∀ l : Fin L,
        PiTower.PiTowerTrdegTwo.polyLen (∑ j : Fin d,
          Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).1) *
            Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)) ≤
          d * (K + L) ^ t * B_c := by
      intro l
      refine (PiTower.PiTowerTrdegTwo.polyLen_sum_le _ _).trans ?_
      have hj_bd : ∀ j : Fin d,
          PiTower.PiTowerTrdegTwo.polyLen
            (Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).1) *
              Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)) ≤
            (K + L) ^ t * B_c := by
        intro j
        rw [PiTower.PiTowerTrdegTwo.polyLen_C_mul_X_pow, Int.natAbs_mul, Int.natAbs_mul]
        have hsgn : ((-1 : ℤ) ^ (k.1 * r + l.1 * s)).natAbs = 1 := by
          rw [Int.natAbs_pow]; simp
        rw [hsgn, mul_one]
        have hg : (gaussPow l.1 k.1 t).1.natAbs ≤ (K + L) ^ t :=
          (natAbs_gaussPow_le l.1 k.1 t).1.trans
            (Nat.pow_le_pow_left (by have := k.isLt; have := l.isLt; omega) t)
        calc (c k l j).natAbs * (gaussPow l.1 k.1 t).1.natAbs
            ≤ B_c * (K + L) ^ t := Nat.mul_le_mul (hc k l j) hg
          _ = (K + L) ^ t * B_c := Nat.mul_comm _ _
      calc ∑ j : Fin d, PiTower.PiTowerTrdegTwo.polyLen _
          ≤ ∑ _j : Fin d, (K + L) ^ t * B_c := Finset.sum_le_sum fun j _ => hj_bd j
        _ = d * ((K + L) ^ t * B_c) := by simp
        _ = d * (K + L) ^ t * B_c := by ring
    calc ∑ l : Fin L, PiTower.PiTowerTrdegTwo.polyLen _
        ≤ ∑ _l : Fin L, d * (K + L) ^ t * B_c := Finset.sum_le_sum fun l _ => hl_bd l
      _ = L * (d * (K + L) ^ t * B_c) := by simp
      _ = L * d * (K + L) ^ t * B_c := by ring
  calc ∑ k : Fin K, PiTower.PiTowerTrdegTwo.polyLen _
      ≤ ∑ _k : Fin K, L * d * (K + L) ^ t * B_c := Finset.sum_le_sum fun k _ => hk_bd k
    _ = K * (L * d * (K + L) ^ t * B_c) := by simp
    _ = K * L * d * (K + L) ^ t * B_c := by ring

theorem polyLen_derivPolyIm_le {K L d B_c : ℕ} (c : Fin K → Fin L → Fin d → ℤ)
    (hc : ∀ k l j, (c k l j).natAbs ≤ B_c) (r s t : ℕ) :
    PiTower.PiTowerTrdegTwo.polyLen (derivPolyIm K L d c r s t) ≤
      K * L * d * (K + L) ^ t * B_c := by
  dsimp only [derivPolyIm]
  refine (PiTower.PiTowerTrdegTwo.polyLen_sum_le _ _).trans ?_
  have hk_bd : ∀ k : Fin K,
      PiTower.PiTowerTrdegTwo.polyLen (∑ l : Fin L, ∑ j : Fin d,
        Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).2) *
          Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)) ≤
        L * d * (K + L) ^ t * B_c := by
    intro k
    refine (PiTower.PiTowerTrdegTwo.polyLen_sum_le _ _).trans ?_
    have hl_bd : ∀ l : Fin L,
        PiTower.PiTowerTrdegTwo.polyLen (∑ j : Fin d,
          Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).2) *
            Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)) ≤
          d * (K + L) ^ t * B_c := by
      intro l
      refine (PiTower.PiTowerTrdegTwo.polyLen_sum_le _ _).trans ?_
      have hj_bd : ∀ j : Fin d,
          PiTower.PiTowerTrdegTwo.polyLen
            (Polynomial.C (c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).2) *
              Polynomial.X ^ (j.1 + l.1 * r + (K - k.1) * s)) ≤
            (K + L) ^ t * B_c := by
        intro j
        rw [PiTower.PiTowerTrdegTwo.polyLen_C_mul_X_pow, Int.natAbs_mul, Int.natAbs_mul]
        have hsgn : ((-1 : ℤ) ^ (k.1 * r + l.1 * s)).natAbs = 1 := by
          rw [Int.natAbs_pow]; simp
        rw [hsgn, mul_one]
        have hg : (gaussPow l.1 k.1 t).2.natAbs ≤ (K + L) ^ t :=
          (natAbs_gaussPow_le l.1 k.1 t).2.trans
            (Nat.pow_le_pow_left (by have := k.isLt; have := l.isLt; omega) t)
        calc (c k l j).natAbs * (gaussPow l.1 k.1 t).2.natAbs
            ≤ B_c * (K + L) ^ t := Nat.mul_le_mul (hc k l j) hg
          _ = (K + L) ^ t * B_c := Nat.mul_comm _ _
      calc ∑ j : Fin d, PiTower.PiTowerTrdegTwo.polyLen _
          ≤ ∑ _j : Fin d, (K + L) ^ t * B_c := Finset.sum_le_sum fun j _ => hj_bd j
        _ = d * ((K + L) ^ t * B_c) := by simp
        _ = d * (K + L) ^ t * B_c := by ring
    calc ∑ l : Fin L, PiTower.PiTowerTrdegTwo.polyLen _
        ≤ ∑ _l : Fin L, d * (K + L) ^ t * B_c := Finset.sum_le_sum fun l _ => hl_bd l
      _ = L * (d * (K + L) ^ t * B_c) := by simp
      _ = L * d * (K + L) ^ t * B_c := by ring
  calc ∑ k : Fin K, PiTower.PiTowerTrdegTwo.polyLen _
      ≤ ∑ _k : Fin K, L * d * (K + L) ^ t * B_c := Finset.sum_le_sum fun k _ => hk_bd k
    _ = K * (L * d * (K + L) ^ t * B_c) := by simp
    _ = K * L * d * (K + L) ^ t * B_c := by ring

theorem polyNorm_derivPolyRe_le {K L d B_c : ℕ} (c : Fin K → Fin L → Fin d → ℤ)
    (hc : ∀ k l j, (c k l j).natAbs ≤ B_c) (r s t : ℕ) :
    polyNorm (derivPolyRe K L d c r s t) ≤ K * L * d * (K + L) ^ t * B_c :=
  (polyNorm_le_polyLen _).trans (polyLen_derivPolyRe_le c hc r s t)

theorem polyNorm_derivPolyIm_le {K L d B_c : ℕ} (c : Fin K → Fin L → Fin d → ℤ)
    (hc : ∀ k l j, (c k l j).natAbs ≤ B_c) (r s t : ℕ) :
    polyNorm (derivPolyIm K L d c r s t) ≤ K * L * d * (K + L) ^ t * B_c :=
  (polyNorm_le_polyLen _).trans (polyLen_derivPolyIm_le c hc r s t)

theorem iteratedDeriv_auxFn_gaussPt (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ)
    (r s t : ℕ) :
    expPiC ^ (K * s) * iteratedDeriv t (auxFn K L d c) (gaussPt r s) =
      (Real.pi : ℂ) ^ t *
        (Polynomial.aeval expPiC (derivPolyRe K L d c r s t) +
          Complex.I * Polynomial.aeval expPiC (derivPolyIm K L d c r s t)) := by
  let term : Fin K → Fin L → ℂ → ℂ := fun k l z =>
    (∑ j : Fin d, (c k l j : ℂ) * expPiC ^ (j : ℕ)) *
      Complex.exp ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * z)
  have haux_eq : auxFn K L d c = fun z => ∑ k : Fin K, ∑ l : Fin L, term k l z := rfl
  have hdiff_term : ∀ k : Fin K, ∀ l : Fin L, ContDiff ℂ ⊤ (term k l) := fun k l =>
    contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hdiff_k : ∀ k : Fin K, ContDiff ℂ ⊤ (fun z => ∑ l : Fin L, term k l z) := fun k =>
    ContDiff.sum fun l _ => hdiff_term k l
  have hfun1 : (fun z => ∑ k : Fin K, ∑ l : Fin L, term k l z) =
      ∑ k : Fin K, fun z => ∑ l : Fin L, term k l z := by
    ext z; simp
  have hfun2 : ∀ k : Fin K, (fun z => ∑ l : Fin L, term k l z) = ∑ l : Fin L, term k l := by
    intro k; ext z; simp
  rw [haux_eq, hfun1, iteratedDeriv_sum (fun k _ => ((hdiff_k k).of_le le_top).contDiffAt)]
  have hsum2 : ∀ k : Fin K,
      iteratedDeriv t (fun z => ∑ l : Fin L, term k l z) (gaussPt r s) =
        ∑ l : Fin L, iteratedDeriv t (term k l) (gaussPt r s) := by
    intro k
    rw [hfun2 k]
    exact iteratedDeriv_sum fun l _ => ((hdiff_term k l).of_le le_top).contDiffAt
  simp_rw [hsum2]
  have hterm_deriv : ∀ (k : Fin K) (l : Fin L),
      expPiC ^ (K * s) * iteratedDeriv t (term k l) (gaussPt r s) =
        (Real.pi : ℂ) ^ t *
          (∑ j : Fin d,
              ((c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).1 : ℤ) : ℂ) *
                expPiC ^ (j.1 + l.1 * r + (K - k.1) * s) +
            Complex.I * ∑ j : Fin d,
              ((c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).2 : ℤ) : ℂ) *
                expPiC ^ (j.1 + l.1 * r + (K - k.1) * s)) := by
    intro k l
    let ω : ℂ := (Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I)
    let coeff : ℂ := ∑ j : Fin d, (c k l j : ℂ) * expPiC ^ (j : ℕ)
    have hcomp : term k l = fun z => coeff * Complex.exp (ω * z) := rfl
    have hdiff_exp : ContDiffAt ℂ t (fun z : ℂ => Complex.exp (ω * z)) (gaussPt r s) :=
      ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).contDiffAt
    rw [hcomp, iteratedDeriv_const_mul coeff hdiff_exp]
    have hexp_deriv : iteratedDeriv t (fun z : ℂ => Complex.exp (ω * z)) (gaussPt r s) =
        ω ^ t * Complex.exp (ω * gaussPt r s) := by
      simp [iteratedDeriv_cexp_const_mul]
    rw [hexp_deriv]
    have hω_pow : ω ^ t = (Real.pi : ℂ) ^ t *
        (((gaussPow l.1 k.1 t).1 : ℂ) + Complex.I * ((gaussPow l.1 k.1 t).2 : ℂ)) := by
      dsimp only [ω]
      rw [mul_pow, gaussPow_eq]
    have hexp_pt : expPiC ^ (K * s) * Complex.exp (ω * gaussPt r s) =
        ((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) * expPiC ^ (l.1 * r + (K - k.1) * s) := by
      have hks : k.1 * s ≤ K * s := Nat.mul_le_mul_right s k.isLt.le
      have hsub_cast : (((K - k.1) * s : ℕ) : ℂ) = (K * s : ℂ) - (k.1 * s : ℂ) := by
        rw [Nat.sub_mul, Nat.cast_sub hks, Nat.cast_mul, Nat.cast_mul]
      have harg : ((K * s : ℕ) : ℂ) * (Real.pi : ℂ) + ω * gaussPt r s =
          (((l.1 * r + (K - k.1) * s : ℕ) : ℂ) * (Real.pi : ℂ)) +
            (((k.1 * r + l.1 * s : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
        dsimp only [ω, gaussPt]
        push_cast [hsub_cast]
        linear_combination (Real.pi : ℂ) * (k.1 : ℂ) * (s : ℂ) * Complex.I_sq
      have hpow_exp : expPiC ^ (K * s) = Complex.exp (((K * s : ℕ) : ℂ) * (Real.pi : ℂ)) := by
        unfold expPiC
        rw [← Complex.exp_nat_mul]
      have hpow_exp2 : expPiC ^ (l.1 * r + (K - k.1) * s) =
          Complex.exp (((l.1 * r + (K - k.1) * s : ℕ) : ℂ) * (Real.pi : ℂ)) := by
        unfold expPiC
        rw [← Complex.exp_nat_mul]
      have hpow_neg1 : Complex.exp (((k.1 * r + l.1 * s : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) =
          ((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) := by
        rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        push_cast
        rfl
      rw [hpow_exp, ← Complex.exp_add, harg, Complex.exp_add, hpow_exp2, hpow_neg1, mul_comm]
    have hsum_re :
        ((gaussPow l.1 k.1 t).1 : ℂ) * ((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) *
            (coeff * expPiC ^ (l.1 * r + (K - k.1) * s)) =
          ∑ j : Fin d,
            ((c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).1 : ℤ) : ℂ) *
              expPiC ^ (j.1 + l.1 * r + (K - k.1) * s) := by
      dsimp only [coeff]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast [pow_add]
      ring
    have hsum_im :
        ((gaussPow l.1 k.1 t).2 : ℂ) * ((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) *
            (coeff * expPiC ^ (l.1 * r + (K - k.1) * s)) =
          ∑ j : Fin d,
            ((c k l j * (-1 : ℤ) ^ (k.1 * r + l.1 * s) * (gaussPow l.1 k.1 t).2 : ℤ) : ℂ) *
              expPiC ^ (j.1 + l.1 * r + (K - k.1) * s) := by
      dsimp only [coeff]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast [pow_add]
      ring
    calc expPiC ^ (K * s) * (coeff * (ω ^ t * Complex.exp (ω * gaussPt r s)))
        = coeff * ω ^ t * (expPiC ^ (K * s) * Complex.exp (ω * gaussPt r s)) := by ring
      _ = coeff * ((Real.pi : ℂ) ^ t *
            (((gaussPow l.1 k.1 t).1 : ℂ) + Complex.I * ((gaussPow l.1 k.1 t).2 : ℂ))) *
            (((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) * expPiC ^ (l.1 * r + (K - k.1) * s)) := by
          rw [hω_pow, hexp_pt]
      _ = (Real.pi : ℂ) ^ t *
            (((gaussPow l.1 k.1 t).1 : ℂ) * ((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) *
              (coeff * expPiC ^ (l.1 * r + (K - k.1) * s)) +
            Complex.I * (((gaussPow l.1 k.1 t).2 : ℂ) * ((-1 : ℤ) ^ (k.1 * r + l.1 * s) : ℂ) *
              (coeff * expPiC ^ (l.1 * r + (K - k.1) * s)))) := by ring
      _ = _ := by rw [hsum_re, hsum_im]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm_deriv]
  simp_rw [← Finset.mul_sum]
  congr 1
  dsimp only [derivPolyRe, derivPolyIm]
  simp only [map_sum, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
  simp only [eq_intCast, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem norm_auxFn_le {K L d B_c : ℕ} (c : Fin K → Fin L → Fin d → ℤ)
    (hc : ∀ k l j, (c k l j).natAbs ≤ B_c)
    {R_rad : ℝ} (hR : 0 ≤ R_rad) {w : ℂ} (hw : ‖w‖ ≤ R_rad) :
    ‖auxFn K L d c w‖ ≤
      ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
        Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := by
  unfold auxFn
  refine (norm_sum_le _ _).trans ?_
  have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hk_bd : ∀ k : Fin K,
      ‖∑ l : Fin L, (∑ j : Fin d, (c k l j : ℂ) * expPiC ^ (j : ℕ)) *
          Complex.exp ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w)‖ ≤
        (L : ℝ) * (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
          Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := by
    intro k
    refine (norm_sum_le _ _).trans ?_
    have hl_bd : ∀ l : Fin L,
        ‖(∑ j : Fin d, (c k l j : ℂ) * expPiC ^ (j : ℕ)) *
            Complex.exp ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w)‖ ≤
          (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
            Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := by
      intro l
      rw [norm_mul]
      have hcoeff : ‖∑ j : Fin d, (c k l j : ℂ) * expPiC ^ (j : ℕ)‖ ≤
          (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin d, ‖(c k l j : ℂ) * expPiC ^ (j : ℕ)‖
            ≤ ∑ _j : Fin d, (B_c : ℝ) * (Real.exp 4) ^ d := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
                Int.cast_natCast]
              have h1 : ((c k l j).natAbs : ℝ) ≤ (B_c : ℝ) := by exact_mod_cast hc k l j
              have h2 : ‖expPiC‖ ^ (j : ℕ) ≤ (Real.exp 4) ^ d :=
                (pow_le_pow_left₀ (norm_nonneg _) norm_expPiC_le_exp_four _).trans
                  (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) j.isLt.le)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hexp : ‖Complex.exp ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w)‖ ≤
          Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre_le : ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w).re ≤
            ‖(Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        have hkl_norm : ‖(Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I)‖ ≤
            4 * ((K : ℝ) + (L : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          have hlk : ‖(l : ℂ) + (k : ℂ) * Complex.I‖ ≤ (K : ℝ) + (L : ℝ) := by
            calc ‖(l : ℂ) + (k : ℂ) * Complex.I‖
                ≤ ‖(l : ℂ)‖ + ‖(k : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = (l : ℝ) + (k : ℝ) := by simp
              _ ≤ (L : ℝ) + (K : ℝ) := add_le_add (by exact_mod_cast l.isLt.le)
                  (by exact_mod_cast k.isLt.le)
              _ = (K : ℝ) + (L : ℝ) := add_comm _ _
          exact mul_le_mul hpi_le hlk (norm_nonneg _) (by norm_num)
        calc ((Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w).re
            ≤ ‖(Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I) * w‖ := hre_le
          _ = ‖(Real.pi : ℂ) * ((l : ℂ) + (k : ℂ) * Complex.I)‖ * ‖w‖ := norm_mul _ _
          _ ≤ 4 * ((K : ℝ) + (L : ℝ)) * R_rad :=
              mul_le_mul hkl_norm hw (norm_nonneg _) (by positivity)
      exact mul_le_mul hcoeff hexp (by positivity) (by positivity)
    calc ∑ l : Fin L, _ ≤ ∑ _l : Fin L, (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
          Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := Finset.sum_le_sum fun l _ => hl_bd l
      _ = (L : ℝ) * (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
          Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∑ k : Fin K, _ ≤ ∑ _k : Fin K, (L : ℝ) * (d : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
        Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := Finset.sum_le_sum fun k _ => hk_bd k
    _ = ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (Real.exp 4) ^ d *
        Real.exp (4 * ((K : ℝ) + (L : ℝ)) * R_rad) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem norm_iteratedDeriv_auxFn_of_dvd {K L d B_c : ℕ}
    (c : Fin K → Fin L → Fin d → ℤ) (hc : ∀ k l j, (c k l j).natAbs ≤ B_c)
    {Q : ℤ[X]} (hQ_ne : Q ≠ 0)
    {R_bd T r s t D_bd : ℕ} (hr : r ≤ R_bd) (hs : s ≤ R_bd)
    (hD : K * R_bd + L * R_bd + d ≤ D_bd) (ht : t ≤ T)
    (hdvd_re : Q ∣ derivPolyRe K L d c r s t)
    (hdvd_im : Q ∣ derivPolyIm K L d c r s t) :
    ‖iteratedDeriv t (auxFn K L d c) (gaussPt r s)‖ ≤
      2 * (4 : ℝ) ^ T * (((D_bd + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D_bd *
        ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ) *
        ‖Polynomial.aeval expPiC Q‖ := by
  let V := derivPolyRe K L d c r s t
  let W := derivPolyIm K L d c r s t
  have hV_deg : V.natDegree ≤ D_bd := by
    refine (natDegree_derivPolyRe_le K L d c r s t).trans ?_
    have : K * s + L * r + d ≤ K * R_bd + L * R_bd + d := by gcongr
    exact this.trans hD
  have hW_deg : W.natDegree ≤ D_bd := by
    refine (natDegree_derivPolyIm_le K L d c r s t).trans ?_
    have : K * s + L * r + d ≤ K * R_bd + L * R_bd + d := by gcongr
    exact this.trans hD
  have hV_norm_nat : polyNorm V ≤ K * L * d * (K + L) ^ T * B_c := by
    by_cases h0 : K + L = 0
    · have hK0 : K = 0 := by omega
      have h1 := polyNorm_derivPolyRe_le c hc r s t
      have hlhs : K * L * d * (K + L) ^ t * B_c = 0 := by simp [hK0]
      have hrhs : K * L * d * (K + L) ^ T * B_c = 0 := by simp [hK0]
      dsimp only [V]
      omega
    · have hKLt : (K + L) ^ t ≤ (K + L) ^ T := Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) ht
      exact (polyNorm_derivPolyRe_le c hc r s t).trans (by gcongr)
  have hW_norm_nat : polyNorm W ≤ K * L * d * (K + L) ^ T * B_c := by
    by_cases h0 : K + L = 0
    · have hK0 : K = 0 := by omega
      have h1 := polyNorm_derivPolyIm_le c hc r s t
      have hlhs : K * L * d * (K + L) ^ t * B_c = 0 := by simp [hK0]
      have hrhs : K * L * d * (K + L) ^ T * B_c = 0 := by simp [hK0]
      dsimp only [W]
      omega
    · have hKLt : (K + L) ^ t ≤ (K + L) ^ T := Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) ht
      exact (polyNorm_derivPolyIm_le c hc r s t).trans (by gcongr)
  have hV_norm : (polyNorm V : ℝ) ≤ ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ) := by
    exact_mod_cast hV_norm_nat
  have hW_norm : (polyNorm W : ℝ) ≤ ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ) := by
    exact_mod_cast hW_norm_nat
  have hmax : (2 * max 1 ‖expPiC‖) ^ D_bd ≤ (2 * Real.exp 4) ^ D_bd :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left max_one_norm_expPiC_le (by norm_num)) D_bd
  have hV_ev : ‖Polynomial.aeval expPiC V‖ ≤
      (((D_bd + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D_bd *
        (((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ)) *
        ‖Polynomial.aeval expPiC Q‖ :=
    (PiTower.Round8EffectivePiAndLogTwoMeasures.norm_aeval_le_of_dvd hQ_ne hV_deg hdvd_re expPiC).trans
      (by gcongr)
  have hW_ev : ‖Polynomial.aeval expPiC W‖ ≤
      (((D_bd + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D_bd *
        (((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ)) *
        ‖Polynomial.aeval expPiC Q‖ :=
    (PiTower.Round8EffectivePiAndLogTwoMeasures.norm_aeval_le_of_dvd hQ_ne hW_deg hdvd_im expPiC).trans
      (by gcongr)
  have hid := congrArg norm (iteratedDeriv_auxFn_gaussPt K L d c r s t)
  rw [norm_mul, norm_pow, norm_mul, norm_pow] at hid
  have hexp_ge1 : (1 : ℝ) ≤ ‖expPiC‖ ^ (K * s) := one_le_pow₀ one_le_norm_expPiC
  have hpi_bd : ‖(Real.pi : ℂ)‖ ^ t ≤ (4 : ℝ) ^ T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le t).trans
      (pow_le_pow_right₀ (by norm_num) ht)
  have hsum_ev : ‖Polynomial.aeval expPiC V + Complex.I * Polynomial.aeval expPiC W‖ ≤
      2 * (((D_bd + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D_bd *
        ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ) *
        ‖Polynomial.aeval expPiC Q‖ := by
    calc ‖Polynomial.aeval expPiC V + Complex.I * Polynomial.aeval expPiC W‖
        ≤ ‖Polynomial.aeval expPiC V‖ + ‖Complex.I * Polynomial.aeval expPiC W‖ := norm_add_le _ _
      _ = ‖Polynomial.aeval expPiC V‖ + ‖Polynomial.aeval expPiC W‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ _ := by linarith only [hV_ev, hW_ev]
  calc ‖iteratedDeriv t (auxFn K L d c) (gaussPt r s)‖
      ≤ ‖expPiC‖ ^ (K * s) * ‖iteratedDeriv t (auxFn K L d c) (gaussPt r s)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hexp_ge1
    _ = ‖(Real.pi : ℂ)‖ ^ t * ‖Polynomial.aeval expPiC V + Complex.I * Polynomial.aeval expPiC W‖ := hid
    _ ≤ (4 : ℝ) ^ T * (2 * (((D_bd + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D_bd *
          ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_c : ℝ) *
          ‖Polynomial.aeval expPiC Q‖) :=
        mul_le_mul hpi_bd hsum_ev (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ExpPiAuxInfra

/-! ## Part 2: Pure-`ℤ[X]` Re/Im Conjugate Pigeonhole (`K * L = 6 * R₀^2 * T`) -/

section ExpPiPigeonhole

private theorem exists_pigeon_box_step_exppi
    {Q : ℤ[X]} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    (d R₀ T K L D₀ q_deg N₀ B_pigeon : ℕ)
    (U₀ δ_res C_box : ℝ)
    (hd_eq : d = Q.natDegree)
    (hR₀_ge1 : 1 ≤ R₀) (hT_ge1 : 1 ≤ T) (hK_ge1 : 1 ≤ K) (hL_ge1 : 1 ≤ L)
    (hKL_eq : K * L = 6 * R₀ ^ 2 * T)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d)
    (hq_eq : q_deg = D₀ / d + 1)
    (hN₀_eq : N₀ = d * q_deg)
    (hδ_eq : δ_res = ((polyMahlerInt Q) ^ q_deg)⁻¹)
    (hU₀_eq : U₀ = (K : ℝ) * (L : ℝ) * (d : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T)
    (hC_eq : C_box = 4 * U₀ / δ_res + 5)
    (hB_eq : B_pigeon = Nat.ceil (C_box ^ 2) + 1)
    (hBp_ge1 : 1 ≤ B_pigeon) :
    ∃ c : Fin K → Fin L → Fin d → ℤ,
      (∃ k l j, c k l j ≠ 0) ∧
      (∀ k l j, (c k l j).natAbs ≤ B_pigeon) ∧
      (∀ (r s t : ℕ), r < R₀ → s < R₀ → t < T →
        Q ∣ derivPolyRe K L d c r s t ∧ Q ∣ derivPolyIm K L d c r s t) := by
  subst hd_eq
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hmQ_pos : 0 < polyMahlerInt Q := polyMahlerInt_pos_of_ne_zero hQ_ne
  have hδ_pos : 0 < δ_res := by rw [hδ_eq]; positivity
  have hD₀_le_N₀ : D₀ ≤ N₀ := by
    rw [hN₀_eq, hq_eq, mul_add, mul_one]
    have hdiv := Nat.div_add_mod D₀ Q.natDegree
    have hmod := Nat.mod_lt D₀ (by omega : 0 < Q.natDegree)
    omega
  have hsplits : (Q.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hcard : (Q.map (Int.castRingHom ℂ)).roots.toList.length = Q.natDegree := by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  let α_root : Fin Q.natDegree → ℂ := fun i =>
    (Q.map (Int.castRingHom ℂ)).roots.toList[i.1]'(by omega)
  have hmem_α : ∀ a ∈ (Q.map (Int.castRingHom ℂ)).roots, ∃ i : Fin Q.natDegree, α_root i = a := by
    intro a ha
    rw [← Multiset.mem_toList] at ha
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨k, by omega⟩, heq⟩
  let step : ℝ := δ_res / 2
  have hstep_pos : 0 < step := by positivity
  let M_box : ℕ := Nat.ceil (U₀ * (B_pigeon : ℝ) / step) + 1
  let evalCoord : (Fin K → Fin L → Fin Q.natDegree → Fin (B_pigeon + 1)) →
      (Fin R₀ × Fin R₀ × Fin T × Fin Q.natDegree × Fin 4) → ℝ := fun c ⟨r, s, t, i, coord⟩ =>
    let c_int : Fin K → Fin L → Fin Q.natDegree → ℤ := fun k l j => (c k l j : ℤ)
    match coord with
    | ⟨0, _⟩ => (Polynomial.aeval (α_root i) (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1)).re /
        (max 1 ‖α_root i‖) ^ N₀
    | ⟨1, _⟩ => (Polynomial.aeval (α_root i) (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1)).im /
        (max 1 ‖α_root i‖) ^ N₀
    | ⟨2, _⟩ => (Polynomial.aeval (α_root i) (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1)).re /
        (max 1 ‖α_root i‖) ^ N₀
    | ⟨3, _⟩ => (Polynomial.aeval (α_root i) (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1)).im /
        (max 1 ‖α_root i‖) ^ N₀
  have heval_bd : ∀ c idx, |evalCoord c idx| ≤ U₀ * (B_pigeon : ℝ) := by
    intro c ⟨r, s, t, i, coord⟩
    let c_int : Fin K → Fin L → Fin Q.natDegree → ℤ := fun k l j => (c k l j : ℤ)
    have hc_bd : ∀ k l j, (c_int k l j).natAbs ≤ B_pigeon := fun k l j => by
      dsimp only [c_int]
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_iff.mp (c k l j).isLt
    have hV_deg : (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1).natDegree ≤ N₀ := by
      refine (natDegree_derivPolyRe_le K L Q.natDegree c_int r.1 s.1 t.1).trans ?_
      have : K * s.1 + L * r.1 ≤ K * R₀ + L * R₀ := by gcongr; exact s.isLt.le; exact r.isLt.le
      omega
    have hW_deg : (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1).natDegree ≤ N₀ := by
      refine (natDegree_derivPolyIm_le K L Q.natDegree c_int r.1 s.1 t.1).trans ?_
      have : K * s.1 + L * r.1 ≤ K * R₀ + L * R₀ := by gcongr; exact s.isLt.le; exact r.isLt.le
      omega
    have hKLt : (K + L) ^ t.1 ≤ (K + L) ^ T :=
      Nat.pow_le_pow_right (by omega) t.isLt.le
    have hlen_V : (PiTower.PiTowerTrdegTwo.polyLen (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1) : ℝ) ≤
        U₀ * (B_pigeon : ℝ) := by
      have h1 : PiTower.PiTowerTrdegTwo.polyLen (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1) ≤
          K * L * Q.natDegree * (K + L) ^ T * B_pigeon :=
        (polyLen_derivPolyRe_le c_int hc_bd r.1 s.1 t.1).trans (by gcongr)
      rw [hU₀_eq]
      exact_mod_cast h1
    have hlen_W : (PiTower.PiTowerTrdegTwo.polyLen (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1) : ℝ) ≤
        U₀ * (B_pigeon : ℝ) := by
      have h1 : PiTower.PiTowerTrdegTwo.polyLen (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1) ≤
          K * L * Q.natDegree * (K + L) ^ T * B_pigeon :=
        (polyLen_derivPolyIm_le c_int hc_bd r.1 s.1 t.1).trans (by gcongr)
      rw [hU₀_eq]
      exact_mod_cast h1
    have hpow_pos : 0 < (max 1 ‖α_root i‖) ^ N₀ := pow_pos (by positivity) N₀
    have hV_norm : ‖Polynomial.aeval (α_root i) (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1)‖ /
        (max 1 ‖α_root i‖) ^ N₀ ≤ U₀ * (B_pigeon : ℝ) := by
      rw [div_le_iff₀ hpow_pos]
      have hev := PiTower.PiTowerTrdegTwo.norm_aeval_le_polyLen (α_root i)
        (derivPolyRe K L Q.natDegree c_int r.1 s.1 t.1)
        (le_max_left 1 ‖α_root i‖) (le_max_right 1 ‖α_root i‖) hV_deg
      exact hev.trans (mul_le_mul_of_nonneg_right hlen_V (by positivity))
    have hW_norm : ‖Polynomial.aeval (α_root i) (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1)‖ /
        (max 1 ‖α_root i‖) ^ N₀ ≤ U₀ * (B_pigeon : ℝ) := by
      rw [div_le_iff₀ hpow_pos]
      have hev := PiTower.PiTowerTrdegTwo.norm_aeval_le_polyLen (α_root i)
        (derivPolyIm K L Q.natDegree c_int r.1 s.1 t.1)
        (le_max_left 1 ‖α_root i‖) (le_max_right 1 ‖α_root i‖) hW_deg
      exact hev.trans (mul_le_mul_of_nonneg_right hlen_W (by positivity))
    fin_cases coord <;> dsimp only [evalCoord]
    · rw [abs_div, abs_of_pos hpow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpow_pos.le).trans hV_norm
    · rw [abs_div, abs_of_pos hpow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hpow_pos.le).trans hV_norm
    · rw [abs_div, abs_of_pos hpow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpow_pos.le).trans hW_norm
    · rw [abs_div, abs_of_pos hpow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hpow_pos.le).trans hW_norm
  have hbox_nat : ∀ c idx, (0 : ℤ) ≤ Int.floor (evalCoord c idx / step) + (M_box : ℤ) ∧
      Int.floor (evalCoord c idx / step) + (M_box : ℤ) < ((2 * M_box + 1 : ℕ) : ℤ) := by
    intro c idx
    have hbd := heval_bd c idx
    have hdiv_bd : |evalCoord c idx / step| ≤ U₀ * (B_pigeon : ℝ) / step := by
      rw [abs_div, abs_of_pos hstep_pos]
      exact div_le_div_of_nonneg_right hbd hstep_pos.le
    have hM_ge : U₀ * (B_pigeon : ℝ) / step < (M_box : ℝ) := by
      dsimp only [M_box]
      have := Nat.le_ceil (U₀ * (B_pigeon : ℝ) / step)
      push_cast; linarith
    have h1 : -(M_box : ℝ) ≤ evalCoord c idx / step := by linarith [(abs_le.mp hdiv_bd).1, hM_ge]
    have h2 : evalCoord c idx / step < (M_box : ℝ) + 1 := by linarith [(abs_le.mp hdiv_bd).2, hM_ge]
    have hf1 : -(M_box : ℤ) ≤ Int.floor (evalCoord c idx / step) :=
      Int.le_floor.mpr (by exact_mod_cast h1)
    have hf2 : Int.floor (evalCoord c idx / step) < (M_box : ℤ) + 1 :=
      Int.floor_lt.mpr (by exact_mod_cast h2)
    push_cast; omega
  let boxMap : (Fin K → Fin L → Fin Q.natDegree → Fin (B_pigeon + 1)) →
      (Fin R₀ × Fin R₀ × Fin T × Fin Q.natDegree × Fin 4 → Fin (2 * M_box + 1)) := fun c idx =>
    ⟨(Int.floor (evalCoord c idx / step) + (M_box : ℤ)).toNat, by have := hbox_nat c idx; omega⟩
  have hcard_lt : Fintype.card (Fin R₀ × Fin R₀ × Fin T × Fin Q.natDegree × Fin 4 → Fin (2 * M_box + 1)) <
      Fintype.card (Fin K → Fin L → Fin Q.natDegree → Fin (B_pigeon + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hbox_le : (2 * M_box + 1 : ℝ) ≤ C_box * ((B_pigeon : ℝ) + 1) := by
      have hU₀_nn : 0 ≤ U₀ := by rw [hU₀_eq]; positivity
      have hceil_lt : (Nat.ceil (U₀ * (B_pigeon : ℝ) / step) : ℝ) <
          U₀ * (B_pigeon : ℝ) / step + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2M : (2 * M_box + 1 : ℝ) < (4 * U₀ / δ_res) * (B_pigeon : ℝ) + 5 := by
        dsimp only [M_box, step]
        dsimp only [step] at hceil_lt
        push_cast
        have hdiv : 2 * (U₀ * (B_pigeon : ℝ) / (δ_res / 2)) = (4 * U₀ / δ_res) * (B_pigeon : ℝ) := by
          field_simp [hδ_pos.ne']; ring
        linarith only [hceil_lt, hdiv]
      have hCB : (4 * U₀ / δ_res) * (B_pigeon : ℝ) + 5 ≤ C_box * ((B_pigeon : ℝ) + 1) := by
        rw [hC_eq]
        have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hBp_ge1
        nlinarith [show (0 : ℝ) ≤ 4 * U₀ / δ_res by positivity]
      linarith only [h2M, hCB]
    have h4_lt_6 : (2 * M_box + 1) ^ 4 < (B_pigeon + 1) ^ 6 := by
      have hC2_lt : C_box ^ 2 < (B_pigeon : ℝ) + 1 := by
        have h := Nat.le_ceil (C_box ^ 2)
        rw [hB_eq]; push_cast; linarith
      have hC4_lt : C_box ^ 4 < ((B_pigeon : ℝ) + 1) ^ 2 := by
        calc C_box ^ 4 = (C_box ^ 2) ^ 2 := by ring
          _ < ((B_pigeon : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ hC2_lt (by positivity) (by norm_num)
      have hR : ((2 * M_box + 1 : ℕ) : ℝ) ^ 4 < ((B_pigeon + 1 : ℕ) : ℝ) ^ 6 := by
        push_cast
        calc ((2 : ℝ) * (M_box : ℝ) + 1) ^ 4 ≤ (C_box * ((B_pigeon : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hbox_le 4
          _ = C_box ^ 4 * ((B_pigeon : ℝ) + 1) ^ 4 := by ring
          _ < ((B_pigeon : ℝ) + 1) ^ 2 * ((B_pigeon : ℝ) + 1) ^ 4 :=
              mul_lt_mul_of_pos_right hC4_lt (by positivity)
          _ = ((B_pigeon : ℝ) + 1) ^ 6 := by ring
      exact_mod_cast hR
    have hN_pos : 1 ≤ R₀ * R₀ * T * Q.natDegree :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR₀_ge1 hR₀_ge1) hT_ge1) hQ_deg
    have hpow_lt : ((2 * M_box + 1) ^ 4) ^ (R₀ * R₀ * T * Q.natDegree) <
        ((B_pigeon + 1) ^ 6) ^ (R₀ * R₀ * T * Q.natDegree) :=
      Nat.pow_lt_pow_left h4_lt_6 (by omega)
    have hlexp : R₀ * (R₀ * (T * (Q.natDegree * 4))) = 4 * (R₀ * R₀ * T * Q.natDegree) := by ring
    have hlexp' : (2 * M_box + 1) ^ (R₀ * (R₀ * (T * (Q.natDegree * 4)))) =
        ((2 * M_box + 1) ^ 4) ^ (R₀ * R₀ * T * Q.natDegree) := by rw [hlexp, pow_mul]
    have hrexp : (((B_pigeon + 1) ^ Q.natDegree) ^ L) ^ K =
        ((B_pigeon + 1) ^ 6) ^ (R₀ * R₀ * T * Q.natDegree) := by
      simp only [← pow_mul]; congr 1
      calc Q.natDegree * L * K = (K * L) * Q.natDegree := by ring
        _ = (6 * R₀ ^ 2 * T) * Q.natDegree := by rw [hKL_eq]
        _ = 6 * (R₀ * R₀ * T * Q.natDegree) := by ring
    rw [hlexp', hrexp]
    exact hpow_lt
  obtain ⟨c₁, c₂, hne12, heq12⟩ := Fintype.exists_ne_map_eq_of_card_lt boxMap hcard_lt
  let c : Fin K → Fin L → Fin Q.natDegree → ℤ := fun k l j => (c₁ k l j : ℤ) - (c₂ k l j : ℤ)
  have hc_ne : ∃ k l j, c k l j ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hne12
    funext k l j; apply Fin.ext
    have := h0 k l j; dsimp only [c] at this; omega
  have hc_bd : ∀ k l j, (c k l j).natAbs ≤ B_pigeon := fun k l j => by
    have h1 : (c₁ k l j : ℤ) ≤ (B_pigeon : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (c₁ k l j).isLt
    have h2 : (c₂ k l j : ℤ) ≤ (B_pigeon : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (c₂ k l j).isLt
    dsimp only [c]
    omega
  have hvan : ∀ (r s t : ℕ), r < R₀ → s < R₀ → t < T →
      Q ∣ derivPolyRe K L Q.natDegree c r s t ∧ Q ∣ derivPolyIm K L Q.natDegree c r s t := by
    intro r s t hr hs ht
    have hV_deg : (derivPolyRe K L Q.natDegree c r s t).natDegree ≤ N₀ := by
      refine (natDegree_derivPolyRe_le K L Q.natDegree c r s t).trans ?_
      have : K * s + L * r ≤ K * R₀ + L * R₀ := by gcongr
      omega
    have hW_deg : (derivPolyIm K L Q.natDegree c r s t).natDegree ≤ N₀ := by
      refine (natDegree_derivPolyIm_le K L Q.natDegree c r s t).trans ?_
      have : K * s + L * r ≤ K * R₀ + L * R₀ := by gcongr
      omega
    have hcoord_lt : ∀ idx, |evalCoord c₁ idx - evalCoord c₂ idx| < step := by
      intro idx
      have hbox := congrArg Fin.val (congrFun heq12 idx)
      dsimp only [boxMap] at hbox
      have hfl1 := hbox_nat c₁ idx
      have hfl2 := hbox_nat c₂ idx
      have hfl_eq : Int.floor (evalCoord c₁ idx / step) = Int.floor (evalCoord c₂ idx / step) := by
        omega
      have ha1 := Int.floor_le (evalCoord c₁ idx / step)
      have ha2 := Int.lt_floor_add_one (evalCoord c₁ idx / step)
      have hb1 := Int.floor_le (evalCoord c₂ idx / step)
      have hb2 := Int.lt_floor_add_one (evalCoord c₂ idx / step)
      rw [hfl_eq] at ha1 ha2
      have hdiv : |evalCoord c₁ idx / step - evalCoord c₂ idx / step| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hstep_pos, div_lt_one hstep_pos] at hdiv
      exact hdiv
    have hroot_V : ∀ a ∈ (Q.map (Int.castRingHom ℂ)).roots,
        ‖Polynomial.aeval a (derivPolyRe K L Q.natDegree c r s t)‖ <
          ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N₀ := by
      intro a ha
      obtain ⟨i, rfl⟩ := hmem_α a ha
      have hsub : Polynomial.aeval (α_root i) (derivPolyRe K L Q.natDegree c r s t) =
          Polynomial.aeval (α_root i) (derivPolyRe K L Q.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t) -
          Polynomial.aeval (α_root i) (derivPolyRe K L Q.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t) := by
        change Polynomial.aeval (α_root i)
            (derivPolyRe K L Q.natDegree (fun k l j => (c₁ k l j : ℤ) - (c₂ k l j : ℤ)) r s t) = _
        rw [derivPolyRe_sub, map_sub]
      rw [hsub]
      have hre := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨0, by norm_num⟩)
      have him := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨1, by norm_num⟩)
      have hpow_pos : 0 < (max 1 ‖α_root i‖) ^ N₀ := pow_pos (by positivity) N₀
      have hnorm : ‖Polynomial.aeval (α_root i)
              (derivPolyRe K L Q.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t) -
            Polynomial.aeval (α_root i)
              (derivPolyRe K L Q.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t)‖ /
            (max 1 ‖α_root i‖) ^ N₀ ≤
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨0, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨0, by norm_num⟩)| +
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨1, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨1, by norm_num⟩)| := by
        have htri := Complex.norm_le_abs_re_add_abs_im
          (Polynomial.aeval (α_root i)
              (derivPolyRe K L Q.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t) -
            Polynomial.aeval (α_root i)
              (derivPolyRe K L Q.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t))
        have hdiv := div_le_div_of_nonneg_right htri hpow_pos.le
        have hsub_div : ∀ x y : ℝ, |x - y| / ((max 1 ‖α_root i‖) ^ N₀) =
            |x / ((max 1 ‖α_root i‖) ^ N₀) - y / ((max 1 ‖α_root i‖) ^ N₀)| := by
          intro x y; rw [← sub_div, abs_div, abs_of_pos hpow_pos]
        simpa [evalCoord, Complex.sub_re, Complex.sub_im, add_div, hsub_div] using hdiv
      have h2step : step + step = ((polyMahlerInt Q) ^ q_deg)⁻¹ := by
        dsimp only [step]; rw [hδ_eq]; ring
      rw [← div_lt_iff₀ hpow_pos]
      linarith only [hnorm, hre, him, h2step]
    have hroot_W : ∀ a ∈ (Q.map (Int.castRingHom ℂ)).roots,
        ‖Polynomial.aeval a (derivPolyIm K L Q.natDegree c r s t)‖ <
          ((polyMahlerInt Q) ^ q_deg)⁻¹ * (max 1 ‖a‖) ^ N₀ := by
      intro a ha
      obtain ⟨i, rfl⟩ := hmem_α a ha
      have hsub : Polynomial.aeval (α_root i) (derivPolyIm K L Q.natDegree c r s t) =
          Polynomial.aeval (α_root i) (derivPolyIm K L Q.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t) -
          Polynomial.aeval (α_root i) (derivPolyIm K L Q.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t) := by
        change Polynomial.aeval (α_root i)
            (derivPolyIm K L Q.natDegree (fun k l j => (c₁ k l j : ℤ) - (c₂ k l j : ℤ)) r s t) = _
        rw [derivPolyIm_sub, map_sub]
      rw [hsub]
      have hre := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨2, by norm_num⟩)
      have him := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨3, by norm_num⟩)
      have hpow_pos : 0 < (max 1 ‖α_root i‖) ^ N₀ := pow_pos (by positivity) N₀
      have hnorm : ‖Polynomial.aeval (α_root i)
              (derivPolyIm K L Q.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t) -
            Polynomial.aeval (α_root i)
              (derivPolyIm K L Q.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t)‖ /
            (max 1 ‖α_root i‖) ^ N₀ ≤
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨2, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨2, by norm_num⟩)| +
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨3, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨3, by norm_num⟩)| := by
        have htri := Complex.norm_le_abs_re_add_abs_im
          (Polynomial.aeval (α_root i)
              (derivPolyIm K L Q.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t) -
            Polynomial.aeval (α_root i)
              (derivPolyIm K L Q.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t))
        have hdiv := div_le_div_of_nonneg_right htri hpow_pos.le
        have hsub_div : ∀ x y : ℝ, |x - y| / ((max 1 ‖α_root i‖) ^ N₀) =
            |x / ((max 1 ‖α_root i‖) ^ N₀) - y / ((max 1 ‖α_root i‖) ^ N₀)| := by
          intro x y; rw [← sub_div, abs_div, abs_of_pos hpow_pos]
        simpa [evalCoord, Complex.sub_re, Complex.sub_im, add_div, hsub_div] using hdiv
      have h2step : step + step = ((polyMahlerInt Q) ^ q_deg)⁻¹ := by
        dsimp only [step]; rw [hδ_eq]; ring
      rw [← div_lt_iff₀ hpow_pos]
      linarith only [hnorm, hre, him, h2step]
    exact ⟨PiTower.Round8EffectivePiAndLogTwoMeasures.dvd_of_eval_roots_small
        hQ_prim hQ_irr hQ_deg hV_deg hN₀_eq.symm hroot_V,
      PiTower.Round8EffectivePiAndLogTwoMeasures.dvd_of_eval_roots_small
        hQ_prim hQ_irr hQ_deg hW_deg hN₀_eq.symm hroot_W⟩
  exact ⟨c, hc_ne, hc_bd, hvan⟩

private theorem exists_b_pigeon_exp_bound_exppi
    (d H h_eff b R₀ u T K L D₀ q_deg B_pigeon : ℕ)
    (M_Q U₀ δ_res C_box : ℝ)
    (hd_ge1 : 1 ≤ d) (hH_ge1 : 1 ≤ H) (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hh_eff_bound : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ))
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2) (hR₀_le_u : R₀ ≤ u) (hR₀_ge100 : 100 ≤ R₀)
    (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d) (hq_eq : q_deg = D₀ / d + 1)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hMQ_ge1 : 1 ≤ M_Q) (hMQ_le_H : M_Q ≤ ((d : ℝ) + 1) * (H : ℝ))
    (hδ_eq : δ_res = (M_Q ^ q_deg)⁻¹)
    (hU₀_eq : U₀ = (K : ℝ) * (L : ℝ) * (d : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T)
    (hC_eq : C_box = 4 * U₀ / δ_res + 5)
    (hB_eq : B_pigeon = Nat.ceil (C_box ^ 2) + 1) :
    (B_pigeon : ℝ) ≤
      Real.exp (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
        5 * (q_deg : ℝ) * (h_eff : ℝ)) := by
  have hCbox_pos : 0 < C_box := by
    have hδ_pos : 0 < δ_res := by rw [hδ_eq]; positivity
    have hU₀_nn : 0 ≤ U₀ := by rw [hU₀_eq]; positivity
    rw [hC_eq]; positivity
  have hu_ge1 : 1 ≤ u := by rw [hu_eq]; omega
  have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
  have hd_le_h : d ≤ h_eff := by
    have h0 : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H + 2))
    exact_mod_cast (by linarith only [hh_eff_bound, h0] : (d : ℝ) ≤ (h_eff : ℝ))
  have hdu : (d : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_le_h.trans (by omega : h_eff ≤ u))
  have hKL_sum_exp : (K : ℝ) + (L : ℝ) ≤ Real.exp (5 * (b : ℝ)) := by
    have h12 : (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by rw [hK_eq, hL_eq]; push_cast; ring
    have h12_exp : (12 : ℝ) ≤ Real.exp (b : ℝ) := by
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      linarith only [hb15, Real.add_one_le_exp (b : ℝ)]
    have hu2 : (u : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
      calc (u : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 2
        _ = Real.exp (4 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := h12
      _ ≤ 12 * (u : ℝ) * (u : ℝ) := by gcongr
      _ = 12 * (u : ℝ) ^ 2 := by ring
      _ ≤ Real.exp (b : ℝ) * Real.exp (4 * (b : ℝ)) :=
          mul_le_mul h12_exp hu2 (by positivity) (by positivity)
      _ = Real.exp (5 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hpow_T : ((K : ℝ) + (L : ℝ)) ^ T ≤ Real.exp (5 * (b : ℝ) * (T : ℝ)) := by
    calc ((K : ℝ) + (L : ℝ)) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T :=
          pow_le_pow_left₀ (by positivity) hKL_sum_exp T
      _ = Real.exp (5 * (b : ℝ) * (T : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hMQ_exp : M_Q ≤ Real.exp (h_eff : ℝ) := by
    have hd1 : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp _
    have hH : (H : ℝ) ≤ Real.exp (Real.log ((H : ℝ) + 2)) :=
      (by linarith : (H : ℝ) ≤ (H : ℝ) + 2).trans_eq (Real.exp_log (by positivity)).symm
    calc M_Q ≤ ((d : ℝ) + 1) * (H : ℝ) := hMQ_le_H
      _ ≤ Real.exp (d : ℝ) * Real.exp (Real.log ((H : ℝ) + 2)) :=
          mul_le_mul hd1 hH (Nat.cast_nonneg H) (by positivity)
      _ = Real.exp ((d : ℝ) + Real.log ((H : ℝ) + 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (h_eff : ℝ) := Real.exp_le_exp.mpr (by linarith only [hh_eff_bound])
  have hMQ_pow : M_Q ^ q_deg ≤ Real.exp ((q_deg : ℝ) * (h_eff : ℝ)) := by
    calc M_Q ^ q_deg ≤ (Real.exp (h_eff : ℝ)) ^ q_deg :=
          pow_le_pow_left₀ (by linarith only [hMQ_ge1]) hMQ_exp _
      _ = Real.exp ((q_deg : ℝ) * (h_eff : ℝ)) := by rw [← Real.exp_nat_mul]
  have hpre_exp : 4 * ((K : ℝ) * (L : ℝ) * (d : ℝ)) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ)) := by
    have hKLd : 4 * ((K : ℝ) * (L : ℝ) * (d : ℝ)) ≤ 144 * (R₀ : ℝ) ^ 4 * (u : ℝ) ^ 2 := by
      have hd_R : d ≤ R₀ ^ 2 := by
        have hdb : d ≤ 10000 * d * b := calc
          d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
          _ = 10000 * d * b := by ring
        exact hdb.trans hR₀_lb
      have hKL : (K : ℝ) * (L : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
        rw [hK_eq, hL_eq]; push_cast; ring
      rw [hKL]
      have hdR : (d : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hd_R
      calc 4 * (36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d : ℝ))
          ≤ 4 * (36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (R₀ : ℝ) ^ 2) := by gcongr
        _ = 144 * (R₀ : ℝ) ^ 4 * (u : ℝ) ^ 2 := by ring
    have h144 : (144 : ℝ) ≤ Real.exp 6 := by
      have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (144 : ℝ) ≤ ((27 : ℝ) / 10) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h27 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hR_le : (R₀ : ℝ) ≤ Real.exp (R₀ : ℝ) := by linarith only [Real.add_one_le_exp (R₀ : ℝ)]
    have hu_le : (u : ℝ) ≤ Real.exp (u : ℝ) := by linarith only [Real.add_one_le_exp (u : ℝ)]
    have hexp_prod : 144 * (R₀ : ℝ) ^ 4 * (u : ℝ) ^ 2 ≤
        Real.exp (6 + 4 * (R₀ : ℝ) + 2 * (u : ℝ)) := by
      calc 144 * (R₀ : ℝ) ^ 4 * (u : ℝ) ^ 2
          ≤ Real.exp 6 * (Real.exp (R₀ : ℝ)) ^ 4 * (Real.exp (u : ℝ)) ^ 2 := by gcongr
        _ = Real.exp 6 * Real.exp (4 * (R₀ : ℝ)) * Real.exp (2 * (u : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
        _ = Real.exp (6 + 4 * (R₀ : ℝ) + 2 * (u : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]
    have hlin : 6 + 4 * (R₀ : ℝ) + 2 * (u : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by
      have hR1 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge100
      have hu10000 : (10000 : ℝ) ≤ (u : ℝ) := by
        have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
        rw [hu_eq]; push_cast; linarith
      have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR1]
      nlinarith only [hR1, hR2, hu10000]
    exact hKLd.trans (hexp_prod.trans (Real.exp_le_exp.mpr hlin))
  have hE_pos : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < R₀) 2) hu_ge1
  have hCbox_exp : C_box ≤
      Real.exp (2 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
        2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    have h4_eq : 4 * U₀ / δ_res = 4 * ((K : ℝ) * (L : ℝ) * (d : ℝ)) * ((K : ℝ) + (L : ℝ)) ^ T *
        M_Q ^ q_deg := by
      rw [hU₀_eq, hδ_eq, div_inv_eq_mul]; ring
    have h4U_ub : 4 * U₀ / δ_res ≤
        Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ)) := by
      rw [h4_eq]
      calc 4 * ((K : ℝ) * (L : ℝ) * (d : ℝ)) * ((K : ℝ) + (L : ℝ)) ^ T * M_Q ^ q_deg
          ≤ Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ)) * Real.exp (5 * (b : ℝ) * (T : ℝ)) *
              Real.exp ((q_deg : ℝ) * (h_eff : ℝ)) := by gcongr
        _ = Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
    have hbT_nn : 0 ≤ (b : ℝ) * (T : ℝ) := by positivity
    have hqh_nn : 0 ≤ (q_deg : ℝ) * (h_eff : ℝ) := by positivity
    have h5_ub' : (5 : ℝ) ≤
        Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ)) := by
      have harg : (2 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ) := by
        have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
        have hu_r1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge1
        nlinarith only [hR2, hu_r1, hbT_nn, hqh_nn]
      have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
        have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        calc (5 : ℝ) ≤ ((27 : ℝ) / 10) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact hexp2.trans (Real.exp_le_exp.mpr harg)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc C_box = 4 * U₀ / δ_res + 5 := hC_eq
      _ ≤ 2 * Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ)) := by
          linarith only [h4U_ub, h5_ub']
      _ ≤ Real.exp 1 * Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ)) := by
          gcongr
      _ = Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) + (q_deg : ℝ) * (h_eff : ℝ) + 1) := by
          rw [← Real.exp_add, add_comm 1]
      _ ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) + 2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith only [hE_pos, hbT_nn, hqh_nn]
  have hC2_le : C_box ^ 2 ≤
      Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) + 4 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    calc C_box ^ 2 ≤ (Real.exp (2 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
            2 * (q_deg : ℝ) * (h_eff : ℝ))) ^ 2 := pow_le_pow_left₀ hCbox_pos.le hCbox_exp 2
      _ = Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            4 * (q_deg : ℝ) * (h_eff : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hceil_lt : (B_pigeon : ℝ) < C_box ^ 2 + 2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ C_box ^ 2)
    rw [hB_eq]; push_cast; linarith only [h1]
  have hbT_nn : 0 ≤ (b : ℝ) * (T : ℝ) := by positivity
  have hqh_nn : 0 ≤ (q_deg : ℝ) * (h_eff : ℝ) := by positivity
  have h2e_le : (2 : ℝ) ≤
      Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) + 4 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    linarith only [Real.add_one_le_exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
      4 * (q_deg : ℝ) * (h_eff : ℝ)), hE_pos, hbT_nn, hqh_nn]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h2mul : 2 * Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
          4 * (q_deg : ℝ) * (h_eff : ℝ)) ≤
      Real.exp (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) + 5 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    calc 2 * Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            4 * (q_deg : ℝ) * (h_eff : ℝ))
        ≤ Real.exp 1 * Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            4 * (q_deg : ℝ) * (h_eff : ℝ)) := by gcongr
      _ = Real.exp (4 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            4 * (q_deg : ℝ) * (h_eff : ℝ) + 1) := by rw [← Real.exp_add, add_comm 1]
      _ ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
            5 * (q_deg : ℝ) * (h_eff : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith only [hE_pos, hbT_nn, hqh_nn]
  linarith only [hceil_lt, hC2_le, h2e_le, h2mul]

theorem exists_nonzero_coeff_vanish_grid_exppi
    (Q : ℤ[X]) (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) :
    let d : ℕ := Q.natDegree
    let H : ℕ := polyNorm Q
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
    let b : ℕ := Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10
    let R₀ : ℕ := 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)
    let u : ℕ := 2000 * h_eff
    let T : ℕ := 6 * u ^ 2
    let K : ℕ := 6 * R₀ * u
    let L : ℕ := 6 * R₀ * u
    let D₀ : ℕ := K * R₀ + L * R₀ + d
    let q_deg : ℕ := D₀ / d + 1
    ∃ (B_pigeon : ℕ) (c : Fin K → Fin L → Fin d → ℤ),
      1 ≤ B_pigeon ∧
      (B_pigeon : ℝ) ≤
        Real.exp (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
          5 * (q_deg : ℝ) * (h_eff : ℝ)) ∧
      (∃ k l j, c k l j ≠ 0) ∧
      (∀ k l j, (c k l j).natAbs ≤ B_pigeon) ∧
      (∀ (r s t : ℕ), r < R₀ → s < R₀ → t < T →
        Q ∣ derivPolyRe K L d c r s t ∧ Q ∣ derivPolyIm K L d c r s t) := by
  intro d H h_eff b R₀ u T K L D₀ q_deg
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hH_ge1 : 1 ≤ H := one_le_polyNorm_of_ne_zero hQ_ne
  let M_Q : ℝ := polyMahlerInt Q
  have hMQ_ge1 : 1 ≤ M_Q := by
    have hlc := (Q.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    have h1 : (1 : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact h1.trans hlc
  have hMQ_le : M_Q ≤ ((d : ℝ) + 1) * (H : ℝ) := by
    have hm := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    have hdegC : (Q.map (Int.castRingHom ℂ)).natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
    have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (H : ℝ) := polySupNormInt_eq_polyNorm Q
    have hsq : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 d
        nlinarith only [hd1]⟩
    rw [hdegC, hsup] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg H))
  have hlogH_gt1 : 1 < Real.log ((H : ℝ) + 2) := by
    have hH2 : Real.exp 1 < (H : ℝ) + 2 := by
      have : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ H + 2)
      linarith only [Real.exp_one_lt_d9, this]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hH2
  have hsum_gt2 : (2 : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hQ_deg
    linarith only [hlogH_gt1, hd_r]
  have hh_eff_ge5 : 5 ≤ h_eff := by
    have hceil3 : 3 ≤ Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
      by_contra hlt; push Not at hlt
      have h1 : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ 2 :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_lt_succ hlt)
      linarith only [hsum_gt2, h1]
    omega
  have hh_eff_ub_raw : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ) - 2 := by
    have hle := Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))
    have : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) = (h_eff : ℝ) - 2 := by
      dsimp only [h_eff]; push_cast; ring
    linarith only [hle, this]
  have hh_eff_bound : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ) := by linarith only [hh_eff_ub_raw]
  have hlog_b_gt4 : (4 : ℝ) < Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by
    have hexp4 : Real.exp 4 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have he : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : Real.exp 4 < 100 := by
        calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
          _ < ((272 : ℝ) / 100) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < 100 := by norm_num
      have hnn : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        mul_nonneg (Nat.cast_nonneg d) (by linarith only [hlogH_gt1])
      linarith only [h1, hnn]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp4
  have hb_ge15 : 15 ≤ b := by
    have hceil5 : 5 ≤ Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) := by
      by_contra hlt; push Not at hlt
      have h1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ 4 :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_lt_succ hlt)
      linarith only [hlog_b_gt4, h1]
    omega
  have hR₀_lb : 10000 * d * b ≤ R₀ ^ 2 := by
    dsimp only [R₀]
    have hd_sq : d ≤ (Nat.sqrt d + 1) ^ 2 := (Nat.lt_succ_sqrt' d).le
    have hb_sq : b ≤ (Nat.sqrt b + 1) ^ 2 := (Nat.lt_succ_sqrt' b).le
    calc 10000 * d * b ≤ 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by gcongr
      _ = (100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)) ^ 2 := by ring
  have hR₀_sq_ub : R₀ ^ 2 ≤ 160000 * d * b := by
    dsimp only [R₀]
    have nat_sq_bd : ∀ n : ℕ, 1 ≤ n → (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := fun n hn => by
      have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
      have h1 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
      calc (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * (Nat.sqrt n) ^ 2 := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sqrt_le' n)
    have hd_sq := nat_sq_bd d hQ_deg
    have hb_sq := nat_sq_bd b (by omega)
    calc (100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)) ^ 2
        = 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by ring
      _ ≤ 10000 * (4 * d) * (4 * b) := by gcongr
      _ = 160000 * d * b := by ring
  have hb_le_3heff : b ≤ 3 * h_eff := by
    have harg_le : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ Real.exp (h_eff : ℝ) := by
      have hd_r : (d : ℝ) ≤ (h_eff : ℝ) := by
        have : 0 ≤ Real.log ((H : ℝ) + 2) := by linarith only [hlogH_gt1]
        linarith only [hh_eff_bound, this]
      have hl_r : Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) := by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith only [hh_eff_bound, this]
      have hprod : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) ^ 2 := by
        calc (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) * (h_eff : ℝ) :=
              mul_le_mul hd_r hl_r (by linarith only [hlogH_gt1]) (by positivity)
          _ = (h_eff : ℝ) ^ 2 := by ring
      have hexp : (h_eff : ℝ) ^ 2 + 100 ≤ Real.exp (h_eff : ℝ) := by
        refine Nat.le_induction ?_ (fun k hk ih => ?_) h_eff hh_eff_ge5
        · have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc ((5 : ℕ) : ℝ) ^ 2 + 100 = 125 := by norm_num
            _ ≤ ((27 : ℝ) / 10) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          have hpoly : ((k + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (27 / 10 : ℝ) * ((k : ℝ) ^ 2 + 100) := by
            push_cast; nlinarith only [hk5]
          calc ((k + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (27 / 10 : ℝ) * ((k : ℝ) ^ 2 + 100) := hpoly
            _ ≤ Real.exp 1 * Real.exp (k : ℝ) := mul_le_mul h27 ih (by positivity) (by positivity)
            _ = Real.exp ((k + 1 : ℕ) : ℝ) := by rw [← Real.exp_add]; push_cast; ring_nf
      linarith only [hprod, hexp]
    have hceil_le : Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ h_eff :=
      Nat.ceil_le.mpr ((Real.log_le_iff_le_exp (by positivity)).mpr harg_le)
    omega
  have hR₀_le_u : R₀ ≤ u := by
    have hd_h : d ≤ h_eff := by
      have h0 : 0 ≤ Real.log ((H : ℝ) + 2) := by linarith only [hlogH_gt1]
      exact_mod_cast (by linarith only [hh_eff_bound, h0] : (d : ℝ) ≤ (h_eff : ℝ))
    have hsq : R₀ ^ 2 ≤ u ^ 2 := by
      calc R₀ ^ 2 ≤ 160000 * d * b := hR₀_sq_ub
        _ ≤ 160000 * h_eff * (3 * h_eff) := by gcongr
        _ = 480000 * h_eff ^ 2 := by ring
        _ ≤ (2000 * h_eff) ^ 2 := by nlinarith only
        _ = u ^ 2 := by rfl
    nlinarith only [hsq]
  have hR₀_ge100 : 100 ≤ R₀ := by
    have hdb1 : 1 ≤ d * b := Nat.mul_pos hQ_deg (by omega)
    have h1 : 100 * 100 ≤ 10000 * d * b := by nlinarith only [hdb1]
    have h2 : 100 * 100 ≤ R₀ ^ 2 := h1.trans hR₀_lb
    nlinarith only [h2]
  have hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
    have harg_le_expb : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ Real.exp (b : ℝ) := by
      have h1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ (b : ℝ) := by
        have hle := Nat.le_ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100))
        have hb10 : (Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (by dsimp only [b]; exact Nat.le_add_right _ _ :
            Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ b)
        linarith only [hle, hb10]
      exact (Real.log_le_iff_le_exp (by positivity)).mp h1
    have hheff_le_expb : (h_eff : ℝ) ≤ Real.exp (b : ℝ) := by
      have hceil_lt := Nat.ceil_lt_add_one (by linarith only [hsum_gt2] :
        0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hQ_deg
      have hsum_le : Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 ≤
          (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
        have hmul : (d : ℝ) + Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 1 := by
          have : 0 ≤ ((d : ℝ) - 1) * (Real.log ((H : ℝ) + 2) - 1) :=
            mul_nonneg (by linarith only [hd_r]) (by linarith only [hlogH_gt1])
          linarith only [this]
        linarith only [hmul]
      have hh1 : (h_eff : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 := by
        dsimp only [h_eff]; push_cast; linarith only [hceil_lt]
      linarith only [hh1, hsum_le, harg_le_expb]
    have h2000_expb : (2000 : ℝ) ≤ Real.exp (b : ℝ) := by
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (2000 : ℝ) ≤ ((27 : ℝ) / 10) ^ 15 := by norm_num
        _ ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) h27 15
        _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr (by linarith only [hb15])
    calc (u : ℝ) = 2000 * (h_eff : ℝ) := by dsimp only [u]; push_cast; ring
      _ ≤ Real.exp (b : ℝ) * Real.exp (b : ℝ) := mul_le_mul h2000_expb hheff_le_expb (by positivity) (by positivity)
      _ = Real.exp (2 * (b : ℝ)) := by rw [← Real.exp_add, two_mul]
  let N₀ : ℕ := d * q_deg
  let δ_res : ℝ := (M_Q ^ q_deg)⁻¹
  let U₀ : ℝ := (K : ℝ) * (L : ℝ) * (d : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T
  let C_box : ℝ := 4 * U₀ / δ_res + 5
  let B_pigeon : ℕ := Nat.ceil (C_box ^ 2) + 1
  have hBp_ge1 : 1 ≤ B_pigeon := by dsimp only [B_pigeon]; omega
  have hu_ge1 : 1 ≤ u := by dsimp only [u]; omega
  have hT_ge1 : 1 ≤ T := by dsimp only [T]; exact Nat.mul_pos (by norm_num) (pow_pos hu_ge1 2)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hu_ge1
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hu_ge1
  have hKL_eq : K * L = 6 * R₀ ^ 2 * T := by dsimp only [K, L, T]; ring
  obtain ⟨c, hc_ne, hc_bd, hvan⟩ := exists_pigeon_box_step_exppi hQ_prim hQ_irr hQ_deg
    d R₀ T K L D₀ q_deg N₀ B_pigeon U₀ δ_res C_box rfl (by omega) hT_ge1 hK_ge1 hL_ge1
    hKL_eq rfl rfl rfl rfl rfl rfl rfl hBp_ge1
  have hB_bd := exists_b_pigeon_exp_bound_exppi d H h_eff b R₀ u T K L D₀ q_deg B_pigeon
    M_Q U₀ δ_res C_box hQ_deg hH_ge1 hh_eff_ge5 hb_ge15 hh_eff_bound
    hR₀_lb hR₀_le_u hR₀_ge100 rfl rfl rfl rfl rfl rfl hu_exp hMQ_ge1 hMQ_le rfl rfl rfl rfl
  exact ⟨B_pigeon, c, hBp_ge1, hB_bd, hc_ne, hc_bd, hvan⟩

end ExpPiPigeonhole

/-! ## Part 3: Pure-`ℤ[X]` Resultant Lower Bound & `diffList` Lower Bound on `closedBall 0 1` -/

section ResultantAndDiffList

theorem int_eval_lower_bound_of_not_dvd
    {Q : ℤ[X]} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {L_Q : ℝ} (hLQ_ge1 : 1 ≤ L_Q)
    (hQL2 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ L_Q)
    {P : ℤ[X]} (hndvd : ¬ Q ∣ P)
    {D_P : ℕ} (hP_deg : P.natDegree ≤ D_P)
    {C_P : ℝ} (hCP_ge1 : 1 ≤ C_P) (hP_norm : (polyNorm P : ℝ) ≤ C_P)
    (hQ_small :
      (2 * ((max D_P Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D_P Q.natDegree) *
        L_Q ^ D_P * (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree) *
      ‖Polynomial.aeval expPiC Q‖ ≤ 1) :
    (2 * ((max D_P Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D_P Q.natDegree) *
        L_Q ^ D_P * (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree)⁻¹ ≤
      ‖Polynomial.aeval expPiC P‖ := by
  let C_res : ℝ := 2 * ((max D_P Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D_P Q.natDegree) *
    L_Q ^ D_P * (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree
  have hCres_ge1 : 1 ≤ C_res := by
    dsimp only [C_res]
    have hM0 : (0 : ℝ) ≤ (max D_P Q.natDegree : ℝ) := by positivity
    have hM1 : (1 : ℝ) ≤ (max D_P Q.natDegree : ℝ) + 1 := by linarith only [hM0]
    have h2M : (1 : ℝ) ≤ 2 * ((max D_P Q.natDegree : ℝ) + 1) := by linarith only [hM1]
    have he4 : (1 : ℝ) ≤ (Real.exp 4) ^ (max D_P Q.natDegree) :=
      one_le_pow₀ (Real.one_le_exp (by norm_num))
    have hL : (1 : ℝ) ≤ L_Q ^ D_P := one_le_pow₀ hLQ_ge1
    have hDP : (1 : ℝ) ≤ (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree := by
      refine one_le_pow₀ ?_
      have hD1 : (1 : ℝ) ≤ (D_P : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D_P
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ ((D_P : ℝ) + 1) * C_P := mul_le_mul hD1 hCP_ge1 zero_le_one (by positivity)
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * ((max D_P Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D_P Q.natDegree) *
            L_Q ^ D_P * (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree := by gcongr
  have hCres_pos : 0 < C_res := zero_lt_one.trans_le hCres_ge1
  have hP_ne : P ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero Q)
  by_cases hP_deg0 : P.natDegree = 0
  · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
    have hc_ne : P.coeff 0 ≠ 0 := fun h0 => hP_ne (by rw [hPC, h0, Polynomial.C_0])
    have hge1 : (1 : ℝ) ≤ ‖Polynomial.aeval expPiC P‖ := by
      rw [hPC, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hc_ne
    exact (inv_le_one_of_one_le₀ hCres_ge1).trans hge1
  · have hP_deg1 : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_deg0
    have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) :=
      hQ_irr.coprime_iff_not_dvd.mpr fun hdvd =>
        hndvd ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q P hQ_prim).mpr hdvd)
    have hres_ge1 : (1 : ℝ) ≤ ‖((Q.resultant P : ℤ) : ℂ)‖ :=
      one_le_norm_resultant_int_of_isCoprime hcop
    have hev := norm_resultant_int_le_eval Q P le_rfl le_rfl (by omega) expPiC
    have hL_P : polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ≤ ((D_P : ℝ) + 1) * C_P := by
      have h1 := polyL2_le_sqrt_mul_supNorm (P.map (Int.castRingHom ℂ)) P.natDegree
      have hsup : (P.map (Int.castRingHom ℂ)).supNorm = (polyNorm P : ℝ) :=
        polySupNormInt_eq_polyNorm P
      have hsq : Real.sqrt ((P.natDegree : ℝ) + 1) ≤ (D_P : ℝ) + 1 := by
        have hg1 : (1 : ℝ) ≤ (D_P : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D_P
        have hle_D : (P.natDegree : ℝ) + 1 ≤ (D_P : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hP_deg 1
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_D.trans (by nlinarith only [hg1])⟩
      rw [hsup] at h1
      exact h1.trans (mul_le_mul hsq hP_norm (Nat.cast_nonneg _) (by positivity))
    have hDP_pos1 : (1 : ℝ) ≤ (D_P : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D_P
    have hLP_ge1 : (1 : ℝ) ≤ ((D_P : ℝ) + 1) * C_P :=
      one_le_mul_of_one_le_of_one_le hDP_pos1 hCP_ge1
    have hM_P : (P.natDegree : ℝ) ≤ (max D_P Q.natDegree : ℝ) + 1 := by
      have h1 : P.natDegree ≤ max D_P Q.natDegree := hP_deg.trans (le_max_left _ _)
      exact_mod_cast h1.trans (Nat.le_succ _)
    have hM_Q : (Q.natDegree : ℝ) ≤ (max D_P Q.natDegree : ℝ) + 1 := by
      have h1 : Q.natDegree ≤ max D_P Q.natDegree := le_max_right _ _
      exact_mod_cast h1.trans (Nat.le_succ _)
    have hpow_w1 : (max 1 ‖expPiC‖) ^ (P.natDegree - 1) ≤ (Real.exp 4) ^ (max D_P Q.natDegree) :=
      (pow_le_pow_left₀ (by positivity) max_one_norm_expPiC_le _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (by norm_num))
          ((Nat.sub_le _ 1).trans (hP_deg.trans (le_max_left _ _))))
    have hpow_w2 : (max 1 ‖expPiC‖) ^ (Q.natDegree - 1) ≤ (Real.exp 4) ^ (max D_P Q.natDegree) :=
      (pow_le_pow_left₀ (by positivity) max_one_norm_expPiC_le _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) ((Nat.sub_le _ 1).trans (le_max_right _ _)))
    have hLQ1 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ (P.natDegree - 1) ≤ L_Q ^ D_P :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) hQL2 _).trans
        (pow_le_pow_right₀ hLQ_ge1 ((Nat.sub_le _ 1).trans hP_deg))
    have hLQ2 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ P.natDegree ≤ L_Q ^ D_P :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) hQL2 _).trans (pow_le_pow_right₀ hLQ_ge1 hP_deg)
    have hLP1 : polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ^ Q.natDegree ≤
        (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree :=
      pow_le_pow_left₀ (polyL2_nonneg _ _) hL_P _
    have hLP2 : polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ^ (Q.natDegree - 1) ≤
        (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) hL_P _).trans (pow_le_pow_right₀ hLP_ge1 (Nat.sub_le _ 1))
    have ht1 : (P.natDegree : ℝ) * (max 1 ‖expPiC‖) ^ (P.natDegree - 1) *
        polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ (P.natDegree - 1) *
        polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ^ Q.natDegree *
        ‖Polynomial.aeval expPiC Q‖ ≤ (C_res / 2) * ‖Polynomial.aeval expPiC Q‖ := by
      have hsub : (P.natDegree : ℝ) * (max 1 ‖expPiC‖) ^ (P.natDegree - 1) *
          polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ (P.natDegree - 1) *
          polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ^ Q.natDegree ≤ C_res / 2 := by
        have heq : C_res / 2 = ((max D_P Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D_P Q.natDegree) *
            L_Q ^ D_P * (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree := by dsimp only [C_res]; ring
        rw [heq]
        refine mul_le_mul ?_ hLP1 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        refine mul_le_mul ?_ hLQ1 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        exact mul_le_mul hM_P hpow_w1 (pow_nonneg (by positivity) _) (by positivity)
      exact mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
    have ht2 : (Q.natDegree : ℝ) * (max 1 ‖expPiC‖) ^ (Q.natDegree - 1) *
        polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ P.natDegree *
        polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ^ (Q.natDegree - 1) *
        ‖Polynomial.aeval expPiC P‖ ≤ (C_res / 2) * ‖Polynomial.aeval expPiC P‖ := by
      have hsub : (Q.natDegree : ℝ) * (max 1 ‖expPiC‖) ^ (Q.natDegree - 1) *
          polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ^ P.natDegree *
          polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ^ (Q.natDegree - 1) ≤ C_res / 2 := by
        have heq : C_res / 2 = ((max D_P Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D_P Q.natDegree) *
            L_Q ^ D_P * (((D_P : ℝ) + 1) * C_P) ^ Q.natDegree := by dsimp only [C_res]; ring
        rw [heq]
        refine mul_le_mul ?_ hLP2 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        refine mul_le_mul ?_ hLQ2 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        exact mul_le_mul hM_Q hpow_w2 (pow_nonneg (by positivity) _) (by positivity)
      exact mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
    have hcomb : (1 : ℝ) ≤ (C_res / 2) * ‖Polynomial.aeval expPiC Q‖ +
        (C_res / 2) * ‖Polynomial.aeval expPiC P‖ :=
      hres_ge1.trans (hev.trans (add_le_add ht1 ht2))
    have hq_half : (C_res / 2) * ‖Polynomial.aeval expPiC Q‖ ≤ 1 / 2 := by
      have hqs : C_res * ‖Polynomial.aeval expPiC Q‖ ≤ 1 := hQ_small
      linarith only [hqs]
    have hp_half : (1 / 2 : ℝ) ≤ (C_res / 2) * ‖Polynomial.aeval expPiC P‖ := by
      linarith only [hcomb, hq_half]
    have h1_le_Cp : 1 ≤ C_res * ‖Polynomial.aeval expPiC P‖ := by linarith only [hp_half]
    exact (inv_le_iff_one_le_mul₀' hCres_pos).mpr h1_le_Cp

private theorem diffList_const_mul_exp (ls : List ℂ) (C₀ ω : ℂ) :
    diffList ls (fun z => C₀ * Complex.exp (ω * z)) =
      fun z => (ls.map (fun a => ω - a)).prod * C₀ * Complex.exp (ω * z) := by
  induction ls generalizing C₀ with
  | nil => funext z; simp [diffList]
  | cons a as ih =>
    have hshift : diffShift a (fun z => C₀ * Complex.exp (ω * z)) =
        fun z => ((ω - a) * C₀) * Complex.exp (ω * z) := by
      funext z
      dsimp only [diffShift]
      have hlin : HasDerivAt (fun w : ℂ => ω * w) ω z := by
        simpa using (hasDerivAt_id z).const_mul ω
      have hmul : HasDerivAt (fun w : ℂ => C₀ * Complex.exp (ω * w))
          (C₀ * (Complex.exp (ω * z) * ω)) z := (hlin.cexp).const_mul C₀
      rw [hmul.deriv]
      ring
    simp only [diffList, hshift, ih ((ω - a) * C₀), List.map_cons, List.prod_cons]
    funext z
    ring

theorem exists_norm_auxFn_closedBall_one_ge_exppi {K L d B_c : ℕ}
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hd1 : 1 ≤ d)
    (c : Fin K → Fin L → Fin d → ℤ) (hc_bd : ∀ k l j, (c k l j).natAbs ≤ B_c)
    (k₀ : Fin K) (l₀ : Fin L) (j₀ : Fin d) (hc_ne : c k₀ l₀ j₀ ≠ 0)
    {Q : ℤ[X]} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) (hd_eq : d = Q.natDegree)
    {L_Q : ℝ} (hLQ_ge1 : 1 ≤ L_Q)
    (hQL2 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ L_Q)
    (hQ_small :
      (2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d * L_Q ^ d *
        (((d : ℝ) + 1) * (B_c : ℝ)) ^ d) *
      ‖Polynomial.aeval expPiC Q‖ ≤ 1) :
    ∃ zStar : ℂ, ‖zStar‖ ≤ 1 ∧
      (2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d * L_Q ^ d *
        (((d : ℝ) + 1) * (B_c : ℝ)) ^ d)⁻¹ ≤
      (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) *
        ‖auxFn K L d c zStar‖ := by
  let P₀ : ℤ[X] := ∑ j : Fin d, Polynomial.C (c k₀ l₀ j) * Polynomial.X ^ (j : ℕ)
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hcf : P₀.coeff (j₀ : ℕ) = 0 := by rw [h0]; simp
    dsimp only [P₀] at hcf
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcf
    rw [Finset.sum_eq_single j₀ (fun y _ hy =>
      ite_eq_right_iff.mpr (fun h => (hy (Fin.ext h.symm)).elim))
      (fun h => (h (Finset.mem_univ _)).elim)] at hcf
    simp only [↓reduceIte] at hcf
    exact hc_ne hcf
  have hP₀_deg_lt : P₀.natDegree < Q.natDegree := by
    have h1 : P₀.natDegree ≤ d - 1 := by
      dsimp only [P₀]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hP₀_deg : P₀.natDegree ≤ d := by omega
  have hndvd : ¬ Q ∣ P₀ := by
    rintro ⟨G, hG⟩
    have hQ0 : Q ≠ 0 := hQ_prim.ne_zero
    have hG0 : G ≠ 0 := fun h0 => hP₀_ne (by rw [hG, h0, mul_zero])
    have hdeg_mul : P₀.natDegree = Q.natDegree + G.natDegree := by
      rw [hG, Polynomial.natDegree_mul hQ0 hG0]
    omega
  have hB_c1 : (1 : ℝ) ≤ (B_c : ℝ) := by
    have hc_abs : 1 ≤ (c k₀ l₀ j₀).natAbs := Int.natAbs_pos.mpr hc_ne
    exact_mod_cast hc_abs.trans (hc_bd k₀ l₀ j₀)
  have hP₀_norm : (polyNorm P₀ : ℝ) ≤ (B_c : ℝ) := by
    have hnat : polyNorm P₀ ≤ B_c := by
      unfold polyNorm
      refine Finset.sup_le fun m _ => ?_
      dsimp only [P₀]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < d
      · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin d) (fun y _ hy =>
          ite_eq_right_iff.mpr (fun h => (hy (Fin.ext h.symm)).elim))
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte]
        exact hc_bd k₀ l₀ ⟨m, hm⟩
      · have hsum0 : (∑ x : Fin d, if m = (x : ℕ) then c k₀ l₀ x else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr (fun h => (hm (h ▸ x.isLt)).elim)
        rw [hsum0, Int.natAbs_zero]
        exact Nat.zero_le B_c
    exact_mod_cast hnat
  let B_Q : ℝ := 2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d * L_Q ^ d * (((d : ℝ) + 1) * (B_c : ℝ)) ^ d
  have hQ_small' :
      (2 * ((max d Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max d Q.natDegree) *
        L_Q ^ d * (((d : ℝ) + 1) * (B_c : ℝ)) ^ Q.natDegree) *
      ‖Polynomial.aeval expPiC Q‖ ≤ 1 := by
    simpa [← hd_eq, max_self] using hQ_small
  have hP₀_eval_ge : B_Q⁻¹ ≤ ‖Polynomial.aeval expPiC P₀‖ := by
    have hlb := int_eval_lower_bound_of_not_dvd hQ_prim hQ_irr hQ_deg hLQ_ge1 hQL2
      hndvd hP₀_deg hB_c1 hP₀_norm hQ_small'
    simpa [B_Q, ← hd_eq, max_self] using hlb
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one)
      (differentiable_auxFn K L d c).continuous.norm.continuousOn
  have hzStar_norm : ‖zStar‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hzStar_mem
  refine ⟨zStar, hzStar_norm, ?_⟩
  let coeffC : Fin K × Fin L → ℂ := fun p => ∑ j : Fin d, (c p.1 p.2 j : ℂ) * expPiC ^ (j : ℕ)
  let freq : Fin K × Fin L → ℂ := fun p => (Real.pi : ℂ) * ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)
  let rest : List (Fin K × Fin L) := ((Finset.univ : Finset (Fin K × Fin L)).erase (k₀, l₀)).toList
  let ls : List ℂ := rest.map freq
  have hls_len : ls.length ≤ K * L := by
    dsimp only [ls, rest]
    rw [List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    exact Nat.sub_le _ 1
  have haux_eq : auxFn K L d c =
      fun z => ∑ p : Fin K × Fin L, coeffC p * Complex.exp (freq p * z) := by
    funext z
    dsimp only [auxFn, coeffC, freq]
    rw [Fintype.sum_prod_type]
  have hdiff_terms : Differentiable ℂ (auxFn K L d c) := differentiable_auxFn K L d c
  have hdiff_p : ∀ p : Fin K × Fin L,
      Differentiable ℂ (fun z => coeffC p * Complex.exp (freq p * z)) := fun p =>
    ((differentiable_id.const_mul (freq p)).cexp).const_mul (coeffC p)
  have hdiff_at_0 : diffList ls (auxFn K L d c) 0 =
      (ls.map (fun a => freq (k₀, l₀) - a)).prod * Polynomial.aeval expPiC P₀ := by
    rw [haux_eq, diffList_finset_sum Finset.univ ls _ (fun p _ => hdiff_p p)]
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k₀, l₀))]
    have hother0 : ∑ p ∈ Finset.univ.erase (k₀, l₀),
        diffList ls (fun z => coeffC p * Complex.exp (freq p * z)) 0 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [diffList_const_mul_exp ls (coeffC p) (freq p)]
      have h0mem : (0 : ℂ) ∈ ls.map (fun a => freq p - a) :=
        List.mem_map.mpr ⟨freq p, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩, sub_self _⟩
      rw [List.prod_eq_zero h0mem]
      simp
    rw [hother0, add_zero, diffList_const_mul_exp]
    have hcoeff_P₀ : coeffC (k₀, l₀) = Polynomial.aeval expPiC P₀ := by
      dsimp only [coeffC, P₀]; simp [map_sum]
    rw [hcoeff_P₀]
    dsimp only
    rw [mul_zero, Complex.exp_zero, mul_one]
  have hprod_ge1 : (1 : ℝ) ≤ ‖(ls.map (fun a => freq (k₀, l₀) - a)).prod‖ := by
    have hprod_norm : ‖(ls.map (fun a => freq (k₀, l₀) - a)).prod‖ =
        (ls.map (fun a => ‖freq (k₀, l₀) - a‖)).prod := by
      induction ls with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hprod_norm]
    have hmem_lb : ∀ x ∈ ls.map (fun a => ‖freq (k₀, l₀) - a‖), (1 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      have hp_ne : p ≠ (k₀, l₀) := (Finset.mem_erase.mp (Finset.mem_toList.mp hp)).1
      have hsep1 : (1 : ℝ) ≤ ‖((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
          ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)‖ := by
        have hne_pair : l₀.1 ≠ p.2.1 ∨ k₀.1 ≠ p.1.1 := by
          by_contra hcon; push Not at hcon
          apply hp_ne
          ext
          · exact hcon.2.symm
          · exact hcon.1.symm
        rcases hne_pair with hl | hk
        · have hre : (((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
              ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)).re = ((l₀.1 : ℤ) - (p.2.1 : ℤ) : ℤ) := by
            simp
          have h1 : (1 : ℝ) ≤ |(((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
              ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)).re| := by
            rw [hre]; exact_mod_cast Int.one_le_abs (show (l₀.1 : ℤ) - (p.2.1 : ℤ) ≠ 0 by omega)
          exact h1.trans (Complex.abs_re_le_norm _)
        · have him : (((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
              ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)).im = ((k₀.1 : ℤ) - (p.1.1 : ℤ) : ℤ) := by
            simp
          have h1 : (1 : ℝ) ≤ |(((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
              ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)).im| := by
            rw [him]; exact_mod_cast Int.one_le_abs (show (k₀.1 : ℤ) - (p.1.1 : ℤ) ≠ 0 by omega)
          exact h1.trans (Complex.abs_im_le_norm _)
      have hdiff_eq : freq (k₀, l₀) - freq p =
          (Real.pi : ℂ) * (((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
            ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)) := by
        dsimp only [freq]; ring
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ Real.pi * ‖((l₀.1 : ℂ) + (k₀.1 : ℂ) * Complex.I) -
              ((p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I)‖ := mul_le_mul hpi1 hsep1 zero_le_one (by positivity)
    have hpow_le_prod : ∀ L0 : List ℝ, (∀ x ∈ L0, (1 : ℝ) ≤ x) → (1 : ℝ) ≤ L0.prod := by
      intro L0 hL0
      induction L0 with
      | nil => simp
      | cons x xs ih =>
        rw [List.prod_cons]
        exact one_le_mul_of_one_le_of_one_le (hL0 x (List.mem_cons_self ..))
          (ih fun y hy => hL0 y (List.mem_cons_of_mem x hy))
    exact hpow_le_prod _ hmem_lb
  have hdiff_lb : B_Q⁻¹ ≤ ‖diffList ls (auxFn K L d c) 0‖ := by
    rw [hdiff_at_0, norm_mul]
    calc B_Q⁻¹ = 1 * B_Q⁻¹ := (one_mul _).symm
      _ ≤ ‖(ls.map (fun a => freq (k₀, l₀) - a)).prod‖ * ‖Polynomial.aeval expPiC P₀‖ :=
          mul_le_mul hprod_ge1 hP₀_eval_ge (by positivity) (norm_nonneg _)
  let Ω : ℝ := 4 * ((K : ℝ) + (L : ℝ))
  have hΩ_ge1 : 1 ≤ Ω := by
    have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    dsimp only [Ω]; linarith only [hK_r, hL_r]
  let lam : ℕ → ℂ := fun i => ls.getD i 0
  let M : ℕ := ls.length
  have hlam_norm : ∀ i < M, ‖lam i‖ ≤ Ω := by
    intro i hi
    have hmem : ls.getD i 0 ∈ ls := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    rcases List.mem_map.mp hmem with ⟨p, _, hp_eq⟩
    dsimp only [lam]
    rw [← hp_eq]
    dsimp only [freq, Ω]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hlk : ‖(p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I‖ ≤ (K : ℝ) + (L : ℝ) := by
      calc ‖(p.2.1 : ℂ) + (p.1.1 : ℂ) * Complex.I‖
          ≤ ‖(p.2.1 : ℂ)‖ + ‖(p.1.1 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = (p.2.1 : ℝ) + (p.1.1 : ℝ) := by simp
        _ ≤ (L : ℝ) + (K : ℝ) := add_le_add (by exact_mod_cast p.2.isLt.le) (by exact_mod_cast p.1.isLt.le)
        _ = (K : ℝ) + (L : ℝ) := add_comm _ _
    exact mul_le_mul Real.pi_lt_four.le hlk (norm_nonneg _) (by norm_num)
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖auxFn K L d c z‖ ≤ ‖auxFn K L d c zStar‖ :=
    fun z hz => hzStar_max (Metric.sphere_subset_closedBall hz)
  have hcauchy : ∀ s : ℕ, ‖iteratedDeriv s (auxFn K L d c) 0‖ ≤ (s.factorial : ℝ) * ‖auxFn K L d c zStar‖ := by
    intro s
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s zero_lt_one
      hdiff_terms.differentiableOn.diffContOnCl hsphere
    simpa using hc
  have hdiff_ub : ‖diffList ls (auxFn K L d c) 0‖ ≤
      (2 * Ω) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxFn K L d c zStar‖ := by
    rw [diffList_eq_diffOp, diffOp_eq_sum_iteratedDeriv lam hdiff_terms]
    refine (norm_sum_le _ _).trans ?_
    have hsum_bd : ∑ s ∈ Finset.range (M + 1),
          ‖diffOpCoeff lam M s * iteratedDeriv s (auxFn K L d c) 0‖ ≤
        ∑ s ∈ Finset.range (M + 1),
          (M.choose s : ℝ) * Ω ^ M * ((M.factorial : ℝ) * ‖auxFn K L d c zStar‖) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [norm_mul]
      have h1 : ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * Ω ^ M :=
        (norm_diffOpCoeff_le lam (zero_le_one.trans hΩ_ge1) M hlam_norm s).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΩ_ge1 (Nat.sub_le M s)) (Nat.cast_nonneg _))
      have h2 : ‖iteratedDeriv s (auxFn K L d c) 0‖ ≤ (M.factorial : ℝ) * ‖auxFn K L d c zStar‖ :=
        (hcauchy s).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hsM) (norm_nonneg _))
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine hsum_bd.trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hchoose : ∑ s ∈ Finset.range (M + 1), (M.choose s : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [hchoose]
    have h2Ω1 : (1 : ℝ) ≤ 2 * Ω := by linarith
    have hfac : (M.factorial : ℝ) ≤ ((K * L).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hls_len
    have hpow2 : (2 * Ω) ^ M ≤ (2 * Ω) ^ (K * L) := pow_le_pow_right₀ h2Ω1 hls_len
    calc (2 : ℝ) ^ M * Ω ^ M * ((M.factorial : ℝ) * ‖auxFn K L d c zStar‖)
        = (2 * Ω) ^ M * (M.factorial : ℝ) * ‖auxFn K L d c zStar‖ := by
          rw [mul_pow (2 : ℝ) Ω M]; ring
      _ ≤ (2 * Ω) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxFn K L d c zStar‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hpow2 hfac (by positivity) (by positivity)) (norm_nonneg _)
  have h2Ω_eq : 2 * Ω = 8 * ((K : ℝ) + (L : ℝ)) := by dsimp only [Ω]; ring
  rw [← h2Ω_eq]
  exact hdiff_lb.trans hdiff_ub

end ResultantAndDiffList

/-! ## Part 4: Parameter Inequalities, Case 1, Case 2, and Irreducible `e^π` Measure -/

section IrreducibleExpPiMeasure

private theorem exp_pi_basic_param_ineq
    (d H h_eff b R₀ R₁ u T K L D₀ D₁ q_deg : ℕ)
    (hd1 : 1 ≤ d) (hH1 : 1 ≤ H)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d) (hD₁_eq : D₁ = K * R₁ + L * R₁ + d)
    (hq_eq : q_deg = D₀ / d + 1) :
    5 ≤ h_eff ∧ 15 ≤ b ∧ 100 ≤ R₀ ∧ 10000 ≤ u ∧ d ≤ h_eff - 2 ∧
    b ≤ 3 * h_eff ∧ R₀ ≤ u ∧ 10000 * d * b ≤ R₀ ^ 2 ∧
    (h_eff : ℝ) ≤ 3 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ∧
    (b : ℝ) ≤ 4 * Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ∧
    (u : ℝ) ≤ Real.exp (2 * (b : ℝ)) ∧
    5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
      (3 * 10 ^ 18 : ℝ) * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 ∧
    ((d : ℝ) + 1) * (H : ℝ) ≤ Real.exp (h_eff : ℝ) := by
  have hlogH_gt1 : 1 < Real.log ((H : ℝ) + 2) := by
    have hH2 : Real.exp 1 < (H : ℝ) + 2 := by
      have : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ H + 2)
      linarith only [Real.exp_one_lt_d9, this]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hH2
  have hsum_gt2 : (2 : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    linarith only [hlogH_gt1, hd_r]
  have hh_eff_ge5 : 5 ≤ h_eff := by
    have hceil3 : 3 ≤ Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
      by_contra hlt; push Not at hlt
      have h1 : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ 2 :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_lt_succ hlt)
      linarith only [hsum_gt2, h1]
    omega
  have hh_eff_ub_raw : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ) - 2 := by
    have hle := Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))
    have : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) = (h_eff : ℝ) - 2 := by
      rw [hh_eff_eq]; push_cast; ring
    linarith only [hle, this]
  have hd_le_heff2 : d ≤ h_eff - 2 := by
    have h1 : (d : ℝ) ≤ (h_eff : ℝ) - 2 := by linarith only [hlogH_gt1, hh_eff_ub_raw]
    have h2 : (d : ℝ) ≤ ((h_eff - 2 : ℕ) : ℝ) := by
      rwa [Nat.cast_sub (by omega : 2 ≤ h_eff), Nat.cast_ofNat]
    exact_mod_cast h2
  have hlog_b_gt4 : (4 : ℝ) < Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by
    have hexp4 : Real.exp 4 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have he : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : Real.exp 4 < 100 := by
        calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
          _ < ((272 : ℝ) / 100) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < 100 := by norm_num
      have hnn : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        mul_nonneg (Nat.cast_nonneg d) (by linarith only [hlogH_gt1])
      linarith only [h1, hnn]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp4
  have hb_ge15 : 15 ≤ b := by
    have hceil5 : 5 ≤ Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) := by
      by_contra hlt; push Not at hlt
      have h1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ 4 :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_lt_succ hlt)
      linarith only [hlog_b_gt4, h1]
    omega
  have hb_le_3heff : b ≤ 3 * h_eff := by
    have harg_le : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ Real.exp (h_eff : ℝ) := by
      have hd_r : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast (by omega : d ≤ h_eff)
      have hl_r : Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) := by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith only [hh_eff_ub_raw, this]
      have hprod : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) ^ 2 := by
        calc (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) * (h_eff : ℝ) :=
              mul_le_mul hd_r hl_r (by linarith only [hlogH_gt1]) (by positivity)
          _ = (h_eff : ℝ) ^ 2 := by ring
      have hexp : (h_eff : ℝ) ^ 2 + 100 ≤ Real.exp (h_eff : ℝ) := by
        refine Nat.le_induction ?_ (fun k hk ih => ?_) h_eff hh_eff_ge5
        · have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc ((5 : ℕ) : ℝ) ^ 2 + 100 = 125 := by norm_num
            _ ≤ ((27 : ℝ) / 10) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          have hpoly : ((k + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (27 / 10 : ℝ) * ((k : ℝ) ^ 2 + 100) := by
            push_cast; nlinarith only [hk5]
          calc ((k + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (27 / 10 : ℝ) * ((k : ℝ) ^ 2 + 100) := hpoly
            _ ≤ Real.exp 1 * Real.exp (k : ℝ) := mul_le_mul h27 ih (by positivity) (by positivity)
            _ = Real.exp ((k + 1 : ℕ) : ℝ) := by rw [← Real.exp_add]; push_cast; ring_nf
      linarith only [hprod, hexp]
    have hceil_le : Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ h_eff :=
      Nat.ceil_le.mpr ((Real.log_le_iff_le_exp (by positivity)).mpr harg_le)
    omega
  have hR₀_lb : 10000 * d * b ≤ R₀ ^ 2 := by
    rw [hR₀_eq]
    have hd_sq : d ≤ (Nat.sqrt d + 1) ^ 2 := (Nat.lt_succ_sqrt' d).le
    have hb_sq : b ≤ (Nat.sqrt b + 1) ^ 2 := (Nat.lt_succ_sqrt' b).le
    calc 10000 * d * b ≤ 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by gcongr
      _ = (100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)) ^ 2 := by ring
  have hR₀_sq_ub : R₀ ^ 2 ≤ 160000 * d * b := by
    rw [hR₀_eq]
    have nat_sq_bd : ∀ n : ℕ, 1 ≤ n → (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := fun n hn => by
      have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
      have h1 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
      calc (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * (Nat.sqrt n) ^ 2 := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sqrt_le' n)
    have hd_sq := nat_sq_bd d hd1
    have hb_sq := nat_sq_bd b (by omega)
    calc (100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)) ^ 2
        = 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by ring
      _ ≤ 10000 * (4 * d) * (4 * b) := by gcongr
      _ = 160000 * d * b := by ring
  have hR₀_le_u : R₀ ≤ u := by
    have hd_h : d ≤ h_eff := by omega
    have hsq : R₀ ^ 2 ≤ u ^ 2 := by
      calc R₀ ^ 2 ≤ 160000 * d * b := hR₀_sq_ub
        _ ≤ 160000 * h_eff * (3 * h_eff) := by gcongr
        _ = 480000 * h_eff ^ 2 := by ring
        _ ≤ (2000 * h_eff) ^ 2 := by nlinarith only
        _ = u ^ 2 := by rw [hu_eq]
    nlinarith only [hsq]
  have hR₀_ge100 : 100 ≤ R₀ := by
    have hdb1 : 1 ≤ d * b := Nat.mul_pos hd1 (by omega)
    have h1 : 100 * 100 ≤ 10000 * d * b := by nlinarith only [hdb1]
    have h2 : 100 * 100 ≤ R₀ ^ 2 := h1.trans hR₀_lb
    nlinarith only [h2]
  have hu_ge10000 : 10000 ≤ u := by rw [hu_eq]; omega
  have hheff_le_3sum : (h_eff : ℝ) ≤ 3 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
    have hceil_lt := Nat.ceil_lt_add_one (by linarith only [hsum_gt2] :
      0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))
    have h1 : (h_eff : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 := by
      rw [hh_eff_eq]; push_cast; linarith only [hceil_lt]
    linarith only [h1, hsum_gt2]
  have hb_le_4log : (b : ℝ) ≤ 4 * Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by
    have hceil_lt := Nat.ceil_lt_add_one (by linarith only [hlog_b_gt4] :
      0 ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100))
    have h1 : (b : ℝ) < Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) + 11 := by
      rw [hb_eq]; push_cast; linarith only [hceil_lt]
    linarith only [h1, hlog_b_gt4]
  have hu_le_exp2b : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
    have harg_le_expb : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ Real.exp (b : ℝ) := by
      have h1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ (b : ℝ) := by
        have hle := Nat.le_ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100))
        have hb10 : (Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (by rw [hb_eq]; exact Nat.le_add_right _ _ :
            Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ b)
        linarith only [hle, hb10]
      exact (Real.log_le_iff_le_exp (by positivity)).mp h1
    have hheff_le_expb : (h_eff : ℝ) ≤ Real.exp (b : ℝ) := by
      have hceil_lt := Nat.ceil_lt_add_one (by linarith only [hsum_gt2] :
        0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hsum_le : Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 ≤
          (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
        have hmul : (d : ℝ) + Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 1 := by
          have : 0 ≤ ((d : ℝ) - 1) * (Real.log ((H : ℝ) + 2) - 1) :=
            mul_nonneg (by linarith only [hd_r]) (by linarith only [hlogH_gt1])
          linarith only [this]
        linarith only [hmul]
      have hh1 : (h_eff : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 := by
        rw [hh_eff_eq]; push_cast; linarith only [hceil_lt]
      linarith only [hh1, hsum_le, harg_le_expb]
    have h2000_expb : (2000 : ℝ) ≤ Real.exp (b : ℝ) := by
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (2000 : ℝ) ≤ ((27 : ℝ) / 10) ^ 15 := by norm_num
        _ ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) h27 15
        _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr (by linarith only [hb15])
    calc (u : ℝ) = 2000 * (h_eff : ℝ) := by rw [hu_eq]; push_cast; ring
      _ ≤ Real.exp (b : ℝ) * Real.exp (b : ℝ) := mul_le_mul h2000_expb hheff_le_expb (by positivity) (by positivity)
      _ = Real.exp (2 * (b : ℝ)) := by rw [← Real.exp_add, two_mul]
  have hE_bound : 5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
      (3 * 10 ^ 18 : ℝ) * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
    have hR₀_r : (R₀ : ℝ) ^ 2 ≤ 160000 * (d : ℝ) * (b : ℝ) := by exact_mod_cast hR₀_sq_ub
    have hT_r : (T : ℝ) = 24000000 * (h_eff : ℝ) ^ 2 := by
      rw [hT_eq, hu_eq]; push_cast; ring
    have hh_sq : (h_eff : ℝ) ^ 2 ≤ 9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 := by
      calc (h_eff : ℝ) ^ 2 ≤ (3 * (Real.log ((H : ℝ) + 2) + (d : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hheff_le_3sum 2
        _ = 9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 := by ring
    have hb_sq : (b : ℝ) ^ 2 ≤ 16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
      calc (b : ℝ) ^ 2 ≤ (4 * Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le_4log 2
        _ = 16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by ring
    have hnn1 : 0 ≤ (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by positivity
    calc 5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)
        ≤ 5000 * (160000 * (d : ℝ) * (b : ℝ)) * (24000000 * (h_eff : ℝ) ^ 2) * (b : ℝ) := by
          rw [hT_r]; gcongr
      _ = 19200000000000000 * (d : ℝ) * (h_eff : ℝ) ^ 2 * (b : ℝ) ^ 2 := by ring
      _ ≤ 19200000000000000 * (d : ℝ) * (9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2) *
            (16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) := by gcongr
      _ = 2764800000000000000 * ((d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
            (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) := by ring
      _ ≤ (3 * 10 ^ 18 : ℝ) * ((d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
            (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn1
      _ = _ := by ring
  have hdH_exp : ((d : ℝ) + 1) * (H : ℝ) ≤ Real.exp (h_eff : ℝ) := by
    have hd1_exp : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp _
    have hH_exp : (H : ℝ) ≤ Real.exp (Real.log ((H : ℝ) + 2)) :=
      (by linarith : (H : ℝ) ≤ (H : ℝ) + 2).trans_eq (Real.exp_log (by positivity)).symm
    calc ((d : ℝ) + 1) * (H : ℝ)
        ≤ Real.exp (d : ℝ) * Real.exp (Real.log ((H : ℝ) + 2)) :=
          mul_le_mul hd1_exp hH_exp (Nat.cast_nonneg H) (by positivity)
      _ = Real.exp ((d : ℝ) + Real.log ((H : ℝ) + 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (h_eff : ℝ) := Real.exp_le_exp.mpr (by linarith only [hh_eff_ub_raw])
  exact ⟨hh_eff_ge5, hb_ge15, hR₀_ge100, hu_ge10000, hd_le_heff2, hb_le_3heff,
    hR₀_le_u, hR₀_lb, hheff_le_3sum, hb_le_4log, hu_le_exp2b, hE_bound, hdH_exp⟩

private theorem exp_pi_b_pigeon_pow_d
    (d h_eff b R₀ u T K L D₀ q_deg B_pigeon : ℕ)
    (hd1 : 1 ≤ d) (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hd_le_heff : d ≤ h_eff - 2) (hR₀_ge100 : 100 ≤ R₀) (hR₀_le_u : R₀ ≤ u)
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d) (hq_eq : q_deg = D₀ / d + 1)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hB_bd : (B_pigeon : ℝ) ≤
      Real.exp (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
        5 * (q_deg : ℝ) * (h_eff : ℝ))) :
    (K : ℝ) + (L : ℝ) ≤ Real.exp (5 * (b : ℝ)) ∧
    (T : ℝ) ≤ Real.exp (5 * (b : ℝ)) ∧
    (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    (B_pigeon : ℝ) ^ d ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
  have h12_expb : (12 : ℝ) ≤ Real.exp (b : ℝ) := by
    have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
    linarith only [hb15, Real.add_one_le_exp (b : ℝ)]
  have hKL_exp : (K : ℝ) + (L : ℝ) ≤ Real.exp (5 * (b : ℝ)) := by
    have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
    have hu2 : (u : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
      calc (u : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 2
        _ = Real.exp (4 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by rw [hK_eq, hL_eq]; push_cast; ring
      _ ≤ 12 * (u : ℝ) * (u : ℝ) := by gcongr
      _ = 12 * (u : ℝ) ^ 2 := by ring
      _ ≤ Real.exp (b : ℝ) * Real.exp (4 * (b : ℝ)) :=
          mul_le_mul h12_expb hu2 (by positivity) (by positivity)
      _ = Real.exp (5 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hT_exp : (T : ℝ) ≤ Real.exp (5 * (b : ℝ)) := by
    have hu2 : (u : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
      calc (u : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 2
        _ = Real.exp (4 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have h6 : (6 : ℝ) ≤ Real.exp (b : ℝ) := by linarith only [h12_expb]
    calc (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hT_eq]; push_cast; ring
      _ ≤ Real.exp (b : ℝ) * Real.exp (4 * (b : ℝ)) := mul_le_mul h6 hu2 (by positivity) (by positivity)
      _ = Real.exp (5 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hT_eq_12000 : (T : ℝ) = 12000 * (h_eff : ℝ) * (u : ℝ) := by
    rw [hT_eq, hu_eq]; push_cast; ring
  have hd_le_heff : (d : ℝ) ≤ (h_eff : ℝ) := by
    exact_mod_cast (hd_le_heff.trans (Nat.sub_le h_eff 2))
  have hd_q : (d : ℝ) * (q_deg : ℝ) ≤ 14 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hd_R : d ≤ R₀ ^ 2 := by
      have h1 : d ≤ 10000 * d * b := by
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
          _ = 10000 * d * b := by ring
      exact h1.trans hR₀_lb
    have hu1 : 1 ≤ u := by rw [hu_eq]; omega
    have hdRu : d ≤ R₀ ^ 2 * u := hd_R.trans (Nat.le_mul_of_pos_right _ hu1)
    have hD₀_ub : D₀ ≤ 13 * R₀ ^ 2 * u := by
      calc D₀ = 12 * (R₀ ^ 2 * u) + d := by rw [hD₀_eq, hK_eq, hL_eq]; ring
        _ ≤ 12 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := Nat.add_le_add_left hdRu _
        _ = 13 * R₀ ^ 2 * u := by ring
    have hdiv : d * (D₀ / d) ≤ D₀ := Nat.mul_div_le D₀ d
    have hnat : d * q_deg ≤ 14 * R₀ ^ 2 * u := by
      rw [hq_eq, mul_add, mul_one]
      calc d * (D₀ / d) + d ≤ D₀ + d := Nat.add_le_add_right hdiv d
        _ ≤ 13 * R₀ ^ 2 * u + R₀ ^ 2 * u := Nat.add_le_add hD₀_ub hdRu
        _ = 14 * R₀ ^ 2 * u := by ring
    exact_mod_cast hnat
  have hq_ub : (q_deg : ℝ) ≤ 14 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    calc (q_deg : ℝ) = 1 * (q_deg : ℝ) := (one_mul _).symm
      _ ≤ (d : ℝ) * (q_deg : ℝ) := mul_le_mul_of_nonneg_right hd1_r (Nat.cast_nonneg _)
      _ ≤ 14 * (R₀ : ℝ) ^ 2 * (u : ℝ) := hd_q
  have h10000_db : 10000 * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hR₀_lb
  have h10000_b : 10000 * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    calc 10000 * (b : ℝ) = 10000 * 1 * (b : ℝ) := by ring
      _ ≤ 10000 * (d : ℝ) * (b : ℝ) := by gcongr
      _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
  have hB_exp1 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    refine hB_bd.trans (Real.exp_le_exp.mpr ?_)
    have hT_ge_60000u : 60000 * (u : ℝ) ≤ (T : ℝ) := by
      have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
      calc 60000 * (u : ℝ) = 12000 * 5 * (u : ℝ) := by ring
        _ ≤ 12000 * (h_eff : ℝ) * (u : ℝ) := by gcongr
        _ = (T : ℝ) := hT_eq_12000.symm
    have hR0_nn : 0 ≤ (R₀ : ℝ) ^ 2 := by positivity
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have ht1 : 5 * (R₀ : ℝ) ^ 2 * (u : ℝ) ≤ (1 : ℝ) / 1000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 5 * (R₀ : ℝ) ^ 2 * (u : ℝ) = (5 : ℝ) / 60000 * ((R₀ : ℝ) ^ 2 * (60000 * (u : ℝ))) := by ring
        _ ≤ (5 : ℝ) / 60000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
        _ ≤ (1 : ℝ) / 1000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have ht2 : 13 * (b : ℝ) * (T : ℝ) ≤ (13 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 13 * (b : ℝ) * (T : ℝ) = (13 : ℝ) / 10000 * ((10000 * (b : ℝ)) * (T : ℝ)) := by ring
        _ ≤ (13 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
    have ht3 : 5 * (q_deg : ℝ) * (h_eff : ℝ) ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 5 * (q_deg : ℝ) * (h_eff : ℝ)
          ≤ 5 * (14 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
        _ = (70 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (12000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (70 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_12000]
        _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) + 5 * (q_deg : ℝ) * (h_eff : ℝ)
        ≤ ((1 : ℝ) / 1000 + 13 / 10000 + 1 / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          linarith only [ht1, ht2, ht3]
      _ ≤ (1 : ℝ) / 30 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hB_expd : (B_pigeon : ℝ) ^ d ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hpow : (B_pigeon : ℝ) ^ d ≤
        Real.exp ((d : ℕ) * (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
          5 * (q_deg : ℝ) * (h_eff : ℝ))) := by
      calc (B_pigeon : ℝ) ^ d
          ≤ (Real.exp (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
              5 * (q_deg : ℝ) * (h_eff : ℝ))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_bd d
        _ = Real.exp _ := (Real.exp_nat_mul _ d).symm
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hR0T_nn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    have ht1 : (d : ℝ) * (5 * (R₀ : ℝ) ^ 2 * (u : ℝ)) ≤ (1 : ℝ) / 2000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc (d : ℝ) * (5 * (R₀ : ℝ) ^ 2 * (u : ℝ))
          ≤ (h_eff : ℝ) * (5 * (R₀ : ℝ) ^ 2 * (u : ℝ)) := by gcongr
        _ = (5 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (12000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (5 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_12000]
        _ ≤ (1 : ℝ) / 2000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hR0T_nn
    have ht2 : (d : ℝ) * (13 * (b : ℝ) * (T : ℝ)) ≤ (13 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc (d : ℝ) * (13 * (b : ℝ) * (T : ℝ))
          = (13 : ℝ) / 10000 * ((10000 * (d : ℝ) * (b : ℝ)) * (T : ℝ)) := by ring
        _ ≤ (13 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
    have ht3 : (d : ℝ) * (5 * (q_deg : ℝ) * (h_eff : ℝ)) ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc (d : ℝ) * (5 * (q_deg : ℝ) * (h_eff : ℝ))
          = 5 * ((d : ℝ) * (q_deg : ℝ)) * (h_eff : ℝ) := by ring
        _ ≤ 5 * (14 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
        _ = (70 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (12000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (70 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_12000]
        _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hR0T_nn
    calc (d : ℝ) * (5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) +
          5 * (q_deg : ℝ) * (h_eff : ℝ))
        = (d : ℝ) * (5 * (R₀ : ℝ) ^ 2 * (u : ℝ)) + (d : ℝ) * (13 * (b : ℝ) * (T : ℝ)) +
            (d : ℝ) * (5 * (q_deg : ℝ) * (h_eff : ℝ)) := by ring
      _ ≤ ((1 : ℝ) / 2000 + 13 / 10000 + 1 / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          linarith only [ht1, ht2, ht3]
      _ ≤ (1 : ℝ) / 30 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hR0T_nn
      _ = (1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  exact ⟨hKL_exp, hT_exp, hB_exp1, hB_expd⟩

private theorem nine_thirteenths_lt_log_two : (9 : ℝ) / 13 < Real.log 2 := by
  have he : Real.exp 1 < (27183 : ℝ) / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h13 : (Real.exp ((9 : ℝ) / 13)) ^ 13 < (2 : ℝ) ^ 13 := by
    calc (Real.exp ((9 : ℝ) / 13)) ^ 13 = Real.exp ((13 : ℕ) * ((9 : ℝ) / 13)) :=
          (Real.exp_nat_mul _ 13).symm
      _ = Real.exp ((9 : ℕ) * 1) := by ring_nf
      _ = (Real.exp 1) ^ 9 := Real.exp_nat_mul 1 9
      _ < ((27183 : ℝ) / 10000) ^ 9 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 13 := by norm_num
  have hexp : Real.exp ((9 : ℝ) / 13) < 2 := by
    by_contra hge
    push Not at hge
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 13
    linarith only [h13, hp]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

private theorem log_two_le_three_quarters : Real.log 2 ≤ (3 : ℝ) / 4 := by
  have he : (271828 : ℝ) / 100000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp ((3 : ℝ) / 4)) ^ 4 := by
    calc (2 : ℝ) ^ 4 ≤ ((271828 : ℝ) / 100000) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
      _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
      _ = Real.exp ((4 : ℕ) * ((3 : ℝ) / 4)) := by ring_nf
      _ = (Real.exp ((3 : ℝ) / 4)) ^ 4 := Real.exp_nat_mul _ 4
  have hexp : (2 : ℝ) ≤ Real.exp ((3 : ℝ) / 4) := by
    by_contra hlt
    push Not at hlt
    have hp := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
    linarith only [h4, hp]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

private theorem exp_pi_case1_ineq
    (d h_eff b R₀ R₁ u T K L D₀ D₁ B_pigeon : ℕ)
    (hd1 : 1 ≤ d) (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hd_le_heff : d ≤ h_eff - 2) (hR₀_ge100 : 100 ≤ R₀) (hR₀_le_u : R₀ ≤ u)
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d) (hD₁_eq : D₁ = K * R₁ + L * R₁ + d)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hKL_exp : (K : ℝ) + (L : ℝ) ≤ Real.exp (5 * (b : ℝ)))
    (hT_exp : (T : ℝ) ≤ Real.exp (5 * (b : ℝ)))
    (hB_exp1 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hB_expd : (B_pigeon : ℝ) ^ d ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ))) :
    let C_P : ℝ := ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ)
    let C_res1 : ℝ := 2 * ((D₁ : ℝ) + 1) * (Real.exp 4) ^ D₁ * (Real.exp (h_eff : ℝ)) ^ D₁ *
      (((D₁ : ℝ) + 1) * C_P) ^ d
    let C_dvd0 : ℝ := 2 * (4 : ℝ) ^ T * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D₀ * C_P
    let r_c1 : ℝ := 33 * (R₀ : ℝ)
    (C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
      (((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d *
        Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1))) *
      (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) < 1 / 2) ∧
    (C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
      (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2) := by
  intro C_P C_res1 C_dvd0 r_c1
  have hu_ge10000 : 10000 ≤ u := by rw [hu_eq]; omega
  have hT_eq_12000 : (T : ℝ) = 12000 * (h_eff : ℝ) * (u : ℝ) := by rw [hT_eq, hu_eq]; push_cast; ring
  have hT_ge_60000u : 60000 * (u : ℝ) ≤ (T : ℝ) := by
    have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
    calc 60000 * (u : ℝ) = 12000 * 5 * (u : ℝ) := by ring
      _ ≤ 12000 * (h_eff : ℝ) * (u : ℝ) := by gcongr
      _ = (T : ℝ) := hT_eq_12000.symm
  have hd_le_heff : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast (hd_le_heff.trans (Nat.sub_le h_eff 2))
  have hT_pos_n : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by norm_num) (pow_pos (by omega : 1 ≤ u) 2)
  have hK1_n : 1 ≤ K := by rw [hK_eq]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have hL1_n : 1 ≤ L := by rw [hL_eq]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have h10000_db : 10000 * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hR₀_lb
  have h10000_b : 10000 * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    calc 10000 * (b : ℝ) = 10000 * 1 * (b : ℝ) := by ring
      _ ≤ 10000 * (d : ℝ) * (b : ℝ) := by gcongr
      _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
  have hbT_le : (b : ℝ) * (T : ℝ) ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    calc (b : ℝ) * (T : ℝ) = (1 : ℝ) / 10000 * (10000 * (b : ℝ)) * (T : ℝ) := by ring
      _ ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
  have hdbT_le : (d : ℝ) * (b : ℝ) * (T : ℝ) ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    calc (d : ℝ) * (b : ℝ) * (T : ℝ) = (1 : ℝ) / 10000 * (10000 * (d : ℝ) * (b : ℝ)) * (T : ℝ) := by ring
      _ ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
  have hR₀T_ge : (10000 : ℝ) * (6 * 10000 ^ 2) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
    have hT2 : (6 * 10000 ^ 2 : ℝ) ≤ (T : ℝ) := by
      rw [hT_eq]; push_cast
      have hu_r : (10000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge10000
      nlinarith only [hu_r]
    exact mul_le_mul hR2 hT2 (by positivity) (by positivity)
  have hd_R_u : d ≤ R₀ ^ 2 * u := by
    have h1 : d ≤ 10000 * d * b := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
        _ = 10000 * d * b := by ring
    exact (h1.trans hR₀_lb).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < u))
  have hD₁_ub : (D₁ : ℝ) ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hnat : D₁ ≤ 193 * R₀ ^ 2 * u := by
      calc D₁ = 192 * (R₀ ^ 2 * u) + d := by rw [hD₁_eq, hK_eq, hL_eq, hR₁_eq]; ring
        _ ≤ 192 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := Nat.add_le_add_left hd_R_u _
        _ = 193 * R₀ ^ 2 * u := by ring
    exact_mod_cast hnat
  have hD₀_le_D₁ : D₀ ≤ D₁ := by
    rw [hD₀_eq, hD₁_eq, hR₁_eq]
    have : R₀ ≤ 16 * R₀ := by omega
    gcongr
  have hpoly_D₁ : ((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ) ≤ Real.exp (20 * (b : ℝ)) := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
    have hdu : (d : ℝ) ≤ (u : ℝ) :=
      hd_le_heff.trans (by exact_mod_cast (by rw [hu_eq]; omega : h_eff ≤ u))
    have hD1_u : (D₁ : ℝ) + 1 ≤ 194 * (u : ℝ) ^ 3 := by
      calc (D₁ : ℝ) + 1 ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 1 := by linarith only [hD₁_ub]
        _ ≤ 193 * (u : ℝ) ^ 2 * (u : ℝ) + (u : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hu1
        _ = 194 * (u : ℝ) ^ 3 := by ring
    have hKLd_u : ((K * L * d : ℕ) : ℝ) ≤ 36 * (u : ℝ) ^ 5 := by
      calc ((K * L * d : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d : ℝ) := by
            rw [hK_eq, hL_eq]; push_cast; ring
        _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 * (u : ℝ) := by gcongr
        _ = 36 * (u : ℝ) ^ 5 := by ring
    have h7000 : (194 * 36 : ℝ) ≤ Real.exp (4 * (b : ℝ)) := by
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (194 * 36 : ℝ) ≤ ((27 : ℝ) / 10) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h27 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (4 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb15])
    have hu8 : (u : ℝ) ^ 8 ≤ Real.exp (16 * (b : ℝ)) := by
      calc (u : ℝ) ^ 8 ≤ (Real.exp (2 * (b : ℝ))) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 8
        _ = Real.exp (16 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc ((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)
        ≤ (194 * (u : ℝ) ^ 3) * (36 * (u : ℝ) ^ 5) := mul_le_mul hD1_u hKLd_u (by positivity) (by positivity)
      _ = (194 * 36) * (u : ℝ) ^ 8 := by ring
      _ ≤ Real.exp (4 * (b : ℝ)) * Real.exp (16 * (b : ℝ)) :=
          mul_le_mul h7000 hu8 (by positivity) (by positivity)
      _ = Real.exp (20 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hCres1_bd : C_res1 ≤ Real.exp ((1 : ℝ) / 4 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hpre : 2 * ((D₁ : ℝ) + 1) ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h2KLd : (2 : ℝ) ≤ ((K * L * d : ℕ) : ℝ) := by
        have hK6 : 6 * 100 * 10000 ≤ K := by rw [hK_eq]; nlinarith only [hR₀_ge100, hu_ge10000]
        exact_mod_cast (calc 2 ≤ 6 * 100 * 10000 * 1 * 1 := by norm_num
          _ ≤ K * L * d := by gcongr)
      have hprod : 2 * ((D₁ : ℝ) + 1) ≤ ((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ) := by
        calc 2 * ((D₁ : ℝ) + 1) = ((D₁ : ℝ) + 1) * 2 := by ring
          _ ≤ ((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ) := by gcongr
      refine (hprod.trans hpoly_D₁).trans (Real.exp_le_exp.mpr ?_)
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
      calc 20 * (b : ℝ) = (20 : ℝ) / 10000 * (10000 * (b : ℝ)) * 1 := by ring
        _ ≤ (20 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
        _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    have he4_D1 : (Real.exp 4) ^ D₁ ≤ Real.exp ((1 : ℝ) / 50 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
      calc (D₁ : ℝ) * 4 ≤ (193 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * 4 := by gcongr
        _ = (772 : ℝ) / 60000 * ((R₀ : ℝ) ^ 2 * (60000 * (u : ℝ))) := by ring
        _ ≤ (1 : ℝ) / 50 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_60000u (by positivity))
              (by positivity) (by positivity)
        _ = (1 : ℝ) / 50 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
    have heh_D1 : (Real.exp (h_eff : ℝ)) ^ D₁ ≤ Real.exp ((1 : ℝ) / 50 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
      calc (D₁ : ℝ) * (h_eff : ℝ) ≤ (193 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
        _ = (193 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (12000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (193 : ℝ) / 12000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_12000]
        _ ≤ (1 : ℝ) / 50 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = (1 : ℝ) / 50 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
    have hpoly_d : (((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) ^ d ≤
        Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc (((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) ^ d ≤ (Real.exp (20 * (b : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) hpoly_D₁ d
        _ = Real.exp ((d : ℝ) * (20 * (b : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            calc (d : ℝ) * (20 * (b : ℝ)) = (20 : ℝ) / 10000 * (10000 * (d : ℝ) * (b : ℝ)) * 1 := by ring
              _ ≤ (20 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
              _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    have hKL_Td : ((K : ℝ) + (L : ℝ)) ^ (T * d) ≤ Real.exp ((1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc ((K : ℝ) + (L : ℝ)) ^ (T * d) ≤ (Real.exp (5 * (b : ℝ))) ^ (T * d) :=
            pow_le_pow_left₀ (by positivity) hKL_exp _
        _ = Real.exp ((T * d : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_; push_cast
            calc (T : ℝ) * (d : ℝ) * (5 * (b : ℝ)) = 5 * ((d : ℝ) * (b : ℝ) * (T : ℝ)) := by ring
              _ ≤ 5 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
              _ = (5 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
              _ ≤ (1 : ℝ) / 1000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
    have hCP_pow : (((D₁ : ℝ) + 1) * C_P) ^ d =
        (((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) ^ d * ((K : ℝ) + (L : ℝ)) ^ (T * d) * (B_pigeon : ℝ) ^ d := by
      have hbase : ((D₁ : ℝ) + 1) * C_P =
          (((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ) := by
        dsimp only [C_P]; ring
      rw [hbase, mul_pow, mul_pow, ← pow_mul]
    calc C_res1
        = (2 * ((D₁ : ℝ) + 1)) * (Real.exp 4) ^ D₁ * (Real.exp (h_eff : ℝ)) ^ D₁ *
            (((D₁ : ℝ) + 1) * C_P) ^ d := rfl
      _ = (2 * ((D₁ : ℝ) + 1)) * (Real.exp 4) ^ D₁ * (Real.exp (h_eff : ℝ)) ^ D₁ *
            ((((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) ^ d * ((K : ℝ) + (L : ℝ)) ^ (T * d) *
              (B_pigeon : ℝ) ^ d) := by rw [hCP_pow]
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 50 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 50 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            (Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ))) := by gcongr
      _ = Real.exp (((1 : ℝ) / 100 + 1 / 50 + 1 / 50 + 1 / 100 + 1 / 1000 + 1 / 30) *
            ((R₀ : ℝ) ^ 2 * (T : ℝ))) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 : ℝ) / 4 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc ((1 : ℝ) / 100 + 1 / 50 + 1 / 50 + 1 / 100 + 1 / 1000 + 1 / 30) * ((R₀ : ℝ) ^ 2 * (T : ℝ))
              ≤ ((1 : ℝ) / 4) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have he4KR : (Real.exp 4) ^ (K * R₁) ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hKR1_eq : K * R₁ = 96 * R₀ ^ 2 * u := by rw [hK_eq, hR₁_eq]; ring
    rw [hKR1_eq]; push_cast
    have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    calc 96 * (R₀ : ℝ) ^ 2 * (u : ℝ) * 4
        = (384 : ℝ) / 60000 * ((R₀ : ℝ) ^ 2 * (60000 * (u : ℝ))) := by ring
      _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_60000u (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring
  have hTfac : (T.factorial : ℝ) ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hT_fac : (T.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast factorial_le_pow_self T
    refine hT_fac.trans ?_
    calc (T : ℝ) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_exp T
      _ = Real.exp ((T : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc (T : ℝ) * (5 * (b : ℝ)) = 5 * ((b : ℝ) * (T : ℝ)) := by ring
            _ ≤ 5 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
            _ = (5 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
            _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hM1_pre : ((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d ≤
      Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hKLd_le : ((K * L * d : ℕ) : ℝ) ≤ Real.exp (20 * (b : ℝ)) := by
      have h1 : ((K * L * d : ℕ) : ℝ) ≤ ((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ D₁ + 1))
      exact h1.trans hpoly_D₁
    have h4d_le : (Real.exp 4) ^ d = Real.exp (4 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hKLd4 : ((K * L * d : ℕ) : ℝ) * (Real.exp 4) ^ d ≤
        Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc ((K * L * d : ℕ) : ℝ) * (Real.exp 4) ^ d
          ≤ Real.exp (20 * (b : ℝ)) * Real.exp (4 * (d : ℝ)) := by rw [h4d_le]; gcongr
        _ = Real.exp (20 * (b : ℝ) + 4 * (d : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
            have hd_R : 10000 * (d : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
              calc 10000 * (d : ℝ) = 10000 * (d : ℝ) * 1 := by ring
                _ ≤ 10000 * (d : ℝ) * (b : ℝ) := by gcongr
                _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
            have hsum : 20 * (b : ℝ) + 4 * (d : ℝ) ≤ 24 / 10000 * (R₀ : ℝ) ^ 2 := by
              linarith only [h10000_b, hd_R]
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 := by positivity
            calc 20 * (b : ℝ) + 4 * (d : ℝ) ≤ 24 / 10000 * (R₀ : ℝ) ^ 2 * 1 := by linarith only [hsum]
              _ ≤ 24 / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
              _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) hnn) (by positivity)
    calc ((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d
        = (((K * L * d : ℕ) : ℝ) * (Real.exp 4) ^ d) * (B_pigeon : ℝ) := by ring
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
      _ = Real.exp (((1 : ℝ) / 100 + 1 / 30) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc ((1 : ℝ) / 100 + 1 / 30) * (R₀ : ℝ) ^ 2 * (T : ℝ)
              = ((1 : ℝ) / 100 + 1 / 30) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
            _ ≤ ((1 : ℝ) / 20) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hM1_exp : Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1)) ≤
      Real.exp ((3 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by rw [hK_eq, hL_eq]; push_cast; ring
    have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    calc 4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1)
        = 4 * (12 * (R₀ : ℝ) * (u : ℝ)) * (5 * (33 * (R₀ : ℝ))) := by rw [h1]
      _ = 7920 / 60000 * ((R₀ : ℝ) ^ 2 * (60000 * (u : ℝ))) := by ring
      _ ≤ (3 : ℝ) / 20 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_60000u (by positivity))
            (by positivity) (by positivity)
      _ = (3 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hhalf_pow : (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) ≤
      Real.exp (-(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have h9 := nine_thirteenths_lt_log_two
    calc (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)
        = (Real.exp (-Real.log 2)) ^ (R₀ ^ 2 * T) := by rw [h12]
      _ = Real.exp ((R₀ ^ 2 * T : ℕ) * (-Real.log 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_; push_cast
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc (R₀ : ℝ) ^ 2 * (T : ℝ) * (-Real.log 2)
              ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (-(9 : ℝ) / 13) :=
                mul_le_mul_of_nonneg_left (by linarith only [h9]) hnn
            _ = -(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hpart1 : C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
      (((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d *
        Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1))) *
      (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) < 1 / 2 := by
    calc C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
          (((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d *
            Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1))) *
          (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)
        = C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
            (((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d) *
            Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1)) *
            (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) := by ring
      _ ≤ Real.exp ((1 : ℝ) / 4 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((3 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp (-(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
      _ = Real.exp (((1 : ℝ) / 4 + 1 / 100 + 1 / 100 + 1 / 20 + 3 / 20 - 9 / 13) *
            ((R₀ : ℝ) ^ 2 * (T : ℝ))) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.mpr ?_
          calc ((1 : ℝ) / 4 + 1 / 100 + 1 / 100 + 1 / 20 + 3 / 20 - 9 / 13) * ((R₀ : ℝ) ^ 2 * (T : ℝ))
              ≤ (-(1 : ℝ) / 10) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ (-(1 : ℝ) / 10) * (10000 * (6 * 10000 ^ 2)) := by linarith only [hR₀T_ge]
            _ ≤ -1 := by norm_num
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  have hCdvd0_bd : C_dvd0 ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h4T : (4 : ℝ) ^ T ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h4e : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        have h2 := log_two_le_three_quarters
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ = (Real.exp (Real.log 2)) ^ 2 := by rw [Real.exp_log (by norm_num)]
          _ = Real.exp ((2 : ℕ) * Real.log 2) := (Real.exp_nat_mul _ 2).symm
          _ ≤ Real.exp (3 / 2 : ℝ) := Real.exp_le_exp.mpr (by push_cast; linarith only [h2])
      calc (4 : ℝ) ^ T ≤ (Real.exp (3 / 2 : ℝ)) ^ T := pow_le_pow_left₀ (by norm_num) h4e T
        _ = Real.exp ((T : ℝ) * (3 / 2 : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            nlinarith only [hR2, show (0 : ℝ) ≤ (T : ℝ) by positivity]
    have hD₀_ub : (D₀ : ℝ) ≤ 13 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
      have hnat : D₀ ≤ 13 * R₀ ^ 2 * u := by
        calc D₀ = 12 * (R₀ ^ 2 * u) + d := by rw [hD₀_eq, hK_eq, hL_eq]; ring
          _ ≤ 12 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := Nat.add_le_add_left hd_R_u _
          _ = 13 * R₀ ^ 2 * u := by ring
      exact_mod_cast hnat
    have h2e4_D0 : (2 * Real.exp 4) ^ D₀ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h2e4 : 2 * Real.exp 4 ≤ Real.exp 5 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * Real.exp 4 ≤ Real.exp 1 * Real.exp 4 := mul_le_mul_of_nonneg_right h2e (by positivity)
          _ = Real.exp 5 := by rw [← Real.exp_add]; norm_num
      calc (2 * Real.exp 4) ^ D₀ ≤ (Real.exp 5) ^ D₀ := pow_le_pow_left₀ (by positivity) h2e4 D₀
        _ = Real.exp ((D₀ : ℝ) * 5) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
            calc (D₀ : ℝ) * 5 ≤ (13 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * 5 := by gcongr
              _ = (65 : ℝ) / 60000 * ((R₀ : ℝ) ^ 2 * (60000 * (u : ℝ))) := by ring
              _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                  mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_60000u (by positivity))
                    (by positivity) (by positivity)
              _ = _ := by ring
    have hpre0 : 2 * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * ((K * L * d : ℕ) : ℝ) ≤
        Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hD0_le : (D₀ : ℝ) + 1 ≤ (D₁ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hD₀_le_D₁ 1
      have hKLd1 : (1 : ℝ) ≤ ((K * L * d : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1_n hL1_n) hd1
      have h1 : 2 * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * ((K * L * d : ℕ) : ℝ) ≤
          2 * (((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) ^ 2 := by
        have hsq : (((D₀ + 1) ^ 2 : ℕ) : ℝ) = ((D₀ : ℝ) + 1) ^ 2 := by push_cast; ring
        rw [hsq]
        calc 2 * ((D₀ : ℝ) + 1) ^ 2 * ((K * L * d : ℕ) : ℝ)
            ≤ 2 * ((D₁ : ℝ) + 1) ^ 2 * ((K * L * d : ℕ) : ℝ) ^ 2 := by
              gcongr; exact le_self_pow₀ hKLd1 (by norm_num)
          _ = 2 * (((D₁ : ℝ) + 1) * ((K * L * d : ℕ) : ℝ)) ^ 2 := by ring
      have h2e : (2 : ℝ) ≤ Real.exp (b : ℝ) := by
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        linarith only [hb15, Real.add_one_le_exp (b : ℝ)]
      calc 2 * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * ((K * L * d : ℕ) : ℝ)
          ≤ Real.exp (b : ℝ) * (Real.exp (20 * (b : ℝ))) ^ 2 :=
            h1.trans (mul_le_mul h2e (pow_le_pow_left₀ (by positivity) hpoly_D₁ 2) (by positivity) (by positivity))
        _ = Real.exp (41 * (b : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            calc 41 * (b : ℝ) = (41 : ℝ) / 10000 * (10000 * (b : ℝ)) * 1 := by ring
              _ ≤ (41 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
              _ ≤ (1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    have hKLT : ((K : ℝ) + (L : ℝ)) ^ T ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc ((K : ℝ) + (L : ℝ)) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T := pow_le_pow_left₀ (by positivity) hKL_exp T
        _ = Real.exp ((T : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_; push_cast
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
            calc (T : ℝ) * (5 * (b : ℝ)) = 5 * ((b : ℝ) * (T : ℝ)) := by ring
              _ ≤ 5 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
              _ = (5 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
              _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = _ := by ring
    calc C_dvd0
        = (2 * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * ((K * L * d : ℕ) : ℝ)) *
            (4 : ℝ) ^ T * (2 * Real.exp 4) ^ D₀ * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ) := by
          dsimp only [C_dvd0, C_P]; ring
      _ ≤ Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
      _ = Real.exp (((1 : ℝ) / 20 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 30) * ((R₀ : ℝ) ^ 2 * (T : ℝ))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc ((1 : ℝ) / 20 + 1 / 100 + 1 / 100 + 1 / 100 + 1 / 30) * ((R₀ : ℝ) ^ 2 * (T : ℝ))
              ≤ ((1 : ℝ) / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hgrid_err_bd : 2 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T) ≤
      Real.exp (20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    have hbase : 2 * (6 * r_c1) ≤ Real.exp (6 * (b : ℝ)) := by
      have heq : 2 * (6 * r_c1) = 396 * (R₀ : ℝ) := by dsimp only [r_c1]; ring
      have hRu : (R₀ : ℝ) ≤ Real.exp (2 * (b : ℝ)) := (by exact_mod_cast hR₀_le_u : (R₀ : ℝ) ≤ (u : ℝ)).trans hu_exp
      have h396 : (396 : ℝ) ≤ Real.exp (4 * (b : ℝ)) := by
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        calc (396 : ℝ) ≤ ((27 : ℝ) / 10) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h27 7
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (4 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb15])
      rw [heq]
      calc 396 * (R₀ : ℝ) ≤ Real.exp (4 * (b : ℝ)) * Real.exp (2 * (b : ℝ)) :=
            mul_le_mul h396 hRu (by positivity) (by positivity)
        _ = Real.exp (6 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hR0sq_le : 2 * (R₀ ^ 2 : ℝ) ≤ Real.exp (6 * (b : ℝ)) := by
      have hRu2 : (R₀ : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
        have hRu : (R₀ : ℝ) ≤ Real.exp (2 * (b : ℝ)) := (by exact_mod_cast hR₀_le_u : (R₀ : ℝ) ≤ (u : ℝ)).trans hu_exp
        calc (R₀ : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRu 2
          _ = Real.exp (4 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h2b : (2 : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        linarith only [hb15, Real.add_one_le_exp (2 * (b : ℝ))]
      calc 2 * (R₀ ^ 2 : ℝ) ≤ Real.exp (2 * (b : ℝ)) * Real.exp (4 * (b : ℝ)) :=
            mul_le_mul h2b hRu2 (by positivity) (by positivity)
        _ = Real.exp (6 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hpow : (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T) ≤
        (Real.exp (6 * (b : ℝ))) ^ ((R₀ ^ 2 + 2) * T) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase _
    calc 2 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)
        = (2 * (R₀ ^ 2 : ℝ)) * ((2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) := by ring
      _ ≤ Real.exp (6 * (b : ℝ)) * (Real.exp (6 * (b : ℝ))) ^ ((R₀ ^ 2 + 2) * T) :=
          mul_le_mul hR0sq_le hpow (by positivity) (by positivity)
      _ = Real.exp (6 * (b : ℝ) + ((R₀ ^ 2 + 2) * T : ℕ) * (6 * (b : ℝ))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp (20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_; push_cast
          have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have hR2T : (R₀ : ℝ) ^ 2 + 2 ≤ 2 * (R₀ : ℝ) ^ 2 := by linarith only [hR2]
          have h6b : 6 * (b : ℝ) ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            have h1 : (6 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR2, hT1]
            calc 6 * (b : ℝ) ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := mul_le_mul_of_nonneg_right h1 hb_nn
              _ = 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
          calc 6 * (b : ℝ) + ((R₀ : ℝ) ^ 2 + 2) * (T : ℝ) * (6 * (b : ℝ))
              ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) + (2 * (R₀ : ℝ) ^ 2) * (T : ℝ) * (6 * (b : ℝ)) := by gcongr
            _ = 13 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
            _ ≤ 20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
                linarith only [hnn]
  have hpart2 : C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
      (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2 := by
    have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
    have hR0T_nn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    have hRT_le_RTb : (R₀ : ℝ) ^ 2 * (T : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
      calc (R₀ : ℝ) ^ 2 * (T : ℝ) = ((R₀ : ℝ) ^ 2 * (T : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := by gcongr; linarith only [hb15]
    calc C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
          (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))
        = (C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ)) * C_dvd0 *
            (2 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
      _ ≤ (Real.exp ((1 : ℝ) / 4 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ))) *
            Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp (20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by gcongr
      _ = Real.exp (((1 : ℝ) / 4 + 1 / 100 + 1 / 100 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) +
            (-4980) * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : ((1 : ℝ) / 4 + 1 / 100 + 1 / 100 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) ≤
              1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
            (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 4 + 1 / 100 + 1 / 100 + 1 / 2 ≤ 1)
              hR0T_nn).trans (by simpa using hRT_le_RTb)
          have h2 : (-4979) * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤ -1 := by
            have h3 : (10000 : ℝ) * (6 * 10000 ^ 2) * 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
              calc (10000 : ℝ) * (6 * 10000 ^ 2) * 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * 1 := by linarith only [hR₀T_ge]
                _ ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by gcongr; linarith only [hb15]
            linarith only [h3]
          linarith only [h1, h2]
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  exact ⟨hpart1, hpart2⟩

private theorem exp_pi_case2_ineq
    (d h_eff b R₀ R₁ u T K L D₁ B_pigeon : ℕ)
    (hd1 : 1 ≤ d) (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hd_le_heff : d ≤ h_eff - 2) (hR₀_ge100 : 100 ≤ R₀) (hR₀_le_u : R₀ ≤ u)
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hKL_exp : (K : ℝ) + (L : ℝ) ≤ Real.exp (5 * (b : ℝ)))
    (hB_exp1 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hB_expd : (B_pigeon : ℝ) ^ d ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ))) :
    let B_Q : ℝ := 2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d * (Real.exp (h_eff : ℝ)) ^ d *
      (((d : ℝ) + 1) * (B_pigeon : ℝ)) ^ d
    let C_P : ℝ := ((K * L * d : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ)
    let C_dvd1 : ℝ := 2 * (4 : ℝ) ^ T * (((D₁ + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D₁ * C_P
    let M_rad : ℝ := (u : ℝ) / 4
    let r_c2 : ℝ := 2 * (R₁ : ℝ)
    let M_R2 : ℝ := ((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ d *
      Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (M_rad * r_c2))
    let F_pre : ℝ := B_Q * (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ)
    (F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) < 1 / 2) ∧
    (F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2) := by
  intro B_Q C_P C_dvd1 M_rad r_c2 M_R2 F_pre
  have hu_ge10000 : 10000 ≤ u := by rw [hu_eq]; omega
  have hu_r : (10000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge10000
  have hT_eq_12000 : (T : ℝ) = 12000 * (h_eff : ℝ) * (u : ℝ) := by rw [hT_eq, hu_eq]; push_cast; ring
  have hT_ge_60000u : 60000 * (u : ℝ) ≤ (T : ℝ) := by
    have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
    calc 60000 * (u : ℝ) = 12000 * 5 * (u : ℝ) := by ring
      _ ≤ 12000 * (h_eff : ℝ) * (u : ℝ) := by gcongr
      _ = (T : ℝ) := hT_eq_12000.symm
  have hd_le_heff : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast (hd_le_heff.trans (Nat.sub_le h_eff 2))
  have hT_pos_n : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by norm_num) (pow_pos (by omega : 1 ≤ u) 2)
  have hMrad_pos : 0 < M_rad - 1 := by dsimp only [M_rad]; linarith only [hu_r]
  have hT_r_eq : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hT_eq]; push_cast; ring
  have hR0u_ge1 : (10000 : ℝ) * 10000 ^ 2 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
    have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
    have hu2 : (10000 : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hu_r 2
    exact mul_le_mul hR2 hu2 (by positivity) (by positivity)
  have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
  have hdu : (d : ℝ) ≤ (u : ℝ) :=
    hd_le_heff.trans (by exact_mod_cast (by rw [hu_eq]; omega : h_eff ≤ u))
  have hBQ_bd : B_Q ≤ Real.exp ((1 : ℝ) * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
    have hT_to_u2 : (R₀ : ℝ) ^ 2 * (T : ℝ) = 6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by rw [hT_r_eq]; ring
    have h1 : 2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      have hd1_exp : 2 * ((d : ℝ) + 1) ≤ Real.exp ((d : ℝ) + 1) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hd1_e : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp _
        calc 2 * ((d : ℝ) + 1) ≤ Real.exp 1 * Real.exp (d : ℝ) :=
              mul_le_mul h2e hd1_e (by positivity) (by positivity)
          _ = Real.exp ((d : ℝ) + 1) := by rw [← Real.exp_add, add_comm]
      have h4_exp : (Real.exp 4) ^ d = Real.exp (4 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      calc 2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d
          ≤ Real.exp ((d : ℝ) + 1) * Real.exp (4 * (d : ℝ)) := by rw [h4_exp]; gcongr
        _ = Real.exp (5 * (d : ℝ) + 1) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have h1u : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith only [hu_r]
            have hdu2 : (d : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith only [hdu, hu_r]
            nlinarith only [hR2, h1u, hdu2]
    have h2 : (Real.exp (h_eff : ℝ)) ^ d ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hh_u : 2000 * (h_eff : ℝ) = (u : ℝ) := by rw [hu_eq]; push_cast; ring
      have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
      calc (d : ℝ) * (h_eff : ℝ) ≤ (h_eff : ℝ) * (h_eff : ℝ) := by gcongr
        _ = (1 : ℝ) / 4000000 * (2000 * (h_eff : ℝ)) ^ 2 := by ring
        _ = (1 : ℝ) / 4000000 * (u : ℝ) ^ 2 := by rw [hh_u]
        _ ≤ ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2) * (u : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hR2]) (by positivity)
        _ = (1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by ring
    have h3 : ((d : ℝ) + 1) ^ d ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      have hd1_le : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp _
      calc ((d : ℝ) + 1) ^ d ≤ (Real.exp (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hd1_le _
        _ = Real.exp ((d : ℝ) * (d : ℝ)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have hdsq : (d : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdu 2
            calc (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 := by ring
              _ ≤ (u : ℝ) ^ 2 := hdsq
              _ = 1 * (u : ℝ) ^ 2 := (one_mul _).symm
              _ ≤ ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2) * (u : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith only [hR2]) (by positivity)
              _ = _ := by ring
    have h4 : (B_pigeon : ℝ) ^ d ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      refine hB_expd.trans (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc (1 / 30 : ℝ), hT_to_u2]
      have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
      calc (1 : ℝ) / 30 * (6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)
          = (1 : ℝ) / 5 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by ring
        _ ≤ (1 : ℝ) / 2 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = _ := by ring
    calc B_Q = (2 * ((d : ℝ) + 1) * (Real.exp 4) ^ d) * (Real.exp (h_eff : ℝ)) ^ d *
            ((d : ℝ) + 1) ^ d * (B_pigeon : ℝ) ^ d := by dsimp only [B_Q]; rw [mul_pow]; ring
      _ ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by gcongr
      _ = Real.exp (((1 : ℝ) / 10 + 1 / 10 + 1 / 10 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 : ℝ) * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
          calc ((1 : ℝ) / 10 + 1 / 10 + 1 / 10 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)
              ≤ 1 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hMR2_bd : M_R2 ≤ Real.exp (386 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
    have hT_to_u2 : (R₀ : ℝ) ^ 2 * (T : ℝ) = 6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by rw [hT_r_eq]; ring
    have hKLd_le : ((K * L * d : ℕ) : ℝ) * (Real.exp 4) ^ d ≤
        Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      have hKLd : ((K * L * d : ℕ) : ℝ) ≤ 36 * (u : ℝ) ^ 5 := by
        calc ((K * L * d : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d : ℝ) := by
              rw [hK_eq, hL_eq]; push_cast; ring
          _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 * (u : ℝ) := by gcongr
          _ = 36 * (u : ℝ) ^ 5 := by ring
      have hKLd_exp : ((K * L * d : ℕ) : ℝ) ≤ Real.exp (5 + 5 * (u : ℝ)) := by
        have h36 : (36 : ℝ) ≤ Real.exp 5 := by
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (36 : ℝ) ≤ ((27 : ℝ) / 10) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        have hu5 : (u : ℝ) ^ 5 ≤ (Real.exp (u : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [Real.add_one_le_exp (u : ℝ)]) 5
        have heq : (Real.exp (u : ℝ)) ^ 5 = Real.exp (5 * (u : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        exact hKLd.trans ((mul_le_mul h36 (hu5.trans_eq heq) (by positivity) (by positivity)).trans_eq
          (Real.exp_add 5 (5 * (u : ℝ))).symm)
      have h4_exp : (Real.exp 4) ^ d = Real.exp (4 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      calc ((K * L * d : ℕ) : ℝ) * (Real.exp 4) ^ d
          ≤ Real.exp (5 + 5 * (u : ℝ)) * Real.exp (4 * (d : ℝ)) := by rw [h4_exp]; gcongr
        _ = Real.exp (5 + 5 * (u : ℝ) + 4 * (d : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have h1 : 5 + 5 * (u : ℝ) + 4 * (d : ℝ) ≤ 10 * (u : ℝ) := by linarith only [hdu, hu_r]
            have h2 : 10 * (u : ℝ) ≤ (1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
              have h3 : (10 : ℝ) ≤ (1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by nlinarith only [hR2, hu_r]
              calc 10 * (u : ℝ) ≤ ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (u : ℝ) :=
                    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
                _ = _ := by ring
            exact h1.trans h2
    have hB_u2 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      refine hB_exp1.trans (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc (1 / 30 : ℝ), hT_to_u2]
      have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
      calc (1 : ℝ) / 30 * (6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)
          = (1 : ℝ) / 5 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by ring
        _ ≤ (1 : ℝ) / 2 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = _ := by ring
    have hexp_384 : Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (M_rad * r_c2)) ≤
        Real.exp (384 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by rw [hK_eq, hL_eq]; push_cast; ring
      have h2 : M_rad * r_c2 = 8 * (R₀ : ℝ) * (u : ℝ) := by
        dsimp only [M_rad, r_c2]; rw [hR₁_eq]; push_cast; ring
      rw [h1, h2]
      calc 4 * (12 * (R₀ : ℝ) * (u : ℝ)) * (8 * (R₀ : ℝ) * (u : ℝ))
          = 384 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by ring
        _ ≤ 384 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := le_rfl
    calc M_R2 = (((K * L * d : ℕ) : ℝ) * (Real.exp 4) ^ d) * (B_pigeon : ℝ) *
            Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (M_rad * r_c2)) := by dsimp only [M_R2]; ring
      _ ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp (384 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by gcongr
      _ = Real.exp (385 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (386 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
          linarith only [hnn]
  have h8KL_u : 8 * ((K : ℝ) + (L : ℝ)) ≤ (u : ℝ) ^ 3 := by
    have h1 : 8 * ((K : ℝ) + (L : ℝ)) ≤ 96 * (u : ℝ) ^ 2 := by
      have hKL_eq : (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by rw [hK_eq, hL_eq]; push_cast; ring
      rw [hKL_eq]
      calc 8 * (12 * (R₀ : ℝ) * (u : ℝ)) ≤ 8 * (12 * (u : ℝ) * (u : ℝ)) := by gcongr
        _ = 96 * (u : ℝ) ^ 2 := by ring
    calc 8 * ((K : ℝ) + (L : ℝ)) ≤ 96 * (u : ℝ) ^ 2 := h1
      _ ≤ (u : ℝ) * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hu_r]) (by positivity)
      _ = (u : ℝ) ^ 3 := by ring
  have hKL_fac_u : ((K * L).factorial : ℝ) ≤ ((u : ℝ) ^ 5) ^ (K * L) := by
    have h1 : ((K * L).factorial : ℝ) ≤ ((K * L : ℕ) : ℝ) ^ (K * L) := by
      exact_mod_cast factorial_le_pow_self (K * L)
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ (K * L))
    have h1' : ((K * L : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
      rw [hK_eq, hL_eq]; push_cast; ring
    calc ((K * L : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := h1'
      _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 := by gcongr
      _ ≤ (u : ℝ) * (u : ℝ) ^ 4 := by
          have : (36 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
          calc 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 = 36 * (u : ℝ) ^ 4 := by ring
            _ ≤ (u : ℝ) * (u : ℝ) ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (u : ℝ) ^ 5 := by ring
  have hu_pow_part : (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) *
      (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) ≤
      Real.exp (-5888 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
    have hnum_u : (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) ≤
        (u : ℝ) ^ (288 * R₀ ^ 2 * u ^ 2) := by
      have hKL_nat : K * L = 36 * R₀ ^ 2 * u ^ 2 := by rw [hK_eq, hL_eq]; ring
      have hpow_288 : ((u : ℝ) ^ 8) ^ (K * L) = (u : ℝ) ^ (288 * R₀ ^ 2 * u ^ 2) := by
        rw [← pow_mul, hKL_nat]; ring_nf
      calc (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ)
          ≤ ((u : ℝ) ^ 3) ^ (K * L) * ((u : ℝ) ^ 5) ^ (K * L) := by
            have hnn1 : 0 ≤ 8 * ((K : ℝ) + (L : ℝ)) := by positivity
            gcongr
        _ = ((u : ℝ) ^ 8) ^ (K * L) := by rw [← mul_pow, show (u : ℝ) ^ 3 * (u : ℝ) ^ 5 = (u : ℝ) ^ 8 by ring]
        _ = (u : ℝ) ^ (288 * R₀ ^ 2 * u ^ 2) := hpow_288
    have hMrad_sub : 2 / (M_rad - 1) ≤ 9 / (u : ℝ) := by
      dsimp only [M_rad]
      have hpos1 : (0 : ℝ) < (u : ℝ) / 4 - 1 := by linarith only [hu_r]
      rw [div_le_div_iff₀ hpos1 (by positivity)]
      linarith only [hu_r]
    have hden_u : (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) ≤
        (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) := by
      have hR1T : R₁ ^ 2 * T = 1536 * R₀ ^ 2 * u ^ 2 := by rw [hR₁_eq, hT_eq]; ring
      have h9pow : (9 : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) ≤ (u : ℝ) ^ (512 * R₀ ^ 2 * u ^ 2) := by
        have h93 : (9 : ℝ) ^ 3 ≤ (u : ℝ) := by linarith only [hu_r]
        calc (9 : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2)
            = ((9 : ℝ) ^ 3) ^ (512 * R₀ ^ 2 * u ^ 2) := by rw [← pow_mul]; ring_nf
          _ ≤ (u : ℝ) ^ (512 * R₀ ^ 2 * u ^ 2) := pow_le_pow_left₀ (by norm_num) h93 _
      have hu_ne : (u : ℝ) ≠ 0 := by linarith only [hu_r]
      have hM_nn : 0 ≤ 2 / (M_rad - 1) := div_nonneg (by norm_num) hMrad_pos.le
      calc (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)
          ≤ (9 / (u : ℝ)) ^ (1536 * R₀ ^ 2 * u ^ 2) := by rw [hR1T]; exact pow_le_pow_left₀ hM_nn hMrad_sub _
        _ = (9 : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) / (u : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) := by rw [div_pow]
        _ ≤ (u : ℝ) ^ (512 * R₀ ^ 2 * u ^ 2) / (u : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) := by gcongr
        _ = (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) := by
            rw [show 1536 * R₀ ^ 2 * u ^ 2 = 512 * R₀ ^ 2 * u ^ 2 + 1024 * (R₀ ^ 2 * u ^ 2) by ring,
              pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hu_ne), zpow_neg, zpow_natCast]
    have hu_exp8 : Real.exp 8 ≤ (u : ℝ) := by
      have he : Real.exp 1 ≤ (272 : ℝ) / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      calc Real.exp 8 = Real.exp ((8 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 8 := Real.exp_nat_mul 1 8
        _ ≤ ((272 : ℝ) / 100) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le he 8
        _ ≤ 10000 := by norm_num
        _ ≤ (u : ℝ) := hu_r
    have hcomb_u : (u : ℝ) ^ (288 * R₀ ^ 2 * u ^ 2) *
        (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) =
        ((u : ℝ)⁻¹) ^ (736 * R₀ ^ 2 * u ^ 2) := by
      have hu_ne : (u : ℝ) ≠ 0 := by linarith only [hu_r]
      rw [← zpow_natCast (u : ℝ), ← zpow_add₀ hu_ne]
      have hz : ((288 * R₀ ^ 2 * u ^ 2 : ℕ) : ℤ) + -((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ) =
          -((736 * R₀ ^ 2 * u ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hz, zpow_neg, zpow_natCast, ← inv_pow]
    calc (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)
        ≤ (u : ℝ) ^ (288 * R₀ ^ 2 * u ^ 2) * (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) :=
          mul_le_mul hnum_u hden_u (by positivity) (by positivity)
      _ = ((u : ℝ)⁻¹) ^ (736 * R₀ ^ 2 * u ^ 2) := hcomb_u
      _ ≤ (Real.exp (-8)) ^ (736 * R₀ ^ 2 * u ^ 2) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 8) hu_exp8
      _ = Real.exp ((736 * R₀ ^ 2 * u ^ 2 : ℕ) * (-8 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-5888 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by push_cast; ring_nf
  have hpart1 : F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) < 1 / 2 := by
    have hnn_log : 0 ≤ (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) *
        (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) :=
      mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (by positivity))
        (pow_nonneg (div_nonneg (by norm_num) hMrad_pos.le) _)
    calc F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T))
        = B_Q * M_R2 * ((8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) *
            (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) := by dsimp only [F_pre]; ring
      _ ≤ (Real.exp ((1 : ℝ) * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
              Real.exp (386 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)) *
            Real.exp (-5888 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul hBQ_bd hMR2_bd (by positivity) (by positivity))
            hu_pow_part hnn_log (by positivity)
      _ = Real.exp (-5501 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by refine Real.exp_le_exp.mpr ?_; linarith only [hR0u_ge1]
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  have hpart2 : F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
      ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2 := by
    have hF_le : F_pre ≤ Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hu8 : ((u : ℝ) ^ 8) ^ (K * L) ≤ Real.exp (140 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have h1 : ((u : ℝ) ^ 8) ^ (K * L) ≤ Real.exp ((16 * (b : ℝ)) * ((K * L : ℕ) : ℝ)) := by
          have hu8_exp : (u : ℝ) ^ 8 ≤ Real.exp (16 * (b : ℝ)) := by
            calc (u : ℝ) ^ 8 ≤ (Real.exp (2 * (b : ℝ))) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 8
              _ = Real.exp (16 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          calc ((u : ℝ) ^ 8) ^ (K * L) ≤ (Real.exp (16 * (b : ℝ))) ^ (K * L) :=
                pow_le_pow_left₀ (by positivity) hu8_exp _
            _ = Real.exp (((K * L : ℕ) : ℝ) * (16 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp ((16 * (b : ℝ)) * ((K * L : ℕ) : ℝ)) := by ring_nf
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hKL_nat : ((K * L : ℕ) : ℝ) = 6 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
          rw [hK_eq, hL_eq, hT_eq]; push_cast; ring
        rw [hKL_nat]
        have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
        linarith only [hnn]
      have hBQ_t : B_Q ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        refine hBQ_bd.trans (Real.exp_le_exp.mpr ?_)
        rw [hT_r_eq]
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
        calc 1 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2
            ≤ 6 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) * (b : ℝ) := by nlinarith only [hb15, hnn]
          _ = 1 * (R₀ : ℝ) ^ 2 * (6 * (u : ℝ) ^ 2) * (b : ℝ) := by ring
      have hBQ_nn : 0 ≤ B_Q := by dsimp only [B_Q]; positivity
      calc F_pre = B_Q * ((8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ)) := by
            dsimp only [F_pre]; ring
        _ ≤ B_Q * (((u : ℝ) ^ 3) ^ (K * L) * ((u : ℝ) ^ 5) ^ (K * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (by positivity) h8KL_u _) hKL_fac_u (by positivity) (by positivity))
              hBQ_nn
        _ = B_Q * ((u : ℝ) ^ 8) ^ (K * L) := by
            rw [← mul_pow, show (u : ℝ) ^ 3 * (u : ℝ) ^ 5 = (u : ℝ) ^ 8 by ring]
        _ ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (140 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
            mul_le_mul hBQ_t hu8 (by positivity) (by positivity)
        _ = Real.exp (141 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
            linarith only [hnn]
    have hCdvd1_le : C_dvd1 ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hd_R : d ≤ R₀ ^ 2 := by
        have h1 : d ≤ 10000 * d * b := by
          calc d = d * 1 := (Nat.mul_one d).symm
            _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
            _ = 10000 * d * b := by ring
        exact h1.trans hR₀_lb
      have hD₁_ub : (D₁ : ℝ) ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
        have h2 : d ≤ R₀ ^ 2 * u := hd_R.trans (Nat.le_mul_of_pos_right _ (by omega))
        have hnat : D₁ ≤ 193 * R₀ ^ 2 * u := by
          calc D₁ = 192 * (R₀ ^ 2 * u) + d := by rw [hD₁_eq, hK_eq, hL_eq, hR₁_eq]; ring
            _ ≤ 192 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := Nat.add_le_add_left h2 _
            _ = 193 * R₀ ^ 2 * u := by ring
        exact_mod_cast hnat
      have hD₁_u3 : (D₁ : ℝ) + 1 ≤ 194 * (u : ℝ) ^ 3 := by
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
        calc (D₁ : ℝ) + 1 ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 1 := by linarith only [hD₁_ub]
          _ ≤ 193 * (u : ℝ) ^ 2 * (u : ℝ) + (u : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hu1
          _ = 194 * (u : ℝ) ^ 3 := by ring
      have h2D1 : 2 * (((D₁ + 1) ^ 2 : ℕ) : ℝ) * ((K * L * d : ℕ) : ℝ) ≤
          Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have hKLd : ((K * L * d : ℕ) : ℝ) ≤ 36 * (u : ℝ) ^ 5 := by
          calc ((K * L * d : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d : ℝ) := by
                rw [hK_eq, hL_eq]; push_cast; ring
            _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 * (u : ℝ) := by gcongr
            _ = 36 * (u : ℝ) ^ 5 := by ring
        have hc : (2 * 194 ^ 2 * 36 : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
          have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (2 * 194 ^ 2 * 36 : ℝ) ≤ ((27 : ℝ) / 10) ^ 16 := by norm_num
            _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h27 16
            _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (2 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb15])
        have hu11 : (u : ℝ) ^ 11 ≤ Real.exp (22 * (b : ℝ)) := by
          calc (u : ℝ) ^ 11 ≤ (Real.exp (2 * (b : ℝ))) ^ 11 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 11
            _ = Real.exp (22 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        have hsq : (((D₁ + 1) ^ 2 : ℕ) : ℝ) = ((D₁ : ℝ) + 1) ^ 2 := by push_cast; ring
        rw [hsq]
        calc 2 * ((D₁ : ℝ) + 1) ^ 2 * ((K * L * d : ℕ) : ℝ)
            ≤ 2 * (194 * (u : ℝ) ^ 3) ^ 2 * (36 * (u : ℝ) ^ 5) := by gcongr
          _ = (2 * 194 ^ 2 * 36) * (u : ℝ) ^ 11 := by ring
          _ ≤ Real.exp (2 * (b : ℝ)) * Real.exp (22 * (b : ℝ)) :=
              mul_le_mul hc hu11 (by positivity) (by positivity)
          _ = Real.exp (24 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : (24 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
                have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
                have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
                nlinarith only [hR2, hT1]
              calc 24 * (b : ℝ) ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) :=
                    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
                _ = _ := by ring
      have h4T : (4 : ℝ) ^ T ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (4 : ℝ) ≤ ((27 : ℝ) / 10) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        calc (4 : ℝ) ^ T ≤ (Real.exp 2) ^ T := pow_le_pow_left₀ (by norm_num) h4e T
          _ = Real.exp (2 * (T : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
              have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
              have hR2b : (2 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (b : ℝ) := by nlinarith only [hR2, hb15]
              have h2T : 2 * (T : ℝ) ≤ ((R₀ : ℝ) ^ 2 * (b : ℝ)) * (T : ℝ) :=
                mul_le_mul_of_nonneg_right hR2b (Nat.cast_nonneg T)
              linarith only [h2T]
      have h2e4_D1 : (2 * Real.exp 4) ^ D₁ ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have h2e4 : 2 * Real.exp 4 ≤ Real.exp 5 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          calc 2 * Real.exp 4 ≤ Real.exp 1 * Real.exp 4 := mul_le_mul_of_nonneg_right h2e (by positivity)
            _ = Real.exp 5 := by rw [← Real.exp_add]; norm_num
        calc (2 * Real.exp 4) ^ D₁ ≤ (Real.exp 5) ^ D₁ := pow_le_pow_left₀ (by positivity) h2e4 D₁
          _ = Real.exp ((D₁ : ℝ) * 5) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
              calc (D₁ : ℝ) * 5 ≤ (193 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * 5 := by gcongr
                _ ≤ 2 * (R₀ : ℝ) ^ 2 * (60000 * (u : ℝ)) * 1 := by
                    have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by positivity
                    linarith only [hnn]
                _ ≤ 2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hT_ge_60000u (by positivity))
                      hb1 (by positivity) (by positivity)
      have hKLT : ((K : ℝ) + (L : ℝ)) ^ T ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        calc ((K : ℝ) + (L : ℝ)) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T := pow_le_pow_left₀ (by positivity) hKL_exp T
          _ = Real.exp ((T : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_; push_cast
              have hR2 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
              have hnn : 0 ≤ (T : ℝ) * (b : ℝ) := by positivity
              calc (T : ℝ) * (5 * (b : ℝ)) = 5 * 1 * ((T : ℝ) * (b : ℝ)) := by ring
                _ ≤ 5 * (R₀ : ℝ) ^ 2 * ((T : ℝ) * (b : ℝ)) := by gcongr
                _ = _ := by ring
      have hB_t : (B_pigeon : ℝ) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        refine hB_exp1.trans (Real.exp_le_exp.mpr ?_)
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
        calc (1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ) ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) * 1 := by linarith only [hnn]
          _ ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := by gcongr
          _ = _ := by ring
      calc C_dvd1 = (2 * (((D₁ + 1) ^ 2 : ℕ) : ℝ) * ((K * L * d : ℕ) : ℝ)) *
              (4 : ℝ) ^ T * (2 * Real.exp 4) ^ D₁ * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ) := by
            dsimp only [C_dvd1, C_P]; ring
        _ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by gcongr
        _ = Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by simp only [← Real.exp_add]; ring_nf
    have hgrid_bd : 2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) ≤
        Real.exp (3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hbase_u : 2 * ((M_rad + 1) * r_c2) ≤ Real.exp (10 * (b : ℝ)) := by
        have hM1 : M_rad + 1 ≤ (u : ℝ) := by dsimp only [M_rad]; linarith only [hu_r]
        have hr_le : r_c2 ≤ 32 * (u : ℝ) := by dsimp only [r_c2]; rw [hR₁_eq]; push_cast; linarith only [hRu]
        have h64 : (64 : ℝ) ≤ (u : ℝ) ^ 3 := by
          have hu3 : (10000 : ℝ) ^ 3 ≤ (u : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hu_r 3
          linarith only [hu3]
        have hu5_exp : (u : ℝ) ^ 5 ≤ Real.exp (10 * (b : ℝ)) := by
          calc (u : ℝ) ^ 5 ≤ (Real.exp (2 * (b : ℝ))) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 5
            _ = Real.exp (10 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        calc 2 * ((M_rad + 1) * r_c2) ≤ 2 * ((u : ℝ) * (32 * (u : ℝ))) := by gcongr
          _ = 64 * (u : ℝ) ^ 2 := by ring
          _ ≤ (u : ℝ) ^ 3 * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h64 (by positivity)
          _ = (u : ℝ) ^ 5 := by ring
          _ ≤ Real.exp (10 * (b : ℝ)) := hu5_exp
      have hR1_le : 2 * (R₁ ^ 2 : ℝ) ≤ Real.exp (10 * (b : ℝ)) := by
        have hR1_eq_r : (R₁ : ℝ) = 16 * (R₀ : ℝ) := by rw [hR₁_eq]; push_cast; ring
        have h512 : (512 : ℝ) ≤ Real.exp (6 * (b : ℝ)) := by
          have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (512 : ℝ) ≤ ((27 : ℝ) / 10) ^ 7 := by norm_num
            _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h27 7
            _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (6 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb15])
        have hu2 : (u : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
          calc (u : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 2
            _ = Real.exp (4 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        calc 2 * (R₁ ^ 2 : ℝ) = 512 * (R₀ : ℝ) ^ 2 := by rw [hR1_eq_r]; ring
          _ ≤ 512 * (u : ℝ) ^ 2 := by gcongr
          _ ≤ Real.exp (6 * (b : ℝ)) * Real.exp (4 * (b : ℝ)) :=
              mul_le_mul h512 hu2 (by positivity) (by positivity)
          _ = Real.exp (10 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
      have hpow : (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) * ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) ≤
          (Real.exp (10 * (b : ℝ))) ^ ((R₁ ^ 2 + 2) * T) := by
        have hbase_nn : 0 ≤ 2 * ((M_rad + 1) * r_c2) := by dsimp only [M_rad, r_c2]; positivity
        rw [← mul_pow]
        exact pow_le_pow_left₀ hbase_nn (by simpa only [mul_assoc] using hbase_u) _
      calc 2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) * ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)
          = (2 * (R₁ ^ 2 : ℝ)) * ((2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) * ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) := by ring
        _ ≤ Real.exp (10 * (b : ℝ)) * (Real.exp (10 * (b : ℝ))) ^ ((R₁ ^ 2 + 2) * T) :=
            mul_le_mul hR1_le hpow (by positivity) (by positivity)
        _ = Real.exp (10 * (b : ℝ) + ((R₁ ^ 2 + 2) * T : ℕ) * (10 * (b : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_; push_cast
            have hR1_sq : (R₁ : ℝ) ^ 2 = 256 * (R₀ : ℝ) ^ 2 := by rw [hR₁_eq]; push_cast; ring
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            have h1 : (R₁ : ℝ) ^ 2 + 2 ≤ 257 * (R₀ : ℝ) ^ 2 := by rw [hR1_sq]; linarith only [hR2]
            have h10b : 10 * (b : ℝ) ≤ 10 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              have hRT1 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR2, hT1]
              have hRTb : (b : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                simpa only [one_mul] using mul_le_mul_of_nonneg_right hRT1 (Nat.cast_nonneg b)
              linarith only [hRTb]
            have h2nd : ((R₁ : ℝ) ^ 2 + 2) * (T : ℝ) * (10 * (b : ℝ)) ≤
                (257 * (R₀ : ℝ) ^ 2) * (T : ℝ) * (10 * (b : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg T)) (by positivity)
            calc 10 * (b : ℝ) + ((R₁ : ℝ) ^ 2 + 2) * (T : ℝ) * (10 * (b : ℝ))
                ≤ 10 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) +
                    (257 * (R₀ : ℝ) ^ 2) * (T : ℝ) * (10 * (b : ℝ)) := add_le_add h10b h2nd
              _ = 2580 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
              _ ≤ 3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                  have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
                  linarith only [hnn]
    have hR0Tb_ge : (10000 : ℝ) * (6 * 10000 ^ 2) * 15 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
      have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
      have hT2 : (6 * 10000 ^ 2 : ℝ) ≤ (T : ℝ) := by
        rw [hT_r_eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu_r 2) (by norm_num)
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      exact mul_le_mul (mul_le_mul hR2 hT2 (by positivity) (by positivity)) hb15 (by positivity) (by positivity)
    have hF_nn : 0 ≤ F_pre := by dsimp only [F_pre, B_Q]; positivity
    have hC_nn : 0 ≤ C_dvd1 := by dsimp only [C_dvd1, C_P]; positivity
    have hM_nn : 0 ≤ 2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) := by
      dsimp only [M_rad, r_c2]; positivity
    calc F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
            ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))
        = F_pre * C_dvd1 *
            (2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
              ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
      _ ≤ (Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by gcongr
      _ = Real.exp (-1840 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by refine Real.exp_le_exp.mpr ?_; linarith only [hR0Tb_ge]
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  exact ⟨hpart1, hpart2⟩

private theorem irreducible_exp_pi_case1
    (Q : ℤ[X]) (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    (d H h_eff b R₀ R₁ u T K L D₀ D₁ B_pigeon : ℕ)
    (hd_eq : d = Q.natDegree) (hH_eq : H = polyNorm Q)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀) (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d) (hD₁_eq : D₁ = K * R₁ + L * R₁ + d)
    (hq_eq : q_deg = D₀ / d + 1) (hB1 : 1 ≤ B_pigeon)
    (c : Fin K → Fin L → Fin d → ℤ)
    (hB_bd : (B_pigeon : ℝ) ≤ Real.exp (
      5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) + 5 * (q_deg : ℝ) * (h_eff : ℝ)))
    (hc_bd : ∀ k l j, (c k l j).natAbs ≤ B_pigeon)
    (hvanish0 : ∀ r s t, r < R₀ → s < R₀ → t < T →
      Q ∣ derivPolyRe K L d c r s t ∧ Q ∣ derivPolyIm K L d c r s t)
    (hndvd : ∃ r₁ s₁ t₁, r₁ < R₁ ∧ s₁ < R₁ ∧ t₁ < T ∧
      ¬ (Q ∣ derivPolyRe K L d c r₁ s₁ t₁ ∧ Q ∣ derivPolyIm K L d c r₁ s₁ t₁))
    (hQ_small : ‖Polynomial.aeval expPiC Q‖ ≤ Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) :
    False := by
  subst hd_eq hH_eq
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ_ne
  obtain ⟨hh5, hb15, hR₀_ge, hu_ge, hd_heff, _, hRu, hR₀_lb, _, _, hu_exp, _, hdH_exp⟩ :=
    exp_pi_basic_param_ineq Q.natDegree (polyNorm Q) h_eff b R₀ R₁ u T K L D₀ D₁ q_deg
      hQ_deg hH1 hh_eff_eq hb_eq hR₀_eq hR₁_eq hu_eq hT_eq hK_eq hL_eq hD₀_eq hD₁_eq hq_eq
  obtain ⟨hKL_exp, hT_exp, hB_exp1, hB_expd⟩ :=
    exp_pi_b_pigeon_pow_d Q.natDegree h_eff b R₀ u T K L D₀ q_deg B_pigeon
      hQ_deg hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hu_eq hT_eq hK_eq hL_eq hD₀_eq hq_eq hu_exp hB_bd
  obtain ⟨hineq1, hineq2⟩ :=
    exp_pi_case1_ineq Q.natDegree h_eff b R₀ R₁ u T K L D₀ D₁ B_pigeon
      hQ_deg hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hR₁_eq hu_eq hT_eq hK_eq hL_eq
      hD₀_eq hD₁_eq hu_exp hKL_exp hT_exp hB_exp1 hB_expd
  let C_P : ℝ := ((K * L * Q.natDegree : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ)
  let C_res1 : ℝ := 2 * ((D₁ : ℝ) + 1) * (Real.exp 4) ^ D₁ * (Real.exp (h_eff : ℝ)) ^ D₁ *
    (((D₁ : ℝ) + 1) * C_P) ^ Q.natDegree
  let C_dvd0 : ℝ := 2 * (4 : ℝ) ^ T * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D₀ * C_P
  let r_c1 : ℝ := 33 * (R₀ : ℝ)
  have hR₀_ge1 : 1 ≤ R₀ := by omega
  have hR₁_ge1 : 1 ≤ R₁ := by rw [hR₁_eq]; omega
  have hT1 : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by norm_num) (pow_pos (by omega : 1 ≤ u) 2)
  have hK1 : 1 ≤ K := by rw [hK_eq]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hR₀_ge1) (by omega)
  have hL1 : 1 ≤ L := by rw [hL_eq]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hR₀_ge1) (by omega)
  have hCP_ge1 : 1 ≤ C_P := by
    have hKLd1 : (1 : ℝ) ≤ ((K * L * Q.natDegree : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1 hL1) hQ_deg
    have hKL_pow : (1 : ℝ) ≤ ((K : ℝ) + (L : ℝ)) ^ T :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K + L))
    have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    dsimp only [C_P]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ ((K * L * Q.natDegree : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ) := by gcongr
  have hCdvd0_ge1 : 1 ≤ C_dvd0 := by
    have h4T : (1 : ℝ) ≤ (4 : ℝ) ^ T := one_le_pow₀ (by norm_num)
    have hD0 : (1 : ℝ) ≤ (((D₀ + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (by omega : 0 < D₀ + 1) 2
    have h2e4 : (1 : ℝ) ≤ (2 * Real.exp 4) ^ D₀ :=
      one_le_pow₀ (by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)])
    dsimp only [C_dvd0]
    have h2 : (1 : ℝ) ≤ 2 := by norm_num
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * (4 : ℝ) ^ T * (((D₀ + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D₀ * C_P := by gcongr
  have hCres1_ge1 : 1 ≤ C_res1 := by
    have hD1 : (1 : ℝ) ≤ (D₁ : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D₁
    have he4 : (1 : ℝ) ≤ (Real.exp 4) ^ D₁ := one_le_pow₀ (Real.one_le_exp (by norm_num))
    have heh : (1 : ℝ) ≤ (Real.exp (h_eff : ℝ)) ^ D₁ := one_le_pow₀ (Real.one_le_exp (Nat.cast_nonneg _))
    have hDp : (1 : ℝ) ≤ (((D₁ : ℝ) + 1) * C_P) ^ Q.natDegree :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD1 hCP_ge1)
    dsimp only [C_res1]
    have h2D1 : (1 : ℝ) ≤ 2 * ((D₁ : ℝ) + 1) := by linarith only [hD1]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * ((D₁ : ℝ) + 1) * (Real.exp 4) ^ D₁ * (Real.exp (h_eff : ℝ)) ^ D₁ *
            (((D₁ : ℝ) + 1) * C_P) ^ Q.natDegree := by gcongr
  have hCres1_small : C_res1 * ‖Polynomial.aeval expPiC Q‖ ≤ 1 := by
    have he4_ge1 : (1 : ℝ) ≤ (Real.exp 4) ^ (K * R₁) := one_le_pow₀ (Real.one_le_exp (by norm_num))
    have hTfac_ge1 : (1 : ℝ) ≤ (T.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos T
    have htail_ge1 : (1 : ℝ) ≤ 2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T) := by
      have hR2 : (1 : ℝ) ≤ (R₀ ^ 2 : ℝ) := by exact_mod_cast pow_pos hR₀_ge1 2
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) := one_le_pow₀ (by norm_num)
      have hrc1 : (1 : ℝ) ≤ 6 * r_c1 := by dsimp only [r_c1]; exact_mod_cast (by omega : 1 ≤ 6 * (33 * R₀))
      have hrcp : (1 : ℝ) ≤ (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T) := one_le_pow₀ hrc1
      have h2 : (1 : ℝ) ≤ 2 := by norm_num
      calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
        _ ≤ 2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
              (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T) := by gcongr
    have h1 : C_res1 * ‖Polynomial.aeval expPiC Q‖ ≤
        C_res1 * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_left hQ_small (zero_le_one.trans hCres1_ge1)
    have h2 : C_res1 ≤ C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
        (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
          (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) := by
      calc C_res1 = C_res1 * 1 * 1 * 1 := by ring
        _ ≤ C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
              (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
                (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) := by gcongr
    have h3 : C_res1 * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤
        C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
          (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    linarith only [h1, h3, hineq2]
  have hQL2 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ Real.exp (h_eff : ℝ) := by
    have hm := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
    have hsq : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (Q.natDegree : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hd1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 Q.natDegree
        nlinarith only [hd1]⟩
    rw [hsup] at hm
    exact (hm.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))).trans hdH_exp
  rcases hndvd with ⟨r₁, s₁, t₁, hr₁, hs₁, ht₁, hnot_and⟩
  have hP_eval_lb : C_res1⁻¹ ≤
      ‖Polynomial.aeval expPiC (derivPolyRe K L Q.natDegree c r₁ s₁ t₁) +
        Complex.I * Polynomial.aeval expPiC (derivPolyIm K L Q.natDegree c r₁ s₁ t₁)‖ := by
    have hLQ1 : (1 : ℝ) ≤ Real.exp (h_eff : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    have hd_le_D1 : Q.natDegree ≤ D₁ := by rw [hD₁_eq]; exact Nat.le_add_left _ _
    have hd_le_D1_r : (Q.natDegree : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hd_le_D1
    have hKLt : (K + L) ^ t₁ ≤ (K + L) ^ T := Nat.pow_le_pow_right (by omega) ht₁.le
    have hQ_small' :
        (2 * ((max D₁ Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D₁ Q.natDegree) *
          (Real.exp (h_eff : ℝ)) ^ D₁ * (((D₁ : ℝ) + 1) * C_P) ^ Q.natDegree) *
        ‖Polynomial.aeval expPiC Q‖ ≤ 1 := by
      rw [max_eq_left hd_le_D1_r, max_eq_left hd_le_D1]
      exact hCres1_small
    have hCres_eq :
        2 * ((max D₁ Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ (max D₁ Q.natDegree) *
          (Real.exp (h_eff : ℝ)) ^ D₁ * (((D₁ : ℝ) + 1) * C_P) ^ Q.natDegree = C_res1 := by
      simp only [max_eq_left hd_le_D1_r, max_eq_left hd_le_D1]
      rfl
    rcases not_and_or.mp hnot_and with hndvd_re | hndvd_im
    · have hV_deg : (derivPolyRe K L Q.natDegree c r₁ s₁ t₁).natDegree ≤ D₁ := by
        refine (natDegree_derivPolyRe_le K L Q.natDegree c r₁ s₁ t₁).trans ?_
        have : K * s₁ + L * r₁ ≤ K * R₁ + L * R₁ := by gcongr
        rw [hD₁_eq]; omega
      have hV_norm : (polyNorm (derivPolyRe K L Q.natDegree c r₁ s₁ t₁) : ℝ) ≤ C_P := by
        dsimp only [C_P]; exact_mod_cast (polyNorm_derivPolyRe_le c hc_bd r₁ s₁ t₁).trans (by gcongr)
      have hlow := int_eval_lower_bound_of_not_dvd hQ_prim hQ_irr hQ_deg hLQ1 hQL2
        hndvd_re hV_deg hCP_ge1 hV_norm hQ_small'
      rw [hCres_eq] at hlow
      exact hlow.trans (norm_aeval_le_norm_re_add_I_im
        (derivPolyRe K L Q.natDegree c r₁ s₁ t₁) (derivPolyIm K L Q.natDegree c r₁ s₁ t₁))
    · have hW_deg : (derivPolyIm K L Q.natDegree c r₁ s₁ t₁).natDegree ≤ D₁ := by
        refine (natDegree_derivPolyIm_le K L Q.natDegree c r₁ s₁ t₁).trans ?_
        have : K * s₁ + L * r₁ ≤ K * R₁ + L * R₁ := by gcongr
        rw [hD₁_eq]; omega
      have hW_norm : (polyNorm (derivPolyIm K L Q.natDegree c r₁ s₁ t₁) : ℝ) ≤ C_P := by
        dsimp only [C_P]; exact_mod_cast (polyNorm_derivPolyIm_le c hc_bd r₁ s₁ t₁).trans (by gcongr)
      have hlow := int_eval_lower_bound_of_not_dvd hQ_prim hQ_irr hQ_deg hLQ1 hQL2
        hndvd_im hW_deg hCP_ge1 hW_norm hQ_small'
      rw [hCres_eq] at hlow
      exact hlow.trans (norm_aeval_im_le_norm_re_add_I_im
        (derivPolyRe K L Q.natDegree c r₁ s₁ t₁) (derivPolyIm K L Q.natDegree c r₁ s₁ t₁))
  have hderiv_lb : (C_res1 * (Real.exp 4) ^ (K * R₁))⁻¹ ≤
      ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖ := by
    have hid := congrArg norm (iteratedDeriv_auxFn_gaussPt K L Q.natDegree c r₁ s₁ t₁)
    rw [norm_mul, norm_pow, norm_mul, norm_pow] at hid
    have hexp_le : ‖expPiC‖ ^ (K * s₁) ≤ (Real.exp 4) ^ (K * R₁) :=
      (pow_le_pow_left₀ (norm_nonneg _) norm_expPiC_le_exp_four _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) (Nat.mul_le_mul_left K hs₁.le))
    have hpi1 : (1 : ℝ) ≤ ‖(Real.pi : ℂ)‖ ^ t₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact one_le_pow₀ (by linarith only [Real.pi_gt_three])
    have h1 : C_res1⁻¹ ≤ (Real.exp 4) ^ (K * R₁) *
        ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖ := by
      calc C_res1⁻¹ ≤ 1 * ‖Polynomial.aeval expPiC (derivPolyRe K L Q.natDegree c r₁ s₁ t₁) +
            Complex.I * Polynomial.aeval expPiC (derivPolyIm K L Q.natDegree c r₁ s₁ t₁)‖ := by
            simpa using hP_eval_lb
        _ ≤ ‖(Real.pi : ℂ)‖ ^ t₁ * ‖Polynomial.aeval expPiC (derivPolyRe K L Q.natDegree c r₁ s₁ t₁) +
              Complex.I * Polynomial.aeval expPiC (derivPolyIm K L Q.natDegree c r₁ s₁ t₁)‖ := by gcongr
        _ = ‖expPiC‖ ^ (K * s₁) * ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖ := hid.symm
        _ ≤ (Real.exp 4) ^ (K * R₁) * ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖ := by gcongr
    rw [mul_inv, mul_comm C_res1⁻¹]
    have he4_pos : 0 < (Real.exp 4) ^ (K * R₁) := pow_pos (Real.exp_pos 4) _
    calc ((Real.exp 4) ^ (K * R₁))⁻¹ * C_res1⁻¹
        ≤ ((Real.exp 4) ^ (K * R₁))⁻¹ * ((Real.exp 4) ^ (K * R₁) *
            ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr he4_pos.le)
      _ = ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ he4_pos.ne', one_mul]
  let M_R1 : ℝ := ((K * L * Q.natDegree : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ Q.natDegree *
    Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (5 * r_c1))
  let ε₁ : ℝ := C_dvd0 * ‖Polynomial.aeval expPiC Q‖
  let M_sup1 : ℝ := M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) +
    2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)
  have hSchwarz1 : ∀ w : ℂ, ‖w‖ ≤ r_c1 → ‖auxFn K L Q.natDegree c w‖ ≤ M_sup1 := by
    intro w hw
    have hZ_card : (gaussSet R₀).card = R₀ ^ 2 := by rw [gaussSet_card]; ring
    have hr_pos : 0 < r_c1 := by dsimp only [r_c1]; positivity
    have hδr : (1 : ℝ) ≤ 6 * r_c1 := by dsimp only [r_c1]; exact_mod_cast (by omega : 1 ≤ 6 * (33 * R₀))
    have hZ_norm : ∀ a ∈ gaussSet R₀, ‖a‖ ≤ r_c1 := by
      intro a ha
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r ≤ R₀ := ((Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp).le
      have hs : s ≤ R₀ := ((Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp).le
      exact (norm_gaussPt_le r s R₀ hr hs).trans (by dsimp only [r_c1]; linarith only [Nat.cast_nonneg (α := ℝ) R₀])
    have hderiv_van : ∀ a ∈ gaussSet R₀, ∀ t < T,
        ‖iteratedDeriv t (auxFn K L Q.natDegree c) a‖ ≤ ε₁ := by
      intro a ha t ht
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r < R₀ := (Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp
      have hs : s < R₀ := (Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp
      have hD : K * R₀ + L * R₀ + Q.natDegree ≤ D₀ := by rw [hD₀_eq]
      refine (norm_iteratedDeriv_auxFn_of_dvd c hc_bd hQ_ne hr.le hs.le hD ht.le
        (hvanish0 r s t hr hs ht).1 (hvanish0 r s t hr hs ht).2).trans_eq ?_
      dsimp only [ε₁, C_dvd0, C_P]
      ring
    have hcircle : ∀ u_pt : ℂ, ‖u_pt‖ = 5 * r_c1 → ‖auxFn K L Q.natDegree c u_pt‖ ≤ M_R1 :=
      fun u_pt hu_pt => norm_auxFn_le c hc_bd (by positivity) hu_pt.le
    have hMR_nn : 0 ≤ M_R1 := by dsimp only [M_R1]; positivity
    have hε_nn : 0 ≤ ε₁ := mul_nonneg (zero_le_one.trans hCdvd0_ge1) (norm_nonneg _)
    have h := approx_schwarz_interpolation_bound_mult_sep (differentiable_auxFn K L Q.natDegree c)
      (gaussSet R₀) (gaussSet_nonempty hR₀_ge1) hT1 hr_pos zero_lt_one le_rfl hδr
      hZ_norm (fun a ha b hb hab => gaussSet_sep a ha b hb hab) hMR_nn hε_nn hderiv_van hcircle hw
    simpa only [hZ_card, Nat.cast_pow, div_one] using h
  have hderiv_ub : ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖ ≤
      (T.factorial : ℝ) * M_sup1 := by
    have hsphere : ∀ w ∈ Metric.sphere (gaussPt r₁ s₁) 1, ‖auxFn K L Q.natDegree c w‖ ≤ M_sup1 := by
      intro w hw
      have hw_dist : ‖w - gaussPt r₁ s₁‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hz_norm : ‖gaussPt r₁ s₁‖ ≤ 32 * (R₀ : ℝ) := by
        have h1 := norm_gaussPt_le r₁ s₁ R₁ hr₁.le hs₁.le
        have hR : (R₁ : ℝ) = 16 * (R₀ : ℝ) := by rw [hR₁_eq]; push_cast; ring
        linarith only [h1, hR]
      have hw_norm : ‖w‖ ≤ r_c1 := by
        have hR : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge1
        dsimp only [r_c1]
        calc ‖w‖ = ‖(w - gaussPt r₁ s₁) + gaussPt r₁ s₁‖ := by ring_nf
          _ ≤ ‖w - gaussPt r₁ s₁‖ + ‖gaussPt r₁ s₁‖ := norm_add_le _ _
          _ ≤ 1 + 32 * (R₀ : ℝ) := by linarith only [hw_dist, hz_norm]
          _ ≤ 33 * (R₀ : ℝ) := by linarith only [hR]
      exact hSchwarz1 w hw_norm
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₁ zero_lt_one
      (differentiable_auxFn K L Q.natDegree c).differentiableOn.diffContOnCl hsphere
    have hM_nn : 0 ≤ M_sup1 := by
      have hε_nn : 0 ≤ ε₁ := mul_nonneg (zero_le_one.trans hCdvd0_ge1) (norm_nonneg _)
      dsimp only [M_sup1, M_R1]; positivity
    have htf : (t₁.factorial : ℝ) ≤ (T.factorial : ℝ) := by exact_mod_cast Nat.factorial_le ht₁.le
    calc ‖iteratedDeriv t₁ (auxFn K L Q.natDegree c) (gaussPt r₁ s₁)‖
        ≤ (t₁.factorial : ℝ) * M_sup1 := by simpa using hc
      _ ≤ (T.factorial : ℝ) * M_sup1 := mul_le_mul_of_nonneg_right htf hM_nn
  have h1_le : 1 ≤ C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) * M_sup1 := by
    have hC_pos : 0 < C_res1 * (Real.exp 4) ^ (K * R₁) :=
      mul_pos (zero_lt_one.trans_le hCres1_ge1) (pow_pos (Real.exp_pos 4) _)
    calc (1 : ℝ) = (C_res1 * (Real.exp 4) ^ (K * R₁)) * (C_res1 * (Real.exp 4) ^ (K * R₁))⁻¹ :=
          (mul_inv_cancel₀ hC_pos.ne').symm
      _ ≤ (C_res1 * (Real.exp 4) ^ (K * R₁)) * ((T.factorial : ℝ) * M_sup1) :=
          mul_le_mul_of_nonneg_left (hderiv_lb.trans hderiv_ub) hC_pos.le
      _ = C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) * M_sup1 := by ring
  have hlt1 : C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) * M_sup1 < 1 := by
    have hsplit : C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) * M_sup1 =
        C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) * (M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)) +
        C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
          (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) := by
      dsimp only [M_sup1]; ring
    have hp2 : C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
        (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) < 1 / 2 := by
      have heq_lhs : C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
          (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T)) =
          (C_res1 * (Real.exp 4) ^ (K * R₁) * (T.factorial : ℝ) *
            (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) * (6 * r_c1) ^ ((R₀ ^ 2 + 2) * T))) *
            ‖Polynomial.aeval expPiC Q‖ := by dsimp only [ε₁]; ring
      rw [heq_lhs]
      exact (mul_le_mul_of_nonneg_left hQ_small (by positivity)).trans_lt hineq2
    linarith only [hsplit, hineq1, hp2]
  linarith only [h1_le, hlt1]

private theorem irreducible_exp_pi_case2
    (Q : ℤ[X]) (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    (d H h_eff b R₀ R₁ u T K L D₀ D₁ B_pigeon : ℕ)
    (hd_eq : d = Q.natDegree) (hH_eq : H = polyNorm Q)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀) (hu_eq : u = 2000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d) (hD₁_eq : D₁ = K * R₁ + L * R₁ + d)
    (hq_eq : q_deg = D₀ / d + 1) (hB1 : 1 ≤ B_pigeon)
    (c : Fin K → Fin L → Fin d → ℤ)
    (hB_bd : (B_pigeon : ℝ) ≤ Real.exp (
      5 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 13 * (b : ℝ) * (T : ℝ) + 5 * (q_deg : ℝ) * (h_eff : ℝ)))
    (hc_ne : ∃ k l j, c k l j ≠ 0)
    (hc_bd : ∀ k l j, (c k l j).natAbs ≤ B_pigeon)
    (hvanish1 : ∀ r₁ s₁ t₁, r₁ < R₁ → s₁ < R₁ → t₁ < T →
      Q ∣ derivPolyRe K L d c r₁ s₁ t₁ ∧ Q ∣ derivPolyIm K L d c r₁ s₁ t₁)
    (hQ_small : ‖Polynomial.aeval expPiC Q‖ ≤ Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) :
    False := by
  subst hd_eq hH_eq
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ_ne
  obtain ⟨hh5, hb15, hR₀_ge, hu_ge, hd_heff, _, hRu, hR₀_lb, _, _, hu_exp, _, hdH_exp⟩ :=
    exp_pi_basic_param_ineq Q.natDegree (polyNorm Q) h_eff b R₀ R₁ u T K L D₀ D₁ q_deg
      hQ_deg hH1 hh_eff_eq hb_eq hR₀_eq hR₁_eq hu_eq hT_eq hK_eq hL_eq hD₀_eq hD₁_eq hq_eq
  obtain ⟨hKL_exp, _, hB_exp1, hB_expd⟩ :=
    exp_pi_b_pigeon_pow_d Q.natDegree h_eff b R₀ u T K L D₀ q_deg B_pigeon
      hQ_deg hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hu_eq hT_eq hK_eq hL_eq hD₀_eq hq_eq hu_exp hB_bd
  obtain ⟨hineq1, hineq2⟩ :=
    exp_pi_case2_ineq Q.natDegree h_eff b R₀ R₁ u T K L D₁ B_pigeon
      hQ_deg hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hR₁_eq hu_eq hT_eq hK_eq hL_eq
      hD₁_eq hu_exp hKL_exp hB_exp1 hB_expd
  let B_Q : ℝ := 2 * ((Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ Q.natDegree * (Real.exp (h_eff : ℝ)) ^ Q.natDegree *
    (((Q.natDegree : ℝ) + 1) * (B_pigeon : ℝ)) ^ Q.natDegree
  let C_P : ℝ := ((K * L * Q.natDegree : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ)
  let C_dvd1 : ℝ := 2 * (4 : ℝ) ^ T * (((D₁ + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D₁ * C_P
  let M_rad : ℝ := (u : ℝ) / 4
  let r_c2 : ℝ := 2 * (R₁ : ℝ)
  let M_R2 : ℝ := ((K * L * Q.natDegree : ℕ) : ℝ) * (B_pigeon : ℝ) * (Real.exp 4) ^ Q.natDegree *
    Real.exp (4 * ((K : ℝ) + (L : ℝ)) * (M_rad * r_c2))
  let F_pre : ℝ := B_Q * (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ)
  have hR₀_ge1 : 1 ≤ R₀ := by omega
  have hR₁_ge1 : 1 ≤ R₁ := by rw [hR₁_eq]; omega
  have hT1 : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by norm_num) (pow_pos (by omega : 1 ≤ u) 2)
  have hK1 : 1 ≤ K := by rw [hK_eq]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hR₀_ge1) (by omega)
  have hL1 : 1 ≤ L := by rw [hL_eq]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hR₀_ge1) (by omega)
  have hBQ_ge1 : 1 ≤ B_Q := by
    have hd1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 Q.natDegree
    have he4 : (1 : ℝ) ≤ (Real.exp 4) ^ Q.natDegree := one_le_pow₀ (Real.one_le_exp (by norm_num))
    have heh : (1 : ℝ) ≤ (Real.exp (h_eff : ℝ)) ^ Q.natDegree := one_le_pow₀ (Real.one_le_exp (Nat.cast_nonneg _))
    have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    have hBp : (1 : ℝ) ≤ (((Q.natDegree : ℝ) + 1) * (B_pigeon : ℝ)) ^ Q.natDegree :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hd1 hBp1)
    dsimp only [B_Q]
    have ha : (1 : ℝ) ≤ 2 * ((Q.natDegree : ℝ) + 1) := by linarith only [hd1]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * ((Q.natDegree : ℝ) + 1) * (Real.exp 4) ^ Q.natDegree * (Real.exp (h_eff : ℝ)) ^ Q.natDegree *
            (((Q.natDegree : ℝ) + 1) * (B_pigeon : ℝ)) ^ Q.natDegree := by gcongr
  have hCP_ge1 : 1 ≤ C_P := by
    have hKLd1 : (1 : ℝ) ≤ ((K * L * Q.natDegree : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1 hL1) hQ_deg
    have hKL_pow : (1 : ℝ) ≤ ((K : ℝ) + (L : ℝ)) ^ T :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K + L))
    have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    dsimp only [C_P]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ ((K * L * Q.natDegree : ℕ) : ℝ) * ((K : ℝ) + (L : ℝ)) ^ T * (B_pigeon : ℝ) := by gcongr
  have hCdvd1_ge1 : 1 ≤ C_dvd1 := by
    have h4T : (1 : ℝ) ≤ (4 : ℝ) ^ T := one_le_pow₀ (by norm_num)
    have hD1 : (1 : ℝ) ≤ (((D₁ + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (by omega : 0 < D₁ + 1) 2
    have h2e4 : (1 : ℝ) ≤ (2 * Real.exp 4) ^ D₁ :=
      one_le_pow₀ (by linarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)])
    dsimp only [C_dvd1]
    have h2 : (1 : ℝ) ≤ 2 := by norm_num
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * (4 : ℝ) ^ T * (((D₁ + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp 4) ^ D₁ * C_P := by gcongr
  have hFpre_ge_BQ : B_Q ≤ F_pre := by
    have h8KL : (1 : ℝ) ≤ (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 8 * (K + L)))
    have hfac : (1 : ℝ) ≤ ((K * L).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (K * L)
    dsimp only [F_pre]
    calc B_Q = B_Q * 1 * 1 := by ring
      _ ≤ B_Q * (8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) := by gcongr
  have hBQ_small : B_Q * ‖Polynomial.aeval expPiC Q‖ ≤ 1 := by
    have hF_nn : 0 ≤ F_pre := zero_le_one.trans (hBQ_ge1.trans hFpre_ge_BQ)
    have htail_ge1 : (1 : ℝ) ≤ 2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) := by
      have hR1_r : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁_ge1
      have hR2 : (1 : ℝ) ≤ (R₁ ^ 2 : ℝ) := one_le_pow₀ hR1_r
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) := one_le_pow₀ (by norm_num)
      have hM1 : (1 : ℝ) ≤ M_rad + 1 := by
        have : (10000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
        dsimp only [M_rad]; linarith only [this]
      have hrc1 : (1 : ℝ) ≤ r_c2 := by dsimp only [r_c2]; linarith only [hR1_r]
      have hmp : (1 : ℝ) ≤ ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hM1 hrc1)
      have h2 : (1 : ℝ) ≤ 2 := by norm_num
      calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by norm_num
        _ ≤ 2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
              ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) := by gcongr
    have h1 : B_Q * ‖Polynomial.aeval expPiC Q‖ ≤ F_pre * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
      mul_le_mul hFpre_ge_BQ hQ_small (norm_nonneg _) hF_nn
    have h2 : F_pre * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤
        F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      rw [mul_assoc F_pre]
      exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le htail_ge1) hF_nn).trans_eq (by ring)
    linarith only [h1, h2, hineq2]
  have hQL2 : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ Real.exp (h_eff : ℝ) := by
    have hm := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
    have hsq : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (Q.natDegree : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hd1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 Q.natDegree
        nlinarith only [hd1]⟩
    rw [hsup] at hm
    exact (hm.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))).trans hdH_exp
  obtain ⟨k₀, l₀, j₀, hklj_ne⟩ := hc_ne
  obtain ⟨zStar, hzStar_norm, hdiff_bd⟩ := exists_norm_auxFn_closedBall_one_ge_exppi
    hK1 hL1 hQ_deg c hc_bd k₀ l₀ j₀ hklj_ne hQ_prim hQ_irr hQ_deg rfl
    (Real.one_le_exp (Nat.cast_nonneg _)) hQL2 hBQ_small
  have h1_le : 1 ≤ F_pre * ‖auxFn K L Q.natDegree c zStar‖ := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_bd (zero_le_one.trans hBQ_ge1)
    have hBQ_pos : 0 < B_Q := zero_lt_one.trans_le hBQ_ge1
    have h_eq1 : B_Q * B_Q⁻¹ = 1 := mul_inv_cancel₀ hBQ_pos.ne'
    have h_eq2 : B_Q * ((8 * ((K : ℝ) + (L : ℝ))) ^ (K * L) * ((K * L).factorial : ℝ) *
        ‖auxFn K L Q.natDegree c zStar‖) = F_pre * ‖auxFn K L Q.natDegree c zStar‖ := by
      dsimp only [F_pre]; ring
    rw [h_eq1, h_eq2] at h1
    exact h1
  let ε₂ : ℝ := C_dvd1 * ‖Polynomial.aeval expPiC Q‖
  have hSchwarz2 : ‖auxFn K L Q.natDegree c zStar‖ ≤
      M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) +
        2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T) := by
    have hZ_card : (gaussSet R₁).card = R₁ ^ 2 := by rw [gaussSet_card]; ring
    have hr_pos : 0 < r_c2 := by dsimp only [r_c2]; positivity
    have hδr : (1 : ℝ) ≤ 6 * r_c2 := by dsimp only [r_c2]; exact_mod_cast (by omega : 1 ≤ 6 * (2 * R₁))
    have hM_rad : 5 ≤ M_rad := by
      have hu20 : (20 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 20 ≤ u)
      dsimp only [M_rad]; linarith only [hu20]
    have hZ_norm : ∀ a ∈ gaussSet R₁, ‖a‖ ≤ r_c2 := by
      intro a ha
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r ≤ R₁ := ((Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp).le
      have hs : s ≤ R₁ := ((Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp).le
      exact norm_gaussPt_le r s R₁ hr hs
    have hderiv_van : ∀ a ∈ gaussSet R₁, ∀ t < T,
        ‖iteratedDeriv t (auxFn K L Q.natDegree c) a‖ ≤ ε₂ := by
      intro a ha t ht
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r < R₁ := (Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp
      have hs : s < R₁ := (Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp
      have hD : K * R₁ + L * R₁ + Q.natDegree ≤ D₁ := by rw [hD₁_eq]
      refine (norm_iteratedDeriv_auxFn_of_dvd c hc_bd hQ_ne hr.le hs.le hD ht.le
        (hvanish1 r s t hr hs ht).1 (hvanish1 r s t hr hs ht).2).trans_eq ?_
      dsimp only [ε₂, C_dvd1, C_P]
      ring
    have hcircle : ∀ w : ℂ, ‖w‖ = M_rad * r_c2 → ‖auxFn K L Q.natDegree c w‖ ≤ M_R2 := fun w hw =>
      norm_auxFn_le c hc_bd (by dsimp only [M_rad, r_c2]; positivity) hw.le
    have hMR_nn : 0 ≤ M_R2 := by dsimp only [M_R2]; positivity
    have hε_nn : 0 ≤ ε₂ := mul_nonneg (zero_le_one.trans hCdvd1_ge1) (norm_nonneg _)
    have hzStar_r : ‖zStar‖ ≤ r_c2 := by
      have hrc1 : (1 : ℝ) ≤ r_c2 := by dsimp only [r_c2]; exact_mod_cast (by omega : 1 ≤ 2 * R₁)
      exact hzStar_norm.trans hrc1
    have h := approx_schwarz_interpolation_bound_mult_sep_rad
      (differentiable_auxFn K L Q.natDegree c)
      (gaussSet R₁) (gaussSet_nonempty hR₁_ge1) hT1 hr_pos zero_lt_one le_rfl hδr
      hM_rad hZ_norm (fun a ha b hb hab => gaussSet_sep a ha b hb hab) hMR_nn hε_nn hderiv_van hcircle hzStar_r
    simpa only [hZ_card, Nat.cast_pow, div_one] using h
  have hlt1 : F_pre * ‖auxFn K L Q.natDegree c zStar‖ < 1 := by
    have hF_nn : 0 ≤ F_pre := zero_le_one.trans (hBQ_ge1.trans hFpre_ge_BQ)
    have hup := mul_le_mul_of_nonneg_left hSchwarz2 hF_nn
    have hsplit : F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) +
        2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) * ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) =
        F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) +
        F_pre * (2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) * ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) := by
      ring
    have hp2 : F_pre * (2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) < 1 / 2 := by
      have heq_lhs : F_pre * (2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T)) =
          (F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
            ((M_rad + 1) * r_c2) ^ ((R₁ ^ 2 + 2) * T))) * ‖Polynomial.aeval expPiC Q‖ := by
        dsimp only [ε₂]; ring
      rw [heq_lhs]
      exact (mul_le_mul_of_nonneg_left hQ_small (by positivity)).trans_lt hineq2
    linarith only [hup, hsplit, hineq1, hp2]
  linarith only [h1_le, hlt1]

/-- Core effective transcendence measure for primitive irreducible `Q : ℤ[X]` at `e^π`. -/
theorem irreducible_exp_pi_measure_core {Q : ℤ[X]}
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) :
    let d : ℝ := (Q.natDegree : ℝ)
    let H : ℝ := (polyNorm Q : ℝ)
    Real.exp (-(3 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
      ‖Polynomial.aeval expPiC Q‖ := by
  intro d_r H_r
  by_contra hlt
  push Not at hlt
  let d : ℕ := Q.natDegree
  let H : ℕ := polyNorm Q
  let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
  let b : ℕ := Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10
  let R₀ : ℕ := 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)
  let R₁ : ℕ := 16 * R₀
  let u : ℕ := 2000 * h_eff
  let T : ℕ := 6 * u ^ 2
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hH1 : 1 ≤ H := one_le_polyNorm_of_ne_zero hQ_ne
  have hE_le := (exp_pi_basic_param_ineq d H h_eff b R₀ R₁ u T (6 * R₀ * u) (6 * R₀ * u)
    (6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + d) (6 * R₀ * u * R₁ + 6 * R₀ * u * R₁ + d)
    ((6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + d) / d + 1)
    hQ_deg hH1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2.2.2.2.2.2.2.2.2.1
  have hQ_small : ‖Polynomial.aeval expPiC Q‖ ≤ Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    refine hlt.le.trans (Real.exp_le_exp.mpr ?_)
    have hE' : 5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
        (3 * 10 ^ 18 : ℝ) * d_r * (Real.log (H_r + 2) + d_r) ^ 2 *
          (Real.log (d_r * Real.log (H_r + 2) + 100)) ^ 2 := hE_le
    linarith only [hE']
  obtain ⟨B_pigeon, c, hB1, hB_bd, hc_ne, hc_bd, hvanish0⟩ :=
    exists_nonzero_coeff_vanish_grid_exppi Q hQ_prim hQ_irr hQ_deg
  by_cases hgrid : ∀ r₁ s₁ t₁, r₁ < R₁ → s₁ < R₁ → t₁ < T →
      Q ∣ derivPolyRe (6 * R₀ * u) (6 * R₀ * u) d c r₁ s₁ t₁ ∧
      Q ∣ derivPolyIm (6 * R₀ * u) (6 * R₀ * u) d c r₁ s₁ t₁
  · exact irreducible_exp_pi_case2 Q hQ_prim hQ_irr hQ_deg d H h_eff b R₀ R₁ u T
      (6 * R₀ * u) (6 * R₀ * u)
      (6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + d) (6 * R₀ * u * R₁ + 6 * R₀ * u * R₁ + d)
      B_pigeon rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hB1 c hB_bd hc_ne hc_bd hgrid hQ_small
  · have hndvd : ∃ r₁ s₁ t₁, r₁ < R₁ ∧ s₁ < R₁ ∧ t₁ < T ∧
        ¬ (Q ∣ derivPolyRe (6 * R₀ * u) (6 * R₀ * u) d c r₁ s₁ t₁ ∧
            Q ∣ derivPolyIm (6 * R₀ * u) (6 * R₀ * u) d c r₁ s₁ t₁) := by
      by_contra hno
      apply hgrid
      intro r₁ s₁ t₁ hr₁ hs₁ ht₁
      by_contra hno'
      exact hno ⟨r₁, s₁, t₁, hr₁, hs₁, ht₁, hno'⟩
    exact irreducible_exp_pi_case1 Q hQ_prim hQ_irr hQ_deg d H h_eff b R₀ R₁ u T
      (6 * R₀ * u) (6 * R₀ * u)
      (6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + d) (6 * R₀ * u * R₁ + 6 * R₀ * u * R₁ + d)
      B_pigeon rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hB1 c hB_bd hc_bd hvanish0 hndvd hQ_small

/-- Unconditional zero-threshold effective transcendence measure for irreducible `Q : ℤ[X]` over `ℚ`
evaluated at `e^π`. -/
theorem irreducible_exp_pi_measure {Q : ℤ[X]}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ))) :
    let d : ℝ := (Q.natDegree : ℝ)
    let H : ℝ := (polyNorm Q : ℝ)
    Real.exp (-(3 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
      ‖Polynomial.aeval expPiC Q‖ := by
  intro d H
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  let Q₀ : ℤ[X] := Q.primPart
  have hQ₀_prim : Q₀.IsPrimitive := Q.isPrimitive_primPart
  have hQ₀_deg_eq : Q₀.natDegree = Q.natDegree := Q.natDegree_primPart
  have hQ₀_deg : 1 ≤ Q₀.natDegree := by omega
  have hQ_eq : Polynomial.C Q.content * Q₀ = Q := Q.eq_C_content_mul_primPart.symm
  have hcont_ne : Q.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hQ_ne
  have hQ₀_irred_rat : Irreducible (Q₀.map (Int.castRingHom ℚ)) := by
    have hmap : Q.map (Int.castRingHom ℚ) =
        Polynomial.C (Q.content : ℚ) * (Q₀.map (Int.castRingHom ℚ)) := by
      conv_lhs => rw [← hQ_eq]
      rw [Polynomial.map_mul, Polynomial.map_C]; rfl
    have hu : IsUnit (Polynomial.C (Q.content : ℚ)) :=
      Polynomial.isUnit_C.mpr (Ne.isUnit (Int.cast_ne_zero.mpr hcont_ne))
    rw [hmap] at hQ_irred
    exact (irreducible_isUnit_mul hu).mp hQ_irred
  have hpolyNorm_le : polyNorm Q₀ ≤ polyNorm Q := by
    unfold polyNorm
    refine Finset.sup_le fun i _ => ?_
    have hcoeff : Q.coeff i = Q.content * Q₀.coeff i := by
      conv_lhs => rw [← hQ_eq]; rw [Polynomial.coeff_C_mul]
    have h1 : (Q₀.coeff i).natAbs ≤ (Q.coeff i).natAbs := by
      rw [hcoeff, Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hcont_ne)
    by_cases h0 : Q.coeff i = 0
    · have hQ₀_c0 : Q₀.coeff i = 0 := by
        rw [h0] at hcoeff; exact (mul_eq_zero.mp hcoeff.symm).resolve_left hcont_ne
      simp [hQ₀_c0]
    · exact h1.trans (Finset.le_sup (f := fun j => (Q.coeff j).natAbs) (Polynomial.mem_support_iff.mpr h0))
  have hcore := irreducible_exp_pi_measure_core hQ₀_prim hQ₀_irred_rat hQ₀_deg
  have heval_le : ‖Polynomial.aeval expPiC Q₀‖ ≤ ‖Polynomial.aeval expPiC Q‖ := by
    have hev : Polynomial.aeval expPiC Q = ((Q.content : ℤ) : ℂ) * Polynomial.aeval expPiC Q₀ := by
      conv_lhs => rw [← hQ_eq]
      rw [map_mul, Polynomial.aeval_C, eq_intCast]
    have hc1 : (1 : ℝ) ≤ ‖((Q.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hcont_ne
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc1
  have hH₀_le : (polyNorm Q₀ : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast hpolyNorm_le
  have hH₀_nn : (0 : ℝ) ≤ (polyNorm Q₀ : ℝ) := Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hlog_le : Real.log ((polyNorm Q₀ : ℝ) + 2) ≤ Real.log (H + 2) :=
    Real.log_le_log (by linarith only [hH₀_nn]) (by linarith only [hH₀_le])
  have hlog0_nn : 0 ≤ Real.log ((polyNorm Q₀ : ℝ) + 2) := Real.log_nonneg (by linarith only [hH₀_nn])
  have hlogH_nn : 0 ≤ Real.log (H + 2) := hlog0_nn.trans hlog_le
  have harg0_nn : 0 ≤ d * Real.log ((polyNorm Q₀ : ℝ) + 2) := mul_nonneg hd_nn hlog0_nn
  have hlogB_le :
      Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100) ≤
      Real.log (d * Real.log (H + 2) + 100) := by
    refine Real.log_le_log (by linarith only [harg0_nn]) ?_; gcongr
  have hlogB0_nn : 0 ≤ Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100) :=
    Real.log_nonneg (by linarith only [harg0_nn])
  have hexp_mono : -(3 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
      -(3 * 10 ^ 18 : ℝ) * (Q₀.natDegree : ℝ) *
        (Real.log ((polyNorm Q₀ : ℝ) + 2) + (Q₀.natDegree : ℝ)) ^ 2 *
        (Real.log ((Q₀.natDegree : ℝ) * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2 := by
    rw [hQ₀_deg_eq]
    have h1 : (Real.log ((polyNorm Q₀ : ℝ) + 2) + d) ^ 2 *
        (Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2 ≤
        (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg hlog0_nn hd_nn) (add_le_add hlog_le (le_refl d)) 2)
        (pow_le_pow_left₀ hlogB0_nn hlogB_le 2) (pow_nonneg hlogB0_nn 2)
        (pow_nonneg (add_nonneg hlogH_nn hd_nn) 2)
    have hpre_nn : (0 : ℝ) ≤ (3 * 10 ^ 18 : ℝ) * d := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hpre_nn
    linarith only [h2]
  exact ((Real.exp_le_exp.mpr hexp_mono).trans hcore).trans heval_le

end IrreducibleExpPiMeasure

/-! ## Part 5: Mahler-Size Reduction & `HasPolyTranscendenceMeasureGenExp` (`A_d = 1, A_H = 2, B = 2`) -/

section ExpPiMahlerReduction

private def c_irred_exppi : ℝ := 3 * 10 ^ 20

private def c_mahler_exppi : ℝ :=
  c_irred_exppi + PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC

private theorem one_le_log_hundred_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) ≤ Real.log (x + 100) := by
  have h1 : Real.exp 1 ≤ x + 100 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith only [he3, hx]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (x + 100) := Real.log_le_log (Real.exp_pos 1) h1

/-- Mahler-size effective transcendence measure for irreducible `Q : ℤ[X]` at `e^π`. -/
theorem irreducible_exp_pi_measure_polySizeInt {Q : ℤ[X]}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ))) :
    Real.exp (-c_irred_exppi * (Q.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt Q) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt Q + 100)) ^ 2) ≤
      ‖Polynomial.aeval expPiC Q‖ := by
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  let d : ℝ := (Q.natDegree : ℝ)
  let H : ℝ := (polyNorm Q : ℝ)
  let tQ : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt Q
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hQ_deg
  have ht1 : 1 ≤ tQ := PiTower.SylvesterResultantAndGelfond.one_le_polySizeInt_of_pos_deg hQ_deg
  have hdt_nn : 0 ≤ d * tQ := by positivity
  have hd_le_tQ : d ≤ tQ := PiTower.SylvesterResultantAndGelfond.natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hnorm_le : H ≤ Real.exp tQ := PiTower.Round8ElementaryEMeasure.polyNorm_le_exp_polySizeInt hQ_ne
  have hlogH2_le : Real.log (H + 2) ≤ 2 * tQ := by
    have h21 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h2e : (2 : ℝ) ≤ Real.exp tQ := h21.trans (Real.exp_le_exp.mpr ht1)
    have hH2_le : H + 2 ≤ Real.exp (tQ + 1) := by
      rw [Real.exp_add]
      calc H + 2 ≤ Real.exp tQ + Real.exp tQ := by linarith only [hnorm_le, h2e]
        _ = Real.exp tQ * 2 := by ring
        _ ≤ Real.exp tQ * Real.exp 1 := mul_le_mul_of_nonneg_left h21 (Real.exp_pos tQ).le
    have h1 : Real.log (H + 2) ≤ tQ + 1 :=
      (Real.log_le_log (by positivity) hH2_le).trans_eq (Real.log_exp _)
    linarith only [h1, ht1]
  have hlogH_nn : 0 ≤ Real.log (H + 2) :=
    Real.log_nonneg (by have : 0 ≤ H := Nat.cast_nonneg _; linarith only [this])
  have hsum_le : Real.log (H + 2) + d ≤ 3 * tQ := by linarith only [hlogH2_le, hd_le_tQ]
  have hsum_sq : (Real.log (H + 2) + d) ^ 2 ≤ 9 * tQ ^ 2 := by
    have hsq : (Real.log (H + 2) + d) ^ 2 ≤ (3 * tQ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlogH_nn, hd1]) hsum_le 2
    linarith only [hsq]
  have hlogB_le : Real.log (d * Real.log (H + 2) + 100) ≤ 2 * Real.log (d * tQ + 100) := by
    have hin : d * Real.log (H + 2) + 100 ≤ (d * tQ + 100) ^ 2 := by
      have h1 : d * Real.log (H + 2) + 100 ≤ 2 * (d * tQ) + 100 := by
        have := mul_le_mul_of_nonneg_left hlogH2_le (by linarith only [hd1])
        linarith only [this]
      have h2 : 2 * (d * tQ) + 100 ≤ (d * tQ + 100) ^ 2 := by nlinarith only [hdt_nn]
      exact h1.trans h2
    calc Real.log (d * Real.log (H + 2) + 100) ≤ Real.log ((d * tQ + 100) ^ 2) :=
          Real.log_le_log (by positivity) hin
      _ = 2 * Real.log (d * tQ + 100) := by rw [Real.log_pow]; norm_num
  have hlogB_nn : 0 ≤ Real.log (d * Real.log (H + 2) + 100) :=
    Real.log_nonneg (by nlinarith only [hd1, hlogH_nn])
  have hlogB_sq : (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤ 4 * (Real.log (d * tQ + 100)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlogB_nn hlogB_le 2; linarith only [hsq]
  have hexp_le : -c_irred_exppi * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 ≤
      -(3 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 := by
    have hprod : (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by
      calc (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2
          ≤ (9 * tQ ^ 2) * (4 * (Real.log (d * tQ + 100)) ^ 2) :=
            mul_le_mul hsum_sq hlogB_sq (pow_nonneg hlogB_nn 2) (by positivity)
        _ = 36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by ring
    have h36 : 36 * (3 * 10 ^ 18 : ℝ) ≤ c_irred_exppi := by dsimp only [c_irred_exppi]; norm_num
    have hmain : (3 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
          (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        c_irred_exppi * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by
      calc (3 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
            (Real.log (d * Real.log (H + 2) + 100)) ^ 2
          = ((3 * 10 ^ 18 : ℝ) * d) *
              ((Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2) := by ring
        _ ≤ ((3 * 10 ^ 18 : ℝ) * d) * (36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (36 * (3 * 10 ^ 18 : ℝ)) * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by ring
        _ ≤ c_irred_exppi * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by gcongr
    linarith only [hmain]
  have hirred := irreducible_exp_pi_measure hQ_deg hQ_irred
  dsimp only at hirred
  exact (Real.exp_le_exp.mpr hexp_le).trans hirred

private theorem norm_aeval_primPart_const_eq_one {B : ℤ[X]}
    (hB_prim : B.IsPrimitive) (hB_deg : B.natDegree = 0) (ω : ℂ) :
    ‖Polynomial.aeval ω B‖ = 1 := by
  have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB_deg
  have hcont : B.content = 1 := hB_prim.content_eq_one
  have hu : IsUnit (B.coeff 0) := by rw [hB_eq, Polynomial.content_C] at hcont; exact normalize_eq_one.mp hcont
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · rw [hB_eq, h1, Polynomial.aeval_C, eq_intCast]; norm_num
  · rw [hB_eq, hm1, Polynomial.aeval_C, eq_intCast]; norm_num

private theorem primitive_exp_pi_measure_polySizeInt :
    ∀ n : ℕ, ∀ P : ℤ[X], P.IsPrimitive → 1 ≤ P.natDegree → P.natDegree ≤ n →
      Real.exp (-c_mahler_exppi * (P.natDegree : ℝ) *
          (PiTower.SylvesterResultantAndGelfond.polySizeInt P) ^ 2 *
          (Real.log ((P.natDegree : ℝ) *
            PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100)) ^ 2) ≤
        ‖Polynomial.aeval expPiC P‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_prim hP_deg hP_le
    have hP_ne : P ≠ 0 := hP_prim.ne_zero
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hPB, hcop⟩ :=
      PiTower.SylvesterResultantAndGelfond.exists_primitive_irreducible_primary_split hP_prim hP_deg
    have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
    have hB_ne : B ≠ 0 := hB_prim.ne_zero
    let A : ℤ[X] := Q ^ e
    have hA_ne : A ≠ 0 := pow_ne_zero e hQ_ne
    have hA_deg_eq : A.natDegree = e * Q.natDegree := by dsimp only [A]; rw [Polynomial.natDegree_pow]
    have hA_deg1 : 1 ≤ A.natDegree := by rw [hA_deg_eq]; exact Nat.mul_pos he1 hQ_deg
    have hP_deg_eq : P.natDegree = A.natDegree + B.natDegree := by rw [hPB]; exact Polynomial.natDegree_mul hA_ne hB_ne
    let tP : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt P
    let tQ : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt Q
    let tA : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt A
    let tB : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt B
    have htA_eq : tA = (e : ℝ) * tQ := by dsimp only [tA, A]; exact PiTower.SylvesterResultantAndGelfond.polySizeInt_pow hQ_ne e
    have htP_eq : tP = tA + tB := by dsimp only [tP, tA, tB]; rw [hPB]; exact PiTower.SylvesterResultantAndGelfond.polySizeInt_mul hA_ne hB_ne
    have htQ_nn : 0 ≤ tQ := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hQ_ne
    have htA_nn : 0 ≤ tA := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hA_ne
    have htB_nn : 0 ≤ tB := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hB_ne
    have htP1 : 1 ≤ tP := PiTower.SylvesterResultantAndGelfond.one_le_polySizeInt_of_pos_deg hP_deg
    have hLP_ge1 : 1 ≤ Real.log ((P.natDegree : ℝ) * tP + 100) :=
      one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans htP1))
    have hcm_pos : 0 < c_mahler_exppi := by
      dsimp only [c_mahler_exppi, c_irred_exppi]
      have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos expPiC
      positivity
    have hci_le_cm : c_irred_exppi ≤ c_mahler_exppi := by
      dsimp only [c_mahler_exppi]; linarith only [PiTower.SylvesterResultantAndGelfond.gelfondConst_pos expPiC]
    have hg_le_cm : PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC ≤ c_mahler_exppi := by
      dsimp only [c_mahler_exppi, c_irred_exppi]; linarith
    have hA_lb : Real.exp (-c_irred_exppi * (Q.natDegree : ℝ) * tA * tQ *
        (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2) ≤ ‖Polynomial.aeval expPiC A‖ := by
      have hQ_lb := irreducible_exp_pi_measure_polySizeInt hQ_deg hQ_irr
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hQ_lb e
      rw [← Real.exp_nat_mul] at hpow
      have hev : ‖Polynomial.aeval expPiC A‖ = ‖Polynomial.aeval expPiC Q‖ ^ e := by
        dsimp only [A]; rw [map_pow, norm_pow]
      rw [hev]
      refine le_trans (Real.exp_le_exp.mpr (le_of_eq ?_)) hpow
      rw [htA_eq]; ring
    have hA_deg_le_P : Q.natDegree ≤ P.natDegree := by
      rw [hP_deg_eq, hA_deg_eq]; have : Q.natDegree ≤ e * Q.natDegree := Nat.le_mul_of_pos_left Q.natDegree (by omega); omega
    have htQ_le_tA : tQ ≤ tA := by
      rw [htA_eq]; exact le_mul_of_one_le_left htQ_nn (by exact_mod_cast he1)
    have htA_le_tP : tA ≤ tP := by linarith only [htP_eq, htB_nn]
    have htB_le_tP : tB ≤ tP := by linarith only [htP_eq, htA_nn]
    have hLQ_le_LP : Real.log ((Q.natDegree : ℝ) * tQ + 100) ≤ Real.log ((P.natDegree : ℝ) * tP + 100) := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : (Q.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hA_deg_le_P
      have h2 : tQ ≤ tP := htQ_le_tA.trans htA_le_tP
      gcongr
    have hLQ_sq : (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2 ≤
        (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
      pow_le_pow_left₀ ((one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) htQ_nn)).trans' zero_le_one)
        hLQ_le_LP 2
    have hA_lb_P : Real.exp (-c_irred_exppi * (A.natDegree : ℝ) * tA ^ 2 *
        (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) ≤ ‖Polynomial.aeval expPiC A‖ := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hA_lb
      have hQ_le_A : (Q.natDegree : ℝ) ≤ (A.natDegree : ℝ) := by
        rw [hA_deg_eq]; exact_mod_cast Nat.le_mul_of_pos_left Q.natDegree (by omega)
      have h1 : c_irred_exppi * (Q.natDegree : ℝ) * tA * tQ * (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2 ≤
          c_irred_exppi * (A.natDegree : ℝ) * tA * tA * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        have hci_nn : 0 ≤ c_irred_exppi := by dsimp only [c_irred_exppi]; norm_num
        gcongr
      linarith only [h1]
    have hP_eval : ‖Polynomial.aeval expPiC P‖ = ‖Polynomial.aeval expPiC A‖ * ‖Polynomial.aeval expPiC B‖ := by
      rw [hPB, map_mul, norm_mul]
    by_cases hB_deg0 : B.natDegree = 0
    · have hB1 : ‖Polynomial.aeval expPiC B‖ = 1 := norm_aeval_primPart_const_eq_one hB_prim hB_deg0 expPiC
      rw [hP_eval, hB1, mul_one]
      refine le_trans (Real.exp_le_exp.mpr ?_) hA_lb_P
      have hA_le_P : (A.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
        rw [hP_deg_eq]; exact_mod_cast Nat.le_add_right A.natDegree B.natDegree
      have hci_nn : 0 ≤ c_irred_exppi := by dsimp only [c_irred_exppi]; norm_num
      have h1 : c_irred_exppi * (A.natDegree : ℝ) * tA ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
          c_mahler_exppi * (P.natDegree : ℝ) * tP ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        gcongr
      linarith only [h1]
    · have hB_deg1 : 1 ≤ B.natDegree := Nat.pos_of_ne_zero hB_deg0
      have hB_lt_P : B.natDegree < P.natDegree := by rw [hP_deg_eq]; omega
      have hB_lt_n : B.natDegree < n := hB_lt_P.trans_le hP_le
      have hB_lb := ih B.natDegree hB_lt_n B hB_prim hB_deg1 le_rfl
      have hLB_le_LP : Real.log ((B.natDegree : ℝ) * tB + 100) ≤ Real.log ((P.natDegree : ℝ) * tP + 100) := by
        refine Real.log_le_log (by positivity) ?_
        have h1 : (B.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_left B.natDegree A.natDegree
        gcongr
      have hLB_sq : (Real.log ((B.natDegree : ℝ) * tB + 100)) ^ 2 ≤
          (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
        pow_le_pow_left₀ ((one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) htB_nn)).trans' zero_le_one)
          hLB_le_LP 2
      have hB_lb_P : Real.exp (-c_mahler_exppi * (B.natDegree : ℝ) * tB ^ 2 *
          (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) ≤ ‖Polynomial.aeval expPiC B‖ := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hB_lb
        have h1 : c_mahler_exppi * (B.natDegree : ℝ) * tB ^ 2 * (Real.log ((B.natDegree : ℝ) * tB + 100)) ^ 2 ≤
            c_mahler_exppi * (B.natDegree : ℝ) * tB ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          gcongr
        linarith only [h1]
      have hmax := PiTower.SylvesterResultantAndGelfond.coprime_max_eval_ge_exp_neg_polySize
        hA_deg1 hB_deg1 hcop expPiC
      have hP1_r : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_deg
      have hLP_sq1 : 1 ≤ (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := one_le_pow₀ hLP_ge1
      have hg_cross : PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * tA * tB ≤
          c_mahler_exppi * (P.natDegree : ℝ) * (2 * tA * tB) *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        have h1 : PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * (tA * tB) ≤
            c_mahler_exppi * (2 * (tA * tB)) := by
          have : tA * tB ≤ 2 * (tA * tB) := by linarith only [mul_nonneg htA_nn htB_nn]
          exact mul_le_mul hg_le_cm this (mul_nonneg htA_nn htB_nn) hcm_pos.le
        have h2 : c_mahler_exppi * (2 * (tA * tB)) ≤
            c_mahler_exppi * (2 * (tA * tB)) * ((P.natDegree : ℝ) *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) :=
          le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hP1_r hLP_sq1)
        calc PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * tA * tB
            = PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * (tA * tB) := by ring
          _ ≤ c_mahler_exppi * (2 * (tA * tB)) * ((P.natDegree : ℝ) *
                (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) := h1.trans h2
          _ = c_mahler_exppi * (P.natDegree : ℝ) * (2 * tA * tB) *
                (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
      rcases le_total ‖Polynomial.aeval expPiC A‖ ‖Polynomial.aeval expPiC B‖ with hAB | hBA
      · have hB_ge : Real.exp (-(PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * tA * tB)) ≤
            ‖Polynomial.aeval expPiC B‖ := by rwa [max_eq_right hAB] at hmax
        have hprod_lb := mul_le_mul hA_lb_P hB_ge (Real.exp_pos _).le (norm_nonneg _)
        rw [← Real.exp_add, ← hP_eval] at hprod_lb
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lb
        have hA_le_P : (A.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_right A.natDegree B.natDegree
        have hterm1 : c_irred_exppi * (A.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            c_mahler_exppi * (P.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          have hci_nn : 0 ≤ c_irred_exppi := by dsimp only [c_irred_exppi]; norm_num
          gcongr
        have hsum_sq_eq : tA ^ 2 + 2 * tA * tB ≤ tP ^ 2 := by rw [htP_eq]; nlinarith only [sq_nonneg tB]
        have hcomb : c_irred_exppi * (A.natDegree : ℝ) * tA ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
            PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * tA * tB ≤
            c_mahler_exppi * (P.natDegree : ℝ) * tP ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          calc _ ≤ c_mahler_exppi * (P.natDegree : ℝ) * tA ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                c_mahler_exppi * (P.natDegree : ℝ) * (2 * tA * tB) * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
                add_le_add hterm1 hg_cross
            _ = c_mahler_exppi * (P.natDegree : ℝ) * (tA ^ 2 + 2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
            _ ≤ c_mahler_exppi * (P.natDegree : ℝ) * tP ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        linarith only [hcomb]
      · have hA_ge : Real.exp (-(PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * tA * tB)) ≤
            ‖Polynomial.aeval expPiC A‖ := by rwa [max_eq_left hBA] at hmax
        have hprod_lb := mul_le_mul hA_ge hB_lb_P (Real.exp_pos _).le (norm_nonneg _)
        rw [← Real.exp_add, ← hP_eval] at hprod_lb
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lb
        have hB_le_P : (B.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_left B.natDegree A.natDegree
        have hterm1 : c_mahler_exppi * (B.natDegree : ℝ) * tB ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            c_mahler_exppi * (P.natDegree : ℝ) * tB ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        have hsum_sq_eq : tB ^ 2 + 2 * tA * tB ≤ tP ^ 2 := by rw [htP_eq]; nlinarith only [sq_nonneg tA]
        have hcomb : PiTower.SylvesterResultantAndGelfond.gelfondConst expPiC * tA * tB +
            c_mahler_exppi * (B.natDegree : ℝ) * tB ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            c_mahler_exppi * (P.natDegree : ℝ) * tP ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          calc _ ≤ c_mahler_exppi * (P.natDegree : ℝ) * (2 * tA * tB) * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                c_mahler_exppi * (P.natDegree : ℝ) * tB ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
                add_le_add hg_cross hterm1
            _ = c_mahler_exppi * (P.natDegree : ℝ) * (tB ^ 2 + 2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
            _ ≤ c_mahler_exppi * (P.natDegree : ℝ) * tP ^ 2 * (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        linarith only [hcomb]

/-- General Mahler-size effective transcendence measure for any nonzero `R : ℤ[X]` of positive
degree evaluated at `e^π`. -/
theorem general_exp_pi_measure_polySizeInt {R : ℤ[X]} (hR_deg : 1 ≤ R.natDegree) :
    Real.exp (-c_mahler_exppi * (R.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt R) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt R + 100)) ^ 2) ≤
      ‖Polynomial.aeval expPiC R‖ := by
  have hR_ne : R ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)
  let P := R.primPart
  have hP_prim : P.IsPrimitive := R.isPrimitive_primPart
  have hP_deg_eq : P.natDegree = R.natDegree := R.natDegree_primPart
  have hP_deg : 1 ≤ P.natDegree := by omega
  have hR_eq : Polynomial.C R.content * P = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR_ne
  have hev_le : ‖Polynomial.aeval expPiC P‖ ≤ ‖Polynomial.aeval expPiC R‖ := by
    have hev : Polynomial.aeval expPiC R = ((R.content : ℤ) : ℂ) * Polynomial.aeval expPiC P := by
      conv_lhs => rw [← hR_eq]
      rw [map_mul, Polynomial.aeval_C, eq_intCast]
    have hc1 : (1 : ℝ) ≤ ‖((R.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hcont_ne
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc1
  have htP_le : PiTower.SylvesterResultantAndGelfond.polySizeInt P ≤
      PiTower.SylvesterResultantAndGelfond.polySizeInt R :=
    PiTower.SylvesterResultantAndGelfond.polySizeInt_primPart_le hR_ne
  have htP_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polySizeInt P :=
    PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hP_prim.ne_zero
  have hLP_le : Real.log ((P.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100) ≤
      Real.log ((R.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt R + 100) := by
    refine Real.log_le_log (by positivity) ?_; rw [hP_deg_eq]; gcongr
  have hLP_nn : 0 ≤ Real.log ((P.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100) :=
    (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
  have hprim := primitive_exp_pi_measure_polySizeInt P.natDegree P hP_prim hP_deg le_rfl
  refine le_trans (Real.exp_le_exp.mpr ?_) (hprim.trans hev_le)
  have hcm_nn : 0 ≤ c_mahler_exppi := by
    dsimp only [c_mahler_exppi, c_irred_exppi]
    have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos expPiC
    positivity
  have hlog_mid_nn : 0 ≤ Real.log ((R.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100) :=
    (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
  have h1 : c_mahler_exppi * (P.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt P) ^ 2 *
        (Real.log ((P.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100)) ^ 2 ≤
      c_mahler_exppi * (R.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt R) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt R + 100)) ^ 2 := by
    rw [hP_deg_eq]; gcongr
  linarith only [h1]

/-- **Main Effective Transcendence Measure Theorem for `e^π` (Complex Exponential Form):**
unconditional, zero-threshold effective polynomial transcendence measure with `(A_d, A_H, B) = (1, 2, 2)`. -/
theorem effective_exp_pi_measure_exp :
    HasPolyTranscendenceMeasureGenExp (Complex.exp (Real.pi : ℂ)) 1 2 2 := by
  have hcm_pos : 0 < c_mahler_exppi := by
    dsimp only [c_mahler_exppi, c_irred_exppi]
    have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos expPiC
    positivity
  refine ⟨(81 / 4 : ℝ) * c_mahler_exppi, by positivity, fun R hR_ne hR_deg => ?_⟩
  dsimp only
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (polyNorm R : ℝ)
  let tR : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt R
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : 1 ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_ge1 : 1 ≤ Real.log (H + 2) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith only [he3, hH1])
  have hsup_le : PiTower.SylvesterResultantAndGelfond.polySupNormInt R ≤ H + 2 := by
    rw [polySupNormInt_eq_polyNorm]; dsimp only [H]; linarith only
  have hnaive_le : PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt R ≤ Real.log (H + 2) + d := by
    unfold PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt
    have hsup_pos : 0 < PiTower.SylvesterResultantAndGelfond.polySupNormInt R :=
      lt_of_lt_of_le one_pos (PiTower.SylvesterResultantAndGelfond.one_le_polySupNormInt_of_ne_zero hR_ne)
    have hlog := Real.log_le_log hsup_pos hsup_le
    change (d + Real.log (PiTower.SylvesterResultantAndGelfond.polySupNormInt R)) ≤ Real.log (H + 2) + d
    linarith only [hlog]
  have ht_le : tR ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) :=
    (PiTower.SylvesterResultantAndGelfond.polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne).trans
      (by gcongr)
  have ht_nn : 0 ≤ tR := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hR_ne
  have ht_sq : tR ^ 2 ≤ (9 / 4 : ℝ) * (Real.log (H + 2) + d) ^ 2 := by
    have h1 := pow_le_pow_left₀ ht_nn ht_le 2; linarith only [h1]
  let x : ℝ := d * Real.log (H + 2) + 100
  have hx100 : 100 ≤ x := by
    dsimp only [x]
    have : 0 ≤ d * Real.log (H + 2) := mul_nonneg (by positivity) (by positivity)
    linarith only [this]
  have hd_le_x : d ≤ x := by
    dsimp only [x]
    have h1 : d ≤ d * Real.log (H + 2) := le_mul_of_one_le_right (by positivity) hlogH2_ge1
    linarith only [h1]
  have hlogB_le : Real.log (d * tR + 100) ≤ 3 * Real.log x := by
    have harg_le : d * tR + 100 ≤ x ^ 3 := by
      have h1 : d * tR + 100 ≤ (3 / 2 : ℝ) * (d * Real.log (H + 2)) + (3 / 2 : ℝ) * d ^ 2 + 100 := by
        have hm := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ d)
        linarith only [hm]
      have h2 : (3 / 2 : ℝ) * (d * Real.log (H + 2)) + (3 / 2 : ℝ) * d ^ 2 + 100 ≤ 4 * x ^ 2 := by
        have hx_le_sq : x ≤ x ^ 2 := by nlinarith only [hx100]
        have hd_sq : d ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_x 2
        have hdl_le : d * Real.log (H + 2) ≤ x := by dsimp only [x]; linarith only
        have hdl_sq : d * Real.log (H + 2) ≤ x ^ 2 := hdl_le.trans hx_le_sq
        nlinarith only [hx_le_sq, hd_sq, hdl_sq, hx100]
      have h3 : 4 * x ^ 2 ≤ x ^ 3 := by nlinarith only [hx100]
      exact h1.trans (h2.trans h3)
    calc Real.log (d * tR + 100) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) harg_le
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hlogB_nn : 0 ≤ Real.log (d * tR + 100) := (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
  have hlogB_sq : (Real.log (d * tR + 100)) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
    have h1 := pow_le_pow_left₀ hlogB_nn hlogB_le 2; linarith only [h1]
  have hgen := general_exp_pi_measure_polySizeInt hR_deg
  change Real.exp _ ≤ ‖Polynomial.aeval expPiC R‖ at hgen
  change Real.exp _ ≤ ‖Polynomial.aeval expPiC R‖
  refine le_trans (Real.exp_le_exp.mpr ?_) hgen
  have hmain : c_mahler_exppi * d * tR ^ 2 * (Real.log (d * tR + 100)) ^ 2 ≤
      ((81 / 4 : ℝ) * c_mahler_exppi) * d ^ 1 * (Real.log (H + 2) + d) ^ 2 * (Real.log x) ^ 2 := by
    calc c_mahler_exppi * d * tR ^ 2 * (Real.log (d * tR + 100)) ^ 2
        = (c_mahler_exppi * d) * (tR ^ 2 * (Real.log (d * tR + 100)) ^ 2) := by ring
      _ ≤ (c_mahler_exppi * d) * (((9 / 4 : ℝ) * (Real.log (H + 2) + d) ^ 2) * (9 * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ht_sq hlogB_sq (pow_nonneg hlogB_nn 2) (by positivity))
            (by positivity)
      _ = ((81 / 4 : ℝ) * c_mahler_exppi) * d ^ 1 * (Real.log (H + 2) + d) ^ 2 * (Real.log x) ^ 2 := by ring
  linarith only [hmain]

/-- **Main Effective Transcendence Measure Theorem for `e^π` (Real Form):**
explicit `(A_d, A_H, B) = (1, 2, 2)` lower bound for `|Polynomial.aeval (Real.exp Real.pi) R|`. -/
theorem effective_exp_pi_measure_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
        let d : ℝ := (R.natDegree : ℝ)
        let H : ℝ := (polyNorm R : ℝ)
        Real.exp (-C * d ^ 1 * (Real.log (H + 2) + d) ^ 2 *
            (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
          |Polynomial.aeval (Real.exp Real.pi) R| := by
  obtain ⟨C, hC_pos, hmeas⟩ := effective_exp_pi_measure_exp
  refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have h := hmeas R hR_ne hR_deg
  change Real.exp _ ≤ ‖Polynomial.aeval expPiC R‖ at h
  rwa [aeval_expPiC_eq_ofReal R, Complex.norm_real, Real.norm_eq_abs] at h

end ExpPiMahlerReduction

/-! ## Part 6: First Zero-`e`, Zero-`π` `3 ≤ Algebra.trdeg ℚ K` Theorems (`e^π` Towers) -/

section ZeroEZeroPiTrdegThree

private lemma inj_natCast_shift {n : ℕ} (k : ℤ) :
    Function.Injective (fun i : Fin n => (i.1 : ℤ) + k) := fun a b hab => by
  have hab' : (a.1 : ℤ) + k = (b.1 : ℤ) + k := hab
  exact Fin.ext (by omega)

/-- Unified `13 × 12` zero-`e`, zero-`π` `3 ≤ Algebra.trdeg ℚ LR` engine over `ℝ` anchored at `Real.exp Real.pi`:
combines `effective_exp_pi_measure_exp` (`A_d = 1, A_H = 2, B = 2`), `2 ≤ trdeg_ℚ LR`,
and a `13 × 12` exponential grid in `LR` via `bivar_gm_13_12_exists_small_poly_seq` and
`three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine`. -/
theorem three_le_trdeg_pure_gm_13_12_with_exp_pi (LR : IntermediateField ℚ ℝ)
    (hepi : Real.exp Real.pi ∈ LR) (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR)
    {x : Fin 13 → ℂ} {y : Fin 12 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ (i : Fin 13) (j : Fin 12), ∃ r ∈ LR, Complex.exp (x i * y j) = (r : ℂ)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let LC : IntermediateField ℚ ℂ := LR.map ι
  have hαC : Complex.exp (Real.pi : ℂ) ∈ LC := by
    refine ⟨Real.exp Real.pi, hepi, ?_⟩
    simp [ι]
  have htr2C : (2 : Cardinal) ≤ Algebra.trdeg ℚ LC :=
    htr2.trans (trdeg_le_of_injective (LR.equivMap ι).toAlgHom (LR.equivMap ι).injective)
  have htr3C : (3 : Cardinal) ≤ Algebra.trdeg ℚ LC := by
    refine three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine LC hαC htr2C
      effective_exp_pi_measure_exp (σ := 25) (E := 156) (by norm_num) (by norm_num)
      (by norm_num) ?_
    intro β _hβK hαβ halgK
    refine bivar_gm_13_12_exists_small_poly_seq hαβ hx hy fun i j => ?_
    obtain ⟨r, hr, hrexp⟩ := hgrid i j
    rw [hrexp]
    exact halgK (r : ℂ) ⟨r, hr, rfl⟩
  exact PiTower.Round8EffectivePiAndLogTwoMeasures.three_le_trdeg_real_of_complex_map LR htr3C

/-- **Headline Zero-`e`, Zero-`π` `3 ≤ trdeg` Corollary 1 (`e^{π e^{k π}}` Tower):**
`3 ≤ Algebra.trdeg ℚ ℚ(e^π, e^{π e^π}, e^{π e^{2π}}, ..., e^{π e^{23π}})` unconditionally
with ZERO `e` and ZERO `π` in the generating set. -/
theorem three_le_trdeg_zero_e_zero_pi_exp_pi_tower :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp Real.pi} ∪
        {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = Real.exp (Real.pi * (Real.exp Real.pi) ^ k)})) := by
  let S : Set ℝ := {Real.exp Real.pi} ∪
    {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = Real.exp (Real.pi * (Real.exp Real.pi) ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hepi : Real.exp Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hpow : ∀ k : ℕ, (Real.exp Real.pi) ^ k = Real.exp ((k : ℝ) * Real.pi) :=
    fun k => (Real.exp_nat_mul Real.pi k).symm
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₈ : Set ℝ :=
      {Real.exp (Real.pi * Real.exp Real.pi), Real.exp (Real.pi * Real.exp (2 * Real.pi)),
       Real.exp (Real.pi * Real.exp (3 * Real.pi)), Real.exp (Real.pi * Real.exp (4 * Real.pi)),
       Real.exp (Real.pi * Real.exp (5 * Real.pi)), Real.exp (Real.pi * Real.exp (6 * Real.pi)),
       Real.exp (Real.pi * Real.exp (7 * Real.pi)), Real.exp (Real.pi * Real.exp (8 * Real.pi))}
    have hsub : IntermediateField.adjoin ℚ S₈ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, by rw [hpow 2]; norm_num⟩
      · exact ⟨3, by omega, by omega, by rw [hpow 3]; norm_num⟩
      · exact ⟨4, by omega, by omega, by rw [hpow 4]; norm_num⟩
      · exact ⟨5, by omega, by omega, by rw [hpow 5]; norm_num⟩
      · exact ⟨6, by omega, by omega, by rw [hpow 6]; norm_num⟩
      · exact ⟨7, by omega, by omega, by rw [hpow 7]; norm_num⟩
      · exact ⟨8, by omega, by omega, by rw [hpow 8]; norm_num⟩
    exact two_le_trdeg_pure_exp_pi_mul_exp_mul_pi_eight.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htrans : Transcendental ℚ expPiC :=
    transcendental_of_hasPolyTranscendenceMeasureGenExp effective_exp_pi_measure_exp
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * expPiC ^ ((i.1 : ℤ) + 0)
  let y : Fin 12 → ℂ := fun j => (Real.pi : ℂ) * expPiC ^ ((j.1 : ℤ) + 0)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental htrans one_ne_zero (inj_natCast_shift 0)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental htrans hpi_ne (inj_natCast_shift 0)
  refine three_le_trdeg_pure_gm_13_12_with_exp_pi LR hepi htr2 hx hy fun i j => ?_
  let k : ℕ := i.1 + j.1
  have hk23 : k ≤ 23 := by dsimp only [k]; have := i.2; have := j.2; omega
  have hxy : x i * y j = ((Real.pi * (Real.exp Real.pi) ^ k : ℝ) : ℂ) := by
    dsimp only [x, y, k]
    rw [one_mul, add_zero, add_zero, zpow_natCast, zpow_natCast]
    calc expPiC ^ i.1 * ((Real.pi : ℂ) * expPiC ^ j.1)
        = (Real.pi : ℂ) * (expPiC ^ i.1 * expPiC ^ j.1) := by ring
      _ = (Real.pi : ℂ) * expPiC ^ (i.1 + j.1) := by rw [← pow_add]
      _ = ((Real.pi * (Real.exp Real.pi) ^ (i.1 + j.1) : ℝ) : ℂ) := by
          rw [expPiC_eq_ofReal]; push_cast; rfl
  by_cases hk0 : k = 0
  · refine ⟨Real.exp Real.pi, hepi, ?_⟩
    rw [hxy, hk0, pow_zero, mul_one, ← Complex.ofReal_exp]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine ⟨Real.exp (Real.pi * (Real.exp Real.pi) ^ k),
      IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk23, rfl⟩), ?_⟩
    rw [hxy, ← Complex.ofReal_exp]

/-- **Headline Zero-`e`, Zero-`π`, Zero-`log 2` `3 ≤ trdeg` Corollary 2 (`2^{e^{k π}}` Tower):**
`3 ≤ Algebra.trdeg ℚ ℚ(e^π, 2^{e^π}, 2^{e^{2π}}, ..., 2^{e^{23π}})` unconditionally
with ZERO `e`, ZERO `π`, and ZERO `log 2` in the generating set. -/
theorem three_le_trdeg_zero_e_zero_pi_zero_log2_two_pow_exp_pi :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp Real.pi} ∪
        {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (2 : ℝ) ^ ((Real.exp Real.pi) ^ k)})) := by
  let S : Set ℝ := {Real.exp Real.pi} ∪
    {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (2 : ℝ) ^ ((Real.exp Real.pi) ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hepi : Real.exp Real.pi ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hpow : ∀ k : ℕ, (Real.exp Real.pi) ^ k = Real.exp ((k : ℝ) * Real.pi) :=
    fun k => (Real.exp_nat_mul Real.pi k).symm
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₇ : Set ℝ :=
      {(2 : ℝ) ^ Real.exp Real.pi, (2 : ℝ) ^ Real.exp (2 * Real.pi),
       (2 : ℝ) ^ Real.exp (3 * Real.pi), (2 : ℝ) ^ Real.exp (4 * Real.pi),
       (2 : ℝ) ^ Real.exp (5 * Real.pi), (2 : ℝ) ^ Real.exp (6 * Real.pi),
       (2 : ℝ) ^ Real.exp (7 * Real.pi)}
    have hsub : IntermediateField.adjoin ℚ S₇ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro r hr
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, by rw [hpow 2]; norm_num⟩
      · exact ⟨3, by omega, by omega, by rw [hpow 3]; norm_num⟩
      · exact ⟨4, by omega, by omega, by rw [hpow 4]; norm_num⟩
      · exact ⟨5, by omega, by omega, by rw [hpow 5]; norm_num⟩
      · exact ⟨6, by omega, by omega, by rw [hpow 6]; norm_num⟩
      · exact ⟨7, by omega, by omega, by rw [hpow 7]; norm_num⟩
    exact two_le_trdeg_pure_two_pow_exp_mul_pi_seven.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have htrans : Transcendental ℚ expPiC :=
    transcendental_of_hasPolyTranscendenceMeasureGenExp effective_exp_pi_measure_exp
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * expPiC ^ ((i.1 : ℤ) + 0)
  let y : Fin 12 → ℂ := fun j => (Real.log 2 : ℂ) * expPiC ^ ((j.1 : ℤ) + 0)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental htrans one_ne_zero (inj_natCast_shift 0)
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental htrans hlog2_ne (inj_natCast_shift 0)
  refine three_le_trdeg_pure_gm_13_12_with_exp_pi LR hepi htr2 hx hy fun i j => ?_
  let k : ℕ := i.1 + j.1
  have hk23 : k ≤ 23 := by dsimp only [k]; have := i.2; have := j.2; omega
  have hxy : x i * y j = (((Real.exp Real.pi) ^ k * Real.log 2 : ℝ) : ℂ) := by
    dsimp only [x, y, k]
    rw [one_mul, add_zero, add_zero, zpow_natCast, zpow_natCast]
    calc expPiC ^ i.1 * ((Real.log 2 : ℂ) * expPiC ^ j.1)
        = (expPiC ^ i.1 * expPiC ^ j.1) * (Real.log 2 : ℂ) := by ring
      _ = expPiC ^ (i.1 + j.1) * (Real.log 2 : ℂ) := by rw [← pow_add]
      _ = (((Real.exp Real.pi) ^ (i.1 + j.1) * Real.log 2 : ℝ) : ℂ) := by
          rw [expPiC_eq_ofReal]; push_cast; rfl
  by_cases hk0 : k = 0
  · refine ⟨(2 : ℝ), LR.natCast_mem 2, ?_⟩
    rw [hxy, hk0, pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine ⟨(2 : ℝ) ^ ((Real.exp Real.pi) ^ k),
      IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk23, rfl⟩), ?_⟩
    rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Headline Zero-`e`, Zero-`π` `3 ≤ trdeg` Corollary 3 (`(e^π)^{(e^π)^k}` Self-Power Tower):**
`3 ≤ Algebra.trdeg ℚ ℚ(e^π, (e^π)^{e^π}, ..., (e^π)^{(e^π)^{23}})` unconditionally. -/
theorem three_le_trdeg_zero_e_zero_pi_exp_pi_self_powers :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      ({Real.exp Real.pi} ∪
        {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ k)})) := by
  have hset :
      ({Real.exp Real.pi} ∪
        {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ k)}) =
      ({Real.exp Real.pi} ∪
        {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = Real.exp (Real.pi * (Real.exp Real.pi) ^ k)}) := by
    have hrpow : ∀ k : ℕ, (Real.exp Real.pi) ^ ((Real.exp Real.pi) ^ k) =
        Real.exp (Real.pi * (Real.exp Real.pi) ^ k) := fun k => by
      rw [Real.rpow_def_of_pos (Real.exp_pos Real.pi), Real.log_exp, mul_comm]
    simp_rw [hrpow]
  rw [hset]
  exact three_le_trdeg_zero_e_zero_pi_exp_pi_tower

end ZeroEZeroPiTrdegThree

/-! ## Part 7: O3 Falsification & Hypothesis-Necessity Controls -/

section O3Controls

/-- **O3 Control 1 (Concrete nonzero `e^π` measure):** `X - 23 : ℤ[X]` witnesses an explicit
non-trivial lower bound `exp(-(3 * 10^18) * (log 25 + 1)^2 * (log(log 25 + 100))^2) ≤ ‖e^π - 23‖`
and strict positivity `0 < ‖aeval expPiC (X - C 23)‖`. -/
theorem o3_exp_pi_measure_concrete_23 :
    Real.exp (-(3 * 10 ^ 18 : ℝ) * (Real.log 25 + 1) ^ 2 *
        (Real.log (Real.log 25 + 100)) ^ 2) ≤
      ‖Complex.exp (Real.pi : ℂ) - 23‖ ∧
    0 < ‖Polynomial.aeval (Complex.exp (Real.pi : ℂ)) (Polynomial.X - Polynomial.C 23 : ℤ[X])‖ := by
  let Q : ℤ[X] := Polynomial.X - Polynomial.C 23
  have hQ_deg : Q.natDegree = 1 := Polynomial.natDegree_X_sub_C (23 : ℤ)
  have hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    have hm : Q.map (Int.castRingHom ℚ) = Polynomial.X - Polynomial.C (23 : ℚ) := by
      dsimp only [Q]; rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; norm_num
    rw [hm]
    exact Polynomial.irreducible_X_sub_C (23 : ℚ)
  have hnorm : polyNorm Q = 23 := by
    unfold polyNorm
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      have hc0 : Q.coeff 0 = -23 := by simp [Q]
      have hc1 : Q.coeff 1 = 1 := by simp [Q]
      rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
      · have : i = 0 := by omega
        subst this; simp [hc0]
      · simp [hc1]
      · have h0 : Q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
    · have hc0 : Q.coeff 0 = -23 := by simp [Q]
      have h0_mem : 0 ∈ Q.support := Polynomial.mem_support_iff.mpr (by rw [hc0]; decide)
      calc (23 : ℕ) = (Q.coeff 0).natAbs := by rw [hc0]; decide
        _ ≤ Q.support.sup (fun i => (Q.coeff i).natAbs) :=
          Finset.le_sup (f := fun i => (Q.coeff i).natAbs) h0_mem
  have hm := irreducible_exp_pi_measure (by omega : 1 ≤ Q.natDegree) hQ_irred
  dsimp only at hm
  rw [hQ_deg, hnorm] at hm
  have hev : Polynomial.aeval expPiC Q = Complex.exp (Real.pi : ℂ) - 23 := by
    dsimp only [Q]
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num; rfl
  rw [hev] at hm
  have h25 : ((23 : ℕ) : ℝ) + 2 = 25 := by norm_num
  have h1s : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h25, h1s] at hm
  have hbd : Real.exp (-(3 * 10 ^ 18 : ℝ) * (Real.log 25 + 1) ^ 2 *
      (Real.log (Real.log 25 + 100)) ^ 2) ≤ ‖Complex.exp (Real.pi : ℂ) - 23‖ := by
    simpa using hm
  have hpos : 0 < ‖Polynomial.aeval (Complex.exp (Real.pi : ℂ)) (Polynomial.X - Polynomial.C 23 : ℤ[X])‖ := by
    have hev2 : Polynomial.aeval (Complex.exp (Real.pi : ℂ)) (Polynomial.X - Polynomial.C 23 : ℤ[X]) =
        ((Real.exp Real.pi - 23 : ℝ) : ℂ) := by
      rw [show Complex.exp (Real.pi : ℂ) = expPiC from rfl, aeval_expPiC_eq_ofReal]
      congr 1
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      norm_num
    rw [hev2, Complex.norm_real, Real.norm_eq_abs, abs_pos]
    linarith only [twenty_three_lt_exp_pi]
  exact ⟨hbd, hpos⟩

/-- **O3 Control 2 (Hypothesis Failure at `θ = 2`):** replacing the transcendental exponent `e^π`
by rational `θ = 2` collapses `{e^π} ∪ {2^(2^k) | 1 ≤ k ≤ 23}` to `ℚ(e^π)` of `trdeg_ℚ ≤ 1`,
refuting `3 ≤ Algebra.trdeg ℚ`. -/
theorem o3_exp_pi_grid_collapses_at_theta_two :
    let K₂ := IntermediateField.adjoin ℚ
      ({Real.exp Real.pi} ∪ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ k)})
    Algebra.trdeg ℚ K₂ ≤ 1 ∧ ¬ ((3 : Cardinal) ≤ Algebra.trdeg ℚ K₂) := by
  let S₂ : Set ℝ := {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ r = (2 : ℝ) ^ ((2 : ℝ) ^ k)}
  have hrat : ∀ r ∈ S₂, ∃ q : ℚ, r = (q : ℝ) := by
    rintro r ⟨k, _, _, rfl⟩
    refine ⟨((2 : ℕ) ^ (2 ^ k) : ℚ), ?_⟩
    have h1 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
      have : (k : ℝ) = ((k : ℕ) : ℝ) := rfl
      rw [Real.rpow_natCast]
      norm_cast
    have h2 : (2 : ℝ) ^ ((2 : ℝ) ^ (k : ℝ)) = (((2 : ℕ) ^ (2 ^ k) : ℕ) : ℝ) := by
      rw [h1, Real.rpow_natCast]
      norm_cast
    simpa [Rat.cast_natCast] using h2
  have h0 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₂) = 0 :=
    (adjoin_eq_bot_and_trdeg_zero_of_forall_ratCast hrat).2.1
  have h1 : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({Real.exp Real.pi} ∪ S₂)) ≤ 1 := by
    rw [Set.singleton_union]
    have hstep := PiTower.MoonshotFourExpAndTowerReductions.trdeg_adjoin_insert_le_add_one
      (Real.exp Real.pi) S₂
    rw [h0, zero_add] at hstep
    exact hstep
  refine ⟨h1, fun h3 => ?_⟩
  have hcontra : (3 : Cardinal) ≤ 1 := h3.trans h1
  norm_num at hcontra

end O3Controls

end

end PiTower.Staging.W12A2EffectiveExpPiMeasure
