import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8ElementaryEMeasure
import PiTower.Verified.Round8PureGmTrdegTwo
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.SylvesterResultantAndGelfond
import PiTower.Verified.TijdemanZeroEstimate

/-!
# Unconditional Zero-Threshold Effective Transcendence Measure for `2^√2` &
# Zero-`e`, Zero-`log 2` `3 ≤ Algebra.trdeg ℚ K` for `2^(2^(k√2))`
(`PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree`)

1. **Part 1 — Symmetric `(A_d, A_H, B)` Scale-Stepping Generalization:**
   - `HasPolyTranscendenceMeasureGenExp α A_d A_H B`
   - `scale_stepping_false_of_poly_measure_gen_exp` and
     `three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine` under
     `1 ≤ σ` and `2 * (A_d + A_H) * σ < E`.
2. **Part 2 — Unconditional Zero-Threshold Effective Measure for `2^√2` (`A_d = 1, A_H = 2, B = 2`):**
   - Separated-point multiplicity Schwarz interpolation `approx_schwarz_interpolation_bound_mult_sep`.
   - `EuclideanDomain (ℤ√2)` and uniform `ℤ√2[X]` irreducible factor extraction `Q_* ∣ Q` with
     `1/3 ≤ M(Q_±) ≤ 3 * M(Q)`.
   - Conjugate-Pigeonhole (`K * L = 6 * R^2 * T`), `diffList` annihilator + resultant bounds, and
     Mahler-size reduction yielding
     `effective_two_pow_sqrt2_measure_exp : HasPolyTranscendenceMeasureGenExp ((2 : ℝ) ^ Real.sqrt 2 : ℂ) 1 2 2`.
3. **Part 3 — First Zero-`e`, Zero-`log 2` `3 ≤ Algebra.trdeg ℚ K` Theorem & O3 Controls:**
   - `three_le_trdeg_zero_e_zero_log2_two_pow_sqrt2_tower`:
     `(3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({(2 : ℝ) ^ Real.sqrt 2} ∪ ...))`
     using only `2^√2` and the 23 tower values `2^(2^(k√2))` (`k ∈ Icc (-11) 12 \ {0}`).
   - O3 controls: `o3_two_pow_sqrt2_measure_concrete`,
     `o3_not_hasPolyTranscendenceMeasureGenExp_two`, and `o3_gen_exponent_condition_tight`.
-/

namespace PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree

open scoped Cardinal Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8PureGmTrdegTwo
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.SylvesterResultantAndGelfond
open PiTower.TijdemanZeroEstimate

noncomputable section

/-! ## Part 1: Symmetric `(A_d, A_H, B)` Scale-Stepping Generalization -/

section GenScaleStepping

/-- Symmetric `(A_d, A_H, B)` polynomial transcendence measure predicate (exponential lower-bound
form): `exp(-C * d ^ A_d * (log (H + 2) + d) ^ A_H * (log (d * log (H + 2) + 100)) ^ B) ≤ ‖aeval α R‖`. -/
def HasPolyTranscendenceMeasureGenExp (α : ℂ) (A_d A_H B : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree →
      let d : ℝ := (R.natDegree : ℝ);
      let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ);
      Real.exp (-C * d ^ A_d * (Real.log (H + 2) + d) ^ A_H *
          (Real.log (d * Real.log (H + 2) + 100)) ^ B)
        ≤ ‖Polynomial.aeval α R‖

private lemma exists_nonzero_int_poly_eval_zero_of_isAlgebraic' {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ∃ R : Polynomial ℤ, R ≠ 0 ∧ 1 ≤ R.natDegree ∧ Polynomial.aeval α R = 0 := by
  rcases hα with ⟨p, hp_ne, hp_eval⟩
  let D : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let q : Polynomial ℤ :=
    ∑ i ∈ p.support, C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hq_coeff : q.coeff k =
        if k ∈ p.support then (p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ) else 0 := by
      have hsum : q.coeff k =
          ∑ i ∈ p.support,
            (C ((p.coeff i).num * ((D / (p.coeff i).den : ℕ) : ℤ)) * X ^ i).coeff k :=
        map_sum (Polynomial.lcoeff ℤ k) _ _
      rw [hsum]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro h; exact absurd hk h
      · refine Finset.sum_eq_zero fun b hb => ?_
        have hne : k ≠ b := fun h => hk (h ▸ hb)
        simp [hne]
    rw [hq_coeff]
    split_ifs with hk
    · have hdvd : (p.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
      have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).pos.ne'
      have hmulD : ((D / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : (p.coeff k) = ((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ) :=
        (Rat.num_div_den (p.coeff k)).symm
      change (((p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * p.coeff k
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat]
      field_simp [hden_ne]
      rw [mul_assoc, hmulD]
    · have hp0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hp0]
  have hq_ne : q ≠ 0 := by
    intro h0
    have hCp : C (D : ℚ) * p = 0 := by rw [← hq_map, h0, Polynomial.map_zero]
    have hC_ne : C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hD_ne
    exact hp_ne ((mul_eq_zero.mp hCp).resolve_left hC_ne)
  have hq_eval : Polynomial.aeval α q = 0 := by
    have h1 : Polynomial.aeval α (q.map (Int.castRingHom ℚ)) = Polynomial.aeval α q := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    rw [← h1, hq_map, map_mul, hp_eval, mul_zero]
  refine ⟨X * q, mul_ne_zero Polynomial.X_ne_zero hq_ne, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X]
    omega
  · rw [map_mul, hq_eval, mul_zero]

/-- `HasPolyTranscendenceMeasureGenExp` implies `Transcendental ℚ α`. -/
theorem transcendental_of_hasPolyTranscendenceMeasureGenExp {α : ℂ} {A_d A_H B : ℕ}
    (h : HasPolyTranscendenceMeasureGenExp α A_d A_H B) : Transcendental ℚ α := by
  intro halg
  obtain ⟨C, _, hC⟩ := h
  obtain ⟨R, hR_ne, hR_deg, hR_eval⟩ := exists_nonzero_int_poly_eval_zero_of_isAlgebraic' halg
  have hbd := hC R hR_ne hR_deg
  rw [hR_eval, norm_zero] at hbd
  linarith [Real.exp_pos (-C * (R.natDegree : ℝ) ^ A_d *
    (Real.log ((polyNorm R : ℝ) + 2) + (R.natDegree : ℝ)) ^ A_H *
    (Real.log ((R.natDegree : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B)]

private lemma step_ratio_half_le_of_double_le' {M k : ℕ} (hM : 1 ≤ M) (hk : 2 * k ≤ M) :
    (1 / 2 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ k ≤ (M : ℝ) ^ k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hratio : ((M + 1 : ℕ) : ℝ) / (M : ℝ) = 1 + 1 / (M : ℝ) := by
    push_cast
    field_simp [hMpos.ne']
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith only [Real.exp_one_lt_d9]
    exact le_of_sq_le_sq hsq.le (by positivity)
  have hdiv_le : ((M + 1 : ℕ) : ℝ) ^ k / (M : ℝ) ^ k ≤ 2 := by
    rw [← div_pow, hratio]
    have h1 : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
      linarith only [Real.add_one_le_exp (1 / (M : ℝ))]
    have h2 : (1 + 1 / (M : ℝ)) ^ k ≤ (Real.exp (1 / (M : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    have h3 : (Real.exp (1 / (M : ℝ))) ^ k = Real.exp ((k : ℝ) / (M : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hk_le : (k : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      exact_mod_cast (by omega : k * 2 ≤ 1 * M)
    exact h2.trans ((h3.symm ▸ Real.exp_le_exp.mpr hk_le).trans hexp_half)
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ k := pow_pos hMpos k
  linarith only [(div_le_iff₀ hMpow_pos).mp hdiv_le]

private theorem scale_stepping_extract_univariate_gen
    {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {σ E M_start : ℕ} (hσ : 1 ≤ σ) (hσE : σ < E)
    {C₁ C₂ c₃ : ℝ} (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂) (hc₃ : 0 < c₃)
    (hseq : ∀ m : ℕ, M_start ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
        ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E))
    {m₀ : ℕ} (hm₀_start : M_start ≤ m₀) (hm₀_2E : 2 * E ≤ m₀) (hm₀_1 : 1 ≤ m₀) :
    let K₁ : ℝ := max 1 ((1 + Real.log 4) * (2 * C₁) + C₂)
    ∃ (N : ℕ) (R : Polynomial ℤ) (w : ℝ),
      m₀ ≤ N ∧ R ≠ 0 ∧
      (1 : ℝ) ≤ w ∧ w ≤ K₁ * (N : ℝ) ^ σ ∧
      (R.natDegree : ℝ) ≤ (K₁ * (N : ℝ) ^ σ) * w ∧
      (polyNorm R : ℝ) + 2 ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          2 * (K₁ * (N : ℝ) ^ σ) + 2) * w) ∧
      ‖Polynomial.aeval α R‖ ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (N : ℝ) ^ σ)) * w -
          (c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
  intro K₁
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left 1 _
  have hK₀_le : (1 + Real.log 4) * (2 * C₁) + C₂ ≤ K₁ := le_max_right 1 _
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  have hweight_bound : ∀ (n : ℕ) (P : Polynomial (Polynomial ℤ)),
      (degX P : ℝ) ≤ C₁ * (n : ℝ) ^ σ → (degY P : ℝ) ≤ C₁ * (n : ℝ) ^ σ →
      Real.log (bivarNorm P : ℝ) ≤ C₂ * (n : ℝ) ^ σ →
      bivarWeight P ≤ K₁ * (n : ℝ) ^ σ := by
    intro n P hx hy hlog
    unfold bivarWeight
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ σ := by positivity
    have hxy : (degX P + degY P : ℝ) ≤ 2 * C₁ * (n : ℝ) ^ σ := by linarith only [hx, hy]
    calc (1 + Real.log 4) * (degX P + degY P : ℝ) + Real.log (bivarNorm P : ℝ)
        ≤ (1 + Real.log 4) * (2 * C₁ * (n : ℝ) ^ σ) + C₂ * (n : ℝ) ^ σ :=
          add_le_add (mul_le_mul_of_nonneg_left hxy (by positivity)) hlog
      _ = ((1 + Real.log 4) * (2 * C₁) + C₂) * (n : ℝ) ^ σ := by ring
      _ ≤ K₁ * (n : ℝ) ^ σ := mul_le_mul_of_nonneg_right hK₀_le hn0
  obtain ⟨P₀, hP₀_ne, hP₀_dx, hP₀_dy, hP₀_log, hP₀_eval⟩ := hseq m₀ hm₀_start
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_1
  have hP₀_lt1 : ‖bivarEval α β P₀‖ < 1 := by
    refine hP₀_eval.trans_lt ?_
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith only [hc₃]) (pow_pos hm₀_pos E)
  have hP₀_deg : 1 ≤ degX P₀ + degY P₀ :=
    one_le_degX_add_degY_of_norm_bivarEval_lt_one hP₀_ne hP₀_lt1
  have hP₀_ev_ne : bivarEval α β P₀ ≠ 0 :=
    Round8ScaleSteppingTrdegThree.bivarEval_ne_zero_of_algIndep hind hP₀_ne
  obtain ⟨Q, e, hQ_irr, he1, hQ_deg, hQ_dvd_e, _, _, _, _, hW₀_pos, hQ_log_bd, _, _⟩ :=
    exists_irreducible_factor_pow_bound α β hP₀_ne hP₀_deg hP₀_ev_ne hP₀_lt1.le
  have hQ_ne : Q ≠ 0 := hQ_irr.ne_zero
  have hQ_ev_ne : bivarEval α β Q ≠ 0 :=
    Round8ScaleSteppingTrdegThree.bivarEval_ne_zero_of_algIndep hind hQ_ne
  have hQ_dvd : Q ∣ P₀ := (dvd_pow_self Q (by omega)).trans hQ_dvd_e
  set w := bivarSize Q
  have hw1 : (1 : ℝ) ≤ w := one_le_bivarSize_of_pos_deg hQ_ne hQ_deg
  have hW₀_le : (1 + Real.log 4) * (degX P₀ + degY P₀ : ℝ) + Real.log (bivarNorm P₀ : ℝ) ≤
      K₁ * (m₀ : ℝ) ^ σ :=
    hweight_bound m₀ P₀ hP₀_dx hP₀_dy hP₀_log
  have hw_m₀ : w ≤ K₁ * (m₀ : ℝ) ^ σ :=
    (bivarSize_le_bivarWeight_of_dvd hP₀_ne hQ_ne hQ_dvd).trans hW₀_le
  have hP₀_log_le : Real.log ‖bivarEval α β P₀‖ ≤ -c₃ * (m₀ : ℝ) ^ E := by
    have hpos : 0 < ‖bivarEval α β P₀‖ := norm_pos_iff.mpr hP₀_ev_ne
    simpa [Real.log_exp] using Real.log_le_log hpos hP₀_eval
  have hQ_log_m₀ : Real.log ‖bivarEval α β Q‖ ≤ -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w := by
    set W₀ : ℝ := (1 + Real.log 4) * (degX P₀ + degY P₀ : ℝ) + Real.log (bivarNorm P₀ : ℝ)
    have hm₀_σ_pos : 0 < K₁ * (m₀ : ℝ) ^ σ := by positivity
    have hinv : (K₁ * (m₀ : ℝ) ^ σ)⁻¹ ≤ W₀⁻¹ := inv_anti₀ hW₀_pos hW₀_le
    have hdiv_le : w / (K₁ * (m₀ : ℝ) ^ σ) ≤ w / W₀ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have hP₀_nonpos : Real.log ‖bivarEval α β P₀‖ ≤ 0 :=
      le_trans hP₀_log_le (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc₃]) (by positivity))
    have h1 : (w / W₀) * Real.log ‖bivarEval α β P₀‖ ≤
        (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E) := by
      calc (w / W₀) * Real.log ‖bivarEval α β P₀‖
          ≤ (w / (K₁ * (m₀ : ℝ) ^ σ)) * Real.log ‖bivarEval α β P₀‖ :=
            mul_le_mul_of_nonpos_right hdiv_le hP₀_nonpos
        _ ≤ (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E) :=
            mul_le_mul_of_nonneg_left hP₀_log_le (div_nonneg (by linarith only [hw1]) hm₀_σ_pos.le)
    have hpow_sub : (m₀ : ℝ) ^ E / (m₀ : ℝ) ^ σ = (m₀ : ℝ) ^ (E - σ) := by
      rw [div_eq_mul_inv, ← pow_sub₀ (m₀ : ℝ) hm₀_pos.ne' hσE.le]
    have h2 : (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E) =
        -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w := by
      calc (w / (K₁ * (m₀ : ℝ) ^ σ)) * (-c₃ * (m₀ : ℝ) ^ E)
          = -(c₃ / K₁) * ((m₀ : ℝ) ^ E / (m₀ : ℝ) ^ σ) * w := by ring
        _ = -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w := by rw [hpow_sub]
    exact hQ_log_bd.trans (h1.trans_eq h2)
  by_cases hdegY0 : degY Q = 0
  · obtain ⟨R, hQR⟩ := Polynomial.natDegree_eq_zero.mp hdegY0
    have hR_ne : R ≠ 0 := fun hz => hQ_ne (by rw [← hQR, hz, Polynomial.C_0])
    have hQR' : Q = Polynomial.C R := hQR.symm
    have hS1 : 1 ≤ K₁ * (m₀ : ℝ) ^ σ := hw1.trans hw_m₀
    have hR_deg : (R.natDegree : ℝ) ≤ (K₁ * (m₀ : ℝ) ^ σ) * w := by
      have hRx : (R.natDegree : ℝ) = (degX Q : ℝ) := by rw [hQR', degX_C]
      have hQx : (degX Q : ℝ) ≤ w := by
        unfold w bivarSize
        have : 0 ≤ Real.log (bivarNorm Q : ℝ) :=
          Real.log_nonneg (by exact_mod_cast one_le_bivarNorm_of_ne_zero hQ_ne)
        linarith [Nat.cast_nonneg (α := ℝ) (degY Q)]
      calc (R.natDegree : ℝ) = (degX Q : ℝ) := hRx
        _ ≤ w := hQx
        _ ≤ (K₁ * (m₀ : ℝ) ^ σ) * w := le_mul_of_one_le_left (by linarith only [hw1]) hS1
    have hR_norm : (polyNorm R : ℝ) + 2 ≤
        Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          2 * (K₁ * (m₀ : ℝ) ^ σ) + 2) * w) := by
      have hRb : (polyNorm R : ℝ) = (bivarNorm Q : ℝ) := by rw [hQR', bivarNorm_C]
      have hR1 : (1 : ℝ) ≤ (polyNorm R : ℝ) := by
        exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
      have hlogR : Real.log (polyNorm R : ℝ) ≤ w := by
        rw [hRb]
        unfold w bivarSize
        linarith [Nat.cast_nonneg (α := ℝ) (degX Q), Nat.cast_nonneg (α := ℝ) (degY Q)]
      have hR_exp : (polyNorm R : ℝ) ≤ Real.exp w := by
        calc (polyNorm R : ℝ) = Real.exp (Real.log (polyNorm R : ℝ)) :=
              (Real.exp_log (by linarith only [hR1])).symm
          _ ≤ Real.exp w := Real.exp_le_exp.mpr hlogR
      have h3_exp : (3 : ℝ) ≤ Real.exp (2 * w) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by positivity) (by positivity)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        exact (by norm_num : (3 : ℝ) ≤ 4).trans (h2.trans (Real.exp_le_exp.mpr (by linarith only [hw1])))
      have h3S : 0 ≤ 2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) :=
        mul_nonneg (by linarith only [hS1]) (Real.log_nonneg (by linarith only [hS1]))
      have hcoef : 3 ≤ 2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          2 * (K₁ * (m₀ : ℝ) ^ σ) + 2 := by linarith only [h3S, hS1]
      calc (polyNorm R : ℝ) + 2 ≤ 3 * (polyNorm R : ℝ) := by linarith only [hR1]
        _ ≤ Real.exp (2 * w) * Real.exp w := mul_le_mul h3_exp hR_exp (by positivity) (by positivity)
        _ = Real.exp (3 * w) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
              2 * (K₁ * (m₀ : ℝ) ^ σ) + 2) * w) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef (by linarith only [hw1]))
    have hR_eval : ‖Polynomial.aeval α R‖ ≤
        Real.exp ((2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ)) * w -
          (c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w) := by
      have hev_eq : Polynomial.aeval α R = bivarEval α β Q := by
        rw [hQR', bivarEval_C, evalIntHom_apply]
      rw [hev_eq]
      have hQ_pos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
      have hstep_le : -(c₃ / K₁) * (m₀ : ℝ) ^ (E - σ) * w ≤
          -(c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w := by
        have hcoeff : c₃ / (12 * K₁) ≤ c₃ / K₁ := by
          rw [div_le_div_iff₀ (by positivity) hK₁_pos]
          nlinarith only [hc₃, hK₁_pos]
        have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (m₀ : ℝ) ^ (E - σ) * w)
        linarith only [hmul]
      have hpos_pref : 0 ≤ (2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ)) * w := by
        have h1 : 0 ≤ 2 * (K₁ * (m₀ : ℝ) ^ σ) * Real.log (3 * (K₁ * (m₀ : ℝ) ^ σ)) :=
          mul_nonneg (by linarith only [hS1]) (Real.log_nonneg (by linarith only [hS1]))
        have hlogα : 0 ≤ Real.log (max 1 ‖α‖) := Real.log_nonneg (le_max_left 1 ‖α‖)
        have hlogβ : 0 ≤ Real.log (max 1 ‖β‖) := Real.log_nonneg (le_max_left 1 ‖β‖)
        have h2 : 0 ≤ (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (m₀ : ℝ) ^ σ) :=
          mul_nonneg (by linarith only [hlogα, hlogβ]) (by linarith only [hS1])
        exact mul_nonneg (add_nonneg h1 h2) (by linarith only [hw1])
      calc ‖bivarEval α β Q‖ = Real.exp (Real.log ‖bivarEval α β Q‖) := (Real.exp_log hQ_pos).symm
        _ ≤ Real.exp (-(c₃ / (12 * K₁)) * (m₀ : ℝ) ^ (E - σ) * w) :=
            Real.exp_le_exp.mpr (hQ_log_m₀.trans hstep_le)
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hpos_pref])
    exact ⟨m₀, R, w, le_rfl, hR_ne, hw1, hw_m₀, hR_deg, hR_norm, hR_eval⟩
  · have hdegY1 : 1 ≤ degY Q := Nat.one_le_iff_ne_zero.mpr hdegY0
    let good : ℕ → Prop := fun n =>
      m₀ ≤ n ∧ Real.log ‖bivarEval α β Q‖ ≤ -(c₃ / (6 * K₁)) * (n : ℝ) ^ (E - σ) * w
    let L_Q : ℝ := Real.log ‖bivarEval α β Q‖
    let n_bound : ℕ := max (m₀ + 1) (⌈-(6 * K₁ / c₃) * L_Q⌉₊ + 2)
    let S_good : Finset ℕ := (Finset.range n_bound).filter good
    have hm₀_good : good m₀ := by
      refine ⟨le_rfl, hQ_log_m₀.trans ?_⟩
      have hc : c₃ / (6 * K₁) ≤ c₃ / K₁ := by
        rw [div_le_div_iff₀ (by positivity) hK₁_pos]; nlinarith only [hc₃, hK₁_pos]
      have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (m₀ : ℝ) ^ (E - σ) * w)
      linarith only [hmul]
    have hm₀_mem : m₀ ∈ S_good := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by dsimp [n_bound]; omega, hm₀_good⟩
    have hS_ne : S_good.Nonempty := ⟨m₀, hm₀_mem⟩
    let M : ℕ := S_good.max' hS_ne
    have hM_good : good M := (Finset.mem_filter.mp (Finset.max'_mem S_good hS_ne)).2
    have hM_ge : m₀ ≤ M := hM_good.1
    have hnot_good_succ : ¬ good (M + 1) := by
      intro hsucc
      have hlt_bound : M + 1 < n_bound := by
        by_contra hge
        have hle_n : n_bound ≤ M + 1 := not_lt.mp hge
        have hM1_1 : 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
        have hEσ1 : 1 ≤ E - σ := by omega
        have hpow_ge : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) := by
          calc ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) := pow_le_pow_right₀ hM1_1 hEσ1
        have hceil : -(6 * K₁ / c₃) * L_Q < ((M + 1 : ℕ) : ℝ) := by
          have h1 : -(6 * K₁ / c₃) * L_Q ≤ (⌈-(6 * K₁ / c₃) * L_Q⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈-(6 * K₁ / c₃) * L_Q⌉₊ : ℝ) + 1 < (n_bound : ℝ) := by
            exact_mod_cast (by dsimp [n_bound]; omega : ⌈-(6 * K₁ / c₃) * L_Q⌉₊ + 1 < n_bound)
          have h3 : (n_bound : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hle_n
          linarith
        have hlt_LQ : -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) < L_Q := by
          have hmul := mul_lt_mul_of_pos_left hceil (by positivity : 0 < c₃ / (6 * K₁))
          have heq : (c₃ / (6 * K₁)) * (-(6 * K₁ / c₃) * L_Q) = -L_Q := by
            field_simp [hc₃.ne', hK₁_pos.ne']
          linarith
        have hpow_neg : -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w ≤
            -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) := by
          have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w :=
            hpow_ge.trans (le_mul_of_one_le_right (by positivity) hw1)
          have hc_pos : 0 ≤ c₃ / (6 * K₁) := by positivity
          nlinarith
        have hgood_eval : L_Q ≤ -(c₃ / (6 * K₁)) * ((M + 1 : ℕ) : ℝ) ^ (E - σ) * w := hsucc.2
        linarith
      have hM1_mem : M + 1 ∈ S_good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_bound, hsucc⟩
      have hle_M : M + 1 ≤ M := Finset.le_max' S_good (M + 1) hM1_mem
      omega
    let N : ℕ := M + 1
    have hN_ge_m₀ : m₀ ≤ N := by dsimp [N]; omega
    have hN_start : M_start ≤ N := hm₀_start.trans hN_ge_m₀
    have hQ_gt_succ : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w < Real.log ‖bivarEval α β Q‖ := by
      by_contra hle; exact hnot_good_succ ⟨hN_ge_m₀, not_lt.mp hle⟩
    obtain ⟨PN, hPN_ne, hPN_dx, hPN_dy, hPN_log, hPN_eval⟩ := hseq N hN_start
    obtain ⟨a, G, hPNG, hG_ne, hQ_ndvd⟩ := exists_pow_mul_not_dvd hQ_deg hPN_ne
    have hWN_le : bivarWeight PN ≤ K₁ * (N : ℝ) ^ σ :=
      hweight_bound N PN hPN_dx hPN_dy hPN_log
    have hQa_w : (a : ℝ) * w ≤ K₁ * (N : ℝ) ^ σ :=
      (mul_bivarSize_le_bivarWeight_of_pow_dvd hPN_ne hQ_ne ⟨G, hPNG⟩).trans hWN_le
    have hG_S : bivarSize G ≤ K₁ * (N : ℝ) ^ σ :=
      (bivarSize_le_bivarWeight_of_dvd hPN_ne hG_ne ⟨Q ^ a, by rw [hPNG, mul_comm]⟩).trans hWN_le
    have hw_N : w ≤ K₁ * (N : ℝ) ^ σ :=
      hw_m₀.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN_ge_m₀) σ) hK₁_pos.le)
    have hS1 : 1 ≤ K₁ * (N : ℝ) ^ σ := hw1.trans hw_N
    have ha_logQ : -(c₃ / 6) * (N : ℝ) ^ E ≤ (a : ℝ) * Real.log ‖bivarEval α β Q‖ := by
      have h1 : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * ((a : ℝ) * w) ≤
          (a : ℝ) * Real.log ‖bivarEval α β Q‖ := by
        calc -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * ((a : ℝ) * w)
            = (a : ℝ) * (-(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by ring
          _ ≤ (a : ℝ) * Real.log ‖bivarEval α β Q‖ :=
              mul_le_mul_of_nonneg_left hQ_gt_succ.le (Nat.cast_nonneg a)
      have hneg_pref : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) ≤ 0 := by
        have : 0 ≤ (c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) := by positivity
        linarith
      have h2 := mul_le_mul_of_nonpos_left hQa_w hneg_pref
      have hpow_E : (N : ℝ) ^ (E - σ) * (N : ℝ) ^ σ = (N : ℝ) ^ E := by
        rw [← pow_add, Nat.sub_add_cancel hσE.le]
      have h3 : -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ) =
          -(c₃ / 6) * (N : ℝ) ^ E := by
        calc -(c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ)
            = -(c₃ / 6) * ((N : ℝ) ^ (E - σ) * (N : ℝ) ^ σ) * (K₁ / K₁) := by ring
          _ = -(c₃ / 6) * (N : ℝ) ^ E := by rw [hpow_E, div_self hK₁_pos.ne', mul_one]
      exact (h3 ▸ h2).trans h1
    have hG_ev_ne : bivarEval α β G ≠ 0 :=
      Round8ScaleSteppingTrdegThree.bivarEval_ne_zero_of_algIndep hind hG_ne
    have hPN_ev_ne : bivarEval α β PN ≠ 0 :=
      Round8ScaleSteppingTrdegThree.bivarEval_ne_zero_of_algIndep hind hPN_ne
    have hlogG_E : Real.log ‖bivarEval α β G‖ ≤ -(5 * c₃ / 6) * (N : ℝ) ^ E := by
      have hev_prod : ‖bivarEval α β PN‖ = ‖bivarEval α β Q‖ ^ a * ‖bivarEval α β G‖ := by
        rw [hPNG, bivarEval_mul, bivarEval_pow, norm_mul, norm_pow]
      have hQ_pos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
      have hG_pos : 0 < ‖bivarEval α β G‖ := norm_pos_iff.mpr hG_ev_ne
      have hPN_pos : 0 < ‖bivarEval α β PN‖ := norm_pos_iff.mpr hPN_ev_ne
      have hlog_eq : Real.log ‖bivarEval α β PN‖ =
          (a : ℝ) * Real.log ‖bivarEval α β Q‖ + Real.log ‖bivarEval α β G‖ := by
        rw [hev_prod, Real.log_mul (pow_pos hQ_pos a).ne' hG_pos.ne', Real.log_pow]
      have hlogPN : Real.log ‖bivarEval α β PN‖ ≤ -c₃ * (N : ℝ) ^ E := by
        simpa [Real.log_exp] using Real.log_le_log hPN_pos hPN_eval
      linarith only [hlog_eq, hlogPN, ha_logQ]
    have hlogG_w : Real.log ‖bivarEval α β G‖ ≤ -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by
      have hpow_E : (N : ℝ) ^ E = (N : ℝ) ^ (E - σ) * (N : ℝ) ^ σ := by
        rw [← pow_add, Nat.sub_add_cancel hσE.le]
      have hneg : -(5 * c₃ / 6) * (N : ℝ) ^ E =
          -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) * (K₁ * (N : ℝ) ^ σ) := by
        rw [hpow_E]; field_simp [hK₁_pos.ne']
      have hnonpos : -(5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) ≤ 0 := by
        have : 0 ≤ (5 * c₃ / (6 * K₁)) * (N : ℝ) ^ (E - σ) := by positivity
        linarith only [this]
      have h1 := mul_le_mul_of_nonpos_left hw_N hnonpos
      have hc : c₃ / (12 * K₁) ≤ 5 * c₃ / (6 * K₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hc₃, hK₁_pos]
      have h2 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (N : ℝ) ^ (E - σ) * w)
      exact hlogG_E.trans ((hneg ▸ h1).trans (by linarith only [h2]))
    have hlogQ_w : Real.log ‖bivarEval α β Q‖ ≤ -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by
      have hM1 : 1 ≤ M := by omega
      have h2Eσ : 2 * (E - σ) ≤ M := by omega
      have hratio := step_ratio_half_le_of_double_le' hM1 h2Eσ
      change (1 / 2 : ℝ) * (N : ℝ) ^ (E - σ) ≤ (M : ℝ) ^ (E - σ) at hratio
      have h1 : Real.log ‖bivarEval α β Q‖ ≤ -((c₃ / (6 * K₁)) * (M : ℝ) ^ (E - σ)) * w := by
        simpa [neg_mul] using hM_good.2
      have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ c₃ / (6 * K₁))
      have h2 := mul_le_mul_of_nonneg_right (neg_le_neg hmul) (by linarith only [hw1])
      have h3 : -((c₃ / (6 * K₁)) * ((1 / 2 : ℝ) * (N : ℝ) ^ (E - σ))) * w =
          -(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w := by ring
      exact h1.trans (h2.trans_eq h3)
    have hmax_le : max ‖bivarEval α β Q‖ ‖bivarEval α β G‖ ≤
        Real.exp (-(c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
      refine max_le ?_ ?_
      · have hpos : 0 < ‖bivarEval α β Q‖ := norm_pos_iff.mpr hQ_ev_ne
        calc ‖bivarEval α β Q‖ = Real.exp (Real.log ‖bivarEval α β Q‖) := (Real.exp_log hpos).symm
          _ ≤ _ := Real.exp_le_exp.mpr hlogQ_w
      · have hpos : 0 < ‖bivarEval α β G‖ := norm_pos_iff.mpr hG_ev_ne
        calc ‖bivarEval α β G‖ = Real.exp (Real.log ‖bivarEval α β G‖) := (Real.exp_log hpos).symm
          _ ≤ _ := Real.exp_le_exp.mpr hlogG_w
    let R : Polynomial ℤ := resY Q G
    have hR_ne : R ≠ 0 := resY_ne_zero_of_irreducible_not_dvd hQ_irr hdegY1 hQ_ndvd
    have hR_deg : (R.natDegree : ℝ) ≤ (K₁ * (N : ℝ) ^ σ) * w :=
      natDegree_resY_le_mul_bivarSize hQ_ne hG_ne hG_S
    have hR_norm : (polyNorm R : ℝ) + 2 ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          2 * (K₁ * (N : ℝ) ^ σ) + 2) * w) :=
      polyNorm_resY_add_two_le_exp hQ_ne hG_ne hw1 hR_ne hS1 hw_N hG_S
    have hR_eval : ‖Polynomial.aeval α R‖ ≤
        Real.exp ((2 * (K₁ * (N : ℝ) ^ σ) * Real.log (3 * (K₁ * (N : ℝ) ^ σ)) +
          (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * (K₁ * (N : ℝ) ^ σ)) * w -
          (c₃ / (12 * K₁)) * (N : ℝ) ^ (E - σ) * w) := by
      have h1 := abs_eval_resY_le Q G (by omega : 0 < degY Q + degY G) α β
      have h2 := sylvEvalConst_le_exp hQ_ne hG_ne hw1 hS1 hw_N hG_S α β
      calc ‖Polynomial.aeval α R‖
          ≤ sylvEvalConst Q G α β * max ‖bivarEval α β Q‖ ‖bivarEval α β G‖ := h1
        _ ≤ _ := mul_le_mul h2 hmax_le (by positivity) (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact ⟨N, R, w, hN_ge_m₀, hR_ne, hw1, hw_N, hR_deg, hR_norm, hR_eval⟩

/-- **Generalized Scale-Stepping Contradiction Theorem:**
given `AlgebraicIndependent ℚ ![α, β]`, `HasPolyTranscendenceMeasureGenExp α A_d A_H B`,
`1 ≤ σ`, `2 * (A_d + A_H) * σ < E`, and a bivariate auxiliary polynomial sequence `P_m ≠ 0`
of degree and log-norm `≤ O(m ^ σ)` with `‖bivarEval α β P_m‖ ≤ exp (-c₃ * m ^ E)`,
derive `False`. -/
theorem scale_stepping_false_of_poly_measure_gen_exp
    {α β : ℂ} (hind : AlgebraicIndependent ℚ ![α, β])
    {A_d A_H B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasureGenExp α A_d A_H B)
    (hσ : 1 ≤ σ) (hA_pos : 1 ≤ A_d + A_H) (hE : 2 * (A_d + A_H) * σ < E)
    {C₁ C₂ c₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₃ : 0 < c₃) (M_start : ℕ)
    (hseq : ∀ m : ℕ, M_start ≤ m →
      ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
        (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
        Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
        ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    False := by
  obtain ⟨C_meas, hC_meas_pos, hC_meas⟩ := hmeas
  have hα : Transcendental ℚ α := hind.transcendental 0
  have hσE : σ < E := by
    have h1 : 2 * 1 * σ ≤ 2 * (A_d + A_H) * σ := by nlinarith
    omega
  let K₁ : ℝ := max 1 ((1 + Real.log 4) * (2 * C₁) + C₂)
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left 1 _
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  let c_step : ℝ := c₃ / (12 * K₁)
  have hc_step : 0 < c_step := by positivity
  let C_log : ℝ := Real.log (3 * K₁ + 1) + (σ : ℝ)
  have hC_log_ge1 : 1 ≤ C_log := by
    have h1 : Real.exp 1 ≤ 3 * K₁ + 1 := by
      have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [hlt, hK₁_ge1]
    have hlog1 : 1 ≤ Real.log (3 * K₁ + 1) := by
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h1
    have hσ0 : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg _
    dsimp only [C_log]
    linarith only [hlog1, hσ0]
  let C_H : ℝ := 2 * C_log + 4
  have hC_H_pos : 0 < C_H := by dsimp only [C_H]; linarith only [hC_log_ge1]
  let C_B : ℝ := max 0 (Real.log ((C_H + 100) * K₁ ^ 5)) + 5 * (σ : ℝ)
  have hC_B_ge1 : 1 ≤ C_B := by
    have h0 : 0 ≤ max 0 (Real.log ((C_H + 100) * K₁ ^ 5)) := le_max_left _ _
    have hσ5 : (5 : ℝ) ≤ 5 * (σ : ℝ) := by
      have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      linarith only [this]
    dsimp only [C_B]
    linarith only [h0, hσ5]
  let E_N_exp : ℕ := if A_d + A_H = 0 then 0 else (2 * (A_d + A_H) - 1) * σ
  let C_tot : ℝ := C_meas * C_B ^ B * (2 * C_H) ^ A_H * K₁ ^ (2 * (A_d + A_H))
  have hC_tot_pos : 0 < C_tot := by positivity
  let C_sylv : ℝ := 2 * C_log + (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖))
  have hlogα : 0 ≤ Real.log (max 1 ‖α‖) := Real.log_nonneg (le_max_left 1 ‖α‖)
  have hlogβ : 0 ≤ Real.log (max 1 ‖β‖) := Real.log_nonneg (le_max_left 1 ‖β‖)
  have hC_sylv_pos : 0 < C_sylv := by dsimp only [C_sylv]; linarith only [hC_log_ge1, hlogα, hlogβ]
  let K_dom : ℝ := (C_sylv * K₁ + C_tot) / c_step + 1
  have hK_dom_pos : 0 < K_dom := by positivity
  let P_log : ℕ := A_H + B + 1
  let m₀ : ℕ := max M_start (max (2 * E) (max 3
    (max (⌈K_dom⌉₊ + 1) (⌈(K_dom * (2 * ((P_log + 1 : ℕ) : ℝ)) ^ P_log) ^ 2⌉₊ + 1))))
  have hm₀_start : M_start ≤ m₀ := le_max_left _ _
  have hm₀_2E : 2 * E ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hm₀_3 : 3 ≤ m₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm₀_K : ⌈K_dom⌉₊ + 1 ≤ m₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hm₀_sq : ⌈(K_dom * (2 * ((P_log + 1 : ℕ) : ℝ)) ^ P_log) ^ 2⌉₊ + 1 ≤ m₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hm₀_1 : 1 ≤ m₀ := by omega
  obtain ⟨N, R, w, hN_m₀, hR_ne, hw1, hw_N, hR_deg, hR_norm, hR_eval⟩ :=
    scale_stepping_extract_univariate_gen hind hσ hσE hC₁ hC₂ hc₃ hseq hm₀_start hm₀_2E hm₀_1
  let S : ℝ := K₁ * (N : ℝ) ^ σ
  have hw_N' : w ≤ S := hw_N
  have hN_3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm₀_3.trans hN_m₀
  have hN_1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN_3]
  have hS1 : 1 ≤ S := hw1.trans hw_N
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have he3 : Real.exp 1 ≤ (N : ℝ) := by
      have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [hlt, hN_3]
    nth_rw 1 [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he3
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge1]
  have hlog3S_le : Real.log (3 * S) ≤ C_log * Real.log (N : ℝ) := by
    have h1 : 3 * S ≤ (3 * K₁ + 1) * (N : ℝ) ^ σ := by
      dsimp only [S]
      have : 0 ≤ (N : ℝ) ^ σ := by positivity
      linarith only [this]
    have hlog := Real.log_le_log (by linarith only [hS1] : 0 < 3 * S) h1
    conv_rhs at hlog => rw [Real.log_mul (by linarith only [hK₁_ge1]) (by positivity), Real.log_pow]
    have h2 : Real.log (3 * K₁ + 1) ≤ Real.log (3 * K₁ + 1) * Real.log (N : ℝ) :=
      le_mul_of_one_le_right (Real.log_nonneg (by linarith only [hK₁_ge1])) hlogN_ge1
    dsimp only [C_log]; linarith only [hlog, h2]
  have hsylv_exp_le : (2 * S * Real.log (3 * S) +
      (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S) ≤
      C_sylv * S * Real.log (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog3S_le (by linarith only [hS1] : 0 ≤ 2 * S)
    have h2 : (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S ≤
        (5 + Real.log (max 1 ‖α‖) + Real.log (max 1 ‖β‖)) * S * Real.log (N : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlogN_ge1
    dsimp only [C_sylv]; linarith only [h1, h2]
  have hMlog_le : (2 * S * Real.log (3 * S) + 2 * S + 2) ≤ C_H * S * Real.log (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog3S_le (by linarith only [hS1] : 0 ≤ 2 * S)
    have h2 : 2 * S + 2 ≤ 4 * S * Real.log (N : ℝ) :=
      (by linarith only [hS1] : 2 * S + 2 ≤ 4 * S).trans
        (le_mul_of_one_le_right (by linarith only [hS1]) hlogN_ge1)
    dsimp only [C_H]; linarith only [h1, h2]
  have hR_eval' : ‖Polynomial.aeval α R‖ ≤
      Real.exp ((C_sylv * S * Real.log (N : ℝ) - c_step * (N : ℝ) ^ (E - σ)) * w) := by
    refine hR_eval.trans (Real.exp_le_exp.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right hsylv_exp_le (by linarith only [hw1] : 0 ≤ w)
    dsimp only [c_step, S] at *; linarith only [h1]
  have hdom_N : K_dom * (Real.log (N : ℝ)) ^ P_log ≤ (N : ℝ) := by
    have hK_le_N : K_dom ≤ (N : ℝ) :=
      (Nat.le_ceil K_dom).trans (by exact_mod_cast (by omega : ⌈K_dom⌉₊ ≤ N))
    have hsq_le_N : (K_dom * (2 * ((P_log + 1 : ℕ) : ℝ)) ^ P_log) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(K_dom * (2 * ((P_log + 1 : ℕ) : ℝ)) ^ P_log) ^ 2⌉₊ ≤ N))
    exact log_pow_mul_le_self P_log hK_dom_pos.le hN_1 hK_le_N hsq_le_N
  have hEσ_ge : E_N_exp + 1 ≤ E - σ := by
    dsimp only [E_N_exp]
    split_ifs with hA
    · omega
    · have h1 : (2 * (A_d + A_H) - 1) * σ + σ = 2 * (A_d + A_H) * σ := by
        have hpos : 1 ≤ A_d + A_H := Nat.pos_of_ne_zero hA
        calc (2 * (A_d + A_H) - 1) * σ + σ = (2 * (A_d + A_H) - 1 + 1) * σ := by ring
          _ = 2 * (A_d + A_H) * σ := by congr 1; omega
      omega
  have hpow_Eσ : (N : ℝ) ^ E_N_exp * (N : ℝ) ≤ (N : ℝ) ^ (E - σ) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hN_1 hEσ_ge
  have hdom_strict : (C_sylv * K₁ + C_tot) * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log <
      c_step * (N : ℝ) ^ (E - σ) := by
    have hlog_pos : 0 < (Real.log (N : ℝ)) ^ P_log := pow_pos hlogN_pos P_log
    have hpow_pos : 0 < (N : ℝ) ^ E_N_exp := by positivity
    have hK_lt : (C_sylv * K₁ + C_tot) / c_step < K_dom := by dsimp only [K_dom]; linarith only
    have h1 : ((C_sylv * K₁ + C_tot) * (Real.log (N : ℝ)) ^ P_log) / c_step < (N : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hK_lt hlog_pos
      rw [div_mul_eq_mul_div] at hmul
      linarith only [hmul, hdom_N]
    have h2 : (C_sylv * K₁ + C_tot) * (Real.log (N : ℝ)) ^ P_log < c_step * (N : ℝ) := by
      linarith only [(div_lt_iff₀ hc_step).mp h1]
    calc (C_sylv * K₁ + C_tot) * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log
        = (N : ℝ) ^ E_N_exp * ((C_sylv * K₁ + C_tot) * (Real.log (N : ℝ)) ^ P_log) := by ring
      _ < (N : ℝ) ^ E_N_exp * (c_step * (N : ℝ)) := mul_lt_mul_of_pos_left h2 hpow_pos
      _ = c_step * ((N : ℝ) ^ E_N_exp * (N : ℝ)) := by ring
      _ ≤ c_step * (N : ℝ) ^ (E - σ) := mul_le_mul_of_nonneg_left hpow_Eσ hc_step.le
  have hσ_le_EN : σ ≤ E_N_exp := by
    dsimp only [E_N_exp]
    have hA0 : A_d + A_H ≠ 0 := by omega
    simp only [hA0, ↓reduceIte]
    exact Nat.le_mul_of_pos_left σ (by omega)
  have hsylv_lt : C_sylv * S * Real.log (N : ℝ) < c_step * (N : ℝ) ^ (E - σ) := by
    have hlog_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ P_log := by
      calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log (N : ℝ)) ^ P_log := pow_le_pow_right₀ hlogN_ge1 (by dsimp [P_log]; omega)
    have hpow_le : (N : ℝ) ^ σ ≤ (N : ℝ) ^ E_N_exp := pow_le_pow_right₀ hN_1 hσ_le_EN
    have h1 : C_sylv * S * Real.log (N : ℝ) = (C_sylv * K₁) * (N : ℝ) ^ σ * Real.log (N : ℝ) := by
      dsimp only [S]; ring
    have h2 : (C_sylv * K₁) * (N : ℝ) ^ σ * Real.log (N : ℝ) ≤
        (C_sylv * K₁ + C_tot) * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log := by
      have hK_le : C_sylv * K₁ ≤ C_sylv * K₁ + C_tot := by linarith only [hC_tot_pos]
      exact mul_le_mul (mul_le_mul hK_le hpow_le (by positivity) (by positivity))
        hlog_le hlogN_pos.le (by positivity)
    linarith only [h1, h2, hdom_strict]
  have hR_lt1 : ‖Polynomial.aeval α R‖ < 1 := by
    refine hR_eval'.trans_lt ?_
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith only [hsylv_lt]) (by linarith only [hw1])
  have hR_deg1 : 1 ≤ R.natDegree := one_le_natDegree_of_norm_aeval_lt_one hR_ne hR_lt1
  have hR_ev_ne : Polynomial.aeval α R ≠ 0 :=
    PiTower.PiTowerTrdegTwo.aeval_ne_zero_of_transcendental hα hR_ne
  have hR_ev_pos : 0 < ‖Polynomial.aeval α R‖ := norm_pos_iff.mpr hR_ev_ne
  have hlogR_upper : Real.log ‖Polynomial.aeval α R‖ ≤
      (C_sylv * S * Real.log (N : ℝ) - c_step * (N : ℝ) ^ (E - σ)) * w := by
    simpa [Real.log_exp] using Real.log_le_log hR_ev_pos hR_eval'
  have hmeas_R := hC_meas R hR_ne hR_deg1
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (polyNorm R : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hR_deg1
  have hH_ge1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_nonneg : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge1])
  have hlogH2_le : Real.log (H + 2) ≤ C_H * S * Real.log (N : ℝ) * w := by
    have h1 : Real.log (H + 2) ≤ (2 * S * Real.log (3 * S) + 2 * S + 2) * w := by
      dsimp only [H]; simpa [Real.log_exp] using Real.log_le_log (by positivity) hR_norm
    exact h1.trans (mul_le_mul_of_nonneg_right hMlog_le (by linarith only [hw1]))
  have hd_le_Sw : d ≤ S * w := hR_deg
  have hsum_le : Real.log (H + 2) + d ≤ 2 * C_H * S * Real.log (N : ℝ) * w := by
    have hd_le_CH : d ≤ C_H * S * Real.log (N : ℝ) * w := by
      have h1 : 1 ≤ C_H := by dsimp only [C_H]; linarith only [hC_log_ge1]
      calc d ≤ S * w := hd_le_Sw
        _ = 1 * S * 1 * w := by ring
        _ ≤ C_H * S * Real.log (N : ℝ) * w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith only [hS1])) hlogN_ge1
                zero_le_one (by positivity))
              (by linarith only [hw1])
    linarith only [hlogH2_le, hd_le_CH]
  have hlogN_le_S : Real.log (N : ℝ) ≤ (N : ℝ) ^ σ := by
    have hadd := Real.add_one_le_exp (Real.log (N : ℝ))
    rw [Real.exp_log (by linarith only [hN_1])] at hadd
    have h1 : Real.log (N : ℝ) ≤ (N : ℝ) := by linarith only [hadd]
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ σ := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ σ := pow_le_pow_right₀ hN_1 hσ
    exact h1.trans h2
  have hlog_inner_le : Real.log (d * Real.log (H + 2) + 100) ≤ C_B * Real.log (N : ℝ) := by
    have hlogH2_S3 : Real.log (H + 2) ≤ C_H * S ^ 3 := by
      calc Real.log (H + 2) ≤ C_H * S * Real.log (N : ℝ) * w := hlogH2_le
        _ ≤ C_H * S * (N : ℝ) ^ σ * S := by gcongr
        _ ≤ C_H * S * S * S := by
            have hN_S : (N : ℝ) ^ σ ≤ S := by dsimp only [S]; exact le_mul_of_one_le_left (by positivity) hK₁_ge1
            gcongr
        _ = C_H * S ^ 3 := by ring
    have hinner_le : d * Real.log (H + 2) + 100 ≤ (C_H + 100) * S ^ 5 := by
      have hd_S2 : d ≤ S ^ 2 := by
        calc d ≤ S * w := hd_le_Sw
          _ ≤ S * S := mul_le_mul_of_nonneg_left hw_N (by linarith only [hS1])
          _ = S ^ 2 := by ring
      have h100 : (100 : ℝ) ≤ 100 * S ^ 5 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hS1)
      have hmul : d * Real.log (H + 2) ≤ S ^ 2 * (C_H * S ^ 3) :=
        mul_le_mul hd_S2 hlogH2_S3 hlogH2_nonneg (by positivity)
      linarith only [hmul, h100]
    have hS5 : S ^ 5 = K₁ ^ 5 * (N : ℝ) ^ (5 * σ) := by
      dsimp only [S]; rw [mul_pow, ← pow_mul, mul_comm σ 5]
    have hlog := Real.log_le_log (by positivity : 0 < d * Real.log (H + 2) + 100) hinner_le
    rw [hS5, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hmax0 : Real.log ((C_H + 100) * K₁ ^ 5) ≤
        max 0 (Real.log ((C_H + 100) * K₁ ^ 5)) * Real.log (N : ℝ) :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hlogN_ge1)
    dsimp only [C_B]
    push_cast at hlog
    linarith only [hlog, hmax0]
  have hlogB_le : (Real.log (d * Real.log (H + 2) + 100)) ^ B ≤ C_B ^ B * (Real.log (N : ℝ)) ^ B := by
    have hlog_nonneg : 0 ≤ Real.log (d * Real.log (H + 2) + 100) :=
      Real.log_nonneg (by have := mul_nonneg (by linarith only [hd_ge1]) hlogH2_nonneg; linarith only [this])
    exact (pow_le_pow_left₀ hlog_nonneg hlog_inner_le B).trans_eq (mul_pow _ _ B)
  have hd_sum_pow_le : d ^ A_d * (Real.log (H + 2) + d) ^ A_H ≤
      (2 * C_H) ^ A_H * K₁ ^ (2 * (A_d + A_H)) * (N : ℝ) ^ E_N_exp *
        (Real.log (N : ℝ)) ^ (A_H + 1) * w := by
    have hA0 : A_d + A_H ≠ 0 := by omega
    have hEN_eq : E_N_exp = (2 * (A_d + A_H) - 1) * σ := by
      dsimp only [E_N_exp]
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hA0 h))]
    have h1 : d ^ A_d ≤ (S * w) ^ A_d :=
      pow_le_pow_left₀ (by linarith only [hd_ge1]) hd_le_Sw A_d
    have h2 : (Real.log (H + 2) + d) ^ A_H ≤ (2 * C_H * S * Real.log (N : ℝ) * w) ^ A_H :=
      pow_le_pow_left₀ (by linarith only [hlogH2_nonneg, hd_ge1]) hsum_le A_H
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hw_split : w ^ (A_d + A_H) ≤ S ^ (A_d + A_H - 1) * w := by
      have hsub : A_d + A_H = (A_d + A_H - 1) + 1 := (Nat.sub_add_cancel hA_pos).symm
      conv_lhs => rw [hsub, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hw1]) hw_N _)
        (by linarith only [hw1])
    have hS_pow : S ^ (A_d + A_H) * S ^ (A_d + A_H - 1) = S ^ (2 * (A_d + A_H) - 1) := by
      rw [← pow_add]; congr 1; omega
    have hS_exp : S ^ (2 * (A_d + A_H) - 1) =
        K₁ ^ (2 * (A_d + A_H) - 1) * (N : ℝ) ^ E_N_exp := by
      rw [hEN_eq]
      dsimp only [S]
      rw [mul_pow, ← pow_mul, mul_comm σ]
    have hK_pow : K₁ ^ (2 * (A_d + A_H) - 1) ≤ K₁ ^ (2 * (A_d + A_H)) :=
      pow_le_pow_right₀ hK₁_ge1 (Nat.sub_le _ 1)
    have hlog_add : (Real.log (N : ℝ)) ^ A_H ≤ (Real.log (N : ℝ)) ^ (A_H + 1) :=
      pow_le_pow_right₀ hlogN_ge1 (Nat.le_succ A_H)
    calc d ^ A_d * (Real.log (H + 2) + d) ^ A_H
        ≤ (S * w) ^ A_d * (2 * C_H * S * Real.log (N : ℝ) * w) ^ A_H := hprod
      _ = (2 * C_H) ^ A_H * (S ^ (A_d + A_H) * w ^ (A_d + A_H)) * (Real.log (N : ℝ)) ^ A_H := by
          simp only [mul_pow, pow_add]; ring
      _ ≤ (2 * C_H) ^ A_H * (S ^ (A_d + A_H) * (S ^ (A_d + A_H - 1) * w)) *
            (Real.log (N : ℝ)) ^ (A_H + 1) := by
          have hmul1 : S ^ (A_d + A_H) * w ^ (A_d + A_H) ≤
              S ^ (A_d + A_H) * (S ^ (A_d + A_H - 1) * w) :=
            mul_le_mul_of_nonneg_left hw_split (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmul1 (by positivity)) hlog_add
            (by positivity) (by positivity)
      _ = (2 * C_H) ^ A_H * K₁ ^ (2 * (A_d + A_H) - 1) * (N : ℝ) ^ E_N_exp *
            (Real.log (N : ℝ)) ^ (A_H + 1) * w := by
          rw [← mul_assoc (S ^ (A_d + A_H)), hS_pow, hS_exp]; ring
      _ ≤ (2 * C_H) ^ A_H * K₁ ^ (2 * (A_d + A_H)) * (N : ℝ) ^ E_N_exp *
            (Real.log (N : ℝ)) ^ (A_H + 1) * w := by
          gcongr
  have hlower_bound : -C_tot * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log * w ≤
      Real.log ‖Polynomial.aeval α R‖ := by
    have hprod_le : C_meas * d ^ A_d * (Real.log (H + 2) + d) ^ A_H *
          (Real.log (d * Real.log (H + 2) + 100)) ^ B ≤
        C_tot * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log * w := by
      have h1 : C_meas * d ^ A_d * (Real.log (H + 2) + d) ^ A_H *
            (Real.log (d * Real.log (H + 2) + 100)) ^ B =
          C_meas * (Real.log (d * Real.log (H + 2) + 100)) ^ B *
            (d ^ A_d * (Real.log (H + 2) + d) ^ A_H) := by ring
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hlogB_le hC_meas_pos.le) hd_sum_pow_le
        (by positivity) (by positivity)
      have h3 : C_meas * (C_B ^ B * (Real.log (N : ℝ)) ^ B) *
            ((2 * C_H) ^ A_H * K₁ ^ (2 * (A_d + A_H)) * (N : ℝ) ^ E_N_exp *
              (Real.log (N : ℝ)) ^ (A_H + 1) * w) =
          C_tot * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log * w := by
        dsimp only [C_tot, P_log]
        rw [show A_H + B + 1 = B + (A_H + 1) by ring, pow_add]
        ring
      exact (h1 ▸ h2).trans_eq h3
    have hlog_meas : -C_meas * d ^ A_d * (Real.log (H + 2) + d) ^ A_H *
        (Real.log (d * Real.log (H + 2) + 100)) ^ B ≤ Real.log ‖Polynomial.aeval α R‖ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hmeas_R
    linarith only [hprod_le, hlog_meas]
  have hcomb : (c_step * (N : ℝ) ^ (E - σ) - C_sylv * S * Real.log (N : ℝ)) * w ≤
      C_tot * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log * w := by
    linarith only [hlogR_upper, hlower_bound]
  have hw_pos : 0 < w := by linarith only [hw1]
  have hdiv_w : c_step * (N : ℝ) ^ (E - σ) - C_sylv * S * Real.log (N : ℝ) ≤
      C_tot * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log := by
    by_contra hlt
    have hmul := mul_lt_mul_of_pos_right (not_le.mp hlt) hw_pos
    linarith only [hmul, hcomb]
  have hpow_le : (N : ℝ) ^ σ ≤ (N : ℝ) ^ E_N_exp := pow_le_pow_right₀ hN_1 hσ_le_EN
  have hlog_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ P_log := by
    calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log (N : ℝ)) ^ P_log := pow_le_pow_right₀ hlogN_ge1 (by dsimp [P_log]; omega)
  have hsylv_le : C_sylv * S * Real.log (N : ℝ) ≤
      (C_sylv * K₁) * (N : ℝ) ^ E_N_exp * (Real.log (N : ℝ)) ^ P_log := by
    have heq : C_sylv * S * Real.log (N : ℝ) = (C_sylv * K₁) * (N : ℝ) ^ σ * Real.log (N : ℝ) := by
      dsimp only [S]; ring
    rw [heq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hlog_le
      hlogN_pos.le (by positivity)
  linarith only [hdiv_w, hsylv_le, hdom_strict]

/-- **Main `trdeg ≥ 3` Elimination Theorem for Symmetric `(A_d, A_H, B)` Measures:**
if `K : IntermediateField ℚ ℂ` contains `α` satisfying `HasPolyTranscendenceMeasureGenExp α A_d A_H B`,
satisfies `2 ≤ Algebra.trdeg ℚ K`, and admits a bivariate `P_m` auxiliary sequence
(`1 ≤ σ`, `1 ≤ A_d + A_H`, `2 * (A_d + A_H) * σ < E`), then `3 ≤ Algebra.trdeg ℚ K`. -/
theorem three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine
    (K : IntermediateField ℚ ℂ) {α : ℂ} (hαK : α ∈ K)
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K)
    {A_d A_H B σ E : ℕ} (hmeas : HasPolyTranscendenceMeasureGenExp α A_d A_H B)
    (hσ : 1 ≤ σ) (hA_pos : 1 ≤ A_d + A_H) (hE : 2 * (A_d + A_H) * σ < E)
    (hbivar : ∀ β ∈ K, AlgebraicIndependent ℚ ![α, β] →
      (∀ z ∈ K, IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) z) →
      ∃ (C₁ C₂ c₃ : ℝ) (M_start : ℕ),
        0 < C₁ ∧ 0 < C₂ ∧ 0 < c₃ ∧
        ∀ m : ℕ, M_start ≤ m →
          ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧
            (degX P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
            (degY P : ℝ) ≤ C₁ * (m : ℝ) ^ σ ∧
            Real.log (bivarNorm P : ℝ) ≤ C₂ * (m : ℝ) ^ σ ∧
            ‖bivarEval α β P‖ ≤ Real.exp (-c₃ * (m : ℝ) ^ E)) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  have hα : Transcendental ℚ α := transcendental_of_hasPolyTranscendenceMeasureGenExp hmeas
  rcases three_le_trdeg_or_exists_algIndep_bivar_basis K hαK hα htr2 with htr3 | ⟨β, hβK, hind, halg⟩
  · exact htr3
  · exfalso
    obtain ⟨C₁, C₂, c₃, M_start, hC₁, hC₂, hc₃, hseq⟩ := hbivar β hβK hind halg
    exact scale_stepping_false_of_poly_measure_gen_exp hind hmeas hσ hA_pos hE hC₁ hC₂ hc₃ M_start hseq

end GenScaleStepping

/-! ## Part 2A: Separated-Point Multiplicity Schwarz Interpolation -/

section SeparatedApproxSchwarz

/-- **General-Radius Separated-Point Approximate Multiplicity Schwarz Interpolation Bound:**
If `F : ℂ → ℂ` is entire, `Z : Finset ℂ` is nonempty (`N_pts := Z.card`), `δ`-separated
with `0 < δ ≤ 1`, contained in `‖c‖ ≤ r`, `‖iteratedDeriv t F c‖ ≤ ε` for all `c ∈ Z, t < T`,
and `‖F w‖ ≤ M_R` on `‖w‖ = M_rad * r` (`5 ≤ M_rad`), then for every `‖z₀‖ ≤ r`:
`‖F z₀‖ ≤ M_R * (2 / (M_rad - 1)) ^ (N_pts * T) + 2 * ε * N_pts * 2 ^ ((N_pts + 2) * T) * ((M_rad + 1) * r / δ) ^ ((N_pts + 2) * T)`. -/
theorem approx_schwarz_interpolation_bound_mult_sep_rad {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (Z : Finset ℂ) (hZ_ne : Z.Nonempty) {T : ℕ} (hT1 : 1 ≤ T)
    {r δ M_rad M_R ε : ℝ} (hr : 0 < r) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hδr : δ ≤ 6 * r)
    (hM_rad : 5 ≤ M_rad)
    (hZ_norm : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hZ_sep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → δ ≤ ‖a - b‖)
    (hMR : 0 ≤ M_R) (hε : 0 ≤ ε)
    (hderiv : ∀ c ∈ Z, ∀ t < T, ‖iteratedDeriv t F c‖ ≤ ε)
    (hcircle : ∀ w : ℂ, ‖w‖ = M_rad * r → ‖F w‖ ≤ M_R)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r) :
    ‖F z₀‖ ≤
      M_R * (2 / (M_rad - 1)) ^ (Z.card * T) +
        2 * ε * (Z.card : ℝ) * (2 : ℝ) ^ ((Z.card + 2) * T) *
          ((M_rad + 1) * r / δ) ^ ((Z.card + 2) * T) := by
  classical
  let G : ℂ → ℂ := fun w => F ((δ : ℂ) * w)
  have hG_diff : Differentiable ℂ G := hF.comp ((differentiable_const _).mul differentiable_id)
  let Z' : Finset ℂ := Z.image (fun c => c / (δ : ℂ))
  have hδC_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  have hinj : Function.Injective (fun c : ℂ => c / (δ : ℂ)) := by
    intro a b hab
    have hmul := congrArg (· * (δ : ℂ)) hab
    simpa [div_mul_cancel₀ _ hδC_ne] using hmul
  have hZ'_card : Z'.card = Z.card := Finset.card_image_of_injective Z hinj
  have hZ'_pos : 1 ≤ Z'.card := by rw [hZ'_card]; exact hZ_ne.card_pos
  let r' : ℝ := r / δ
  have hr'_pos : 0 < r' := div_pos hr hδ_pos
  have hMr'_ge1 : (1 : ℝ) ≤ (M_rad + 1) * r' := by
    have h6r'_ge1 : (1 : ℝ) ≤ 6 * r' := by
      have heq : 6 * r' = (6 * r) / δ := by dsimp only [r']; ring
      rw [heq]
      exact (one_le_div hδ_pos).mpr hδr
    have hle : 6 * r' ≤ (M_rad + 1) * r' :=
      mul_le_mul_of_nonneg_right (by linarith) hr'_pos.le
    exact h6r'_ge1.trans hle
  have hZ'_norm : ∀ c' ∈ Z', ‖c'‖ ≤ r' := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact div_le_div_of_nonneg_right (hZ_norm c hc) hδ_pos.le
  have hZ'_sep : ∀ a' ∈ Z', ∀ b' ∈ Z', a' ≠ b' → (1 : ℝ) ≤ ‖a' - b'‖ := by
    intro a' ha' b' hb' hab'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    have hab : a ≠ b := fun h => hab' (by rw [h])
    have hsep := hZ_sep a ha b hb hab
    have heq : a / (δ : ℂ) - b / (δ : ℂ) = (a - b) / (δ : ℂ) := by ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (one_le_div hδ_pos).mpr hsep
  have hG_deriv : ∀ c' ∈ Z', ∀ t < T, ‖iteratedDeriv t G c'‖ ≤ ε := by
    intro c' hc' t ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hcomp : iteratedDeriv t G (c / (δ : ℂ)) =
        (δ : ℂ) ^ t * iteratedDeriv t F ((δ : ℂ) * (c / (δ : ℂ))) := by
      have hfn : G = fun w => F ((δ : ℂ) * w) := rfl
      rw [hfn]
      exact congrFun (iteratedDeriv_comp_const_mul (hF.contDiff.of_le le_top) (δ : ℂ)) (c / (δ : ℂ))
    have hcancel : (δ : ℂ) * (c / (δ : ℂ)) = c := mul_div_cancel₀ c hδC_ne
    rw [hcomp, hcancel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hpow1 : δ ^ t ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
    calc δ ^ t * ‖iteratedDeriv t F c‖ ≤ 1 * ε :=
          mul_le_mul hpow1 (hderiv c hc t ht) (norm_nonneg _) zero_le_one
      _ = ε := one_mul _
  have hG_circle : ∀ w : ℂ, ‖w‖ = M_rad * r' → ‖G w‖ ≤ M_R := by
    intro w hw
    apply hcircle ((δ : ℂ) * w)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos, hw]
    dsimp only [r']
    field_simp [hδ_pos.ne']
  -- Hermite-interpolation polynomial on `Z'`
  let prodLinear : ℂ → Polynomial ℂ := fun c =>
    ∏ u ∈ Z'.erase c, (C (c - u) + X) ^ T
  let Qinv : ℂ → Polynomial ℂ := fun c =>
    ∏ u ∈ Z'.erase c, (geomInvPoly T (c - u)) ^ T
  let Pjet : ℂ → Polynomial ℂ := fun c =>
    ∑ t ∈ Finset.range T, C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t G c) * X ^ t
  let H : ℂ → ℂ := fun z =>
    ∑ c ∈ Z', (Pjet c * truncPoly T (Qinv c) * prodLinear c).eval (z - c)
  have hH_diff : Differentiable ℂ H := by
    unfold H
    refine Differentiable.fun_sum fun c _ => ?_
    exact (Pjet c * truncPoly T (Qinv c) * prodLinear c).differentiable.comp
      (differentiable_id.sub (differentiable_const c))
  have hdiv_one : ∀ c ∈ Z',
      (X : Polynomial ℂ) ^ T ∣ prodLinear c * truncPoly T (Qinv c) - 1 := by
    intro c _
    have hprod_div : (X : Polynomial ℂ) ^ T ∣ prodLinear c * Qinv c - 1 := by
      have hmul : prodLinear c * Qinv c =
          ∏ u ∈ Z'.erase c, ((C (c - u) + X) * geomInvPoly T (c - u)) ^ T := by
        unfold prodLinear Qinv
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun u _ => by rw [mul_pow]
      rw [hmul]
      have hgen : ∀ A : Finset ℂ, (∀ u ∈ A, u ≠ c) →
          (X : Polynomial ℂ) ^ T ∣
            (∏ u ∈ A, ((C (c - u) + X) * geomInvPoly T (c - u)) ^ T) - 1 := by
        intro A hA
        induction A using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat]
          have hne_ac : c - a ≠ 0 := sub_ne_zero.mpr (hA a (Finset.mem_insert_self a t)).symm
          have ha_dvd : (X : Polynomial ℂ) ^ T ∣
              ((C (c - a) + X) * geomInvPoly T (c - a)) ^ T - 1 :=
            X_pow_dvd_pow_sub_one_of_dvd (X_pow_dvd_mul_geomInvPoly_sub_one T hne_ac) T
          exact X_pow_dvd_mul_sub_one_of_dvd ha_dvd (ih fun u hu => hA u (Finset.mem_insert_of_mem hu))
      exact hgen (Z'.erase c) fun u hu => (Finset.mem_erase.mp hu).1
    have htrunc_div : (X : Polynomial ℂ) ^ T ∣ Qinv c - truncPoly T (Qinv c) :=
      X_pow_dvd_sub_truncPoly T (Qinv c)
    have hrew : prodLinear c * truncPoly T (Qinv c) - 1 =
        (prodLinear c * Qinv c - 1) - prodLinear c * (Qinv c - truncPoly T (Qinv c)) := by ring
    rw [hrew]
    exact dvd_sub hprod_div (dvd_mul_of_dvd_right htrunc_div _)
  have hvan : ∀ c₀ ∈ Z', ∀ t < T,
      iteratedDeriv t (fun z => G z - H z) c₀ = 0 := by
    intro c₀ hc₀ t ht
    obtain ⟨R₀, hR₀⟩ := hdiv_one c₀ hc₀
    have hG_an : AnalyticAt ℂ (fun w : ℂ => G (w + c₀)) 0 :=
      (hG_diff.comp (differentiable_id.add (differentiable_const _))).analyticAt 0
    obtain ⟨G_rem, hG_rem_an, hG_rem_eq⟩ := hG_an.exists_eq_sum_add_pow_mul T
    have hPjet_eval : ∀ w : ℂ,
        ∑ i ∈ Finset.range T,
          (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i (fun u : ℂ => G (u + c₀)) 0 =
        (Pjet c₀).eval w := by
      intro w
      unfold Pjet
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomp : iteratedDeriv i (fun u : ℂ => G (u + c₀)) 0 = iteratedDeriv i G c₀ := by
        simpa using congrFun (iteratedDeriv_comp_add_const i G c₀) 0
      rw [hcomp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul]
      ring
    have hother : ∀ c ∈ Z'.erase c₀,
        ∃ P_other : Polynomial ℂ, ∀ w : ℂ,
          (Pjet c * truncPoly T (Qinv c) * prodLinear c).eval (w + c₀ - c) =
            w ^ T * P_other.eval w := by
      intro c hc
      have hc₀_mem : c₀ ∈ Z'.erase c := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1.symm, hc₀⟩
      have hProd_eq : prodLinear c = (C (c - c₀) + X) ^ T *
          ∏ u ∈ (Z'.erase c).erase c₀, (C (c - u) + X) ^ T := by
        unfold prodLinear
        rw [← Finset.mul_prod_erase (Z'.erase c) (fun u => (C (c - u) + X) ^ T) hc₀_mem]
      let P_base : Polynomial ℂ :=
        Pjet c * truncPoly T (Qinv c) *
          ∏ u ∈ (Z'.erase c).erase c₀, (C (c - u) + X) ^ T
      refine ⟨P_base.comp (X + C (c₀ - c)), fun w => ?_⟩
      have hX_val : (C (c - c₀) + X).eval (w + c₀ - c) = w := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
      have hP_eval : (prodLinear c).eval (w + c₀ - c) =
          w ^ T * (∏ u ∈ (Z'.erase c).erase c₀, (C (c - u) + X) ^ T).eval (w + c₀ - c) := by
        rw [hProd_eq, Polynomial.eval_mul, Polynomial.eval_pow, hX_val]
      have hcomp_eval : (P_base.comp (X + C (c₀ - c))).eval w =
          (Pjet c).eval (w + c₀ - c) * (truncPoly T (Qinv c)).eval (w + c₀ - c) *
            (∏ u ∈ (Z'.erase c).erase c₀, (C (c - u) + X) ^ T).eval (w + c₀ - c) := by
        dsimp only [P_base]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          show w + (c₀ - c) = w + c₀ - c by ring, Polynomial.eval_mul, Polynomial.eval_mul]
      simp only [Polynomial.eval_mul, hP_eval, hcomp_eval]; ring
    choose P_other hP_other using hother
    let E_rem : ℂ → ℂ := fun w =>
      G_rem w - (Pjet c₀ * R₀).eval w -
        ∑ c ∈ Z'.erase c₀, (if h : c ∈ Z'.erase c₀ then (P_other c h).eval w else 0)
    have hE_an : AnalyticAt ℂ E_rem 0 := by
      have h1 : AnalyticAt ℂ (fun w => (Pjet c₀ * R₀).eval w) 0 :=
        (Polynomial.differentiable _).analyticAt 0
      have h2 : AnalyticAt ℂ (fun w => ∑ c ∈ Z'.erase c₀,
          if h : c ∈ Z'.erase c₀ then (P_other c h).eval w else 0) 0 := by
        refine Finset.analyticAt_fun_sum _ fun c hc => ?_
        have heq : (fun w => if h : c ∈ Z'.erase c₀ then (P_other c h).eval w else 0) =
            fun w => (P_other c hc).eval w := funext fun w => by simp [hc]
        rw [heq]
        exact (Polynomial.differentiable _).analyticAt 0
      exact (hG_rem_an.sub h1).sub h2
    have hGH_eq : ∀ w : ℂ, G (w + c₀) - H (w + c₀) = w ^ T * E_rem w := by
      intro w
      have hH_split : H (w + c₀) =
          (Pjet c₀ * truncPoly T (Qinv c₀) * prodLinear c₀).eval (w + c₀ - c₀) +
            ∑ c ∈ Z'.erase c₀, (Pjet c * truncPoly T (Qinv c) * prodLinear c).eval (w + c₀ - c) := by
        unfold H
        rw [← Finset.add_sum_erase Z' _ hc₀]
      have hc₀_term : (Pjet c₀ * truncPoly T (Qinv c₀) * prodLinear c₀).eval (w + c₀ - c₀) =
          (Pjet c₀).eval w + w ^ T * (Pjet c₀ * R₀).eval w := by
        rw [show w + c₀ - c₀ = w by ring]
        have hR₀_eval : (prodLinear c₀).eval w * (truncPoly T (Qinv c₀)).eval w =
            1 + w ^ T * R₀.eval w := by
          have h1 := congrArg (Polynomial.eval w) hR₀
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
            Polynomial.eval_pow, Polynomial.eval_X] at h1
          linear_combination h1
        simp only [Polynomial.eval_mul]
        calc (Pjet c₀).eval w * (truncPoly T (Qinv c₀)).eval w * (prodLinear c₀).eval w
            = (Pjet c₀).eval w * ((prodLinear c₀).eval w * (truncPoly T (Qinv c₀)).eval w) := by ring
          _ = (Pjet c₀).eval w * (1 + w ^ T * R₀.eval w) := by rw [hR₀_eval]
          _ = (Pjet c₀).eval w + w ^ T * ((Pjet c₀).eval w * R₀.eval w) := by ring
      have hsum_other : ∑ c ∈ Z'.erase c₀,
            (Pjet c * truncPoly T (Qinv c) * prodLinear c).eval (w + c₀ - c) =
          w ^ T * ∑ c ∈ Z'.erase c₀,
            (if h : c ∈ Z'.erase c₀ then (P_other c h).eval w else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        simp only [hc, ↓reduceDIte, hP_other c hc]
      have hGw : G (w + c₀) = (Pjet c₀).eval w + w ^ T * G_rem w := by
        have h1 := hG_rem_eq w
        rw [hPjet_eval w, smul_eq_mul] at h1
        exact h1
      rw [hGw, hH_split, hc₀_term, hsum_other]
      dsimp only [E_rem]
      ring
    have hcomp_deriv : iteratedDeriv t (fun z => G z - H z) c₀ =
        iteratedDeriv t (fun w => w ^ T * E_rem w) 0 := by
      have h1 : (fun w => G (w + c₀) - H (w + c₀)) = fun w => w ^ T * E_rem w := funext hGH_eq
      rw [← h1]
      simpa using (congrFun (iteratedDeriv_comp_add_const t (fun z => G z - H z) c₀) 0).symm
    rw [hcomp_deriv]
    have hpow_sm : ContDiffAt ℂ t (fun w : ℂ => w ^ T) 0 :=
      ((analyticAt_id.pow T).contDiffAt).of_le le_top
    have hE_sm : ContDiffAt ℂ t E_rem 0 := hE_an.contDiffAt.of_le le_top
    change iteratedDeriv t ((fun w : ℂ => w ^ T) * E_rem) 0 = 0
    rw [iteratedDeriv_mul (n := t) (x := (0 : ℂ)) hpow_sm hE_sm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjT : j < T := lt_of_le_of_lt hjt ht
    have hpoly_pow : (fun w : ℂ => w ^ T) = fun w : ℂ => (X ^ T : Polynomial ℂ).eval w := by
      funext w; simp
    rw [hpoly_pow, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval_zero,
      Polynomial.coeff_X_pow]
    simp [hjT.ne]
  let B_H : ℝ := ε * (Z'.card : ℝ) * (2 : ℝ) ^ ((Z'.card + 2) * T) *
    ((M_rad + 1) * r') ^ ((Z'.card + 2) * T)
  have hBH_nonneg : 0 ≤ B_H := by dsimp only [B_H]; positivity
  have hH_bound : ∀ w : ℂ, ‖w‖ ≤ M_rad * r' → ‖H w‖ ≤ B_H := by
    intro w hw
    unfold H
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ c ∈ Z',
        ‖(Pjet c * truncPoly T (Qinv c) * prodLinear c).eval (w - c)‖ ≤
          ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (Z'.card * T) *
            ((M_rad + 1) * r') ^ ((Z'.card + 2) * T) := by
      intro c hc
      have hc_le : ‖c‖ ≤ r' := hZ'_norm c hc
      have hz_norm : ‖w - c‖ ≤ (M_rad + 1) * r' := by
        calc ‖w - c‖ ≤ ‖w‖ + ‖c‖ := norm_sub_le _ _
          _ ≤ M_rad * r' + r' := add_le_add hw hc_le
          _ = (M_rad + 1) * r' := by ring
      have hP_bd : ‖(Pjet c).eval (w - c)‖ ≤ (T : ℝ) * ε * ((M_rad + 1) * r') ^ T := by
        unfold Pjet
        rw [Polynomial.eval_finsetSum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ t ∈ Finset.range T,
              ‖(C (((t.factorial : ℂ)⁻¹) * iteratedDeriv t G c) * X ^ t).eval (w - c)‖
            ≤ ∑ _t ∈ Finset.range T, ε * ((M_rad + 1) * r') ^ T := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_lt : t < T := Finset.mem_range.mp ht
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
              have hfac1 : (t.factorial : ℝ)⁻¹ ≤ 1 := by
                apply inv_le_one_of_one_le₀
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos t)
              have hcoef : (t.factorial : ℝ)⁻¹ * ‖iteratedDeriv t G c‖ ≤ ε :=
                (mul_le_mul hfac1 (hG_deriv c hc t ht_lt) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              have hz_pow : ‖w - c‖ ^ t ≤ ((M_rad + 1) * r') ^ T :=
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm t).trans (pow_le_pow_right₀ hMr'_ge1 ht_lt.le)
              exact mul_le_mul hcoef hz_pow (by positivity) hε
          _ = (T : ℝ) * ε * ((M_rad + 1) * r') ^ T := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hQ_bd : ‖(truncPoly T (Qinv c)).eval (w - c)‖ ≤
          (T : ℝ) * (2 : ℝ) ^ (Z'.card * T) * ((M_rad + 1) * r') ^ T := by
        have hcoeff_bd : ∀ k : ℕ, k < T → ‖(Qinv c).coeff k‖ ≤ (2 : ℝ) ^ (Z'.card * T) := by
          intro k hk
          have hdy := norm_coeff_prod_pow_dyadic (Z'.erase c) (fun u => geomInvPoly T (c - u)) T
            (fun u hu j => norm_coeff_geomInvPoly_le T
              (hZ'_sep c hc u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm) j) k
          rw [Finset.card_erase_of_mem hc] at hdy
          have hexp : (Z'.card - 1) * T + k ≤ Z'.card * T := by
            have hsub : Z'.card - 1 + 1 = Z'.card := Nat.sub_add_cancel hZ'_pos
            calc (Z'.card - 1) * T + k ≤ (Z'.card - 1) * T + T := Nat.add_le_add_left hk.le _
              _ = (Z'.card - 1 + 1) * T := by ring
              _ = Z'.card * T := by rw [hsub]
          exact hdy.trans (pow_le_pow_right₀ (by norm_num) hexp)
        unfold truncPoly
        rw [Polynomial.eval_finsetSum]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range T, ‖(C ((Qinv c).coeff k) * X ^ k).eval (w - c)‖
            ≤ ∑ _k ∈ Finset.range T, (2 : ℝ) ^ (Z'.card * T) * ((M_rad + 1) * r') ^ T := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < T := Finset.mem_range.mp hk
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                norm_mul, norm_pow]
              have hz_pow : ‖w - c‖ ^ k ≤ ((M_rad + 1) * r') ^ T :=
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm k).trans (pow_le_pow_right₀ hMr'_ge1 hk_lt.le)
              exact mul_le_mul (hcoeff_bd k hk_lt) hz_pow (by positivity) (by positivity)
          _ = (T : ℝ) * (2 : ℝ) ^ (Z'.card * T) * ((M_rad + 1) * r') ^ T := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hProd_bd : ‖(prodLinear c).eval (w - c)‖ ≤ ((M_rad + 1) * r') ^ (Z'.card * T) := by
        unfold prodLinear
        rw [Polynomial.eval_prod, norm_prod]
        have hfac : ∀ u ∈ Z'.erase c, ‖((C (c - u) + X) ^ T).eval (w - c)‖ ≤ ((M_rad + 1) * r') ^ T := by
          intro u hu
          have hu_le : ‖u‖ ≤ r' := hZ'_norm u (Finset.mem_of_mem_erase hu)
          rw [Polynomial.eval_pow, norm_pow]
          have harg : (C (c - u) + X).eval (w - c) = w - u := by
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; ring
          rw [harg]
          have hwu : ‖w - u‖ ≤ (M_rad + 1) * r' := by
            calc ‖w - u‖ ≤ ‖w‖ + ‖u‖ := norm_sub_le _ _
              _ ≤ M_rad * r' + r' := add_le_add hw hu_le
              _ = (M_rad + 1) * r' := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) hwu T
        calc ∏ u ∈ Z'.erase c, ‖((C (c - u) + X) ^ T).eval (w - c)‖
            ≤ ∏ _u ∈ Z'.erase c, ((M_rad + 1) * r') ^ T :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
          _ = (((M_rad + 1) * r') ^ T) ^ (Z'.erase c).card := by simp
          _ ≤ (((M_rad + 1) * r') ^ T) ^ Z'.card :=
              pow_le_pow_right₀ (one_le_pow₀ hMr'_ge1) Finset.card_erase_le
          _ = ((M_rad + 1) * r') ^ (Z'.card * T) := by rw [← pow_mul, mul_comm T Z'.card]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul]
      calc ‖(Pjet c).eval (w - c)‖ * ‖(truncPoly T (Qinv c)).eval (w - c)‖ * ‖(prodLinear c).eval (w - c)‖
          ≤ ((T : ℝ) * ε * ((M_rad + 1) * r') ^ T) *
              ((T : ℝ) * (2 : ℝ) ^ (Z'.card * T) * ((M_rad + 1) * r') ^ T) *
              ((M_rad + 1) * r') ^ (Z'.card * T) := by gcongr
        _ = ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (Z'.card * T) * ((M_rad + 1) * r') ^ ((Z'.card + 2) * T) := by
            rw [show (Z'.card + 2) * T = T + T + Z'.card * T by ring, pow_add, pow_add]; ring
    calc ∑ c ∈ Z', ‖(Pjet c * truncPoly T (Qinv c) * prodLinear c).eval (w - c)‖
        ≤ ∑ _c ∈ Z', ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (Z'.card * T) *
            ((M_rad + 1) * r') ^ ((Z'.card + 2) * T) :=
          Finset.sum_le_sum hterm
      _ = (Z'.card : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (Z'.card * T) *
            ((M_rad + 1) * r') ^ ((Z'.card + 2) * T)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B_H := by
          have hT2 : (T : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * T) := by
            have hT_pow : (T : ℝ) ≤ (2 : ℝ) ^ T := by
              exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2) (n := T)).le
            calc (T : ℝ) ^ 2 ≤ ((2 : ℝ) ^ T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_pow 2
              _ = (2 : ℝ) ^ (2 * T) := by rw [← pow_mul, mul_comm]
          have hpow_sum : (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (Z'.card * T) = (2 : ℝ) ^ ((Z'.card + 2) * T) := by
            rw [← pow_add]; congr 1; ring
          calc (Z'.card : ℝ) * (ε * (T : ℝ) ^ 2 * (2 : ℝ) ^ (Z'.card * T) *
                  ((M_rad + 1) * r') ^ ((Z'.card + 2) * T))
              ≤ (Z'.card : ℝ) * (ε * (2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (Z'.card * T) *
                  ((M_rad + 1) * r') ^ ((Z'.card + 2) * T)) := by gcongr
            _ = ε * (Z'.card : ℝ) * ((2 : ℝ) ^ (2 * T) * (2 : ℝ) ^ (Z'.card * T)) *
                  ((M_rad + 1) * r') ^ ((Z'.card + 2) * T) := by ring
            _ = B_H := by rw [hpow_sum]
  have hGH_circle : ∀ w : ℂ, ‖w‖ = M_rad * r' → ‖G w - H w‖ ≤ M_R + B_H := fun w hw =>
    (norm_sub_le _ _).trans (add_le_add (hG_circle w hw) (hH_bound w hw.le))
  let z₀' : ℂ := z₀ / (δ : ℂ)
  have hz₀' : ‖z₀'‖ ≤ r' := by
    dsimp only [z₀', r']
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact div_le_div_of_nonneg_right hz₀ hδ_pos.le
  have hsch := schwarz_interpolation_bound_mult (hG_diff.sub hH_diff) Z' (fun _ => T) hvan
    hr'_pos.le (by nlinarith : r' < M_rad * r') (add_nonneg hMR hBH_nonneg) hZ'_norm hz₀' hGH_circle
  have hsum_mult : ∑ _c ∈ Z', T = Z'.card * T := by simp
  have hratio : 2 * r' / (M_rad * r' - r') = 2 / (M_rad - 1) := by
    rw [show M_rad * r' - r' = (M_rad - 1) * r' by ring]
    field_simp [hr'_pos.ne']
  rw [hsum_mult, hratio] at hsch
  have hz₀'_Mr : ‖z₀'‖ ≤ M_rad * r' := hz₀'.trans (by nlinarith)
  have hfrac_le1 : 2 / (M_rad - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hpow_le1 : (2 / (M_rad - 1)) ^ (Z'.card * T) ≤ 1 :=
    pow_le_one₀ (div_nonneg (by norm_num) (by linarith)) hfrac_le1
  have hFz₀ : F z₀ = G z₀' := by
    dsimp only [G, z₀']
    rw [mul_div_cancel₀ _ hδC_ne]
  rw [hFz₀, ← hZ'_card]
  calc ‖G z₀'‖ = ‖(G z₀' - H z₀') + H z₀'‖ := by ring_nf
    _ ≤ ‖G z₀' - H z₀'‖ + ‖H z₀'‖ := norm_add_le _ _
    _ ≤ (M_R + B_H) * (2 / (M_rad - 1)) ^ (Z'.card * T) + B_H :=
        add_le_add hsch (hH_bound z₀' hz₀'_Mr)
    _ = M_R * (2 / (M_rad - 1)) ^ (Z'.card * T) +
          B_H * (2 / (M_rad - 1)) ^ (Z'.card * T) + B_H := by ring
    _ ≤ M_R * (2 / (M_rad - 1)) ^ (Z'.card * T) + B_H * 1 + B_H := by gcongr
    _ = M_R * (2 / (M_rad - 1)) ^ (Z'.card * T) +
          2 * ε * (Z'.card : ℝ) * (2 : ℝ) ^ ((Z'.card + 2) * T) *
            ((M_rad + 1) * r / δ) ^ ((Z'.card + 2) * T) := by
        dsimp only [B_H, r']; ring

/-- **Separated-Point Approximate Multiplicity Schwarz Interpolation Bound** (`M_rad = 5`). -/
theorem approx_schwarz_interpolation_bound_mult_sep {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (Z : Finset ℂ) (hZ_ne : Z.Nonempty) {T : ℕ} (hT1 : 1 ≤ T)
    {r δ M_R ε : ℝ} (hr : 0 < r) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hδr : δ ≤ 6 * r)
    (hZ_norm : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hZ_sep : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → δ ≤ ‖a - b‖)
    (hMR : 0 ≤ M_R) (hε : 0 ≤ ε)
    (hderiv : ∀ c ∈ Z, ∀ t < T, ‖iteratedDeriv t F c‖ ≤ ε)
    (hcircle : ∀ w : ℂ, ‖w‖ = 5 * r → ‖F w‖ ≤ M_R)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r) :
    ‖F z₀‖ ≤
      M_R * (1 / 2 : ℝ) ^ (Z.card * T) +
        2 * ε * (Z.card : ℝ) * (2 : ℝ) ^ ((Z.card + 2) * T) * (6 * r / δ) ^ ((Z.card + 2) * T) := by
  have h := approx_schwarz_interpolation_bound_mult_sep_rad hF Z hZ_ne hT1 hr hδ_pos hδ_le1 hδr
    (by norm_num : (5 : ℝ) ≤ 5) hZ_norm hZ_sep hMR hε hderiv hcircle hz₀
  norm_num at h ⊢
  exact h

end SeparatedApproxSchwarz

/-! ## Part 2B: `EuclideanDomain (ℤ√2)`, `sqrt2Pow` Recurrence, and `Q_* ∈ ℤ√2[X]` Extraction -/

section ZsqrtdTwoInfra

theorem two_ne_mul_self (n : ℤ) : (2 : ℤ) ≠ n * n := by
  intro h
  have hsq : n.natAbs * n.natAbs = 2 := by
    have hz : ((n.natAbs * n.natAbs : ℕ) : ℤ) = 2 := by
      calc ((n.natAbs * n.natAbs : ℕ) : ℤ) = (n.natAbs : ℤ) ^ 2 := by push_cast; ring
        _ = |n| ^ 2 := by rw [Int.abs_eq_natAbs]
        _ = n * n := by rw [sq_abs]; ring
        _ = 2 := h.symm
    exact_mod_cast hz
  rcases le_or_gt 2 n.natAbs with hge | hlt
  · have : 4 ≤ n.natAbs * n.natAbs := Nat.mul_le_mul hge hge
    omega
  · interval_cases hn : n.natAbs <;> simp_all

/-- Explicit division on `ℤ√2` rounding `x * star y / norm y`. -/
noncomputable instance instDivZsqrtdTwo : Div (ℤ√2) where
  div x y :=
    let n : ℚ := (y.norm : ℚ)
    let xy := x * star y
    ⟨round ((xy.re : ℚ) / n), round ((xy.im : ℚ) / n)⟩

noncomputable instance instModZsqrtdTwo : Mod (ℤ√2) where
  mod x y := x - y * (x / y)

private theorem zsqrtd2_div_def (x y : ℤ√2) :
    x / y = ⟨round (((x * star y).re : ℚ) / (y.norm : ℚ)),
      round (((x * star y).im : ℚ) / (y.norm : ℚ))⟩ := rfl

private theorem zsqrtd2_mod_def (x y : ℤ√2) : x % y = x - y * (x / y) := rfl

private theorem zsqrtd2_norm_mod_lt (x : ℤ√2) {y : ℤ√2} (hy : y ≠ 0) :
    (x % y).norm.natAbs < y.norm.natAbs := by
  have hy_norm_ne : y.norm ≠ 0 := (Zsqrtd.norm_eq_zero two_ne_mul_self y).not.mpr hy
  have hy_norm_q_ne : (y.norm : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy_norm_ne
  let q := x / y
  let r := x % y
  have hr_eq : r * star y = x * star y - (y.norm : ℤ√2) * q := by
    dsimp only [r, q, zsqrtd2_mod_def]
    rw [sub_mul, mul_assoc, mul_comm (x / y) (star y), ← mul_assoc y (star y),
      ← Zsqrtd.norm_eq_mul_conj]
  let xr : ℚ := ((x * star y).re : ℚ) / (y.norm : ℚ)
  let xi : ℚ := ((x * star y).im : ℚ) / (y.norm : ℚ)
  have hre : ((r * star y).re : ℚ) = (y.norm : ℚ) * (xr - (round xr : ℚ)) := by
    rw [hr_eq]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_smul, Int.cast_sub, Int.cast_mul]
    have hqre : q.re = round xr := by simp [q, zsqrtd2_div_def, xr]
    rw [hqre]
    dsimp only [xr]
    field_simp [hy_norm_q_ne]
  have him : ((r * star y).im : ℚ) = (y.norm : ℚ) * (xi - (round xi : ℚ)) := by
    rw [hr_eq]
    simp only [Zsqrtd.im_sub, Zsqrtd.im_smul, Int.cast_sub, Int.cast_mul]
    have hqim : q.im = round xi := by simp [q, zsqrtd2_div_def, xi]
    rw [hqim]
    dsimp only [xi]
    field_simp [hy_norm_q_ne]
  have hxr : |xr - (round xr : ℚ)| ≤ 1 / 2 := abs_sub_round xr
  have hxi : |xi - (round xi : ℚ)| ≤ 1 / 2 := abs_sub_round xi
  have hnorm_prod : (r * star y).norm = r.norm * y.norm := by
    rw [Zsqrtd.norm_mul]
    congr 1
    simp [Zsqrtd.norm]
  have hnorm_q : |((r * star y).norm : ℚ)| < (y.norm : ℚ) ^ 2 := by
    have heq : ((r * star y).norm : ℚ) =
        ((r * star y).re : ℚ) ^ 2 - 2 * ((r * star y).im : ℚ) ^ 2 := by
      simp [Zsqrtd.norm]; ring
    rw [heq, hre, him]
    have hfac : ((y.norm : ℚ) * (xr - (round xr : ℚ))) ^ 2 -
        2 * ((y.norm : ℚ) * (xi - (round xi : ℚ))) ^ 2 =
        (y.norm : ℚ) ^ 2 * ((xr - (round xr : ℚ)) ^ 2 - 2 * (xi - (round xi : ℚ)) ^ 2) := by
      ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq1 : (xr - (round xr : ℚ)) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq.mpr (show |xr - (round xr : ℚ)| ≤ |1 / 2| by simpa using hxr)
      linarith
    have hsq2 : (xi - (round xi : ℚ)) ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq.mpr (show |xi - (round xi : ℚ)| ≤ |1 / 2| by simpa using hxi)
      linarith
    have habs_diff : |(xr - (round xr : ℚ)) ^ 2 - 2 * (xi - (round xi : ℚ)) ^ 2| ≤ 3 / 4 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (xr - (round xr : ℚ)), sq_nonneg (xi - (round xi : ℚ))]
    have hy2_pos : 0 < (y.norm : ℚ) ^ 2 := sq_pos_of_ne_zero hy_norm_q_ne
    nlinarith
  have hnorm_z : |(r * star y).norm| < y.norm * y.norm := by
    have hmul_eq : (y.norm : ℚ) ^ 2 = ((y.norm * y.norm : ℤ) : ℚ) := by push_cast; ring
    rw [hmul_eq, ← Int.cast_abs] at hnorm_q
    exact_mod_cast hnorm_q
  rw [hnorm_prod, abs_mul] at hnorm_z
  have hy_abs_pos : 0 < |y.norm| := abs_pos.mpr hy_norm_ne
  have hy_sq : y.norm * y.norm = |y.norm| * |y.norm| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  rw [hy_sq] at hnorm_z
  have hr_lt : |r.norm| < |y.norm| := lt_of_mul_lt_mul_right hnorm_z hy_abs_pos.le
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hr_lt
  exact_mod_cast hr_lt

private theorem zsqrtd2_norm_le_mul (a : ℤ√2) {b : ℤ√2} (hb : b ≠ 0) :
    a.norm.natAbs ≤ (a * b).norm.natAbs := by
  have hb_norm_ne : b.norm ≠ 0 := (Zsqrtd.norm_eq_zero two_ne_mul_self b).not.mpr hb
  have hb1 : 1 ≤ b.norm.natAbs := Int.natAbs_pos.mpr hb_norm_ne
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ hb1

noncomputable instance instEuclideanDomainZsqrtdTwo : EuclideanDomain (ℤ√2) :=
  { (inferInstance : CommRing (ℤ√2)),
    Zsqrtd.nontrivial with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := fun a => by
      simp [zsqrtd2_div_def]
      rfl
    quotient_mul_add_remainder_eq := fun a b => by
      simp [zsqrtd2_mod_def]
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := fun a b hb => zsqrtd2_norm_mod_lt a hb
    mul_left_not_lt := fun a b hb => not_lt_of_ge (zsqrtd2_norm_le_mul a hb) }

end ZsqrtdTwoInfra

/-! ## Section 3: Embeddings, Derivative Polynomial `derivPolyZ2`, and `Q_*` Extraction -/

section ZsqrtdTwoMeasureInfra

private theorem zsqrtd2_mul_re (x y : ℤ√2) :
    (x * y).re = x.re * y.re + 2 * x.im * y.im := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  rfl

private theorem zsqrtd2_mul_im (x y : ℤ√2) :
    (x * y).im = x.re * y.im + x.im * y.re := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  rfl

/-- Positive real embedding `a + b√2 : ℤ√2 →+* ℝ`. -/
noncomputable def z2ToRealPos : ℤ√2 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    rw [zsqrtd2_mul_re, zsqrtd2_mul_im]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ((x.re * y.re + 2 * x.im * y.im : ℤ) : ℝ) + ((x.re * y.im + x.im * y.re : ℤ) : ℝ) * Real.sqrt 2
        = ((x.re : ℝ) * y.re + (x.im : ℝ) * y.im * (Real.sqrt 2 * Real.sqrt 2)) +
            ((x.re : ℝ) * y.im + (x.im : ℝ) * y.re) * Real.sqrt 2 := by
          rw [hsq]; push_cast; ring
      _ = ((x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2) * ((y.re : ℝ) + (y.im : ℝ) * Real.sqrt 2) := by ring

/-- Conjugate real embedding `a - b√2 : ℤ√2 →+* ℝ`. -/
noncomputable def z2ToRealNeg : ℤ√2 →+* ℝ where
  toFun x := (x.re : ℝ) - (x.im : ℝ) * Real.sqrt 2
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    rw [zsqrtd2_mul_re, zsqrtd2_mul_im]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ((x.re * y.re + 2 * x.im * y.im : ℤ) : ℝ) - ((x.re * y.im + x.im * y.re : ℤ) : ℝ) * Real.sqrt 2
        = ((x.re : ℝ) * y.re + (x.im : ℝ) * y.im * (Real.sqrt 2 * Real.sqrt 2)) -
            ((x.re : ℝ) * y.im + (x.im : ℝ) * y.re) * Real.sqrt 2 := by
          rw [hsq]; push_cast; ring
      _ = ((x.re : ℝ) - (x.im : ℝ) * Real.sqrt 2) * ((y.re : ℝ) - (y.im : ℝ) * Real.sqrt 2) := by ring

/-- Complex embeddings `z2ToComplexPos` and `z2ToComplexNeg`. -/
noncomputable def z2ToComplexPos : ℤ√2 →+* ℂ := Complex.ofRealHom.comp z2ToRealPos
noncomputable def z2ToComplexNeg : ℤ√2 →+* ℂ := Complex.ofRealHom.comp z2ToRealNeg

/-- Ring conjugation `a + b√2 ↦ a - b√2` on `ℤ√2`. -/
def conjZ2 : ℤ√2 →+* ℤ√2 where
  toFun := star
  map_zero' := star_zero _
  map_one' := star_one _
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add

@[simp] theorem z2ToRealPos_mk (a b : ℤ) :
    z2ToRealPos ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := rfl

@[simp] theorem z2ToRealNeg_mk (a b : ℤ) :
    z2ToRealNeg ⟨a, b⟩ = (a : ℝ) - (b : ℝ) * Real.sqrt 2 := rfl

@[simp] theorem z2ToComplexPos_apply (x : ℤ√2) : z2ToComplexPos x = (z2ToRealPos x : ℂ) := rfl
@[simp] theorem z2ToComplexNeg_apply (x : ℤ√2) : z2ToComplexNeg x = (z2ToRealNeg x : ℂ) := rfl

@[simp] theorem z2ToRealPos_intCast (n : ℤ) : z2ToRealPos (n : ℤ√2) = (n : ℝ) := by
  have hn : (n : ℤ√2) = ⟨n, 0⟩ := by ext <;> simp
  rw [hn, z2ToRealPos_mk]; simp

@[simp] theorem z2ToRealNeg_intCast (n : ℤ) : z2ToRealNeg (n : ℤ√2) = (n : ℝ) := by
  have hn : (n : ℤ√2) = ⟨n, 0⟩ := by ext <;> simp
  rw [hn, z2ToRealNeg_mk]; simp

@[simp] theorem conjZ2_mk (a b : ℤ) : conjZ2 ⟨a, b⟩ = ⟨a, -b⟩ := by
  ext <;> simp [conjZ2]

@[simp] theorem conjZ2_conjZ2 (x : ℤ√2) : conjZ2 (conjZ2 x) = x := by
  rcases x with ⟨a, b⟩; simp

@[simp] theorem conjZ2_intCast (n : ℤ) : conjZ2 (n : ℤ√2) = (n : ℤ√2) := by
  have hn : (n : ℤ√2) = ⟨n, 0⟩ := by ext <;> simp
  rw [hn]; simp

theorem conjZ2_injective : Function.Injective conjZ2 := by
  intro a b hab
  have h := congrArg conjZ2 hab
  simpa using h

@[simp] theorem z2ToRealPos_conjZ2 (x : ℤ√2) : z2ToRealPos (conjZ2 x) = z2ToRealNeg x := by
  rcases x with ⟨a, b⟩; simp [sub_eq_add_neg]

@[simp] theorem z2ToRealNeg_conjZ2 (x : ℤ√2) : z2ToRealNeg (conjZ2 x) = z2ToRealPos x := by
  rcases x with ⟨a, b⟩; simp [sub_eq_add_neg]

@[simp] theorem z2ToComplexPos_conjZ2 (x : ℤ√2) : z2ToComplexPos (conjZ2 x) = z2ToComplexNeg x := by
  simp [z2ToComplexPos, z2ToComplexNeg]

@[simp] theorem z2ToComplexNeg_conjZ2 (x : ℤ√2) : z2ToComplexNeg (conjZ2 x) = z2ToComplexPos x := by
  simp [z2ToComplexPos, z2ToComplexNeg]

theorem z2ToRealPos_mul_neg (x : ℤ√2) :
    z2ToRealPos x * z2ToRealNeg x = (x.norm : ℝ) := by
  rcases x with ⟨a, b⟩
  simp only [z2ToRealPos_mk, z2ToRealNeg_mk, Zsqrtd.norm_def, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination -((b : ℝ) ^ 2) * hsq

theorem z2ToRealPos_injective : Function.Injective z2ToRealPos := by
  intro x y hxy
  have h0 : z2ToRealPos (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rcases zxy : x - y with ⟨a, b⟩
  rw [zxy, z2ToRealPos_mk] at h0
  have hb : b = 0 := by
    by_contra hb0
    have hsqrt : Real.sqrt 2 = (((-a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
      push_cast
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
      field_simp [hbR]
      linarith only [h0]
    exact irrational_sqrt_two.ne_rat (-a / b) hsqrt
  have ha : a = 0 := by
    rw [hb, Int.cast_zero, zero_mul, add_zero] at h0
    exact Int.cast_eq_zero.mp h0
  have hdiff : x - y = 0 := by rw [zxy, ha, hb]; rfl
  exact sub_eq_zero.mp hdiff

theorem z2ToRealNeg_injective : Function.Injective z2ToRealNeg := by
  intro x y hxy
  apply conjZ2_injective
  apply z2ToRealPos_injective
  simpa [z2ToRealPos_conjZ2] using hxy

theorem z2ToComplexPos_injective : Function.Injective z2ToComplexPos :=
  Complex.ofReal_injective.comp z2ToRealPos_injective

theorem z2ToComplexNeg_injective : Function.Injective z2ToComplexNeg :=
  Complex.ofReal_injective.comp z2ToRealNeg_injective

theorem z2Norm_ne_zero {x : ℤ√2} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro hnorm
  have hprod : z2ToRealPos x * z2ToRealNeg x = 0 := by
    rw [z2ToRealPos_mul_neg, hnorm, Int.cast_zero]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hx (z2ToRealPos_injective (by simpa using h1))
  · exact hx (z2ToRealNeg_injective (by simpa using h2))

theorem one_le_norm_z2ToComplex_mul {x : ℤ√2} (hx : x ≠ 0) :
    (1 : ℝ) ≤ ‖z2ToComplexPos x‖ * ‖z2ToComplexNeg x‖ := by
  rw [z2ToComplexPos_apply, z2ToComplexNeg_apply, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, z2ToRealPos_mul_neg]
  exact_mod_cast Int.one_le_abs (z2Norm_ne_zero hx)

private theorem z2_isUnit_of_mul_eq_one {x y : ℤ√2} (h : x * y = 1) : IsUnit x :=
  isUnit_iff_exists_inv.mpr ⟨y, h⟩

theorem isUnit_iff_natAbs_norm_eq_one (x : ℤ√2) : IsUnit x ↔ x.norm.natAbs = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hn : u.norm * v.norm = 1 := by
      rw [← Zsqrtd.norm_mul, huv]; simp [Zsqrtd.norm_def]
    have hnat : u.norm.natAbs * v.norm.natAbs = 1 := by
      rw [← Int.natAbs_mul, hn]; rfl
    exact Nat.eq_one_of_mul_eq_one_right hnat
  · intro hn
    have h1 : x.norm = 1 ∨ x.norm = -1 := Int.natAbs_eq_iff.mp hn
    have hmul : x * star x = (x.norm : ℤ√2) := (Zsqrtd.norm_eq_mul_conj x).symm
    rcases h1 with hpos | hneg
    · exact z2_isUnit_of_mul_eq_one (by rw [hmul, hpos, Int.cast_one])
    · exact z2_isUnit_of_mul_eq_one (by rw [mul_neg, hmul, hneg, Int.cast_neg, Int.cast_one, neg_neg])

/-- Maximum of the two Archimedean embeddings on `ℤ√2`. -/
noncomputable def z2Abs (x : ℤ√2) : ℝ := max |z2ToRealPos x| |z2ToRealNeg x|

theorem z2Abs_nonneg (x : ℤ√2) : 0 ≤ z2Abs x := le_max_of_le_left (abs_nonneg _)

@[simp] theorem z2Abs_zero : z2Abs 0 = 0 := by simp [z2Abs]

@[simp] theorem z2Abs_intCast (n : ℤ) : z2Abs (n : ℤ√2) = |(n : ℝ)| := by
  simp [z2Abs]

@[simp] theorem z2Abs_conj (x : ℤ√2) : z2Abs (conjZ2 x) = z2Abs x := by
  simpa [z2Abs] using max_comm |z2ToRealNeg x| |z2ToRealPos x|

theorem z2Abs_add (x y : ℤ√2) : z2Abs (x + y) ≤ z2Abs x + z2Abs y := by
  apply max_le
  · rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem z2Abs_mul (x y : ℤ√2) : z2Abs (x * y) ≤ z2Abs x * z2Abs y := by
  apply max_le
  · rw [map_mul, abs_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) (z2Abs_nonneg _)
  · rw [map_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (z2Abs_nonneg _)

theorem z2Abs_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ√2) :
    z2Abs (∑ x ∈ s, f x) ≤ ∑ x ∈ s, z2Abs (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (z2Abs_add _ _).trans (add_le_add le_rfl ih)

theorem norm_z2ToComplexPos_le_z2Abs (x : ℤ√2) : ‖z2ToComplexPos x‖ ≤ z2Abs x := by
  rw [z2ToComplexPos_apply, Complex.norm_real, Real.norm_eq_abs]
  exact le_max_left _ _

theorem norm_z2ToComplexNeg_le_z2Abs (x : ℤ√2) : ‖z2ToComplexNeg x‖ ≤ z2Abs x := by
  rw [z2ToComplexNeg_apply, Complex.norm_real, Real.norm_eq_abs]
  exact le_max_right _ _

theorem z2Abs_mk_le (a b : ℤ) : z2Abs ⟨a, b⟩ ≤ |(a : ℝ)| + 2 * |(b : ℝ)| := by
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by norm_num
  apply max_le
  · rw [z2ToRealPos_mk]
    calc |(a : ℝ) + (b : ℝ) * Real.sqrt 2|
        ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| := abs_add_le _ _
      _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ |(a : ℝ)| + |(b : ℝ)| * 2 := by gcongr
      _ = |(a : ℝ)| + 2 * |(b : ℝ)| := by ring
  · rw [z2ToRealNeg_mk]
    calc |(a : ℝ) - (b : ℝ) * Real.sqrt 2|
        ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| := abs_sub _ _
      _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ |(a : ℝ)| + |(b : ℝ)| * 2 := by gcongr
      _ = |(a : ℝ)| + 2 * |(b : ℝ)| := by ring

/-- Fundamental unit `1 + √2 ∈ ℤ√2` and its inverse `-1 + √2`. -/
def z2Eps : ℤ√2 := ⟨1, 1⟩
def z2EpsInv : ℤ√2 := ⟨-1, 1⟩

theorem isUnit_z2Eps : IsUnit z2Eps :=
  z2_isUnit_of_mul_eq_one (y := z2EpsInv) (by ext <;> simp [z2Eps, z2EpsInv])

theorem isUnit_z2EpsInv : IsUnit z2EpsInv :=
  z2_isUnit_of_mul_eq_one (y := z2Eps) (by ext <;> simp [z2Eps, z2EpsInv])

theorem two_lt_z2ToRealPos_z2Eps : (2 : ℝ) < z2ToRealPos z2Eps := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [z2Eps, z2ToRealPos_mk, Int.cast_one, one_mul]
  linarith

theorem z2ToRealPos_z2Eps_lt_three : z2ToRealPos z2Eps < 3 := by
  have h2 : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  simp only [z2Eps, z2ToRealPos_mk, Int.cast_one, one_mul]
  linarith

theorem exists_unit_mul_abs_pos_in_one_three {c : ℤ√2} (hc : c ≠ 0) :
    ∃ u : ℤ√2, IsUnit u ∧ 1 ≤ |z2ToRealPos (u * c)| ∧ |z2ToRealPos (u * c)| < 3 := by
  set r : ℝ := |z2ToRealPos c|
  set e : ℝ := z2ToRealPos z2Eps
  have hr_pos : 0 < r := abs_pos.mpr (fun h => hc (z2ToRealPos_injective (by simpa using h)))
  have he_gt2 : 2 < e := two_lt_z2ToRealPos_z2Eps
  have he_lt3 : e < 3 := z2ToRealPos_z2Eps_lt_three
  have he_gt1 : 1 < e := by linarith
  have he_pos : 0 < e := by linarith
  have he_inv : z2ToRealPos z2EpsInv = e⁻¹ := by
    have hmul : z2ToRealPos z2EpsInv * e = 1 := by
      rw [← map_mul, show z2EpsInv * z2Eps = 1 by ext <;> simp [z2Eps, z2EpsInv], map_one]
    exact eq_inv_of_mul_eq_one_left hmul
  classical
  by_cases hr1 : 1 ≤ r
  · have hex : ∃ n : ℕ, r < e ^ (n + 1) := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / e) he_gt1
      refine ⟨m, ?_⟩
      rw [pow_succ]
      exact (div_lt_iff₀ he_pos).mp hm
    let n : ℕ := Nat.find hex
    have hn_lt : r < e ^ (n + 1) := Nat.find_spec hex
    have hn_ge : e ^ n ≤ r := by
      by_cases hn0 : n = 0
      · rw [hn0, pow_zero]; exact hr1
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hm_lt_n : m < Nat.find hex := by change m < n; omega
        rw [hm_eq]
        exact not_lt.mp (Nat.find_min hex hm_lt_n)
    refine ⟨z2EpsInv ^ n, isUnit_z2EpsInv.pow n, ?_, ?_⟩
    · rw [map_mul, abs_mul, map_pow, he_inv, abs_pow, abs_inv, abs_of_pos he_pos,
        inv_pow, inv_mul_eq_div]
      exact (one_le_div (pow_pos he_pos n)).mpr hn_ge
    · rw [map_mul, abs_mul, map_pow, he_inv, abs_pow, abs_inv, abs_of_pos he_pos,
        inv_pow, inv_mul_eq_div]
      have hlt_e : r / e ^ n < e := by
        rw [div_lt_iff₀ (pow_pos he_pos n)]
        simpa [pow_succ'] using hn_lt
      exact hlt_e.trans he_lt3
  · have hr_lt1 : r < 1 := not_le.mp hr1
    have hex : ∃ n : ℕ, 1 ≤ r * e ^ n := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / r) he_gt1
      refine ⟨m, ?_⟩
      have hm1 : 1 < r * e ^ m := by rwa [div_lt_iff₀' hr_pos] at hm
      exact hm1.le
    let n : ℕ := Nat.find hex
    have hn_ge : 1 ≤ r * e ^ n := Nat.find_spec hex
    have hn_pos : n ≠ 0 := by
      intro hn0
      have h1' : 1 ≤ r * e ^ 0 := hn0 ▸ hn_ge
      simp at h1'
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos
    have hm_lt_n : m < Nat.find hex := by change m < n; omega
    have hm_lt : r * e ^ m < 1 := not_le.mp (Nat.find_min hex hm_lt_n)
    refine ⟨z2Eps ^ n, isUnit_z2Eps.pow n, ?_, ?_⟩
    · rw [map_mul, abs_mul, map_pow, abs_pow, abs_of_pos he_pos]
      linarith only [hn_ge]
    · rw [map_mul, abs_mul, map_pow, abs_pow, abs_of_pos he_pos, hm_eq, pow_succ]
      calc e ^ m * e * r = (r * e ^ m) * e := by ring
        _ < 1 * e := mul_lt_mul_of_pos_right hm_lt he_pos
        _ < 3 := by linarith

/-- Auxiliary exponential sum `F(z) = ∑_{k,l} (∑_j c_{k,l,j} α₀^j) exp((k + l√2) log 2 * z)`. -/
noncomputable def auxFn (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (α₀ : ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin K, ∑ l : Fin L,
    (∑ j : Fin d, (c k l j : ℂ) * α₀ ^ (j : ℕ)) *
      Complex.exp (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * z)

/-- Exact `ℤ√2[X]` polynomial encoding `iteratedDeriv t (auxFn K L d c α₀) (r + s√2) / (log 2)^t`. -/
noncomputable def derivPolyZ2 (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ)
    (r s t : ℕ) : Polynomial (ℤ√2) :=
  ∑ k : Fin K, ∑ l : Fin L, ∑ j : Fin d,
    Polynomial.C (((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
      ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s) * (c k l j : ℤ√2))) *
    Polynomial.X ^ ((k : ℕ) * s + (l : ℕ) * r + (j : ℕ))

theorem natDegree_derivPolyZ2_le (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) :
    (derivPolyZ2 K L d c r s t).natDegree ≤ K * s + L * r + d := by
  dsimp only [derivPolyZ2]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun l _ => ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hk : (k : ℕ) ≤ K := k.isLt.le
  have hl : (l : ℕ) ≤ L := l.isLt.le
  have hj : (j : ℕ) ≤ d := j.isLt.le
  nlinarith

theorem z2Abs_coeff_derivPolyZ2_le (K L d : ℕ) (B : ℕ)
    (c : Fin K → Fin L → Fin d → ℤ) (hc : ∀ k l j, |(c k l j : ℝ)| ≤ (B : ℝ))
    (r s t i : ℕ) :
    z2Abs ((derivPolyZ2 K L d c r s t).coeff i) ≤
      (K : ℝ) * (L : ℝ) * (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ t *
        (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) := by
  dsimp only [derivPolyZ2]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hsum_k : ∀ k : Fin K,
      z2Abs (∑ l : Fin L, ∑ j : Fin d,
        if i = (k : ℕ) * s + (l : ℕ) * r + (j : ℕ) then
          ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
            ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s) * (c k l j : ℤ√2))
        else 0) ≤
      (L : ℝ) * (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ t * (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) := by
    intro k
    have hsum_l : ∀ l : Fin L,
        z2Abs (∑ j : Fin d,
          if i = (k : ℕ) * s + (l : ℕ) * r + (j : ℕ) then
            ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
              ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s) * (c k l j : ℤ√2))
          else 0) ≤
        (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ t * (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) := by
      intro l
      have hterm : ∀ j : Fin d,
          z2Abs (if i = (k : ℕ) * s + (l : ℕ) * r + (j : ℕ) then
            ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
              ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s) * (c k l j : ℤ√2))
          else 0) ≤
          ((K : ℝ) + 2 * (L : ℝ)) ^ t * (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) := by
        intro j
        split_ifs
        · have hkl : z2Abs (⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ≤ (K : ℝ) + 2 * (L : ℝ) := by
            refine (z2Abs_mk_le _ _).trans ?_
            have hk1 : |((k : ℤ) : ℝ)| ≤ (K : ℝ) := by
              rw [abs_of_nonneg (by positivity)]; exact_mod_cast k.isLt.le
            have hl1 : |((l : ℤ) : ℝ)| ≤ (L : ℝ) := by
              rw [abs_of_nonneg (by positivity)]; exact_mod_cast l.isLt.le
            linarith only [hk1, hl1]
          have hpow1 : z2Abs ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ t := by
            have hzpow : ∀ m : ℕ, z2Abs ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ m) ≤
                (z2Abs (⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2)) ^ m := by
              intro m; induction m with
              | zero => simp [z2Abs]
              | succ m ih =>
                rw [pow_succ', pow_succ']
                exact (z2Abs_mul _ _).trans (mul_le_mul_of_nonneg_left ih (z2Abs_nonneg _))
            exact (hzpow t).trans (pow_le_pow_left₀ (z2Abs_nonneg _) hkl t)
          have hpow2 : z2Abs ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s)) ≤
              (2 : ℝ) ^ (K * r + 2 * L * s) := by
            rw [show (2 : ℤ√2) = ((2 : ℤ) : ℤ√2) by norm_num, ← Int.cast_pow, z2Abs_intCast]
            rw [Int.cast_pow, Int.cast_ofNat, abs_of_nonneg (by positivity)]
            exact pow_le_pow_right₀ (by norm_num) (by
              have hk : (k : ℕ) ≤ K := k.isLt.le
              have hl : (l : ℕ) ≤ L := l.isLt.le
              nlinarith)
          have hhc : z2Abs (c k l j : ℤ√2) ≤ (B : ℝ) := by
            rw [z2Abs_intCast]; exact hc k l j
          calc z2Abs (((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
                ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s) * (c k l j : ℤ√2)))
              ≤ z2Abs ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
                  (z2Abs ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s)) * z2Abs (c k l j : ℤ√2)) :=
                (z2Abs_mul _ _).trans (mul_le_mul_of_nonneg_left (z2Abs_mul _ _) (z2Abs_nonneg _))
            _ ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ t * ((2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ)) := by
                refine mul_le_mul hpow1 (mul_le_mul hpow2 hhc (z2Abs_nonneg _) (by positivity))
                  (mul_nonneg (z2Abs_nonneg _) (z2Abs_nonneg _)) (by positivity)
            _ = _ := by ring
        · simp only [z2Abs_zero]; positivity
      calc z2Abs (∑ j : Fin d, _) ≤ ∑ j : Fin d, z2Abs _ := z2Abs_finset_sum _ _
        _ ≤ ∑ _j : Fin d, ((K : ℝ) + 2 * (L : ℝ)) ^ t * (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) :=
          Finset.sum_le_sum (fun j _ => hterm j)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    calc z2Abs (∑ l : Fin L, _) ≤ ∑ l : Fin L, z2Abs _ := z2Abs_finset_sum _ _
      _ ≤ ∑ _l : Fin L, (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ t * (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) :=
        Finset.sum_le_sum (fun l _ => hsum_l l)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc z2Abs (∑ k : Fin K, _) ≤ ∑ k : Fin K, z2Abs _ := z2Abs_finset_sum _ _
    _ ≤ ∑ _k : Fin K, (L : ℝ) * (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ t *
        (2 : ℝ) ^ (K * r + 2 * L * s) * (B : ℝ) :=
      Finset.sum_le_sum (fun k _ => hsum_k k)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem iteratedDeriv_auxFn_grid (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ)
    (r s t : ℕ) :
    iteratedDeriv t (auxFn K L d c (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ))
      ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) =
      ((Real.log 2 : ℂ) ^ t) *
        ((derivPolyZ2 K L d c r s t).map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let term : Fin K → Fin L → ℂ → ℂ := fun k l z =>
    (∑ j : Fin d, (c k l j : ℂ) * α₀ ^ (j : ℕ)) *
      Complex.exp (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * z)
  have haux_eq : auxFn K L d c α₀ = fun z => ∑ k : Fin K, ∑ l : Fin L, term k l z := by
    ext z; rfl
  have hdiff_term : ∀ k : Fin K, ∀ l : Fin L, ContDiff ℂ ⊤ (term k l) := fun k l =>
    contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hdiff_k : ∀ k : Fin K, ContDiff ℂ ⊤ (fun z => ∑ l : Fin L, term k l z) := fun k =>
    ContDiff.sum (fun l _ => hdiff_term k l)
  have hfun1 : (fun z => ∑ k : Fin K, ∑ l : Fin L, term k l z) =
      ∑ k : Fin K, fun z => ∑ l : Fin L, term k l z := by
    ext z; simp
  have hfun2 : ∀ k : Fin K, (fun z => ∑ l : Fin L, term k l z) = ∑ l : Fin L, term k l := by
    intro k; ext z; simp
  rw [haux_eq, hfun1]
  have hsum1 : iteratedDeriv t (∑ k : Fin K, fun z => ∑ l : Fin L, term k l z)
      ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) =
      ∑ k : Fin K, iteratedDeriv t (fun z => ∑ l : Fin L, term k l z)
        ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) :=
    iteratedDeriv_sum (fun k _ => ((hdiff_k k).of_le le_top).contDiffAt)
  rw [hsum1]
  have hsum2 : ∀ k : Fin K,
      iteratedDeriv t (fun z => ∑ l : Fin L, term k l z)
        ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) =
      ∑ l : Fin L, iteratedDeriv t (term k l) ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) := by
    intro k
    rw [hfun2 k]
    exact iteratedDeriv_sum (fun l _ => ((hdiff_term k l).of_le le_top).contDiffAt)
  simp_rw [hsum2]
  have hterm_deriv : ∀ (k : Fin K) (l : Fin L),
      iteratedDeriv t (term k l) ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) =
      (Real.log 2 : ℂ) ^ t *
        ∑ j : Fin d, z2ToComplexPos (((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) *
          ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s) * (c k l j : ℤ√2))) *
          α₀ ^ ((k : ℕ) * s + (l : ℕ) * r + (j : ℕ)) := by
    intro k l
    let ω : ℂ := ((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ)
    let coeff : ℂ := ∑ j : Fin d, (c k l j : ℂ) * α₀ ^ (j : ℕ)
    have hcomp : term k l = fun z => coeff * Complex.exp (ω * z) := rfl
    have hdiff_exp : ContDiffAt ℂ t (fun z : ℂ => Complex.exp (ω * z))
        ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) :=
      ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).contDiffAt
    rw [hcomp, iteratedDeriv_const_mul coeff hdiff_exp]
    have hexp_deriv : iteratedDeriv t (fun z : ℂ => Complex.exp (ω * z))
        ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) =
        ω ^ t * Complex.exp (ω * ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ))) := by
      simp [iteratedDeriv_cexp_const_mul]
    rw [hexp_deriv]
    have hω_pow : ω ^ t = (Real.log 2 : ℂ) ^ t * z2ToComplexPos ((⟨(k : ℤ), (l : ℤ)⟩ : ℤ√2) ^ t) := by
      dsimp only [ω]
      rw [mul_pow, map_pow, z2ToComplexPos_apply, z2ToRealPos_mk]
      push_cast
      ring
    have hexp_grid : Complex.exp (ω * ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ))) =
        z2ToComplexPos ((2 : ℤ√2) ^ ((k : ℕ) * r + 2 * (l : ℕ) * s)) *
          α₀ ^ ((k : ℕ) * s + (l : ℕ) * r) := by
      have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hlin : ω * ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ)) =
          (((k : ℕ) * r + 2 * (l : ℕ) * s : ℕ) : ℂ) * (Real.log 2 : ℂ) +
            (((k : ℕ) * s + (l : ℕ) * r : ℕ) : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.log 2 : ℂ)) := by
        dsimp only [ω]
        push_cast
        linear_combination ((l : ℂ) * (s : ℂ) * (Real.log 2 : ℂ)) * hsqrt2
      rw [hlin, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
      have hexp_log2 : Complex.exp (Real.log 2 : ℂ) = (2 : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
        norm_num
      have hexp_α₀ : Complex.exp ((Real.sqrt 2 : ℂ) * (Real.log 2 : ℂ)) = α₀ := by
        dsimp only [α₀]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (Real.sqrt 2),
          ← Real.rpow_def_of_pos (by norm_num)]
      rw [hexp_log2, hexp_α₀]
      congr 1
      rw [map_pow, z2ToComplexPos_apply, show (2 : ℤ√2) = ((2 : ℤ) : ℤ√2) by norm_num,
        z2ToRealPos_intCast]
      norm_num
    rw [hω_pow, hexp_grid]
    dsimp only [coeff]
    simp_rw [Finset.mul_sum, Finset.sum_mul, map_mul, pow_add]
    congr 1
    ext j
    simp only [z2ToComplexPos_apply, map_intCast]
    ring
  simp_rw [hterm_deriv]
  simp_rw [← Finset.mul_sum]
  congr 1
  dsimp only [derivPolyZ2]
  rw [← Polynomial.coe_aeval_eq_eval, Polynomial.map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul]
  rfl

private theorem int_finset_gcd_eq_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    ∃ a : ℕ → ℤ, ∑ i ∈ s, a i * f i = ((s.gcd (fun i => (f i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a, ha⟩ := ih
    let g : ℕ := s.gcd (fun i => (f i).natAbs)
    have hbez := Int.gcd_eq_gcd_ab (f x) (g : ℤ)
    have hgcd_nat : Int.gcd (f x) (g : ℤ) = Nat.gcd (f x).natAbs g := by
      simp [Int.gcd]
    rw [hgcd_nat] at hbez
    let a' : ℕ → ℤ := fun i => if i = x then Int.gcdA (f x) (g : ℤ) else Int.gcdB (f x) (g : ℤ) * a i
    refine ⟨a', ?_⟩
    rw [Finset.sum_insert hx]
    have hgcd_ins : ((insert x s).gcd (fun i => (f i).natAbs) : ℕ) = Nat.gcd (f x).natAbs g := by
      rw [Finset.gcd_insert]; rfl
    rw [hgcd_ins]
    have hx_val : a' x = Int.gcdA (f x) (g : ℤ) := by simp [a']
    have hs_val : ∑ i ∈ s, a' i * f i = Int.gcdB (f x) (g : ℤ) * ∑ i ∈ s, a i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ x := fun h => hx (h ▸ hi)
      simp [a', hne, mul_assoc]
    rw [hx_val, hs_val, ha]
    change Int.gcdA (f x) (g : ℤ) * f x + Int.gcdB (f x) (g : ℤ) * (g : ℤ) =
      ((Nat.gcd (f x).natAbs g : ℕ) : ℤ)
    linarith only [hbez]

private theorem z2_C_dvd_coeff_of_dvd {r : ℤ√2} {p : Polynomial (ℤ√2)}
    (h : Polynomial.C r ∣ p) (i : ℕ) : r ∣ p.coeff i := by
  rcases h with ⟨g, rfl⟩
  rw [Polynomial.coeff_C_mul]
  exact dvd_mul_right _ _

private theorem int_C_dvd_of_dvd_coeff {r : ℤ} {p : ℤ[X]}
    (h : ∀ i, r ∣ p.coeff i) : Polynomial.C r ∣ p := by
  refine ⟨∑ i ∈ p.support, Polynomial.C (p.coeff i / r) * Polynomial.X ^ i, ?_⟩
  rw [Polynomial.ext_iff]
  intro i
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rcases h i with ⟨q, hq⟩
      by_cases hr0 : r = 0
      · simp [hr0, hq]
      · rw [hq, Int.mul_ediv_cancel_left _ hr0]
    · intro j _ hji; simp [hji.symm]
    · intro hni; exact False.elim (hni hi)
  · rw [Finset.sum_eq_zero, mul_zero, Polynomial.notMem_support_iff.mp hi]
    intro j hj
    have hne : i ≠ j := fun h' => hi (h' ▸ hj)
    simp [hne]

theorem z2_prim_of_int_prim (Q : ℤ[X]) (hQ : Q.IsPrimitive) :
    (Q.map (Int.castRingHom (ℤ√2))).IsPrimitive := by
  intro r hr
  obtain ⟨a, ha⟩ := int_finset_gcd_eq_sum Q.support (fun i => Q.coeff i)
  set g : ℕ := Q.support.gcd (fun i => (Q.coeff i).natAbs)
  have hg_dvd : Polynomial.C (g : ℤ) ∣ Q := by
    refine int_C_dvd_of_dvd_coeff (fun i => ?_)
    by_cases hi : i ∈ Q.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hi)
    · rw [Polynomial.notMem_support_iff.mp hi]; exact dvd_zero _
  have hg_unit : IsUnit (g : ℤ) := hQ (g : ℤ) hg_dvd
  have hg_eq1 : (g : ℤ) = 1 := by
    rcases Int.isUnit_eq_one_or hg_unit with h1 | hneg
    · exact h1
    · omega
  have ha1 : ∑ i ∈ Q.support, a i * Q.coeff i = 1 := by
    change ∑ i ∈ Q.support, a i * Q.coeff i = (g : ℤ) at ha
    rwa [hg_eq1] at ha
  have hr_coeff : ∀ i, r ∣ ((Q.coeff i : ℤ) : ℤ√2) := fun i => by
    have h := z2_C_dvd_coeff_of_dvd hr i
    simpa using h
  have hr_one : r ∣ (1 : ℤ√2) := by
    have hsum : (∑ i ∈ Q.support, (a i : ℤ√2) * ((Q.coeff i : ℤ) : ℤ√2)) = 1 := by
      exact_mod_cast ha1
    rw [← hsum]
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (hr_coeff i) _)
  exact isUnit_of_dvd_one hr_one

theorem z2_irreducible_prime {pr : ℤ√2} (hpr : Irreducible pr) : Prime pr := by
  refine ⟨hpr.ne_zero, hpr.not_isUnit, fun a b hab => ?_⟩
  by_cases ha : pr ∣ a
  · exact Or.inl ha
  · right
    let g := EuclideanDomain.gcd pr a
    have hgpr : g ∣ pr := EuclideanDomain.gcd_dvd_left pr a
    have hga : g ∣ a := EuclideanDomain.gcd_dvd_right pr a
    have hg_unit : IsUnit g := by
      rcases hpr.dvd_iff.mp hgpr with hu | hassoc
      · exact hu
      · exfalso; exact ha (hassoc.dvd.trans hga)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab pr a
    have hdiv_gb : pr ∣ g * b := by
      have hmul : g * b = pr * (EuclideanDomain.gcdA pr a * b) + (a * b) * EuclideanDomain.gcdB pr a := by
        dsimp only [g]; rw [hbez]; ring
      rw [hmul]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hab _)
    exact hg_unit.dvd_mul_left.mp hdiv_gb

private theorem z2_prim_exists_not_dvd {p : Polynomial (ℤ√2)} (hp : p.IsPrimitive)
    {pr : ℤ√2} (hpr : Prime pr) : ∃ i, ¬ (pr ∣ p.coeff i) := by
  by_contra h
  push Not at h
  have hdiv : Polynomial.C pr ∣ p := by
    refine ⟨∑ i ∈ p.support, Polynomial.C (p.coeff i / pr) * Polynomial.X ^ i, ?_⟩
    rw [Polynomial.ext_iff]
    intro i
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rcases h i with ⟨q, hq⟩
        rw [hq, mul_div_cancel_left₀ _ hpr.ne_zero]
      · intro j _ hji; simp [hji.symm]
      · intro hni; exact False.elim (hni hi)
    · rw [Finset.sum_eq_zero, mul_zero, Polynomial.notMem_support_iff.mp hi]
      intro j hj
      have hne : i ≠ j := fun h' => hi (h' ▸ hj)
      simp [hne]
  exact hpr.not_isUnit (hp pr hdiv)

theorem z2_isPrimitive_mul {p q : Polynomial (ℤ√2)} (hp : p.IsPrimitive) (hq : q.IsPrimitive) :
    (p * q).IsPrimitive := by
  intro r hr
  by_contra hnot
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_dvd_iff, mul_eq_zero] at hr
    rcases hr with hp0 | hq0
    · have h2 : IsUnit (2 : ℤ√2) := hp 2 (by simp [hp0])
      rw [isUnit_iff_natAbs_norm_eq_one] at h2
      simp [Zsqrtd.norm_def] at h2
    · have h2 : IsUnit (2 : ℤ√2) := hq 2 (by simp [hq0])
      rw [isUnit_iff_natAbs_norm_eq_one] at h2
      simp [Zsqrtd.norm_def] at h2
  obtain ⟨pr, hpr_irred, hpr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot hr0
  have hpr : Prime pr := z2_irreducible_prime hpr_irred
  rcases hpr_dvd with ⟨c_r, hc_r⟩
  have hpr_div_r : pr ∣ r := ⟨c_r, hc_r⟩
  have hcoeff_dvd : ∀ n, pr ∣ (p * q).coeff n := fun n =>
    hpr_div_r.trans (z2_C_dvd_coeff_of_dvd hr n)
  classical
  have hex_p := z2_prim_exists_not_dvd hp hpr
  have hex_q := z2_prim_exists_not_dvd hq hpr
  let i₀ := Nat.find hex_p
  let j₀ := Nat.find hex_q
  have hi₀ : ¬ (pr ∣ p.coeff i₀) := Nat.find_spec hex_p
  have hj₀ : ¬ (pr ∣ q.coeff j₀) := Nat.find_spec hex_q
  have hi_lt : ∀ i < i₀, pr ∣ p.coeff i := fun i hi => by
    by_contra h; exact Nat.find_min hex_p hi h
  have hj_lt : ∀ j < j₀, pr ∣ q.coeff j := fun j hj => by
    by_contra h; exact Nat.find_min hex_q hj h
  have hsum_dvd : pr ∣ ∑ x ∈ Finset.antidiagonal (i₀ + j₀), p.coeff x.1 * q.coeff x.2 := by
    simpa [Polynomial.coeff_mul] using hcoeff_dvd (i₀ + j₀)
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := by simp
  have hother : ∀ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
      pr ∣ p.coeff x.1 * q.coeff x.2 := by
    intro x hx
    have hne : x ≠ (i₀, j₀) := (Finset.mem_erase.mp hx).1
    have hadd : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    rcases lt_trichotomy x.1 i₀ with h1 | h1 | h1
    · exact dvd_mul_of_dvd_left (hi_lt x.1 h1) _
    · exfalso; apply hne; ext <;> omega
    · exact dvd_mul_of_dvd_right (hj_lt x.2 (by omega)) _
  have hsplit : ∑ x ∈ Finset.antidiagonal (i₀ + j₀), p.coeff x.1 * q.coeff x.2 =
      p.coeff i₀ * q.coeff j₀ +
        ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), p.coeff x.1 * q.coeff x.2 := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsplit] at hsum_dvd
  have hprod_dvd : pr ∣ p.coeff i₀ * q.coeff j₀ :=
    (dvd_add_left (Finset.dvd_sum hother)).mp hsum_dvd
  rcases hpr.dvd_or_dvd hprod_dvd with hpi | hqj
  · exact hi₀ hpi
  · exact hj₀ hqj

private theorem z2_clear_denom (f : Polynomial (FractionRing (ℤ√2))) :
    ∃ (b : ℤ√2) (g : Polynomial (ℤ√2)),
      b ≠ 0 ∧ Polynomial.C (algebraMap (ℤ√2) (FractionRing (ℤ√2)) b) * f =
        g.map (algebraMap (ℤ√2) (FractionRing (ℤ√2))) := by
  classical
  let K := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K := algebraMap (ℤ√2) K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective (ℤ√2) K
  choose num den hden hfrac using fun i => IsFractionRing.div_surjective (A := ℤ√2) (f.coeff i)
  let b : ℤ√2 := ∏ i ∈ f.support, den i
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nonZeroDivisors.ne_zero (hden i))
  let g : Polynomial (ℤ√2) := ∑ i ∈ f.support,
    Polynomial.C (num i * (∏ j ∈ f.support.erase i, den j)) * Polynomial.X ^ i
  refine ⟨b, g, hb0, ?_⟩
  rw [Polynomial.ext_iff]
  intro i
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  simp only [g, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hbi : ιK b = ιK (den i) * ∏ j ∈ f.support.erase i, ιK (den j) := by
        dsimp only [b]; rw [← Finset.mul_prod_erase f.support den hi, map_mul, map_prod]
      have hdi : (algebraMap (ℤ√2) (FractionRing (ℤ√2))) (den i) ≠ 0 :=
        fun h0 => nonZeroDivisors.ne_zero (hden i) (hιK_inj (h0.trans (map_zero _).symm))
      dsimp only [ιK, K] at hbi ⊢
      rw [hbi, ← hfrac i, map_mul, map_prod]
      field_simp [hdi]
    · intro j _ hji; simp [hji.symm]
    · intro hni; exact False.elim (hni hi)
  · rw [Polynomial.notMem_support_iff.mp hi, mul_zero, Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hne : i ≠ j := fun h' => hi (h' ▸ hj)
      simp [hne]

theorem z2_prim_dvd_of_map_dvd {p q : Polynomial (ℤ√2)} (hp : p.IsPrimitive)
    (hdvd : p.map (algebraMap (ℤ√2) (FractionRing (ℤ√2))) ∣
      q.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))) : p ∣ q := by
  let K := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K := algebraMap (ℤ√2) K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective (ℤ√2) K
  rcases hdvd with ⟨r, hr⟩
  obtain ⟨b, g, hb0, hbg⟩ := z2_clear_denom r
  have heq : Polynomial.C b * q = p * g := by
    apply Polynomial.map_injective ιK hιK_inj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, ← hbg, hr]
    ring
  have hstep : ∀ (n : ℕ) (b : ℤ√2) (g : Polynomial (ℤ√2)),
      b ≠ 0 → b.norm.natAbs ≤ n → Polynomial.C b * q = p * g → p ∣ q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b g hb0 hbn heq
      by_cases hbu : IsUnit b
      · rcases hbu with ⟨u, rfl⟩
        exact ⟨Polynomial.C ((u⁻¹ : (ℤ√2)ˣ) : ℤ√2) * g, by
          calc q = Polynomial.C ((u⁻¹ : (ℤ√2)ˣ) : ℤ√2) * (Polynomial.C (u : ℤ√2) * q) := by
                rw [← mul_assoc, ← Polynomial.C_mul]; simp
            _ = Polynomial.C ((u⁻¹ : (ℤ√2)ˣ) : ℤ√2) * (p * g) := by rw [heq]
            _ = p * (Polynomial.C ((u⁻¹ : (ℤ√2)ˣ) : ℤ√2) * g) := by ring⟩
      · obtain ⟨pr, hpr_irred, hpr_b⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb0
        have hpr : Prime pr := z2_irreducible_prime hpr_irred
        rcases hpr_b with ⟨b', hb'⟩
        have hpr_div_b : pr ∣ b := ⟨b', hb'⟩
        have hpg_dvd : ∀ m, pr ∣ (p * g).coeff m := by
          intro m
          rw [← heq, Polynomial.coeff_C_mul]
          exact dvd_mul_of_dvd_left hpr_div_b _
        have hg_dvd : ∀ j, pr ∣ g.coeff j := by
          by_contra hnot
          push Not at hnot
          classical
          have hex_p := z2_prim_exists_not_dvd hp hpr
          let i₀ := Nat.find hex_p
          let j₀ := Nat.find hnot
          have hi₀ := Nat.find_spec hex_p
          have hj₀ := Nat.find_spec hnot
          have hi_lt : ∀ i < i₀, pr ∣ p.coeff i := fun i hi => by
            by_contra h; exact Nat.find_min hex_p hi h
          have hj_lt : ∀ j < j₀, pr ∣ g.coeff j := fun j hj => by
            by_contra h; exact Nat.find_min hnot hj h
          have hsum_dvd : pr ∣ ∑ x ∈ Finset.antidiagonal (i₀ + j₀), p.coeff x.1 * g.coeff x.2 := by
            simpa [Polynomial.coeff_mul] using hpg_dvd (i₀ + j₀)
          have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := by simp
          have hother : ∀ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
              pr ∣ p.coeff x.1 * g.coeff x.2 := by
            intro x hx
            have hne : x ≠ (i₀, j₀) := (Finset.mem_erase.mp hx).1
            have hadd : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
            rcases lt_trichotomy x.1 i₀ with h1 | h1 | h1
            · exact dvd_mul_of_dvd_left (hi_lt x.1 h1) _
            · exfalso; apply hne; ext <;> omega
            · exact dvd_mul_of_dvd_right (hj_lt x.2 (by omega)) _
          have hsplit : ∑ x ∈ Finset.antidiagonal (i₀ + j₀), p.coeff x.1 * g.coeff x.2 =
              p.coeff i₀ * g.coeff j₀ +
                ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), p.coeff x.1 * g.coeff x.2 := by
            rw [← Finset.add_sum_erase _ _ hmem]
          rw [hsplit] at hsum_dvd
          have hprod_dvd : pr ∣ p.coeff i₀ * g.coeff j₀ :=
            (dvd_add_left (Finset.dvd_sum hother)).mp hsum_dvd
          rcases hpr.dvd_or_dvd hprod_dvd with hpi | hgj
          · exact hi₀ hpi
          · exact hj₀ hgj
        have hb'0 : b' ≠ 0 := right_ne_zero_of_mul (hb' ▸ hb0)
        have hpr_norm : 2 ≤ pr.norm.natAbs := by
          have hn0 : pr.norm ≠ 0 := z2Norm_ne_zero hpr.ne_zero
          have hn1 : pr.norm.natAbs ≠ 1 := fun h => hpr.not_isUnit ((isUnit_iff_natAbs_norm_eq_one pr).mpr h)
          omega
        have hb'_lt : b'.norm.natAbs < b.norm.natAbs := by
          have hb'n : 1 ≤ b'.norm.natAbs := Int.natAbs_pos.mpr (z2Norm_ne_zero hb'0)
          rw [hb', Zsqrtd.norm_mul, Int.natAbs_mul]
          nlinarith
        let g' : Polynomial (ℤ√2) := ∑ j ∈ g.support, Polynomial.C (g.coeff j / pr) * Polynomial.X ^ j
        have hg_eq : g = Polynomial.C pr * g' := by
          rw [Polynomial.ext_iff]
          intro j
          rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_C_mul_X_pow]
          by_cases hj : j ∈ g.support
          · rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte]
              rcases hg_dvd j with ⟨q', hq'⟩
              rw [hq', mul_div_cancel_left₀ _ hpr.ne_zero]
            · intro k _ hkj; simp [hkj.symm]
            · intro hnj; exact False.elim (hnj hj)
          · rw [Polynomial.notMem_support_iff.mp hj, Finset.sum_eq_zero, mul_zero]
            intro k hk
            have hne : j ≠ k := fun h' => hj (h' ▸ hk)
            simp [hne]
        have heq' : Polynomial.C b' * q = p * g' := by
          have hmul : Polynomial.C pr * (Polynomial.C b' * q) = Polynomial.C pr * (p * g') := by
            calc Polynomial.C pr * (Polynomial.C b' * q)
                = Polynomial.C (pr * b') * q := by rw [← mul_assoc, ← Polynomial.C_mul]
              _ = Polynomial.C b * q := by rw [hb']
              _ = p * g := heq
              _ = p * (Polynomial.C pr * g') := by rw [hg_eq]
              _ = Polynomial.C pr * (p * g') := by ring
          exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hpr.ne_zero) hmul
        exact ih b'.norm.natAbs (hb'_lt.trans_le hbn) b' g' hb'0 le_rfl heq'
  exact hstep b.norm.natAbs b g hb0 le_rfl heq

theorem z2_exists_prim_of_ne_zero (f : Polynomial (ℤ√2)) (hf : f ≠ 0) :
    ∃ (c : ℤ√2) (p : Polynomial (ℤ√2)), c ≠ 0 ∧ p.IsPrimitive ∧
      f = Polynomial.C c * p ∧ p.natDegree = f.natDegree := by
  have hstrong : ∀ (n : ℕ) (f : Polynomial (ℤ√2)),
      f ≠ 0 → f.leadingCoeff.norm.natAbs ≤ n →
        ∃ (c : ℤ√2) (p : Polynomial (ℤ√2)), c ≠ 0 ∧ p.IsPrimitive ∧
          f = Polynomial.C c * p ∧ p.natDegree = f.natDegree := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hf hfn
      by_cases hprim : f.IsPrimitive
      · exact ⟨1, f, one_ne_zero, hprim, by simp, rfl⟩
      · have hex : ∃ r : ℤ√2, Polynomial.C r ∣ f ∧ ¬ IsUnit r := by
          by_contra h; push_neg at h; exact hprim h
        rcases hex with ⟨r, hr_dvd, hr_nu⟩
        have hr0 : r ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_dvd_iff] at hr_dvd; exact hf hr_dvd
        rcases hr_dvd with ⟨f₁, hf₁⟩
        have hf₁0 : f₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hf₁; exact hf hf₁
        have hlc : f.leadingCoeff = r * f₁.leadingCoeff := by
          rw [hf₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        have hr_norm : 2 ≤ r.norm.natAbs := by
          have hn0 : r.norm ≠ 0 := z2Norm_ne_zero hr0
          have hn1 : r.norm.natAbs ≠ 1 := fun h => hr_nu ((isUnit_iff_natAbs_norm_eq_one r).mpr h)
          omega
        have hf₁_lt : f₁.leadingCoeff.norm.natAbs < f.leadingCoeff.norm.natAbs := by
          have hpos : 1 ≤ f₁.leadingCoeff.norm.natAbs :=
            Int.natAbs_pos.mpr (z2Norm_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf₁0))
          rw [hlc, Zsqrtd.norm_mul, Int.natAbs_mul]
          nlinarith
        obtain ⟨c, p, hc0, hp_prim, hp_eq, hp_deg⟩ :=
          ih f₁.leadingCoeff.norm.natAbs (hf₁_lt.trans_le hfn) f₁ hf₁0 le_rfl
        refine ⟨r * c, p, mul_ne_zero hr0 hc0, hp_prim, ?_, ?_⟩
        · rw [hf₁, hp_eq, Polynomial.C_mul, mul_assoc]
        · rw [hp_deg, hf₁, Polynomial.natDegree_C_mul hr0]
  exact hstrong f.leadingCoeff.norm.natAbs f hf le_rfl

/-- Conjugate polynomial `P.map conjZ2`. -/
noncomputable def conjPolyZ2 (P : Polynomial (ℤ√2)) : Polynomial (ℤ√2) := P.map conjZ2

private theorem z2_int_coeff_poly (P : Polynomial (ℤ√2)) (hconj : conjPolyZ2 P = P) :
    ∃ R : ℤ[X], R.map (Int.castRingHom (ℤ√2)) = P := by
  classical
  let R : ℤ[X] := ∑ i ∈ P.support, Polynomial.C (P.coeff i).re * Polynomial.X ^ i
  refine ⟨R, ?_⟩
  rw [Polynomial.ext_iff]
  intro i
  rw [Polynomial.coeff_map]
  have him : (P.coeff i).im = 0 := by
    have := congrArg (fun p : Polynomial (ℤ√2) => (p.coeff i).im) hconj
    rw [conjPolyZ2, Polynomial.coeff_map] at this
    have hcm : (conjZ2 (P.coeff i)).im = -(P.coeff i).im := by
      rcases P.coeff i with ⟨a, b⟩; simp
    omega
  have hcoeff_eq : ((P.coeff i).re : ℤ√2) = P.coeff i := by ext <;> simp [him]
  simp only [R, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp [hcoeff_eq]
    · intro j _ hji; simp [hji.symm]
    · intro hni; exact False.elim (hni hi)
  · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hi]
    intro j hj
    have hne : i ≠ j := fun h' => hi (h' ▸ hj)
    simp [hne]

theorem z2_isPrimitive_conj {P : Polynomial (ℤ√2)} (hP : P.IsPrimitive) :
    (conjPolyZ2 P).IsPrimitive := by
  intro r hr
  have hcr : Polynomial.C (conjZ2 r) ∣ P := by
    rcases hr with ⟨g, hg⟩
    refine ⟨g.map conjZ2, ?_⟩
    have h1 := congrArg (Polynomial.map conjZ2) hg
    have hidem : (P.map conjZ2).map conjZ2 = P := by
      rw [Polynomial.map_map]
      have hc : conjZ2.comp conjZ2 = RingHom.id _ := by ext <;> simp
      rw [hc, Polynomial.map_id]
    dsimp only [conjPolyZ2] at h1
    rw [hidem, Polynomial.map_mul, Polynomial.map_C] at h1
    exact h1
  have huc : IsUnit (conjZ2 r) := hP (conjZ2 r) hcr
  rcases huc with ⟨⟨u, v, huv, _⟩, huv_eq⟩
  refine z2_isUnit_of_mul_eq_one (y := conjZ2 v) ?_
  have h1 := congrArg conjZ2 huv
  simp only [map_mul, map_one] at h1
  have hu_eq : u = conjZ2 r := huv_eq
  rw [hu_eq, conjZ2_conjZ2] at h1
  exact h1

theorem irreducible_conjPolyZ2_map {P : Polynomial (ℤ√2)}
    (hP : Irreducible (P.map (algebraMap (ℤ√2) (FractionRing (ℤ√2))))) :
    Irreducible ((conjPolyZ2 P).map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))) := by
  let K := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K := algebraMap (ℤ√2) K
  have hg_inj : Function.Injective (ιK.comp conjZ2) :=
    (IsFractionRing.injective (ℤ√2) K).comp conjZ2_injective
  let conjK : K →+* K := IsFractionRing.lift hg_inj
  have hcomp : ∀ z : ℤ√2, conjK (ιK z) = ιK (conjZ2 z) := fun z =>
    IsFractionRing.lift_algebraMap hg_inj z
  let conjK_equiv : K ≃+* K :=
    { toFun := conjK
      invFun := conjK
      left_inv := fun x => by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := ℤ√2) x
        change conjK (conjK (ιK a / ιK b)) = ιK a / ιK b
        simp only [map_div₀, hcomp, conjZ2_conjZ2]
      right_inv := fun x => by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := ℤ√2) x
        change conjK (conjK (ιK a / ιK b)) = ιK a / ιK b
        simp only [map_div₀, hcomp, conjZ2_conjZ2]
      map_mul' := map_mul conjK
      map_add' := map_add conjK }
  have hmap_eq : (conjPolyZ2 P).map ιK = (P.map ιK).map (conjK_equiv : K →+* K) := by
    dsimp only [conjPolyZ2]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro z
    exact (hcomp z).symm
  rw [hmap_eq]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv conjK_equiv).toMulEquiv).mpr hP

private theorem rat_hom_K_bezout_contra (R Q : ℤ[X])
    (hQ_prim : Q.IsPrimitive) (hQ_irred : Irreducible Q)
    (hR_deg1 : 1 ≤ R.natDegree) (hR_lt : R.natDegree < Q.natDegree)
    (hdiv : R.map (Int.castRingHom (FractionRing (ℤ√2))) ∣
      Q.map (Int.castRingHom (FractionRing (ℤ√2)))) : False := by
  let K := FractionRing (ℤ√2)
  have hQ_rat_irred : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hQ_prim).mp hQ_irred
  have hnot_dvd : ¬ (Q.map (Int.castRingHom ℚ) ∣ R.map (Int.castRingHom ℚ)) := by
    intro hd
    have hR0 : R.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0
      have hdeg := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective (p := R)
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hle := Polynomial.natDegree_le_of_dvd hd hR0
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hle
    omega
  have hcop : IsCoprime (R.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) := by
    let g := EuclideanDomain.gcd (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ))
    have hgQ : g ∣ Q.map (Int.castRingHom ℚ) := EuclideanDomain.gcd_dvd_left _ _
    have hgR : g ∣ R.map (Int.castRingHom ℚ) := EuclideanDomain.gcd_dvd_right _ _
    have hgu : IsUnit g := by
      rcases hQ_rat_irred.dvd_iff.mp hgQ with hu | hassoc
      · exact hu
      · exfalso; exact hnot_dvd (hassoc.dvd.trans hgR)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ))
    rcases hgu with ⟨u, hu⟩
    let cA := EuclideanDomain.gcdB (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) * ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X])
    let cB := EuclideanDomain.gcdA (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) * ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X])
    refine ⟨cA, cB, ?_⟩
    dsimp only [cA, cB]
    calc (EuclideanDomain.gcdB (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) * ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X])) *
            R.map (Int.castRingHom ℚ) +
          (EuclideanDomain.gcdA (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) * ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X])) *
            Q.map (Int.castRingHom ℚ)
        = (Q.map (Int.castRingHom ℚ) * EuclideanDomain.gcdA (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ)) +
            R.map (Int.castRingHom ℚ) * EuclideanDomain.gcdB (Q.map (Int.castRingHom ℚ)) (R.map (Int.castRingHom ℚ))) *
            ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X]) := by ring
      _ = g * ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X]) := by rw [← hbez]
      _ = (u : ℚ[X]) * ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X]) := by rw [← hu]
      _ = 1 := by simp
  rcases hcop with ⟨A, B, hAB⟩
  let qK : ℚ →+* K := Rat.castHom K
  have hqK_comp : qK.comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    ext n; simp [qK]
  have hAB_K : A.map qK * R.map (Int.castRingHom K) + B.map qK * Q.map (Int.castRingHom K) = 1 := by
    have h1 := congrArg (Polynomial.map qK) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_map,
      hqK_comp] at h1
    exact h1
  have hR_dvd1 : R.map (Int.castRingHom K) ∣ 1 := by
    have hmul : R.map (Int.castRingHom K) ∣ A.map qK * R.map (Int.castRingHom K) +
        B.map qK * Q.map (Int.castRingHom K) :=
      dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdiv _)
    rwa [hAB_K] at hmul
  have hdeg0 : (R.map (Int.castRingHom K)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hR_dvd1)
  have hK_inj : Function.Injective (Int.castRingHom K) := by
    have hcomp : Int.castRingHom K = (algebraMap (ℤ√2) K).comp (Int.castRingHom (ℤ√2)) := by
      ext n; simp
    rw [hcomp]
    refine (IsFractionRing.injective (ℤ√2) K).comp (fun a b hab => ?_)
    have := congrArg Zsqrtd.re hab
    simpa using this
  rw [Polynomial.natDegree_map_eq_of_injective hK_inj] at hdeg0
  omega

/-- Extract a primitive polynomial `Qs : Polynomial (ℤ√2)` that stays irreducible over `Frac(ℤ√2)`,
divides `Q` in `ℤ√2[X]`, satisfies `(1/3) ≤ M(Qs_±) ≤ 3 * M(Q)` and `M(Qs_+) * M(Qs_-) ≤ M(Q)^2`,
and `‖(Qs.map z2ToComplexPos).eval α₀‖ ^ 2 ≤ ‖aeval α₀ Q‖` (whenever `‖aeval α₀ Q‖ ≤ 1`). -/
theorem exists_zsqrtd_prim_irred_factor_of_int_irred
    (Q : Polynomial ℤ) (hQ_prim : Q.IsPrimitive) (hQ_irred : Irreducible Q)
    (hQ_deg : 1 ≤ Q.natDegree) (α₀ : ℂ) (hQ_small : ‖Polynomial.aeval α₀ Q‖ ≤ 1) :
    ∃ Qs : Polynomial (ℤ√2),
      Qs.IsPrimitive ∧
      Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))) ∧
      1 ≤ Qs.natDegree ∧
      Qs.natDegree ≤ Q.natDegree ∧
      Qs ∣ Q.map (Int.castRingHom (ℤ√2)) ∧
      ‖(Qs.map z2ToComplexPos).eval α₀‖ ^ 2 ≤ ‖Polynomial.aeval α₀ Q‖ ∧
      (1 / 3 : ℝ) ≤ (Qs.map z2ToComplexPos).mahlerMeasure ∧
      (1 / 3 : ℝ) ≤ (Qs.map z2ToComplexNeg).mahlerMeasure ∧
      (Qs.map z2ToComplexPos).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (Qs.map z2ToComplexNeg).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (Qs.map z2ToComplexPos).mahlerMeasure * (Qs.map z2ToComplexNeg).mahlerMeasure ≤
        ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 := by
  let K := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K := algebraMap (ℤ√2) K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective (ℤ√2) K
  let Q_Z2 : Polynomial (ℤ√2) := Q.map (Int.castRingHom (ℤ√2))
  have hQZ2_prim : Q_Z2.IsPrimitive := z2_prim_of_int_prim Q hQ_prim
  have hZ2_inj : Function.Injective (Int.castRingHom (ℤ√2)) := fun a b hab => by
    have := congrArg Zsqrtd.re hab; simpa using this
  have hQZ2_deg : Q_Z2.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hZ2_inj (p := Q)
  have hQ_int_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  have hQZ2_ne : Q_Z2 ≠ 0 := fun h0 => hQ_int_ne (Polynomial.map_injective _ hZ2_inj (by simpa [Q_Z2] using h0))
  have hM_Q_ge1 : 1 ≤ (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
    have hlc := (Q.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    have h1 : (1 : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_int_ne)
    exact h1.trans hlc
  have hmap_pos_Q : Q_Z2.map z2ToComplexPos = Q.map (Int.castRingHom ℂ) := by
    dsimp only [Q_Z2]; rw [Polynomial.map_map]; congr 1; ext n; simp
  have hmap_neg_Q : Q_Z2.map z2ToComplexNeg = Q.map (Int.castRingHom ℂ) := by
    dsimp only [Q_Z2]; rw [Polynomial.map_map]; congr 1; ext n; simp
  by_cases hQK_irred : Irreducible (Q_Z2.map ιK)
  · refine ⟨Q_Z2, hQZ2_prim, hQK_irred, hQZ2_deg ▸ hQ_deg, hQZ2_deg.le, dvd_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmap_pos_Q]
      have hev : (Q.map (Int.castRingHom ℂ)).eval α₀ = Polynomial.aeval α₀ Q := by
        simp [Polynomial.aeval_def, Polynomial.eval_map]
      rw [hev, sq]
      exact mul_le_of_le_one_left (norm_nonneg _) hQ_small
    · rw [hmap_pos_Q]; linarith only [hM_Q_ge1]
    · rw [hmap_neg_Q]; linarith only [hM_Q_ge1]
    · rw [hmap_pos_Q]; linarith only [hM_Q_ge1]
    · rw [hmap_neg_Q]; linarith only [hM_Q_ge1]
    · rw [hmap_pos_Q, hmap_neg_Q, sq]
  · have hQK_ne : Q_Z2.map ιK ≠ 0 := fun h0 =>
      hQZ2_ne (Polynomial.map_injective ιK hιK_inj (by simpa using h0))
    have hQK_nu : ¬ IsUnit (Q_Z2.map ιK) := fun hu => by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_map_eq_of_injective hιK_inj (p := Q_Z2), hQZ2_deg] at hdeg
      omega
    obtain ⟨F_K, hFK_irred, hFK_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hQK_nu hQK_ne
    have hFK_ne : F_K ≠ 0 := hFK_irred.ne_zero
    obtain ⟨b, F_Z2, hb0, hFb⟩ := z2_clear_denom F_K
    have hFZ2_ne : F_Z2 ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hFb
      have hC0 : Polynomial.C (ιK b) ≠ 0 := Polynomial.C_ne_zero.mpr (fun h => hb0 (hιK_inj (by simpa using h)))
      exact mul_ne_zero hC0 hFK_ne hFb
    obtain ⟨c_f, Q₁_raw, hc_f0, hQ1_prim, hF_eq, _⟩ := z2_exists_prim_of_ne_zero F_Z2 hFZ2_ne
    have hQ1_irred : Irreducible (Q₁_raw.map ιK) := by
      have hc_K0 : ιK c_f ≠ 0 := fun h => hc_f0 (hιK_inj (by simpa using h))
      have hb_K0 : ιK b ≠ 0 := fun h => hb0 (hιK_inj (by simpa using h))
      have heq1 : Polynomial.C (ιK c_f) * Q₁_raw.map ιK = Polynomial.C (ιK b) * F_K := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← hF_eq, hFb]
      have h1 : Q₁_raw.map ιK = Polynomial.C ((ιK c_f)⁻¹ * ιK b) * F_K := by
        rw [Polynomial.C_mul, mul_assoc, ← heq1, ← mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ hc_K0, map_one, one_mul]
      have hu : IsUnit (Polynomial.C ((ιK c_f)⁻¹ * ιK b)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc_K0) hb_K0))
      exact Associated.irreducible ⟨hu.unit, by rw [hu.unit_spec, mul_comm, ← h1]⟩ hFK_irred
    have hQ1_ne : Q₁_raw ≠ 0 := hQ1_prim.ne_zero
    obtain ⟨u, hu_unit, hu_ge1, hu_lt3⟩ :=
      exists_unit_mul_abs_pos_in_one_three (Polynomial.leadingCoeff_ne_zero.mpr hQ1_ne)
    let Q₁ : Polynomial (ℤ√2) := Polynomial.C u * Q₁_raw
    have hu_ne : u ≠ 0 := hu_unit.ne_zero
    have hQ1_prim' : Q₁.IsPrimitive := by
      intro r hr
      rcases hr with ⟨g, hg⟩
      rcases hu_unit with ⟨u_x, rfl⟩
      exact hQ1_prim r ⟨Polynomial.C ((u_x⁻¹ : (ℤ√2)ˣ) : ℤ√2) * g, by
        calc Q₁_raw = Polynomial.C ((u_x⁻¹ : (ℤ√2)ˣ) : ℤ√2) * Q₁ := by
              dsimp only [Q₁]; rw [← mul_assoc, ← Polynomial.C_mul]; simp
          _ = Polynomial.C ((u_x⁻¹ : (ℤ√2)ˣ) : ℤ√2) * (Polynomial.C r * g) := by rw [hg]
          _ = Polynomial.C r * (Polynomial.C ((u_x⁻¹ : (ℤ√2)ˣ) : ℤ√2) * g) := by ring⟩
    have hQ1_irred' : Irreducible (Q₁.map ιK) := by
      have huC : IsUnit (Polynomial.C (ιK u)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hu_ne (hιK_inj (by simpa using h))))
      have hmap : Q₁.map ιK = Polynomial.C (ιK u) * Q₁_raw.map ιK := by
        simp [Q₁, Polynomial.map_mul]
      exact Associated.irreducible ⟨huC.unit, by rw [huC.unit_spec, mul_comm, ← hmap]⟩ hQ1_irred
    have hQ1_deg1 : 1 ≤ Q₁.natDegree := by
      have hdeg0 : (Q₁.map ιK).natDegree ≠ 0 := fun h => hQ1_irred'.not_isUnit
        (Polynomial.isUnit_iff.mpr ⟨((Q₁.map ιK).coeff 0), isUnit_iff_ne_zero.mpr (by
          intro h0
          apply hQ1_irred'.ne_zero
          rw [Polynomial.eq_C_of_natDegree_eq_zero h, h0, map_zero]),
          (Polynomial.eq_C_of_natDegree_eq_zero h).symm⟩)
      rw [Polynomial.natDegree_map_eq_of_injective hιK_inj] at hdeg0
      omega
    have hQ1_dvd_K : Q₁.map ιK ∣ Q_Z2.map ιK := by
      have hQ1_dvd_FK : Q₁.map ιK ∣ F_K := by
        have hc_K0 : ιK c_f ≠ 0 := fun h => hc_f0 (hιK_inj (by simpa using h))
        have hb_K0 : ιK b ≠ 0 := fun h => hb0 (hιK_inj (by simpa using h))
        have hu_K0 : ιK u ≠ 0 := fun h => hu_ne (hιK_inj (by simpa using h))
        have heq1 : Q₁.map ιK = Polynomial.C (ιK u * (ιK c_f)⁻¹ * ιK b) * F_K := by
          dsimp only [Q₁]
          rw [Polynomial.map_mul, Polynomial.map_C]
          have heq2 : Polynomial.C (ιK c_f) * Q₁_raw.map ιK = Polynomial.C (ιK b) * F_K := by
            rw [← Polynomial.map_C, ← Polynomial.map_mul, ← hF_eq, hFb]
          calc Polynomial.C (ιK u) * Q₁_raw.map ιK
              = Polynomial.C (ιK u * (ιK c_f)⁻¹) * (Polynomial.C (ιK c_f) * Q₁_raw.map ιK) := by
                rw [Polynomial.C_mul, mul_assoc, ← mul_assoc (Polynomial.C (ιK c_f)⁻¹),
                  ← Polynomial.C_mul, inv_mul_cancel₀ hc_K0, map_one, one_mul]
            _ = Polynomial.C (ιK u * (ιK c_f)⁻¹) * (Polynomial.C (ιK b) * F_K) := by rw [heq2]
            _ = Polynomial.C (ιK u * (ιK c_f)⁻¹ * ιK b) * F_K := by rw [← mul_assoc, ← Polynomial.C_mul]
        have hucb : IsUnit (ιK u * (ιK c_f)⁻¹ * ιK b) :=
          isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu_K0 (inv_ne_zero hc_K0)) hb_K0)
        rcases hucb with ⟨w, hw⟩
        refine ⟨Polynomial.C ((w⁻¹ : Kˣ) : K), ?_⟩
        rw [heq1, ← hw, mul_comm (Polynomial.C (w : K)), mul_assoc, ← Polynomial.C_mul,
          Units.mul_inv, map_one, mul_one]
      exact hQ1_dvd_FK.trans hFK_dvd
    have hQ1_dvd : Q₁ ∣ Q_Z2 := z2_prim_dvd_of_map_dvd hQ1_prim' hQ1_dvd_K
    have hQ1_lt_deg : Q₁.natDegree < Q.natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd hQ1_dvd hQZ2_ne
      rw [hQZ2_deg] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hdeg_eq : (Q₁.map ιK).natDegree = (Q_Z2.map ιK).natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective hιK_inj,
              Polynomial.natDegree_map_eq_of_injective hιK_inj, hQZ2_deg, heq]
        rcases hQ1_dvd_K with ⟨G, hG⟩
        have hG0 : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hG; exact hQK_ne hG
        have hGdeg : G.natDegree = 0 := by
          have hQ1K_ne : Q₁.map ιK ≠ 0 := fun h0 =>
            hQ1_prim'.ne_zero (Polynomial.map_injective ιK hιK_inj (by simpa using h0))
          have := Polynomial.natDegree_mul hQ1K_ne hG0
          rw [← hG, hdeg_eq] at this
          omega
        have hGu : IsUnit G := Polynomial.isUnit_iff.mpr ⟨G.coeff 0, isUnit_iff_ne_zero.mpr (fun h0 =>
          hG0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hGdeg, h0, map_zero])),
          (Polynomial.eq_C_of_natDegree_eq_zero hGdeg).symm⟩
        exact hQK_irred (Associated.irreducible ⟨hGu.unit, by rw [hGu.unit_spec, ← hG]⟩ hQ1_irred')
    let Q₁' : Polynomial (ℤ√2) := conjPolyZ2 Q₁
    have hQ1'_prim : Q₁'.IsPrimitive := z2_isPrimitive_conj hQ1_prim'
    have hQ1'_irred : Irreducible (Q₁'.map ιK) := irreducible_conjPolyZ2_map hQ1_irred'
    have hQ1'_dvd_QZ2 : Q₁' ∣ Q_Z2 := by
      rcases hQ1_dvd with ⟨G, hG⟩
      have hconj := congrArg conjPolyZ2 hG
      have hQ_conj : conjPolyZ2 Q_Z2 = Q_Z2 := by
        dsimp only [conjPolyZ2, Q_Z2]; rw [Polynomial.map_map]; congr 1
      rw [hQ_conj] at hconj
      dsimp only [Q₁', conjPolyZ2] at hconj ⊢
      rw [Polynomial.map_mul] at hconj
      exact ⟨G.map conjZ2, hconj⟩
    have hQ1'_dvd_K : Q₁'.map ιK ∣ Q_Z2.map ιK :=
      Polynomial.map_dvd ιK hQ1'_dvd_QZ2
    have hnot_assoc : ¬ Associated (Q₁.map ιK) (Q₁'.map ιK) := by
      intro hassoc
      have hdvd1 : Q₁' ∣ Q₁ := z2_prim_dvd_of_map_dvd hQ1'_prim hassoc.symm.dvd
      have hdvd2 : Q₁ ∣ Q₁' := z2_prim_dvd_of_map_dvd hQ1_prim' hassoc.dvd
      have hex_u : ∃ u' : ℤ√2, IsUnit u' ∧ Q₁' = Polynomial.C u' * Q₁ := by
        rcases hdvd2 with ⟨A, hA⟩
        rcases hdvd1 with ⟨B, hB⟩
        have hQ10 : Q₁ ≠ 0 := hQ1_prim'.ne_zero
        have hAB : A * B = 1 := by
          have h1 : Q₁ = Q₁ * (A * B) := by
            calc Q₁ = Q₁' * B := hB
              _ = (Q₁ * A) * B := by rw [hA]
              _ = Q₁ * (A * B) := by ring
          exact mul_left_cancel₀ hQ10 (by simpa using h1.symm)
        have hAu : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B, hAB⟩
        have hAdeg : A.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hAu
        have hAu0 : IsUnit (A.coeff 0) := by
          have h1 : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hAdeg
          rw [h1] at hAu
          exact Polynomial.isUnit_C.mp hAu
        exact ⟨A.coeff 0, hAu0, by rw [hA, mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero hAdeg]⟩
      rcases hex_u with ⟨u', hu'_unit, hu'_eq⟩
      let R_Z2 : Polynomial (ℤ√2) := Q₁ * Polynomial.C Q₁'.leadingCoeff
      have hR_conj : conjPolyZ2 R_Z2 = R_Z2 := by
        rw [Polynomial.ext_iff]
        intro i
        rw [conjPolyZ2, Polynomial.coeff_map]
        dsimp only [R_Z2]
        rw [Polynomial.coeff_mul_C, map_mul]
        have hlc1 : Q₁'.leadingCoeff = conjZ2 Q₁.leadingCoeff := by
          dsimp only [Q₁', conjPolyZ2]
          exact Polynomial.leadingCoeff_map_of_injective conjZ2_injective (p := Q₁)
        rw [hlc1, conjZ2_conjZ2]
        have hcoeff_conj : conjZ2 (Q₁.coeff i) = u' * Q₁.coeff i := by
          have := congrArg (fun p : Polynomial (ℤ√2) => p.coeff i) hu'_eq
          simpa [Q₁', conjPolyZ2, Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
        have hlc_conj : conjZ2 Q₁.leadingCoeff = u' * Q₁.leadingCoeff := by
          have := congrArg Polynomial.leadingCoeff hu'_eq
          have hlc2 : (Polynomial.C u' * Q₁).leadingCoeff = u' * Q₁.leadingCoeff := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          rw [hlc1, hlc2] at this
          exact this
        rw [hcoeff_conj, ← hlc1]
        have hlc_swap : u' * Q₁.coeff i * Q₁.leadingCoeff = Q₁.coeff i * (u' * Q₁.leadingCoeff) := by ring
        rw [hlc_swap, ← hlc_conj, hlc1]
      obtain ⟨R, hR_map⟩ := z2_int_coeff_poly R_Z2 hR_conj
      have hR_deg : R.natDegree = Q₁.natDegree := by
        have hlc0 : Q₁'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ1'_prim.ne_zero
        rw [← Polynomial.natDegree_map_eq_of_injective hZ2_inj, hR_map]
        dsimp only [R_Z2]
        exact Polynomial.natDegree_mul_C hlc0
      have hR_dvd_K : R.map (Int.castRingHom K) ∣ Q.map (Int.castRingHom K) := by
        have hcomp : Int.castRingHom K = ιK.comp (Int.castRingHom (ℤ√2)) := by ext n; simp
        rw [hcomp, ← Polynomial.map_map, hR_map, ← Polynomial.map_map]
        change (Q₁ * Polynomial.C Q₁'.leadingCoeff).map ιK ∣ Q_Z2.map ιK
        rw [Polynomial.map_mul, Polynomial.map_C]
        have hlc_ne : ιK Q₁'.leadingCoeff ≠ 0 := fun h0 =>
          Polynomial.leadingCoeff_ne_zero.mpr hQ1'_prim.ne_zero (hιK_inj (by simpa using h0))
        rcases hQ1_dvd_K with ⟨G, hG⟩
        refine ⟨Polynomial.C (ιK Q₁'.leadingCoeff)⁻¹ * G, ?_⟩
        rw [hG]
        calc Q₁.map ιK * G
            = Q₁.map ιK * (1 * G) := by rw [one_mul]
          _ = Q₁.map ιK * ((Polynomial.C (ιK Q₁'.leadingCoeff) *
                Polynomial.C (ιK Q₁'.leadingCoeff)⁻¹) * G) := by
              rw [← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne, map_one]
          _ = Q₁.map ιK * Polynomial.C (ιK Q₁'.leadingCoeff) *
                (Polynomial.C (ιK Q₁'.leadingCoeff)⁻¹ * G) := by ring
      exact rat_hom_K_bezout_contra R Q hQ_prim hQ_irred (by omega) (by omega) hR_dvd_K
    have hprod_dvd_K : (Q₁ * Q₁').map ιK ∣ Q_Z2.map ιK := by
      rw [Polynomial.map_mul]
      have hcop : IsCoprime (Q₁.map ιK) (Q₁'.map ιK) := by
        let g := EuclideanDomain.gcd (Q₁.map ιK) (Q₁'.map ιK)
        have hg_l : g ∣ Q₁.map ιK := EuclideanDomain.gcd_dvd_left (Q₁.map ιK) (Q₁'.map ιK)
        have hg_r : g ∣ Q₁'.map ιK := EuclideanDomain.gcd_dvd_right (Q₁.map ιK) (Q₁'.map ιK)
        have hgu : IsUnit g := by
          rcases hQ1_irred'.dvd_iff.mp hg_l with hu | ha1
          · exact hu
          · rcases hQ1'_irred.dvd_iff.mp hg_r with hu' | ha2
            · exact hu'
            · exact False.elim (hnot_assoc (ha1.trans ha2.symm))
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (Q₁.map ιK) (Q₁'.map ιK)
        rcases hgu with ⟨v, hv⟩
        let cA := EuclideanDomain.gcdA (Q₁.map ιK) (Q₁'.map ιK) * ((v⁻¹ : (K[X])ˣ) : K[X])
        let cB := EuclideanDomain.gcdB (Q₁.map ιK) (Q₁'.map ιK) * ((v⁻¹ : (K[X])ˣ) : K[X])
        refine ⟨cA, cB, ?_⟩
        dsimp only [cA, cB]
        calc (EuclideanDomain.gcdA (Q₁.map ιK) (Q₁'.map ιK) * ((v⁻¹ : (K[X])ˣ) : K[X])) * Q₁.map ιK +
              (EuclideanDomain.gcdB (Q₁.map ιK) (Q₁'.map ιK) * ((v⁻¹ : (K[X])ˣ) : K[X])) * Q₁'.map ιK
            = (Q₁.map ιK * EuclideanDomain.gcdA (Q₁.map ιK) (Q₁'.map ιK) +
                Q₁'.map ιK * EuclideanDomain.gcdB (Q₁.map ιK) (Q₁'.map ιK)) *
                ((v⁻¹ : (K[X])ˣ) : K[X]) := by ring
          _ = g * ((v⁻¹ : (K[X])ˣ) : K[X]) := by rw [← hbez]
          _ = (v : K[X]) * ((v⁻¹ : (K[X])ˣ) : K[X]) := by rw [← hv]
          _ = 1 := by simp
      exact hcop.mul_dvd hQ1_dvd_K hQ1'_dvd_K
    have hN_prim : (Q₁ * Q₁').IsPrimitive := z2_isPrimitive_mul hQ1_prim' hQ1'_prim
    have hN_dvd : Q₁ * Q₁' ∣ Q_Z2 := z2_prim_dvd_of_map_dvd hN_prim hprod_dvd_K
    have hN_conj : conjPolyZ2 (Q₁ * Q₁') = Q₁ * Q₁' := by
      dsimp only [Q₁', conjPolyZ2]
      rw [Polynomial.map_mul, Polynomial.map_map]
      have hQ1_idem : Q₁.map (conjZ2.comp conjZ2) = Q₁ := by
        have hcomp : conjZ2.comp conjZ2 = RingHom.id _ := by ext x <;> simp
        rw [hcomp, Polynomial.map_id]
      rw [hQ1_idem, mul_comm]
    obtain ⟨N_int, hN_map⟩ := z2_int_coeff_poly (Q₁ * Q₁') hN_conj
    have hN_deg1 : 1 ≤ N_int.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hZ2_inj, hN_map,
        Polynomial.natDegree_mul hQ1_prim'.ne_zero hQ1'_prim.ne_zero]
      omega
    have hQ_dvd_N_int : Q ∣ N_int := by
      by_cases hlt : N_int.natDegree < Q.natDegree
      · exfalso
        have hdiv : N_int.map (Int.castRingHom K) ∣ Q.map (Int.castRingHom K) := by
          have hcomp : Int.castRingHom K = ιK.comp (Int.castRingHom (ℤ√2)) := by ext n; simp
          rw [hcomp, ← Polynomial.map_map, hN_map, ← Polynomial.map_map]
          exact hprod_dvd_K
        exact rat_hom_K_bezout_contra N_int Q hQ_prim hQ_irred hN_deg1 hlt hdiv
      · obtain ⟨G, hG⟩ := id hN_dvd
        have hG0 : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hG; exact hQZ2_ne hG
        have hN0 : Q₁ * Q₁' ≠ 0 := mul_ne_zero hQ1_prim'.ne_zero hQ1'_prim.ne_zero
        have hGdeg : G.natDegree = 0 := by
          have := Polynomial.natDegree_mul hN0 hG0
          rw [← hG, hQZ2_deg, ← hN_map, Polynomial.natDegree_map_eq_of_injective hZ2_inj (p := N_int)] at this
          omega
        have hG_eq : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hGdeg
        have hGu : IsUnit (G.coeff 0) := hQZ2_prim (G.coeff 0) ⟨Q₁ * Q₁', by rw [← hG_eq, mul_comm, hG]⟩
        rcases hGu with ⟨uG, huG⟩
        have hQZ2_dvd_N : Q_Z2 ∣ Q₁ * Q₁' := ⟨Polynomial.C ((uG⁻¹ : (ℤ√2)ˣ) : ℤ√2), by
          rw [hG, hG_eq, ← huG]
          calc Q₁ * Q₁' = (Q₁ * Q₁') * (Polynomial.C (uG : ℤ√2) * Polynomial.C ((uG⁻¹ : (ℤ√2)ˣ) : ℤ√2)) := by
                rw [← Polynomial.C_mul]; simp
            _ = Q₁ * Q₁' * Polynomial.C (uG : ℤ√2) * Polynomial.C ((uG⁻¹ : (ℤ√2)ˣ) : ℤ√2) := by ring⟩
        have hN_deg_le : N_int.natDegree ≤ Q.natDegree := by
          rw [← hQZ2_deg, ← Polynomial.natDegree_map_eq_of_injective hZ2_inj (p := N_int), hN_map]
          exact Polynomial.natDegree_le_of_dvd hN_dvd hQZ2_ne
        have hQ_rat_dvd : Q.map (Int.castRingHom ℚ) ∣ N_int.map (Int.castRingHom ℚ) := by
          rcases hQZ2_dvd_N with ⟨H, hH⟩
          have hH0 : H ≠ 0 := by intro h0; rw [h0, mul_zero] at hH; exact hN0 hH
          have hHdeg : H.natDegree = 0 := by
            have := Polynomial.natDegree_mul hQZ2_ne hH0
            rw [← hH, hQZ2_deg, ← hN_map, Polynomial.natDegree_map_eq_of_injective hZ2_inj (p := N_int)] at this
            omega
          have hH_im : (H.coeff 0).im = 0 := by
            have hH_eq : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hHdeg
            have hlc_eq : Q_Z2.leadingCoeff * H.coeff 0 = (Q₁ * Q₁').leadingCoeff := by
              calc Q_Z2.leadingCoeff * H.coeff 0
                  = (Q_Z2 * Polynomial.C (H.coeff 0)).leadingCoeff := by
                    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
                _ = (Q₁ * Q₁').leadingCoeff := by rw [← hH_eq, ← hH]
            have hQlc_im : Q_Z2.leadingCoeff.im = 0 := by
              dsimp only [Q_Z2]; rw [Polynomial.leadingCoeff_map_of_injective hZ2_inj]; simp
            have hNlc_im : (Q₁ * Q₁').leadingCoeff.im = 0 := by
              rw [← hN_map, Polynomial.leadingCoeff_map_of_injective hZ2_inj]; simp
            have hQlc_re : Q_Z2.leadingCoeff.re ≠ 0 := by
              intro h0
              have hlc0 : Q_Z2.leadingCoeff = 0 := by ext <;> simp [h0, hQlc_im]
              exact hQZ2_ne (Polynomial.leadingCoeff_eq_zero.mp hlc0)
            have hprod_im := congrArg Zsqrtd.im hlc_eq
            rw [zsqrtd2_mul_im, hQlc_im, zero_mul, add_zero, hNlc_im] at hprod_im
            exact mul_eq_zero.mp hprod_im |>.resolve_left hQlc_re
          have hH_map : ((H.coeff 0).re : ℤ√2) = H.coeff 0 := by ext <;> simp [hH_im]
          have h_int_eq : Q * Polynomial.C (H.coeff 0).re = N_int := by
            apply Polynomial.map_injective (Int.castRingHom (ℤ√2)) hZ2_inj
            rw [Polynomial.map_mul, Polynomial.map_C]
            change Q_Z2 * Polynomial.C ((H.coeff 0).re : ℤ√2) = Polynomial.map (Int.castRingHom (ℤ√2)) N_int
            rw [hH_map, hN_map]
            have hH_eq : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hHdeg
            rw [← hH_eq, ← hH]
          refine ⟨Polynomial.C ((H.coeff 0).re : ℚ), ?_⟩
          rw [← h_int_eq, Polynomial.map_mul, Polynomial.map_C]
          rfl
        exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (p := Q) (q := N_int) hQ_prim).mpr hQ_rat_dvd
    have hQZ2_eq_N : Q_Z2 = Q₁ * Q₁' ∨ Q_Z2 = -(Q₁ * Q₁') := by
      rcases hQ_dvd_N_int with ⟨C_int, hC_int⟩
      have hN_map_eq := congrArg (Polynomial.map (Int.castRingHom (ℤ√2))) hC_int
      rw [Polynomial.map_mul, hN_map] at hN_map_eq
      rcases hN_dvd with ⟨G, hG⟩
      have hCG : Polynomial.map (Int.castRingHom (ℤ√2)) C_int * G = 1 := by
        have h1 : Q_Z2 * (C_int.map (Int.castRingHom (ℤ√2)) * G) = Q_Z2 * 1 := by
          calc Q_Z2 * (C_int.map (Int.castRingHom (ℤ√2)) * G)
              = (Q_Z2 * C_int.map (Int.castRingHom (ℤ√2))) * G := by ring
            _ = (Q₁ * Q₁') * G := by rw [← hN_map_eq]
            _ = Q_Z2 := hG.symm
            _ = Q_Z2 * 1 := by ring
        exact mul_left_cancel₀ hQZ2_ne h1
      have hC_deg : C_int.natDegree = 0 := by
        have hCu : IsUnit (C_int.map (Int.castRingHom (ℤ√2))) := isUnit_iff_exists_inv.mpr ⟨G, hCG⟩
        have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hCu
        rwa [Polynomial.natDegree_map_eq_of_injective hZ2_inj] at hdeg
      have hC_eq : C_int = Polynomial.C (C_int.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hC_deg
      have hCu_int : IsUnit (C_int.coeff 0) := by
        have hGu_z2 : IsUnit ((C_int.coeff 0 : ℤ) : ℤ√2) := by
          rw [hC_eq, Polynomial.map_C] at hCG
          exact Polynomial.isUnit_C.mp (isUnit_iff_exists_inv.mpr ⟨G, hCG⟩)
        rw [isUnit_iff_natAbs_norm_eq_one] at hGu_z2
        have hn : ((C_int.coeff 0 : ℤ) : ℤ√2).norm = C_int.coeff 0 * C_int.coeff 0 := by
          simp [Zsqrtd.norm_def]
        rw [hn, Int.natAbs_mul] at hGu_z2
        have hpos : 1 ≤ (C_int.coeff 0).natAbs :=
          Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hGu_z2)
        have hle : (C_int.coeff 0).natAbs ≤ (C_int.coeff 0).natAbs * (C_int.coeff 0).natAbs :=
          Nat.le_mul_self _
        have hnat1 : (C_int.coeff 0).natAbs = 1 := by nlinarith
        exact Int.isUnit_iff_natAbs_eq.mpr hnat1
      rcases Int.isUnit_eq_one_or hCu_int with h1 | hneg
      · left; rw [hN_map_eq, hC_eq, h1]; simp [Q_Z2]
      · right; rw [hN_map_eq, hC_eq, hneg]; simp [Q_Z2]
    have hM_prod : (Q₁.map z2ToComplexPos).mahlerMeasure * (Q₁.map z2ToComplexNeg).mahlerMeasure =
        (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
      have hneg_map : Q₁.map z2ToComplexNeg = Q₁'.map z2ToComplexPos := by
        dsimp only [Q₁', conjPolyZ2]; rw [Polynomial.map_map]; congr 1; ext <;> simp
      rw [hneg_map, ← Polynomial.mahlerMeasure_mul]
      rcases hQZ2_eq_N with hpos | hneg
      · rw [← Polynomial.map_mul, ← hpos, hmap_pos_Q]
      · have heq : (Q₁ * Q₁').map z2ToComplexPos = -(Q.map (Int.castRingHom ℂ)) := by
          have hneg' : Q₁ * Q₁' = -Q_Z2 := by rw [hneg, neg_neg]
          rw [hneg', Polynomial.map_neg, hmap_pos_Q]
        rw [← Polynomial.map_mul, heq, show -(Q.map (Int.castRingHom ℂ)) =
          Polynomial.C (-1 : ℂ) * Q.map (Int.castRingHom ℂ) by simp,
          Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const]
        norm_num
    have hM_Q1_pos : (1 : ℝ) ≤ (Q₁.map z2ToComplexPos).mahlerMeasure := by
      have hlc := (Q₁.map z2ToComplexPos).leadingCoeff_le_mahlerMeasure
      rw [Polynomial.leadingCoeff_map_of_injective z2ToComplexPos_injective, z2ToComplexPos_apply,
        Complex.norm_real, Real.norm_eq_abs] at hlc
      have hlc1 : (1 : ℝ) ≤ |z2ToRealPos Q₁.leadingCoeff| := by
        dsimp only [Q₁]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact hu_ge1
      exact hlc1.trans hlc
    have hM_Q1_neg : (1 / 3 : ℝ) ≤ (Q₁.map z2ToComplexNeg).mahlerMeasure := by
      have hlc := (Q₁.map z2ToComplexNeg).leadingCoeff_le_mahlerMeasure
      rw [Polynomial.leadingCoeff_map_of_injective z2ToComplexNeg_injective, z2ToComplexNeg_apply,
        Complex.norm_real, Real.norm_eq_abs] at hlc
      have hlc_prod : (1 : ℝ) ≤ |z2ToRealPos Q₁.leadingCoeff| * |z2ToRealNeg Q₁.leadingCoeff| := by
        rw [← abs_mul, z2ToRealPos_mul_neg]
        exact_mod_cast Int.one_le_abs (z2Norm_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ1_prim'.ne_zero))
      have hpos_lt3 : |z2ToRealPos Q₁.leadingCoeff| < 3 := by
        dsimp only [Q₁]; rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]; exact hu_lt3
      have h1_3 : (1 / 3 : ℝ) ≤ |z2ToRealNeg Q₁.leadingCoeff| := by
        nlinarith [abs_nonneg (z2ToRealPos Q₁.leadingCoeff), abs_nonneg (z2ToRealNeg Q₁.leadingCoeff)]
      exact h1_3.trans hlc
    have hM_Q1_pos_ub : (Q₁.map z2ToComplexPos).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
      nlinarith [hM_prod, hM_Q1_neg, (Q₁.map z2ToComplexPos).mahlerMeasure_nonneg]
    have hM_Q1_neg_ub : (Q₁.map z2ToComplexNeg).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
      nlinarith [hM_prod, hM_Q1_pos, (Q₁.map z2ToComplexNeg).mahlerMeasure_nonneg]
    have hM_prod_sq : (Q₁.map z2ToComplexPos).mahlerMeasure * (Q₁.map z2ToComplexNeg).mahlerMeasure ≤
        ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2 := by
      rw [hM_prod, sq]; exact le_mul_of_one_le_left (by positivity) hM_Q_ge1
    have heval_prod : ‖(Q₁.map z2ToComplexPos).eval α₀‖ * ‖(Q₁'.map z2ToComplexPos).eval α₀‖ =
        ‖Polynomial.aeval α₀ Q‖ := by
      rw [← norm_mul, ← Polynomial.eval_mul, ← Polynomial.map_mul]
      have heq_norm : ‖((Q₁ * Q₁').map z2ToComplexPos).eval α₀‖ = ‖(Q_Z2.map z2ToComplexPos).eval α₀‖ := by
        rcases hQZ2_eq_N with hpos | hneg
        · rw [hpos]
        · rw [hneg, Polynomial.map_neg, Polynomial.eval_neg, norm_neg]
      rw [heq_norm, hmap_pos_Q]
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    have hQ1'_pos_eq : Q₁'.map z2ToComplexPos = Q₁.map z2ToComplexNeg := by
      dsimp only [Q₁', conjPolyZ2]; rw [Polynomial.map_map]; congr 1; ext x; simp
    have hQ1'_neg_eq : Q₁'.map z2ToComplexNeg = Q₁.map z2ToComplexPos := by
      dsimp only [Q₁', conjPolyZ2]; rw [Polynomial.map_map]; congr 1; ext x; simp
    by_cases hcmp : ‖(Q₁.map z2ToComplexPos).eval α₀‖ ≤ ‖(Q₁'.map z2ToComplexPos).eval α₀‖
    · refine ⟨Q₁, hQ1_prim', hQ1_irred', hQ1_deg1, hQ1_lt_deg.le, hQ1_dvd, ?_,
        hM_Q1_pos.trans' (by norm_num), hM_Q1_neg, hM_Q1_pos_ub, hM_Q1_neg_ub, hM_prod_sq⟩
      rw [sq, ← heval_prod]
      exact mul_le_mul_of_nonneg_left hcmp (norm_nonneg _)
    · have hcmp' : ‖(Q₁'.map z2ToComplexPos).eval α₀‖ ≤ ‖(Q₁.map z2ToComplexPos).eval α₀‖ := (not_le.mp hcmp).le
      have hQ1'_deg1 : 1 ≤ Q₁'.natDegree := by
        dsimp only [Q₁', conjPolyZ2]
        rwa [Polynomial.natDegree_map_eq_of_injective conjZ2_injective]
      have hQ1'_deg_le : Q₁'.natDegree ≤ Q.natDegree := by
        have := Polynomial.natDegree_le_of_dvd hQ1'_dvd_QZ2 hQZ2_ne
        rwa [hQZ2_deg] at this
      refine ⟨Q₁', hQ1'_prim, hQ1'_irred, hQ1'_deg1, hQ1'_deg_le, hQ1'_dvd_QZ2, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [sq, ← heval_prod]
        exact mul_le_mul_of_nonneg_right hcmp' (norm_nonneg _)
      · rw [hQ1'_pos_eq]; exact hM_Q1_neg
      · rw [hQ1'_neg_eq]; exact hM_Q1_pos.trans' (by norm_num)
      · rw [hQ1'_pos_eq]; exact hM_Q1_neg_ub
      · rw [hQ1'_neg_eq]; exact hM_Q1_pos_ub
      · rw [hQ1'_pos_eq, hQ1'_neg_eq, mul_comm]; exact hM_prod_sq

end ZsqrtdTwoMeasureInfra

/-! ## Section 4A: Separated Grid Points, Resultant Vanishing Criterion, and Conjugate Pigeonhole -/

section ConjugatePigeonhole

/-- Separated-grid property for `r + s √2` (`0 ≤ r, s < R_bd`). -/
theorem zsqrtd2_grid_sep (R_bd : ℕ) (hR : 1 ≤ R_bd)
    {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : r₁ < R_bd) (hs₁ : s₁ < R_bd) (hr₂ : r₂ < R_bd) (hs₂ : s₂ < R_bd)
    (hne : (r₁, s₁) ≠ (r₂, s₂)) :
    (1 / (3 * (R_bd : ℝ)) : ℝ) ≤
      ‖((r₁ : ℂ) + (s₁ : ℂ) * (Real.sqrt 2 : ℂ)) -
        ((r₂ : ℂ) + (s₂ : ℂ) * (Real.sqrt 2 : ℂ))‖ := by
  let a : ℤ := (r₁ : ℤ) - (r₂ : ℤ)
  let b : ℤ := (s₁ : ℤ) - (s₂ : ℤ)
  let x : ℤ√2 := ⟨a, b⟩
  have hx0 : x ≠ 0 := by
    intro hx
    have ha : a = 0 := congrArg Zsqrtd.re hx
    have hb : b = 0 := congrArg Zsqrtd.im hx
    apply hne
    ext <;> omega
  have h1 : (1 : ℝ) ≤ ‖z2ToComplexPos x‖ * ‖z2ToComplexNeg x‖ := one_le_norm_z2ToComplex_mul hx0
  have hdiff : ((r₁ : ℂ) + (s₁ : ℂ) * (Real.sqrt 2 : ℂ)) -
      ((r₂ : ℂ) + (s₂ : ℂ) * (Real.sqrt 2 : ℂ)) = z2ToComplexPos x := by
    rw [z2ToComplexPos_apply, z2ToRealPos_mk]
    dsimp only [x, a, b]
    push_cast
    ring
  have ha_bd : |(a : ℝ)| ≤ (R_bd : ℝ) := by
    rw [abs_le]
    have : -(R_bd : ℤ) ≤ a ∧ a ≤ (R_bd : ℤ) := by omega
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hb_bd : |(b : ℝ)| ≤ (R_bd : ℝ) := by
    rw [abs_le]
    have : -(R_bd : ℤ) ≤ b ∧ b ≤ (R_bd : ℤ) := by omega
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hneg_bd : ‖z2ToComplexNeg x‖ ≤ 3 * (R_bd : ℝ) := by
    calc ‖z2ToComplexNeg x‖ ≤ z2Abs x := norm_z2ToComplexNeg_le_z2Abs x
      _ ≤ |(a : ℝ)| + 2 * |(b : ℝ)| := z2Abs_mk_le a b
      _ ≤ (R_bd : ℝ) + 2 * (R_bd : ℝ) := by linarith only [ha_bd, hb_bd]
      _ = 3 * (R_bd : ℝ) := by ring
  have hR_pos : (0 : ℝ) < 3 * (R_bd : ℝ) := by positivity
  rw [hdiff]
  rw [div_le_iff₀ hR_pos]
  calc (1 : ℝ) ≤ ‖z2ToComplexPos x‖ * ‖z2ToComplexNeg x‖ := h1
    _ ≤ ‖z2ToComplexPos x‖ * (3 * (R_bd : ℝ)) :=
      mul_le_mul_of_nonneg_left hneg_bd (norm_nonneg _)

/-- Coprimality over `Frac(ℤ√2)` when `Qs` is irreducible over `K` and does not divide `P`. -/
theorem z2_isCoprime_K_of_irred_not_dvd {Qs P : Polynomial (ℤ√2)}
    (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hndvd : ¬ Qs ∣ P) :
    IsCoprime (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2))))
      (P.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))) := by
  let K := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K := algebraMap (ℤ√2) K
  have hndvd_K : ¬ (Qs.map ιK ∣ P.map ιK) := fun h =>
    hndvd (z2_prim_dvd_of_map_dvd hQs_prim h)
  let g := EuclideanDomain.gcd (Qs.map ιK) (P.map ιK)
  have hgQ : g ∣ Qs.map ιK := EuclideanDomain.gcd_dvd_left (Qs.map ιK) (P.map ιK)
  have hgP : g ∣ P.map ιK := EuclideanDomain.gcd_dvd_right (Qs.map ιK) (P.map ιK)
  have hgu : IsUnit g := by
    rcases hQs_irred.dvd_iff.mp hgQ with hu | hassoc
    · exact hu
    · exfalso; exact hndvd_K (hassoc.dvd.trans hgP)
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (Qs.map ιK) (P.map ιK)
  rcases hgu with ⟨u, hu⟩
  let cA := EuclideanDomain.gcdA (Qs.map ιK) (P.map ιK) * ((u⁻¹ : (K[X])ˣ) : K[X])
  let cB := EuclideanDomain.gcdB (Qs.map ιK) (P.map ιK) * ((u⁻¹ : (K[X])ˣ) : K[X])
  refine ⟨cA, cB, ?_⟩
  dsimp only [cA, cB]
  calc (EuclideanDomain.gcdA (Qs.map ιK) (P.map ιK) * ((u⁻¹ : (K[X])ˣ) : K[X])) * Qs.map ιK +
        (EuclideanDomain.gcdB (Qs.map ιK) (P.map ιK) * ((u⁻¹ : (K[X])ˣ) : K[X])) * P.map ιK
      = (Qs.map ιK * EuclideanDomain.gcdA (Qs.map ιK) (P.map ιK) +
          P.map ιK * EuclideanDomain.gcdB (Qs.map ιK) (P.map ιK)) * ((u⁻¹ : (K[X])ˣ) : K[X]) := by ring
    _ = g * ((u⁻¹ : (K[X])ˣ) : K[X]) := by rw [← hbez]
    _ = (u : K[X]) * ((u⁻¹ : (K[X])ˣ) : K[X]) := by rw [← hu]
    _ = 1 := by simp

private theorem multiset_prod_le_pow {s : Multiset ℝ} {δ : ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ δ) (hδ : 0 ≤ δ) :
    s.prod ≤ δ ^ s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    exact mul_le_mul ha.2 ih' (Multiset.prod_nonneg (fun x hx => (hs x (Multiset.mem_cons_of_mem hx)).1)) hδ

private theorem multiset_prod_lt_pow {s : Multiset ℝ} {δ : ℝ} (hne : s ≠ 0)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < δ) (hδ : 0 < δ) :
    s.prod < δ ^ s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hne rfl)
  | @cons a s _ =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs_le : s.prod ≤ δ ^ s.card :=
      multiset_prod_le_pow (fun x hx => ⟨(hs x (Multiset.mem_cons_of_mem hx)).1,
        (hs x (Multiset.mem_cons_of_mem hx)).2.le⟩) hδ.le
    calc a * s.prod ≤ a * δ ^ s.card := mul_le_mul_of_nonneg_left hs_le ha.1
      _ < δ * δ ^ s.card := mul_lt_mul_of_pos_right ha.2 (pow_pos hδ s.card)

private theorem complex_norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

private theorem multiset_prod_lt_pow_mul {α : Type*} {s : Multiset α} {f w : α → ℝ} {δ : ℝ}
    (hs : s ≠ 0) (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x < δ * w x)
    (hw : ∀ x ∈ s, (1 : ℝ) ≤ w x) (hδ : 0 < δ) :
    (s.map f).prod < δ ^ s.card * (s.map w).prod := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hs rfl)
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
      Multiset.map_cons, Multiset.prod_cons]
    have ha := hf a (Multiset.mem_cons_self a s)
    have hwa : 0 < w a := by linarith [hw a (Multiset.mem_cons_self a s)]
    rcases eq_or_ne s 0 with rfl | hs_ne
    · simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero,
        mul_one, one_mul]
      exact ha.2
    · have hs_lt := ih hs_ne
        (fun x hx => hf x (Multiset.mem_cons_of_mem hx))
        (fun x hx => hw x (Multiset.mem_cons_of_mem hx))
      have hs_nn : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun y hy => by
        rw [Multiset.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
        exact (hf x (Multiset.mem_cons_of_mem hx)).1
      calc f a * (s.map f).prod
          < (δ * w a) * (δ ^ s.card * (s.map w).prod) :=
            mul_lt_mul'' ha.2 hs_lt ha.1 hs_nn
        _ = δ * δ ^ s.card * (w a * (s.map w).prod) := by ring

private theorem multiset_prod_map_pow {α : Type*} (s : Multiset α) (w : α → ℝ) (n : ℕ) :
    (s.map (fun x => w x ^ n)).prod = ((s.map w).prod) ^ n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih, mul_pow]

/-- If `Qs` is primitive, irreducible over `Frac(ℤ√2)`, and `P` has small values at all roots of
`Qs.map z2ToComplexPos` and `Qs.map z2ToComplexNeg` (scaled by `(max 1 ‖root‖) ^ D₀`),
then `Qs ∣ P` in `ℤ√2[X]`. -/
theorem z2_dvd_of_roots_eval_lt {Qs P : Polynomial (ℤ√2)}
    (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree)
    {D₀ : ℕ} (hP_deg : P.natDegree ≤ D₀)
    {M_Q : ℝ} (hMQ_ge1 : 1 ≤ M_Q)
    (hM_prod : (Qs.map z2ToComplexPos).mahlerMeasure * (Qs.map z2ToComplexNeg).mahlerMeasure ≤ M_Q ^ 2)
    (hroot_pos : ∀ α ∈ (Qs.map z2ToComplexPos).roots,
      ‖(P.map z2ToComplexPos).eval α‖ <
        (2 * (3 * M_Q) ^ (D₀ / Qs.natDegree + 1))⁻¹ * (max 1 ‖α‖) ^ D₀)
    (hroot_neg : ∀ β ∈ (Qs.map z2ToComplexNeg).roots,
      ‖(P.map z2ToComplexNeg).eval β‖ <
        (2 * (3 * M_Q) ^ (D₀ / Qs.natDegree + 1))⁻¹ * (max 1 ‖β‖) ^ D₀) :
    Qs ∣ P := by
  by_contra hndvd
  let K := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K := algebraMap (ℤ√2) K
  have hcop := z2_isCoprime_K_of_irred_not_dvd hQs_prim hQs_irred hndvd
  let d_star : ℕ := Qs.natDegree
  let res : ℤ√2 := Qs.resultant P d_star D₀
  have hres_ne : res ≠ 0 := by
    intro hres0
    have hpos_res0 : z2ToComplexPos res = 0 := by rw [hres0, map_zero]
    have hmap_res : z2ToComplexPos res =
        (Qs.map z2ToComplexPos).resultant (P.map z2ToComplexPos) d_star D₀ := by
      dsimp only [res]
      rw [Polynomial.resultant_map_map]
    rw [hmap_res] at hpos_res0
    have hsplits : (Qs.map z2ToComplexPos).Splits := IsAlgClosed.splits _
    have hdeg_pos : (Qs.map z2ToComplexPos).natDegree = d_star :=
      Polynomial.natDegree_map_eq_of_injective z2ToComplexPos_injective (p := Qs)
    have hdeg_P_pos : (P.map z2ToComplexPos).natDegree ≤ D₀ :=
      Polynomial.natDegree_map_le.trans hP_deg
    have hprod_eq := Polynomial.resultant_eq_prod_eval (Qs.map z2ToComplexPos)
      (P.map z2ToComplexPos) D₀ hdeg_P_pos hsplits
    rw [hdeg_pos] at hprod_eq
    rw [hprod_eq] at hpos_res0
    have hlc_ne : (Qs.map z2ToComplexPos).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h0 =>
        hQs_prim.ne_zero (Polynomial.map_injective _ z2ToComplexPos_injective (by simpa using h0)))
    rcases mul_eq_zero.mp hpos_res0 with hlc0 | hroots0
    · exact hlc_ne (eq_zero_of_pow_eq_zero hlc0)
    · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroots0
      rcases hroots0 with ⟨α, hα_mem, hPα0⟩
      have hQα0 : (Qs.map z2ToComplexPos).eval α = 0 :=
        Polynomial.isRoot_of_mem_roots hα_mem
      have hclear : ∀ (f : Polynomial K), ∃ (c : ℤ√2) (f₀ : Polynomial (ℤ√2)),
          c ≠ 0 ∧ Polynomial.C (ιK c) * f = f₀.map ιK := by
        intro f
        have hfin : ∀ (s : Finset ℕ), ∃ (c : ℤ√2), c ≠ 0 ∧
            ∀ j ∈ s, ∃ a : ℤ√2, ιK c * f.coeff j = ιK a := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨1, one_ne_zero, fun _ h => by simp at h⟩
          | @insert j s hj ih =>
            obtain ⟨c, hc0, hc⟩ := ih
            obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (ℤ√2)) (f.coeff j)
            have hb0 : (b : ℤ√2) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
            refine ⟨c * b, mul_ne_zero hc0 hb0, fun m hm => ?_⟩
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · refine ⟨c * a, ?_⟩
              calc ιK (c * b) * f.coeff m = ιK c * (f.coeff m * ιK b) := by
                    rw [map_mul]; ring
                _ = ιK c * ιK a := by rw [hab]
                _ = ιK (c * a) := (map_mul ιK c a).symm
            · obtain ⟨a', ha'⟩ := hc m hm'
              refine ⟨a' * b, ?_⟩
              calc ιK (c * b) * f.coeff m = (ιK c * f.coeff m) * ιK b := by
                    rw [map_mul]; ring
                _ = ιK a' * ιK b := by rw [ha']
                _ = ιK (a' * b) := (map_mul ιK a' b).symm
        obtain ⟨c, hc0, hc⟩ := hfin f.support
        choose a ha using hc
        let f₀ : Polynomial (ℤ√2) :=
          ∑ j ∈ f.support.attach, Polynomial.C (a j.1 j.2) * Polynomial.X ^ j.1
        refine ⟨c, f₀, hc0, ?_⟩
        rw [← Polynomial.smul_eq_C_mul]
        ext n
        rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map]
        dsimp only [f₀]
        change _ = ιK ((Polynomial.lcoeff (ℤ√2) n) _)
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, map_sum]
        by_cases hn : n ∈ f.support
        · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun y _ hy => by
              simp [show n ≠ y.1 from fun h => hy (Subtype.ext h.symm)])
            (fun habs => (habs (Finset.mem_attach _ _)).elim)]
          simp [ha n hn]
        · rw [Finset.sum_eq_zero (fun y _ => by
              simp [show n ≠ y.1 from fun h => hn (h ▸ y.2)])]
          simp [Polynomial.notMem_support_iff.mp hn]
      rcases hcop with ⟨A, B, hAB⟩
      obtain ⟨c₁, A₀, hc₁, hA₀⟩ := hclear A
      obtain ⟨c₂, B₀, hc₂, hB₀⟩ := hclear B
      have hAB_mul := congrArg (fun p => Polynomial.C (ιK (c₁ * c₂)) * p) hAB
      have hLHS : Polynomial.C (ιK (c₁ * c₂)) * (A * Qs.map ιK + B * P.map ιK) =
          ((Polynomial.C c₂ * A₀) * Qs + (Polynomial.C c₁ * B₀) * P).map ιK := by
        calc Polynomial.C (ιK (c₁ * c₂)) * (A * Qs.map ιK + B * P.map ιK)
            = (Polynomial.C (ιK c₂) * (Polynomial.C (ιK c₁) * A)) * Qs.map ιK +
              (Polynomial.C (ιK c₁) * (Polynomial.C (ιK c₂) * B)) * P.map ιK := by
                rw [map_mul, Polynomial.C_mul]; ring
          _ = (Polynomial.C (ιK c₂) * A₀.map ιK) * Qs.map ιK +
              (Polynomial.C (ιK c₁) * B₀.map ιK) * P.map ιK := by rw [hA₀, hB₀]
          _ = ((Polynomial.C c₂ * A₀) * Qs + (Polynomial.C c₁ * B₀) * P).map ιK := by
                simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      have hRHS : Polynomial.C (ιK (c₁ * c₂)) * 1 = (Polynomial.C (c₁ * c₂)).map ιK := by
        simp only [mul_one, Polynomial.map_C]
      rw [hLHS, hRHS] at hAB_mul
      have hAB_Z2 := Polynomial.map_injective ιK (IsFractionRing.injective (ℤ√2) K) hAB_mul
      have hAB_C := congrArg (fun p => (p.map z2ToComplexPos).eval α) hAB_Z2
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        hQα0, hPα0, mul_zero, add_zero] at hAB_C
      have hc12 : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁ hc₂
      exact hc12 (z2ToComplexPos_injective (by simpa [map_zero] using hAB_C.symm))
  have hnorm_ge1 : (1 : ℝ) ≤ ‖z2ToComplexPos res‖ * ‖z2ToComplexNeg res‖ :=
    one_le_norm_z2ToComplex_mul hres_ne
  let δ : ℝ := (2 * (3 * M_Q) ^ (D₀ / d_star + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hsplits_pos : (Qs.map z2ToComplexPos).Splits := IsAlgClosed.splits _
  have hsplits_neg : (Qs.map z2ToComplexNeg).Splits := IsAlgClosed.splits _
  have hdeg_pos : (Qs.map z2ToComplexPos).natDegree = d_star :=
    Polynomial.natDegree_map_eq_of_injective z2ToComplexPos_injective (p := Qs)
  have hdeg_neg : (Qs.map z2ToComplexNeg).natDegree = d_star :=
    Polynomial.natDegree_map_eq_of_injective z2ToComplexNeg_injective (p := Qs)
  have hcard_pos : (Qs.map z2ToComplexPos).roots.card = d_star := by
    rw [← hsplits_pos.natDegree_eq_card_roots, hdeg_pos]
  have hcard_neg : (Qs.map z2ToComplexNeg).roots.card = d_star := by
    rw [← hsplits_neg.natDegree_eq_card_roots, hdeg_neg]
  have hpos_eval_eq := Polynomial.resultant_eq_prod_eval (Qs.map z2ToComplexPos)
    (P.map z2ToComplexPos) D₀ (Polynomial.natDegree_map_le.trans hP_deg) hsplits_pos
  have hneg_eval_eq := Polynomial.resultant_eq_prod_eval (Qs.map z2ToComplexNeg)
    (P.map z2ToComplexNeg) D₀ (Polynomial.natDegree_map_le.trans hP_deg) hsplits_neg
  rw [hdeg_pos] at hpos_eval_eq
  rw [hdeg_neg] at hneg_eval_eq
  have hpos_ub : ‖z2ToComplexPos res‖ < (Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ * δ ^ d_star := by
    have hmap_res : z2ToComplexPos res =
        (Qs.map z2ToComplexPos).resultant (P.map z2ToComplexPos) d_star D₀ := by
      dsimp only [res]; rw [Polynomial.resultant_map_map]
    rw [hmap_res, hpos_eval_eq, norm_mul, norm_pow, complex_norm_multiset_prod, Multiset.map_map]
    have hroots_ne : (Qs.map z2ToComplexPos).roots ≠ 0 := by
      intro h0
      have hcard0 := congrArg Multiset.card h0
      simp only [Multiset.card_zero, hcard_pos] at hcard0
      omega
    have hprod_lt : ((Qs.map z2ToComplexPos).roots.map
        (fun a => ‖(P.map z2ToComplexPos).eval a‖)).prod <
        δ ^ d_star * (((Qs.map z2ToComplexPos).roots.map (fun a => max 1 ‖a‖)).prod) ^ D₀ := by
      have h1 := multiset_prod_lt_pow_mul hroots_ne
        (fun a ha => ⟨norm_nonneg _, hroot_pos a ha⟩)
        (fun a _ => one_le_pow₀ (le_max_left 1 ‖a‖)) hδ_pos
      rwa [hcard_pos, multiset_prod_map_pow] at h1
    have hlc_pos : 0 < ‖(Qs.map z2ToComplexPos).leadingCoeff‖ := by
      rw [norm_pos_iff]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 =>
        hQs_prim.ne_zero (Polynomial.map_injective _ z2ToComplexPos_injective (by simpa using h0)))
    have hM_eq : ‖(Qs.map z2ToComplexPos).leadingCoeff‖ *
        ((Qs.map z2ToComplexPos).roots.map (fun a => max 1 ‖a‖)).prod =
        (Qs.map z2ToComplexPos).mahlerMeasure :=
      (Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots _).symm
    calc ‖(Qs.map z2ToComplexPos).leadingCoeff‖ ^ D₀ *
          ((Qs.map z2ToComplexPos).roots.map (fun a => ‖(P.map z2ToComplexPos).eval a‖)).prod
        < ‖(Qs.map z2ToComplexPos).leadingCoeff‖ ^ D₀ *
            (δ ^ d_star * (((Qs.map z2ToComplexPos).roots.map (fun a => max 1 ‖a‖)).prod) ^ D₀) :=
          mul_lt_mul_of_pos_left hprod_lt (pow_pos hlc_pos D₀)
      _ = (‖(Qs.map z2ToComplexPos).leadingCoeff‖ *
            ((Qs.map z2ToComplexPos).roots.map (fun a => max 1 ‖a‖)).prod) ^ D₀ * δ ^ d_star := by
          rw [mul_pow]; ring
      _ = (Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ * δ ^ d_star := by rw [hM_eq]
  have hneg_ub : ‖z2ToComplexNeg res‖ < (Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀ * δ ^ d_star := by
    have hmap_res : z2ToComplexNeg res =
        (Qs.map z2ToComplexNeg).resultant (P.map z2ToComplexNeg) d_star D₀ := by
      dsimp only [res]; rw [Polynomial.resultant_map_map]
    rw [hmap_res, hneg_eval_eq, norm_mul, norm_pow, complex_norm_multiset_prod, Multiset.map_map]
    have hroots_ne : (Qs.map z2ToComplexNeg).roots ≠ 0 := by
      intro h0
      have hcard0 := congrArg Multiset.card h0
      simp only [Multiset.card_zero, hcard_neg] at hcard0
      omega
    have hprod_lt : ((Qs.map z2ToComplexNeg).roots.map
        (fun a => ‖(P.map z2ToComplexNeg).eval a‖)).prod <
        δ ^ d_star * (((Qs.map z2ToComplexNeg).roots.map (fun a => max 1 ‖a‖)).prod) ^ D₀ := by
      have h1 := multiset_prod_lt_pow_mul hroots_ne
        (fun b hb => ⟨norm_nonneg _, hroot_neg b hb⟩)
        (fun b _ => one_le_pow₀ (le_max_left 1 ‖b‖)) hδ_pos
      rwa [hcard_neg, multiset_prod_map_pow] at h1
    have hlc_pos : 0 < ‖(Qs.map z2ToComplexNeg).leadingCoeff‖ := by
      rw [norm_pos_iff]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 =>
        hQs_prim.ne_zero (Polynomial.map_injective _ z2ToComplexNeg_injective (by simpa using h0)))
    have hM_eq : ‖(Qs.map z2ToComplexNeg).leadingCoeff‖ *
        ((Qs.map z2ToComplexNeg).roots.map (fun a => max 1 ‖a‖)).prod =
        (Qs.map z2ToComplexNeg).mahlerMeasure :=
      (Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots _).symm
    calc ‖(Qs.map z2ToComplexNeg).leadingCoeff‖ ^ D₀ *
          ((Qs.map z2ToComplexNeg).roots.map (fun a => ‖(P.map z2ToComplexNeg).eval a‖)).prod
        < ‖(Qs.map z2ToComplexNeg).leadingCoeff‖ ^ D₀ *
            (δ ^ d_star * (((Qs.map z2ToComplexNeg).roots.map (fun a => max 1 ‖a‖)).prod) ^ D₀) :=
          mul_lt_mul_of_pos_left hprod_lt (pow_pos hlc_pos D₀)
      _ = (‖(Qs.map z2ToComplexNeg).leadingCoeff‖ *
            ((Qs.map z2ToComplexNeg).roots.map (fun a => max 1 ‖a‖)).prod) ^ D₀ * δ ^ d_star := by
          rw [mul_pow]; ring
      _ = (Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀ * δ ^ d_star := by rw [hM_eq]
  have hprod_lt1 : ‖z2ToComplexPos res‖ * ‖z2ToComplexNeg res‖ < 1 := by
    have hD0_le : D₀ ≤ d_star * (D₀ / d_star + 1) := by
      have hdiv := Nat.div_add_mod D₀ d_star
      have hmod := Nat.mod_lt D₀ (by omega : 0 < d_star)
      have hmul : d_star * (D₀ / d_star + 1) = d_star * (D₀ / d_star) + d_star := by ring
      omega
    have hMQ2_ge1 : 1 ≤ M_Q ^ 2 := one_le_pow₀ hMQ_ge1
    have hM_pow : (Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ *
        (Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀ ≤ (M_Q ^ 2) ^ (d_star * (D₀ / d_star + 1)) := by
      calc (Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ * (Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀
          = ((Qs.map z2ToComplexPos).mahlerMeasure * (Qs.map z2ToComplexNeg).mahlerMeasure) ^ D₀ := by
            rw [← mul_pow]
        _ ≤ (M_Q ^ 2) ^ D₀ :=
            pow_le_pow_left₀ (mul_nonneg (Polynomial.mahlerMeasure_nonneg _) (Polynomial.mahlerMeasure_nonneg _))
              hM_prod D₀
        _ ≤ (M_Q ^ 2) ^ (d_star * (D₀ / d_star + 1)) :=
            pow_le_pow_right₀ hMQ2_ge1 hD0_le
    have hδ_sq_le : ((3 * M_Q) ^ (D₀ / d_star + 1)) ^ 2 * δ ^ 2 ≤ (1 / 4 : ℝ) := by
      dsimp only [δ]
      rw [inv_pow, mul_pow]
      have hpos_m : 0 < ((3 * M_Q) ^ (D₀ / d_star + 1)) ^ 2 := by positivity
      field_simp [hpos_m.ne']
      norm_num
    have hM_to_3M : (M_Q ^ 2) ^ (d_star * (D₀ / d_star + 1)) ≤
        (((3 * M_Q) ^ (D₀ / d_star + 1)) ^ 2) ^ d_star := by
      have h1 : M_Q ^ 2 ≤ (3 * M_Q) ^ 2 := by
        have : M_Q ≤ 3 * M_Q := by linarith only [hMQ_ge1]
        exact pow_le_pow_left₀ (by positivity) this 2
      calc (M_Q ^ 2) ^ (d_star * (D₀ / d_star + 1))
          = ((M_Q ^ 2) ^ (D₀ / d_star + 1)) ^ d_star := by rw [mul_comm, pow_mul]
        _ ≤ (((3 * M_Q) ^ 2) ^ (D₀ / d_star + 1)) ^ d_star := by
            refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _) _
        _ = (((3 * M_Q) ^ (D₀ / d_star + 1)) ^ 2) ^ d_star := by
            congr 1; rw [← pow_mul, mul_comm 2, pow_mul]
    have hmul_strict : ‖z2ToComplexPos res‖ * ‖z2ToComplexNeg res‖ <
        ((Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ * δ ^ d_star) *
          ((Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀ * δ ^ d_star) := by
      have h2_pos : 0 < ‖z2ToComplexNeg res‖ := by
        by_contra h0
        have heq0 : ‖z2ToComplexNeg res‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [heq0, mul_zero] at hnorm_ge1
        linarith
      exact mul_lt_mul hpos_ub hneg_ub.le h2_pos
        (mul_nonneg (pow_nonneg (Polynomial.mahlerMeasure_nonneg _) D₀) (pow_nonneg hδ_pos.le d_star))
    calc ‖z2ToComplexPos res‖ * ‖z2ToComplexNeg res‖
        < ((Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ * δ ^ d_star) *
            ((Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀ * δ ^ d_star) := hmul_strict
      _ = ((Qs.map z2ToComplexPos).mahlerMeasure ^ D₀ * (Qs.map z2ToComplexNeg).mahlerMeasure ^ D₀) *
            (δ ^ 2) ^ d_star := by
          rw [← pow_mul]; ring
      _ ≤ (((3 * M_Q) ^ (D₀ / d_star + 1)) ^ 2) ^ d_star * (δ ^ 2) ^ d_star := by
          gcongr
          exact hM_pow.trans hM_to_3M
      _ = (((3 * M_Q) ^ (D₀ / d_star + 1)) ^ 2 * δ ^ 2) ^ d_star := by rw [← mul_pow]
      _ ≤ (1 / 4 : ℝ) ^ d_star := pow_le_pow_left₀ (by positivity) hδ_sq_le d_star
      _ ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hQs_deg
      _ < 1 := by norm_num
  linarith only [hnorm_ge1, hprod_lt1]

/-- Bound `max 1 ‖α‖ ≤ Q.mahlerMeasure` for any root `α` of `P ∣ Q.map ℂ` where `1 ≤ ‖Q.leadingCoeff‖`. -/
theorem root_max_one_norm_le_mahlerMeasure_of_dvd {Q : ℤ[X]} (hQ_ne : Q ≠ 0)
    {P : Polynomial (ℤ√2)} (hP_dvd : P ∣ Q.map (Int.castRingHom (ℤ√2)))
    (σ : ℤ√2 →+* ℂ) (hσ_int : ∀ n : ℤ, σ (n : ℤ√2) = (n : ℂ))
    {α : ℂ} (hα : α ∈ (P.map σ).roots) :
    max 1 ‖α‖ ≤ (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQC_ne : QC ≠ 0 := fun h0 =>
    hQ_ne (Polynomial.map_injective _ Int.cast_injective (by simpa [QC] using h0))
  have hQ_map_σ : (Q.map (Int.castRingHom (ℤ√2))).map σ = QC := by
    rw [Polynomial.map_map]; congr 1; ext n; exact hσ_int n
  have hP_dvd_C : P.map σ ∣ QC := by
    rw [← hQ_map_σ]; exact Polynomial.map_dvd σ hP_dvd
  have hPα0 : (P.map σ).eval α = 0 :=
    Polynomial.isRoot_of_mem_roots hα
  have hQα0 : QC.eval α = 0 := by
    rcases hP_dvd_C with ⟨G, hG⟩
    rw [hG, Polynomial.eval_mul, hPα0, zero_mul]
  have hα_QC : α ∈ QC.roots := (Polynomial.mem_roots hQC_ne).mpr hQα0
  have hcons := Multiset.cons_erase hα_QC
  have hprod_ge : max 1 ‖α‖ ≤ (QC.roots.map (fun a => max 1 ‖a‖)).prod := by
    conv_rhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
    have hrest : (1 : ℝ) ≤ ((QC.roots.erase α).map (fun a => max 1 ‖a‖)).prod :=
      Multiset.one_le_prod (fun x hx => by
        rw [Multiset.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; exact le_max_left 1 ‖a‖)
    exact le_mul_of_one_le_right (by positivity) hrest
  have hlc1 : 1 ≤ ‖QC.leadingCoeff‖ := by
    dsimp only [QC]
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  exact hprod_ge.trans (Polynomial.prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc1)

/-- Coefficient-height evaluation bound for `P.map σ` at `z : ℂ`. -/
theorem norm_eval_z2_poly_le {P : Polynomial (ℤ√2)} {D₀ : ℕ} (hdeg : P.natDegree ≤ D₀)
    {C_coeff : ℝ} (hC_nonneg : 0 ≤ C_coeff) (hcoeff : ∀ i, z2Abs (P.coeff i) ≤ C_coeff)
    (σ : ℤ√2 →+* ℂ) (hσ : ∀ x, ‖σ x‖ ≤ z2Abs x) (z : ℂ) :
    ‖(P.map σ).eval z‖ ≤ ((D₀ : ℝ) + 1) * C_coeff * (max 1 ‖z‖) ^ D₀ := by
  have hdeg_map : (P.map σ).natDegree < D₀ + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hdeg)
  rw [Polynomial.eval_eq_sum_range' hdeg_map]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (D₀ + 1),
      ‖(P.map σ).coeff i * z ^ i‖ ≤ C_coeff * (max 1 ‖z‖) ^ D₀ := by
    intro i hi
    have hi_le : i ≤ D₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖σ (P.coeff i)‖ ≤ C_coeff := (hσ (P.coeff i)).trans (hcoeff i)
    have hz : ‖z‖ ^ i ≤ (max 1 ‖z‖) ^ D₀ := by
      calc ‖z‖ ^ i ≤ (max 1 ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖z‖) i
        _ ≤ (max 1 ‖z‖) ^ D₀ := pow_le_pow_right₀ (le_max_left 1 ‖z‖) hi_le
    exact mul_le_mul hc hz (pow_nonneg (norm_nonneg _) i) hC_nonneg
  calc ∑ i ∈ Finset.range (D₀ + 1), ‖(P.map σ).coeff i * z ^ i‖
      ≤ ∑ _i ∈ Finset.range (D₀ + 1), C_coeff * (max 1 ‖z‖) ^ D₀ := Finset.sum_le_sum hterm
    _ = ((D₀ : ℝ) + 1) * C_coeff * (max 1 ‖z‖) ^ D₀ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem derivPolyZ2_sub (K L d : ℕ) (c₁ c₂ : Fin K → Fin L → Fin d → ℤ) (r s t : ℕ) :
    derivPolyZ2 K L d (fun k l j => c₁ k l j - c₂ k l j) r s t =
      derivPolyZ2 K L d c₁ r s t - derivPolyZ2 K L d c₂ r s t := by
  dsimp only [derivPolyZ2]
  simp only [Int.cast_sub, mul_sub, map_sub, sub_mul, ← Finset.sum_sub_distrib]

private theorem exists_pigeon_box_step
    {Q : ℤ[X]} (hQ_ne : Q ≠ 0)
    {Qs : Polynomial (ℤ√2)} (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree)
    (hQs_dvd : Qs ∣ Q.map (Int.castRingHom (ℤ√2)))
    (d_star R₀ T K L D₀ q_deg B_pigeon : ℕ)
    (M_Q U₀ δ_res C_box : ℝ)
    (hd_star_eq : d_star = Qs.natDegree)
    (hR₀_ge1 : 1 ≤ R₀) (hT_ge1 : 1 ≤ T) (hK_ge1 : 1 ≤ K) (hL_ge1 : 1 ≤ L)
    (hKL_eq : K * L = 6 * R₀ ^ 2 * T)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hMQ_ge1 : 1 ≤ M_Q)
    (hMQ_def : M_Q = (Q.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hM_prod : (Qs.map z2ToComplexPos).mahlerMeasure * (Qs.map z2ToComplexNeg).mahlerMeasure ≤
      M_Q ^ 2)
    (hδ_eq : δ_res = (2 * (3 * M_Q) ^ q_deg)⁻¹)
    (hU₀_eq : U₀ = ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) *
      ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀))
    (hU₀_nn : 0 ≤ U₀)
    (hC_eq : C_box = 4 * U₀ / δ_res + 5)
    (hB_eq : B_pigeon = Nat.ceil (C_box ^ 2) + 1)
    (hBp_ge1 : 1 ≤ B_pigeon) :
    ∃ c : Fin K → Fin L → Fin d_star → ℤ,
      (∃ k l j, c k l j ≠ 0) ∧
      (∀ k l j, |(c k l j : ℝ)| ≤ (B_pigeon : ℝ)) ∧
      (∀ (r s t : ℕ), r < R₀ → s < R₀ → t < T → Qs ∣ derivPolyZ2 K L d_star c r s t) := by
  subst hd_star_eq
  have hδ_pos : 0 < δ_res := by
    rw [hδ_eq]; positivity
  have hCbox_pos : 0 < C_box := by
    rw [hC_eq]; positivity
  have hsplits_pos : (Qs.map z2ToComplexPos).Splits := IsAlgClosed.splits _
  have hsplits_neg : (Qs.map z2ToComplexNeg).Splits := IsAlgClosed.splits _
  have hcard_pos : (Qs.map z2ToComplexPos).roots.toList.length = Qs.natDegree := by
    rw [Multiset.length_toList, ← hsplits_pos.natDegree_eq_card_roots]
    exact Polynomial.natDegree_map_eq_of_injective z2ToComplexPos_injective (p := Qs)
  have hcard_neg : (Qs.map z2ToComplexNeg).roots.toList.length = Qs.natDegree := by
    rw [Multiset.length_toList, ← hsplits_neg.natDegree_eq_card_roots]
    exact Polynomial.natDegree_map_eq_of_injective z2ToComplexNeg_injective (p := Qs)
  let α_root : Fin Qs.natDegree → ℂ := fun i =>
    (Qs.map z2ToComplexPos).roots.toList[i.1]'(by omega)
  let β_root : Fin Qs.natDegree → ℂ := fun i =>
    (Qs.map z2ToComplexNeg).roots.toList[i.1]'(by omega)
  have hα_mem : ∀ i : Fin Qs.natDegree, α_root i ∈ (Qs.map z2ToComplexPos).roots := fun i =>
    Multiset.mem_toList.mp (List.getElem_mem _)
  have hβ_mem : ∀ i : Fin Qs.natDegree, β_root i ∈ (Qs.map z2ToComplexNeg).roots := fun i =>
    Multiset.mem_toList.mp (List.getElem_mem _)
  have hmem_α : ∀ α ∈ (Qs.map z2ToComplexPos).roots, ∃ i : Fin Qs.natDegree, α_root i = α := by
    intro α hα
    rw [← Multiset.mem_toList] at hα
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hα
    exact ⟨⟨k, by omega⟩, heq⟩
  have hmem_β : ∀ β ∈ (Qs.map z2ToComplexNeg).roots, ∃ i : Fin Qs.natDegree, β_root i = β := by
    intro β hβ
    rw [← Multiset.mem_toList] at hβ
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hβ
    exact ⟨⟨k, by omega⟩, heq⟩
  let M_box : ℕ := Nat.ceil (U₀ * (B_pigeon : ℝ) / (δ_res / 2)) + 1
  let step : ℝ := δ_res / 2
  have hstep_pos : 0 < step := by positivity
  let evalCoord : (Fin K → Fin L → Fin Qs.natDegree → Fin (B_pigeon + 1)) →
      (Fin R₀ × Fin R₀ × Fin T × Fin Qs.natDegree × Fin 4) → ℝ := fun c ⟨r, s, t, i, coord⟩ =>
    let P := derivPolyZ2 K L Qs.natDegree (fun k l j => (c k l j : ℤ)) r.1 s.1 t.1
    match coord with
    | ⟨0, _⟩ => ((P.map z2ToComplexPos).eval (α_root i)).re / (max 1 ‖α_root i‖) ^ D₀
    | ⟨1, _⟩ => ((P.map z2ToComplexPos).eval (α_root i)).im / (max 1 ‖α_root i‖) ^ D₀
    | ⟨2, _⟩ => ((P.map z2ToComplexNeg).eval (β_root i)).re / (max 1 ‖β_root i‖) ^ D₀
    | ⟨3, _⟩ => ((P.map z2ToComplexNeg).eval (β_root i)).im / (max 1 ‖β_root i‖) ^ D₀
  have heval_bd : ∀ c idx, |evalCoord c idx| ≤ U₀ * (B_pigeon : ℝ) := by
    intro c ⟨r, s, t, i, coord⟩
    let c_int : Fin K → Fin L → Fin Qs.natDegree → ℤ := fun k l j => (c k l j : ℤ)
    let P := derivPolyZ2 K L Qs.natDegree c_int r.1 s.1 t.1
    have hc_bd : ∀ k l j, |(c_int k l j : ℝ)| ≤ (B_pigeon : ℝ) := fun k l j => by
      rw [abs_of_nonneg (by positivity)]
      dsimp only [c_int]
      exact_mod_cast Nat.lt_succ_iff.mp (c k l j).isLt
    have hP_deg : P.natDegree ≤ D₀ := by
      refine (natDegree_derivPolyZ2_le K L Qs.natDegree c_int r.1 s.1 t.1).trans ?_
      rw [hD₀_eq]
      have hr : r.1 ≤ R₀ := r.isLt.le
      have hs : s.1 ≤ R₀ := s.isLt.le
      nlinarith
    let C_coeff : ℝ := (K : ℝ) * (L : ℝ) * (Qs.natDegree : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
      (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) * (B_pigeon : ℝ)
    have hC_coeff_nn : 0 ≤ C_coeff := by positivity
    have hcoeff_bd : ∀ m, z2Abs (P.coeff m) ≤ C_coeff := fun m => by
      refine (z2Abs_coeff_derivPolyZ2_le K L Qs.natDegree B_pigeon c_int hc_bd r.1 s.1 t.1 m).trans ?_
      dsimp only [C_coeff]
      have ht_le : ((K : ℝ) + 2 * (L : ℝ)) ^ t.1 ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ T :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ K + 2 * L)) t.isLt.le
      have h2_le : (2 : ℝ) ^ (K * r.1 + 2 * L * s.1) ≤ (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) :=
        pow_le_pow_right₀ (by norm_num) (by
          have hr : r.1 ≤ R₀ := r.isLt.le; have hs : s.1 ≤ R₀ := s.isLt.le; nlinarith)
      gcongr
    have hα_pow_pos : 0 < (max 1 ‖α_root i‖) ^ D₀ := pow_pos (by positivity) D₀
    have hβ_pow_pos : 0 < (max 1 ‖β_root i‖) ^ D₀ := pow_pos (by positivity) D₀
    have hnorm_pos : ‖(P.map z2ToComplexPos).eval (α_root i)‖ / (max 1 ‖α_root i‖) ^ D₀ ≤
        U₀ * (B_pigeon : ℝ) := by
      have hev := norm_eval_z2_poly_le hP_deg hC_coeff_nn hcoeff_bd z2ToComplexPos
        norm_z2ToComplexPos_le_z2Abs (α_root i)
      rw [div_le_iff₀ hα_pow_pos]
      calc ‖(P.map z2ToComplexPos).eval (α_root i)‖
          ≤ ((D₀ : ℝ) + 1) * C_coeff * (max 1 ‖α_root i‖) ^ D₀ := hev
        _ = (U₀ * (B_pigeon : ℝ)) * (max 1 ‖α_root i‖) ^ D₀ := by
            rw [hU₀_eq]; dsimp only [C_coeff]; ring
    have hnorm_neg : ‖(P.map z2ToComplexNeg).eval (β_root i)‖ / (max 1 ‖β_root i‖) ^ D₀ ≤
        U₀ * (B_pigeon : ℝ) := by
      have hev := norm_eval_z2_poly_le hP_deg hC_coeff_nn hcoeff_bd z2ToComplexNeg
        norm_z2ToComplexNeg_le_z2Abs (β_root i)
      rw [div_le_iff₀ hβ_pow_pos]
      calc ‖(P.map z2ToComplexNeg).eval (β_root i)‖
          ≤ ((D₀ : ℝ) + 1) * C_coeff * (max 1 ‖β_root i‖) ^ D₀ := hev
        _ = (U₀ * (B_pigeon : ℝ)) * (max 1 ‖β_root i‖) ^ D₀ := by
            rw [hU₀_eq]; dsimp only [C_coeff]; ring
    fin_cases coord <;> dsimp only [evalCoord]
    · rw [abs_div, abs_of_pos hα_pow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hα_pow_pos.le).trans hnorm_pos
    · rw [abs_div, abs_of_pos hα_pow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hα_pow_pos.le).trans hnorm_pos
    · rw [abs_div, abs_of_pos hβ_pow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hβ_pow_pos.le).trans hnorm_neg
    · rw [abs_div, abs_of_pos hβ_pow_pos]
      exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hβ_pow_pos.le).trans hnorm_neg
  have hbox_nat : ∀ c idx, (0 : ℤ) ≤ Int.floor (evalCoord c idx / step) + (M_box : ℤ) ∧
      Int.floor (evalCoord c idx / step) + (M_box : ℤ) < ((2 * M_box + 1 : ℕ) : ℤ) := by
    intro c idx
    have hbd := heval_bd c idx
    have hdiv_bd : |evalCoord c idx / step| ≤ U₀ * (B_pigeon : ℝ) / step := by
      rw [abs_div, abs_of_pos hstep_pos]
      exact div_le_div_of_nonneg_right hbd hstep_pos.le
    have hM_ge : U₀ * (B_pigeon : ℝ) / step < (M_box : ℝ) := by
      dsimp only [M_box, step]
      have := Nat.le_ceil (U₀ * (B_pigeon : ℝ) / (δ_res / 2))
      push_cast; linarith
    have h1 : -(M_box : ℝ) ≤ evalCoord c idx / step := by linarith [(abs_le.mp hdiv_bd).1, hM_ge]
    have h2 : evalCoord c idx / step < (M_box : ℝ) + 1 := by linarith [(abs_le.mp hdiv_bd).2, hM_ge]
    have hf1 : -(M_box : ℤ) ≤ Int.floor (evalCoord c idx / step) :=
      Int.le_floor.mpr (by exact_mod_cast h1)
    have hf2 : Int.floor (evalCoord c idx / step) < (M_box : ℤ) + 1 :=
      Int.floor_lt.mpr (by exact_mod_cast h2)
    push_cast
    omega
  let boxMap : (Fin K → Fin L → Fin Qs.natDegree → Fin (B_pigeon + 1)) →
      (Fin R₀ × Fin R₀ × Fin T × Fin Qs.natDegree × Fin 4 → Fin (2 * M_box + 1)) := fun c idx =>
    ⟨(Int.floor (evalCoord c idx / step) + (M_box : ℤ)).toNat, by
      have h := hbox_nat c idx
      omega⟩
  have hcard_lt : Fintype.card (Fin R₀ × Fin R₀ × Fin T × Fin Qs.natDegree × Fin 4 → Fin (2 * M_box + 1)) <
      Fintype.card (Fin K → Fin L → Fin Qs.natDegree → Fin (B_pigeon + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hbox_le : (2 * M_box + 1 : ℝ) ≤ C_box * ((B_pigeon : ℝ) + 1) := by
      have hceil_lt : (Nat.ceil (U₀ * (B_pigeon : ℝ) / (δ_res / 2)) : ℝ) <
          U₀ * (B_pigeon : ℝ) / (δ_res / 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2M : (2 * M_box + 1 : ℝ) < (4 * U₀ / δ_res) * (B_pigeon : ℝ) + 5 := by
        dsimp only [M_box]
        push_cast
        have hdiv : 2 * (U₀ * (B_pigeon : ℝ) / (δ_res / 2)) = (4 * U₀ / δ_res) * (B_pigeon : ℝ) := by
          field_simp [hδ_pos.ne']
          ring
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
          _ < ((B_pigeon : ℝ) + 1) ^ 2 :=
              pow_lt_pow_left₀ hC2_lt (by positivity) (by norm_num)
      have hR : ((2 * M_box + 1 : ℕ) : ℝ) ^ 4 < ((B_pigeon + 1 : ℕ) : ℝ) ^ 6 := by
        push_cast
        calc ((2 : ℝ) * (M_box : ℝ) + 1) ^ 4 ≤ (C_box * ((B_pigeon : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hbox_le 4
          _ = C_box ^ 4 * ((B_pigeon : ℝ) + 1) ^ 4 := by ring
          _ < ((B_pigeon : ℝ) + 1) ^ 2 * ((B_pigeon : ℝ) + 1) ^ 4 :=
              mul_lt_mul_of_pos_right hC4_lt (by positivity)
          _ = ((B_pigeon : ℝ) + 1) ^ 6 := by ring
      exact_mod_cast hR
    have hN_pos : 1 ≤ R₀ * R₀ * T * Qs.natDegree :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR₀_ge1 hR₀_ge1) hT_ge1) hQs_deg
    have hpow_lt : ((2 * M_box + 1) ^ 4) ^ (R₀ * R₀ * T * Qs.natDegree) <
        ((B_pigeon + 1) ^ 6) ^ (R₀ * R₀ * T * Qs.natDegree) :=
      Nat.pow_lt_pow_left h4_lt_6 (by omega)
    have hlexp : R₀ * (R₀ * (T * (Qs.natDegree * 4))) = 4 * (R₀ * R₀ * T * Qs.natDegree) := by ring
    have hlexp' : (2 * M_box + 1) ^ (R₀ * (R₀ * (T * (Qs.natDegree * 4)))) =
        ((2 * M_box + 1) ^ 4) ^ (R₀ * R₀ * T * Qs.natDegree) := by
      rw [hlexp, pow_mul]
    have hrexp : (((B_pigeon + 1) ^ Qs.natDegree) ^ L) ^ K =
        ((B_pigeon + 1) ^ 6) ^ (R₀ * R₀ * T * Qs.natDegree) := by
      simp only [← pow_mul]
      congr 1
      calc Qs.natDegree * L * K = (K * L) * Qs.natDegree := by ring
        _ = (6 * R₀ ^ 2 * T) * Qs.natDegree := by rw [hKL_eq]
        _ = 6 * (R₀ * R₀ * T * Qs.natDegree) := by ring
    rw [hlexp', hrexp]
    exact hpow_lt
  obtain ⟨c₁, c₂, hne12, heq12⟩ := Fintype.exists_ne_map_eq_of_card_lt boxMap hcard_lt
  let c : Fin K → Fin L → Fin Qs.natDegree → ℤ := fun k l j => (c₁ k l j : ℤ) - (c₂ k l j : ℤ)
  have hc_ne : ∃ k l j, c k l j ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hne12
    funext k l j
    apply Fin.ext
    have := h0 k l j
    dsimp only [c] at this
    omega
  have hc_bd : ∀ k l j, |(c k l j : ℝ)| ≤ (B_pigeon : ℝ) := fun k l j => by
    have h1 : (c₁ k l j : ℤ) ≤ (B_pigeon : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (c₁ k l j).isLt
    have h2 : (c₂ k l j : ℤ) ≤ (B_pigeon : ℤ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (c₂ k l j).isLt
    have h3 : (0 : ℤ) ≤ (c₁ k l j : ℤ) := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ (c₂ k l j : ℤ) := Int.natCast_nonneg _
    rw [abs_le]
    constructor <;> exact_mod_cast (by dsimp only [c]; omega)
  have hvan : ∀ (r s t : ℕ), r < R₀ → s < R₀ → t < T → Qs ∣ derivPolyZ2 K L Qs.natDegree c r s t := by
    intro r s t hr hs ht
    have hP_deg : (derivPolyZ2 K L Qs.natDegree c r s t).natDegree ≤ D₀ := by
      refine (natDegree_derivPolyZ2_le K L Qs.natDegree c r s t).trans ?_
      rw [hD₀_eq]; nlinarith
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
    have hroot_pos : ∀ α ∈ (Qs.map z2ToComplexPos).roots,
        ‖((derivPolyZ2 K L Qs.natDegree c r s t).map z2ToComplexPos).eval α‖ <
          δ_res * (max 1 ‖α‖) ^ D₀ := by
      intro α hα
      obtain ⟨i, rfl⟩ := hmem_α α hα
      have hsub : ((derivPolyZ2 K L Qs.natDegree c r s t).map z2ToComplexPos).eval (α_root i) =
          ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t).map z2ToComplexPos).eval (α_root i) -
          ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t).map z2ToComplexPos).eval (α_root i) := by
        change ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ) - (c₂ k l j : ℤ)) r s t).map
          z2ToComplexPos).eval (α_root i) = _
        rw [derivPolyZ2_sub, Polynomial.map_sub, Polynomial.eval_sub]
      rw [hsub]
      have hre := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨0, by norm_num⟩)
      have him := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨1, by norm_num⟩)
      have hα_pow_pos : 0 < (max 1 ‖α_root i‖) ^ D₀ := pow_pos (by positivity) D₀
      have hnorm : ‖((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t).map
            z2ToComplexPos).eval (α_root i) -
          ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t).map
            z2ToComplexPos).eval (α_root i)‖ / (max 1 ‖α_root i‖) ^ D₀ ≤
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨0, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨0, by norm_num⟩)| +
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨1, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨1, by norm_num⟩)| := by
        have htri := Complex.norm_le_abs_re_add_abs_im
          (((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t).map
              z2ToComplexPos).eval (α_root i) -
            ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t).map
              z2ToComplexPos).eval (α_root i))
        have hdiv := div_le_div_of_nonneg_right htri hα_pow_pos.le
        have hsub_div : ∀ x y : ℝ, |x - y| / ((max 1 ‖α_root i‖) ^ D₀) =
            |x / ((max 1 ‖α_root i‖) ^ D₀) - y / ((max 1 ‖α_root i‖) ^ D₀)| := by
          intro x y
          rw [← sub_div, abs_div, abs_of_pos hα_pow_pos]
        simpa [evalCoord, Complex.sub_re, Complex.sub_im, add_div, hsub_div] using hdiv
      have h2step : step + step = δ_res := by dsimp only [step]; ring
      rw [← div_lt_iff₀ hα_pow_pos]
      linarith only [hnorm, hre, him, h2step]
    have hroot_neg : ∀ β ∈ (Qs.map z2ToComplexNeg).roots,
        ‖((derivPolyZ2 K L Qs.natDegree c r s t).map z2ToComplexNeg).eval β‖ <
          δ_res * (max 1 ‖β‖) ^ D₀ := by
      intro β hβ
      obtain ⟨i, rfl⟩ := hmem_β β hβ
      have hsub : ((derivPolyZ2 K L Qs.natDegree c r s t).map z2ToComplexNeg).eval (β_root i) =
          ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t).map z2ToComplexNeg).eval (β_root i) -
          ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t).map z2ToComplexNeg).eval (β_root i) := by
        change ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ) - (c₂ k l j : ℤ)) r s t).map
          z2ToComplexNeg).eval (β_root i) = _
        rw [derivPolyZ2_sub, Polynomial.map_sub, Polynomial.eval_sub]
      rw [hsub]
      have hre := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨2, by norm_num⟩)
      have him := hcoord_lt (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨3, by norm_num⟩)
      have hβ_pow_pos : 0 < (max 1 ‖β_root i‖) ^ D₀ := pow_pos (by positivity) D₀
      have hnorm : ‖((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t).map
            z2ToComplexNeg).eval (β_root i) -
          ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t).map
            z2ToComplexNeg).eval (β_root i)‖ / (max 1 ‖β_root i‖) ^ D₀ ≤
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨2, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨2, by norm_num⟩)| +
          |evalCoord c₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨3, by norm_num⟩) -
            evalCoord c₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i, ⟨3, by norm_num⟩)| := by
        have htri := Complex.norm_le_abs_re_add_abs_im
          (((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₁ k l j : ℤ)) r s t).map
              z2ToComplexNeg).eval (β_root i) -
            ((derivPolyZ2 K L Qs.natDegree (fun k l j => (c₂ k l j : ℤ)) r s t).map
              z2ToComplexNeg).eval (β_root i))
        have hdiv := div_le_div_of_nonneg_right htri hβ_pow_pos.le
        have hsub_div : ∀ x y : ℝ, |x - y| / ((max 1 ‖β_root i‖) ^ D₀) =
            |x / ((max 1 ‖β_root i‖) ^ D₀) - y / ((max 1 ‖β_root i‖) ^ D₀)| := by
          intro x y
          rw [← sub_div, abs_div, abs_of_pos hβ_pow_pos]
        simpa [evalCoord, Complex.sub_re, Complex.sub_im, add_div, hsub_div] using hdiv
      have h2step : step + step = δ_res := by dsimp only [step]; ring
      rw [← div_lt_iff₀ hβ_pow_pos]
      linarith only [hnorm, hre, him, h2step]
    have hz_dvd := z2_dvd_of_roots_eval_lt hQs_prim hQs_irred hQs_deg hP_deg hMQ_ge1 hM_prod
      (by simpa only [← hq_eq, ← hMQ_def, ← hδ_eq] using hroot_pos)
      (by simpa only [← hq_eq, ← hMQ_def, ← hδ_eq] using hroot_neg)
    exact hz_dvd
  exact ⟨c, hc_ne, hc_bd, hvan⟩

private theorem exists_b_pigeon_exp_bound
    (d d_star H h_eff b R₀ u T K L D₀ q_deg B_pigeon : ℕ)
    (M_Q U₀ δ_res C_box : ℝ)
    (hd_ge1 : 1 ≤ d) (hd_star_le : d_star ≤ d)
    (hH_ge1 : 1 ≤ H) (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hh_eff_bound : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ))
    (hheff_le_exp_b : (h_eff : ℝ) ≤ 3 * Real.exp (b : ℝ))
    (hd_le_exp_b : (d : ℝ) ≤ Real.exp (b : ℝ))
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hR₀_ub : R₀ ≤ 4 * d * b * 100)
    (hR₀_ge100 : 100 ≤ R₀)
    (hu_eq : u = 1000 * h_eff)
    (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u)
    (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hMQ_ge1 : 1 ≤ M_Q) (hMQ_le_H : M_Q ≤ ((d : ℝ) + 1) * (H : ℝ))
    (hδ_eq : δ_res = (2 * (3 * M_Q) ^ q_deg)⁻¹)
    (hU₀_eq : U₀ = ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) *
      ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀))
    (hC_eq : C_box = 4 * U₀ / δ_res + 5)
    (hB_eq : B_pigeon = Nat.ceil (C_box ^ 2) + 1) :
    (B_pigeon : ℝ) ≤
      Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
        10 * (q_deg : ℝ) * (h_eff : ℝ)) := by
  have hCbox_pos : 0 < C_box := by
    have hδ_pos : 0 < δ_res := by rw [hδ_eq]; positivity
    have hU₀_nn : 0 ≤ U₀ := by rw [hU₀_eq]; positivity
    rw [hC_eq]; positivity
  have hD₀_ub : (D₀ : ℝ) ≤ 13 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hd_R : d_star ≤ R₀ ^ 2 := hd_star_le.trans (by nlinarith)
    have h1 : D₀ = 12 * R₀ ^ 2 * u + d_star := by rw [hD₀_eq, hK_eq, hL_eq]; ring
    have hu1 : 1 ≤ u := by rw [hu_eq]; omega
    have h2 : D₀ ≤ 13 * R₀ ^ 2 * u := by rw [h1]; nlinarith
    exact_mod_cast h2
  have hb_le_exp : (b : ℝ) ≤ Real.exp (b : ℝ) := by
    have := Real.add_one_le_exp (b : ℝ); linarith
  have hR₀_exp : (R₀ : ℝ) ≤ 400 * Real.exp (2 * (b : ℝ)) := by
    have hR₀R : (R₀ : ℝ) ≤ 400 * (d : ℝ) * (b : ℝ) := by exact_mod_cast (by linarith [hR₀_ub] : R₀ ≤ 400 * d * b)
    calc (R₀ : ℝ) ≤ 400 * (d : ℝ) * (b : ℝ) := hR₀R
      _ ≤ 400 * Real.exp (b : ℝ) * Real.exp (b : ℝ) := by gcongr
      _ = 400 * Real.exp (2 * (b : ℝ)) := by rw [mul_assoc, ← Real.exp_add, two_mul]
  have hu_exp : (u : ℝ) ≤ 3000 * Real.exp (b : ℝ) := by
    calc (u : ℝ) = 1000 * (h_eff : ℝ) := by rw [hu_eq]; push_cast; ring
      _ ≤ 1000 * (3 * Real.exp (b : ℝ)) := by gcongr
      _ = 3000 * Real.exp (b : ℝ) := by ring
  have hKL_sum_exp : (K : ℝ) + 2 * (L : ℝ) ≤ Real.exp (5 * (b : ℝ)) := by
    have h18 : (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := by
      rw [hK_eq, hL_eq]; push_cast; ring
    have h216 : (21600000 : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
      have hb30 : (30 : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : 30 ≤ 2 * b)
      calc (21600000 : ℝ) ≤ 2 ^ 25 := by norm_num
        _ ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 : ℝ)]) 25
        _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (2 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := h18
      _ ≤ 18 * (400 * Real.exp (2 * (b : ℝ))) * (3000 * Real.exp (b : ℝ)) := by gcongr
      _ = 21600000 * Real.exp (3 * (b : ℝ)) := by
          rw [show (3 : ℝ) * (b : ℝ) = 2 * (b : ℝ) + (b : ℝ) by ring, Real.exp_add]; ring
      _ ≤ Real.exp (2 * (b : ℝ)) * Real.exp (3 * (b : ℝ)) := by gcongr
      _ = Real.exp (5 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hpow_T : ((K : ℝ) + 2 * (L : ℝ)) ^ T ≤ Real.exp (5 * (b : ℝ) * (T : ℝ)) := by
    calc ((K : ℝ) + 2 * (L : ℝ)) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T :=
          pow_le_pow_left₀ (by positivity) hKL_sum_exp T
      _ = Real.exp ((T : ℝ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (5 * (b : ℝ) * (T : ℝ)) := by ring_nf
  have hpow_2 : (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) ≤ Real.exp (18 * (R₀ : ℝ) ^ 2 * (u : ℝ)) := by
    have hexp_eq : K * R₀ + 2 * L * R₀ = 18 * R₀ ^ 2 * u := by rw [hK_eq, hL_eq]; ring
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) ≤ (Real.exp 1) ^ (18 * R₀ ^ 2 * u) := by
          rw [hexp_eq]; exact pow_le_pow_left₀ (by positivity) h2e _
      _ = Real.exp (18 * (R₀ : ℝ) ^ 2 * (u : ℝ)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3MQ_exp : 3 * M_Q ≤ Real.exp (2 * (h_eff : ℝ)) := by
    have hH_exp : (H : ℝ) + 2 ≤ Real.exp (h_eff : ℝ) := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      calc (H : ℝ) + 2 = Real.exp (Real.log ((H : ℝ) + 2)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log ((H : ℝ) + 2) + (d : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp (h_eff : ℝ) := Real.exp_le_exp.mpr hh_eff_bound
    have hd_le_h : d ≤ h_eff := by
      have h0 : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H + 2))
      have h1 : (d : ℝ) ≤ (h_eff : ℝ) := by linarith only [hh_eff_bound, h0]
      exact_mod_cast h1
    have h3d1_exp : 3 * ((d : ℝ) + 1) ≤ Real.exp (h_eff : ℝ) := by
      have h2pow : 3 * (h_eff + 1) ≤ 2 ^ h_eff := by
        refine Nat.le_induction (by norm_num) (fun k hk ih => ?_) h_eff hh_eff_ge5
        have h1 : 3 ≤ 2 ^ k := by omega
        calc 3 * ((k + 1) + 1) = 3 * (k + 1) + 3 := by ring
          _ ≤ 2 ^ k + 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
      have h3d : 3 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ h_eff := by
        exact_mod_cast (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hd_le_h 1)).trans h2pow
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 3 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ h_eff := h3d
        _ ≤ (Real.exp 1) ^ h_eff := pow_le_pow_left₀ (by positivity) h2e h_eff
        _ = Real.exp (h_eff : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
    calc 3 * M_Q ≤ (3 * ((d : ℝ) + 1)) * ((H : ℝ) + 2) := by
          have h1 : M_Q ≤ ((d : ℝ) + 1) * ((H : ℝ) + 2) := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
            nlinarith only [hMQ_le_H, hd_nn]
          linarith only [h1]
      _ ≤ Real.exp (h_eff : ℝ) * Real.exp (h_eff : ℝ) := by gcongr
      _ = Real.exp (2 * (h_eff : ℝ)) := by rw [← Real.exp_add, two_mul]
  have hMQ_pow : (3 * M_Q) ^ q_deg ≤
      Real.exp (2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    calc (3 * M_Q) ^ q_deg ≤ (Real.exp (2 * (h_eff : ℝ))) ^ q_deg :=
          pow_le_pow_left₀ (by positivity) h3MQ_exp _
      _ = Real.exp ((q_deg : ℝ) * (2 * (h_eff : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (2 * (q_deg : ℝ) * (h_eff : ℝ)) := by ring_nf
  have hpre_exp : 8 * ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ≤
      Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ)) := by
    have hu1 : 1 ≤ u := by rw [hu_eq]; omega
    have hD1 : (D₀ : ℝ) + 1 ≤ 14 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
      have : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by
        exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < R₀) 2) hu1
      linarith only [hD₀_ub, this]
    have hKLd : (K : ℝ) * (L : ℝ) * (d_star : ℝ) ≤ 36 * (R₀ : ℝ) ^ 4 * (u : ℝ) ^ 2 := by
      have hd_R : (d_star : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
        have hdb : d ≤ 10000 * d * b := calc
          d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
          _ = 10000 * d * b := by ring
        have hdR : d_star ≤ R₀ ^ 2 := hd_star_le.trans (hdb.trans hR₀_lb)
        exact_mod_cast hdR
      have hKL_eqR : (K : ℝ) * (L : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
        rw [hK_eq, hL_eq]; push_cast; ring
      rw [hKL_eqR]
      calc 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d_star : ℝ)
          ≤ 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 := by gcongr
        _ = 36 * (R₀ : ℝ) ^ 4 * (u : ℝ) ^ 2 := by ring
    have hpoly : 8 * ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ≤
        4032 * (R₀ : ℝ) ^ 6 * (u : ℝ) ^ 3 := by
      have := mul_le_mul hD1 hKLd (by positivity) (by positivity)
      linarith only [this]
    have hR_le : (R₀ : ℝ) ≤ Real.exp (R₀ : ℝ) := by linarith [Real.add_one_le_exp (R₀ : ℝ)]
    have hu_le : (u : ℝ) ≤ Real.exp (u : ℝ) := by linarith [Real.add_one_le_exp (u : ℝ)]
    have h4032 : (4032 : ℝ) ≤ Real.exp 10 := by
      have he2 : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (4032 : ℝ) ≤ (27 / 10 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by positivity) he2 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_prod : 4032 * (R₀ : ℝ) ^ 6 * (u : ℝ) ^ 3 ≤ Real.exp (10 + 6 * (R₀ : ℝ) + 3 * (u : ℝ)) := by
      calc 4032 * (R₀ : ℝ) ^ 6 * (u : ℝ) ^ 3
          ≤ Real.exp 10 * (Real.exp (R₀ : ℝ)) ^ 6 * (Real.exp (u : ℝ)) ^ 3 := by gcongr
        _ = Real.exp 10 * Real.exp (6 * (R₀ : ℝ)) * Real.exp (3 * (u : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
        _ = Real.exp (10 + 6 * (R₀ : ℝ) + 3 * (u : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
    have hlin_exp : 10 + 6 * (R₀ : ℝ) + 3 * (u : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by
      have hR1 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge100
      have hh1 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
      have hu5000 : (5000 : ℝ) ≤ (u : ℝ) := by
        rw [hu_eq]; push_cast; linarith
      have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith
      have h10 : (10 : ℝ) ≤ (1 / 4 : ℝ) * ((R₀ : ℝ) ^ 2 * (u : ℝ)) := by
        have hmul : (10000 : ℝ) * 5000 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) :=
          mul_le_mul hR2 (by linarith only [hu5000]) (by norm_num) (by positivity)
        linarith only [hmul]
      have h6R : 6 * (R₀ : ℝ) ≤ (1 / 4 : ℝ) * ((R₀ : ℝ) ^ 2 * (u : ℝ)) := by
        have h1 : (6 : ℝ) ≤ (1 / 4 : ℝ) * ((R₀ : ℝ) * (u : ℝ)) := by
          have hmul : (100 : ℝ) * 5000 ≤ (R₀ : ℝ) * (u : ℝ) :=
            mul_le_mul hR1 (by linarith only [hu5000]) (by norm_num) (by positivity)
          linarith only [hmul]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (R₀ : ℝ))
        linarith only [h2]
      have h3u : 3 * (u : ℝ) ≤ (1 / 2 : ℝ) * ((R₀ : ℝ) ^ 2 * (u : ℝ)) := by
        have h1 : (3 : ℝ) ≤ (1 / 2 : ℝ) * (R₀ : ℝ) ^ 2 := by linarith only [hR2]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (u : ℝ))
        linarith only [h2]
      linarith only [h10, h6R, h3u]
    exact hpoly.trans (hexp_prod.trans (Real.exp_le_exp.mpr hlin_exp))
  have hE_pos : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hu1 : 1 ≤ u := by rw [hu_eq]; omega
    exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < R₀) 2) hu1
  have hCbox_exp : C_box ≤
      Real.exp (25 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
        4 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    have h4_eq : 4 * U₀ / δ_res = 8 * ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) *
        ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) *
        (3 * M_Q) ^ q_deg := by
      rw [hU₀_eq, hδ_eq, div_inv_eq_mul]; ring
    have h4U_ub : 4 * U₀ / δ_res ≤
        Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
          2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
      rw [h4_eq]
      calc 8 * ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) *
            ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) *
            (3 * M_Q) ^ q_deg
          ≤ Real.exp ((R₀ : ℝ) ^ 2 * (u : ℝ)) *
            Real.exp (5 * (b : ℝ) * (T : ℝ)) *
            Real.exp (18 * (R₀ : ℝ) ^ 2 * (u : ℝ)) *
            Real.exp (2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
            gcongr
        _ = Real.exp (19 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
              2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
              2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith only [hE_pos]
    have hbT_nn : 0 ≤ (b : ℝ) * (T : ℝ) := by positivity
    have hqh_nn : 0 ≤ (q_deg : ℝ) * (h_eff : ℝ) := by positivity
    have h5_ub : (5 : ℝ) ≤
        Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
          2 * (q_deg : ℝ) * (h_eff : ℝ)) := by
      calc (5 : ℝ) ≤ 20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
            2 * (q_deg : ℝ) * (h_eff : ℝ) + 1 := by linarith only [hE_pos, hbT_nn, hqh_nn]
        _ ≤ Real.exp _ := Real.add_one_le_exp _
    have h2exp : 2 * Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
            2 * (q_deg : ℝ) * (h_eff : ℝ)) ≤
        Real.exp (25 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
          4 * (q_deg : ℝ) * (h_eff : ℝ)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc 2 * Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
              2 * (q_deg : ℝ) * (h_eff : ℝ))
          ≤ Real.exp 1 * Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
              2 * (q_deg : ℝ) * (h_eff : ℝ)) := by gcongr
        _ = Real.exp (20 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 5 * (b : ℝ) * (T : ℝ) +
              2 * (q_deg : ℝ) * (h_eff : ℝ) + 1) := by
            rw [← Real.exp_add, add_comm 1]
        _ ≤ Real.exp (25 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
              4 * (q_deg : ℝ) * (h_eff : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith only [hE_pos, hbT_nn, hqh_nn]
    rw [hC_eq]
    linarith only [h4U_ub, h5_ub, h2exp]
  have hC2_le : C_box ^ 2 ≤
      Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
        8 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    calc C_box ^ 2 ≤ (Real.exp (25 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
            4 * (q_deg : ℝ) * (h_eff : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hCbox_pos.le hCbox_exp 2
      _ = Real.exp (2 * (25 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 6 * (b : ℝ) * (T : ℝ) +
            4 * (q_deg : ℝ) * (h_eff : ℝ))) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ = Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            8 * (q_deg : ℝ) * (h_eff : ℝ)) := by ring_nf
  have hceil_lt : (B_pigeon : ℝ) < C_box ^ 2 + 2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ C_box ^ 2)
    rw [hB_eq]; push_cast; linarith only [h1]
  have hbT_nn : 0 ≤ (b : ℝ) * (T : ℝ) := by positivity
  have hqh_nn : 0 ≤ (q_deg : ℝ) * (h_eff : ℝ) := by positivity
  have h2e_le : (2 : ℝ) ≤
      Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
        8 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    linarith only [Real.add_one_le_exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
      8 * (q_deg : ℝ) * (h_eff : ℝ)), hE_pos, hbT_nn, hqh_nn]
  have h2mul : 2 * Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
          8 * (q_deg : ℝ) * (h_eff : ℝ)) ≤
      Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
        10 * (q_deg : ℝ) * (h_eff : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            8 * (q_deg : ℝ) * (h_eff : ℝ))
        ≤ Real.exp 1 * Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            8 * (q_deg : ℝ) * (h_eff : ℝ)) := by gcongr
      _ = Real.exp (50 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 12 * (b : ℝ) * (T : ℝ) +
            8 * (q_deg : ℝ) * (h_eff : ℝ) + 1) := by
          rw [← Real.exp_add, add_comm 1]
      _ ≤ Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
            10 * (q_deg : ℝ) * (h_eff : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith only [hE_pos, hbT_nn, hqh_nn]
  linarith only [hceil_lt, hC2_le, h2e_le, h2mul]

theorem exists_nonzero_coeff_vanish_grid
    (Q : ℤ[X]) (hQ_ne : Q ≠ 0) (hQ_deg : 1 ≤ Q.natDegree)
    (Qs : Polynomial (ℤ√2)) (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree) (hQs_deg_le : Qs.natDegree ≤ Q.natDegree)
    (hQs_dvd : Qs ∣ Q.map (Int.castRingHom (ℤ√2)))
    (hM_prod : (Qs.map z2ToComplexPos).mahlerMeasure * (Qs.map z2ToComplexNeg).mahlerMeasure ≤
      ((Q.map (Int.castRingHom ℂ)).mahlerMeasure) ^ 2) :
    let d : ℕ := Q.natDegree
    let d_star : ℕ := Qs.natDegree
    let H : ℕ := PiTower.Round8BivariateGelfondResultant.polyNorm Q
    let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
    let b : ℕ := Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10
    let R₀ : ℕ := 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)
    let u : ℕ := 1000 * h_eff
    let T : ℕ := 6 * u ^ 2
    let K : ℕ := 6 * R₀ * u
    let L : ℕ := 6 * R₀ * u
    let D₀ : ℕ := K * R₀ + L * R₀ + d_star
    let q_deg : ℕ := D₀ / d_star + 1
    ∃ (B_pigeon : ℕ) (c : Fin K → Fin L → Fin d_star → ℤ),
      1 ≤ B_pigeon ∧
      (B_pigeon : ℝ) ≤
        Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
          10 * (q_deg : ℝ) * (h_eff : ℝ)) ∧
      (∃ k l j, c k l j ≠ 0) ∧
      (∀ k l j, |(c k l j : ℝ)| ≤ (B_pigeon : ℝ)) ∧
      (∀ (r s t : ℕ), r < R₀ → s < R₀ → t < T → Qs ∣ derivPolyZ2 K L d_star c r s t) := by
  intro d d_star H h_eff b R₀ u T K L D₀ q_deg
  let M_Q : ℝ := (Q.map (Int.castRingHom ℂ)).mahlerMeasure
  have hH_ge1 : 1 ≤ H := PiTower.Round8BivariateGelfondResultant.one_le_polyNorm_of_ne_zero hQ_ne
  have hMQ_ge1 : 1 ≤ M_Q := by
    have hlc := (Q.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    have h1 : (1 : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact h1.trans hlc
  have hMQ_le_H : M_Q ≤ ((d : ℝ) + 1) * (H : ℝ) := by
    have hm := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sum_norm_coeff
    have hsum_le : (Q.map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) ≤ ((d : ℝ) + 1) * (H : ℝ) := by
      rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ Int.cast_injective]
      have hterm : ∀ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖ ≤ (H : ℝ) := by
        intro i hi
        rw [Polynomial.coeff_map]
        change ‖((Q.coeff i : ℤ) : ℂ)‖ ≤ (H : ℝ)
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hi
      have hcard : Q.support.card ≤ d + 1 := by
        have hsub : Q.support ⊆ Finset.range (d + 1) := by
          intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      calc ∑ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖
          ≤ ∑ _i ∈ Q.support, (H : ℝ) := Finset.sum_le_sum hterm
        _ = (Q.support.card : ℝ) * (H : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (H : ℝ) := by
            gcongr; exact_mod_cast hcard
    exact hm.trans hsum_le
  have hh_eff_ge5 : 5 ≤ h_eff := by
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    have hge : (2 : ℝ) < Real.log ((H : ℝ) + 2) + (d : ℝ) := by
      have hH3 : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hH_ge1 2
      have hlogH : Real.log 3 ≤ Real.log ((H : ℝ) + 2) := Real.log_le_log (by norm_num) hH3
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hQ_deg
      linarith
    have hceil : 3 ≤ Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
      by_contra hlt
      have hle2 : Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) ≤ 2 := by omega
      have hleR : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ 2 :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle2)
      linarith
    dsimp only [h_eff]; omega
  have hb_ge15 : 15 ≤ b := by
    have hlog100 : (4 : ℝ) < Real.log 100 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ he3 (by positivity) (by norm_num)
        _ = 81 := by norm_num
        _ < 100 := by norm_num
    have hge : (4 : ℝ) < Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by
      have hH2 : (1 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 1 ≤ H + 2)
      have hlog_nonneg : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg hH2
      have hinner : (100 : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
      exact hlog100.trans_le (Real.log_le_log (by norm_num) hinner)
    have hceil : 5 ≤ Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) := by
      by_contra hlt
      have hle4 : Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ 4 := by omega
      have hleR : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ 4 :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle4)
      linarith
    dsimp only [b]; omega
  have hh_eff_bound : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (h_eff : ℝ) := by
    have h1 := Nat.le_ceil (Real.log ((H : ℝ) + 2) + (d : ℝ))
    have h2 : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) ≤ (h_eff : ℝ) := by
      dsimp only [h_eff]; exact_mod_cast Nat.le_add_right _ 2
    exact h1.trans h2
  have hb_bound : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ (b : ℝ) := by
    have h1 := Nat.le_ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100))
    have h2 : (Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) : ℝ) ≤ (b : ℝ) := by
      dsimp only [b]; exact_mod_cast Nat.le_add_right _ 10
    exact h1.trans h2
  have hd_le_exp_b : (d : ℝ) ≤ Real.exp (b : ℝ) := by
    have hlog3 : (1 : ℝ) ≤ Real.log ((H : ℝ) + 2) := by
      have hH3 : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hH_ge1 2
      have hle := Real.log_le_log (by norm_num) hH3
      have h1 : (1 : ℝ) ≤ Real.log 3 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      exact h1.trans hle
    have hle_inner : (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    calc (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := hle_inner
      _ = Real.exp (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hb_bound
  have hheff_le_exp_b : (h_eff : ℝ) ≤ 3 * Real.exp (b : ℝ) := by
    have hH2 : (1 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 1 ≤ H + 2)
    have hlog_nonneg : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg hH2
    have hlogH2_le_exp_b : Real.log ((H : ℝ) + 2) ≤ Real.exp (b : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hQ_deg
      calc Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by nlinarith
        _ = Real.exp (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hb_bound
    have hceil_lt : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) <
        Real.log ((H : ℝ) + 2) + (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp (b : ℝ) := by
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      linarith [Real.add_one_le_exp (b : ℝ)]
    calc (h_eff : ℝ) = (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) + 2 := by
          dsimp only [h_eff]; push_cast; ring
      _ ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) + 3 := by linarith only [hceil_lt]
      _ ≤ Real.exp (b : ℝ) + Real.exp (b : ℝ) + Real.exp (b : ℝ) := by
          linarith only [hlogH2_le_exp_b, hd_le_exp_b, h3]
      _ = 3 * Real.exp (b : ℝ) := by ring
  have hR₀_lb : 10000 * d * b ≤ R₀ ^ 2 := by
    have hd_lt : d < (Nat.sqrt d + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt d
    have hb_lt : b < (Nat.sqrt b + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt b
    have heq : R₀ ^ 2 = 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by
      dsimp only [R₀]; ring
    rw [heq]
    nlinarith
  have hR₀_ub : R₀ ≤ 4 * d * b * 100 := by
    have h1 : Nat.sqrt d + 1 ≤ 2 * d := by
      have hsq : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr hQ_deg
      have hle : Nat.sqrt d ≤ d := Nat.sqrt_le_self d
      omega
    have h2 : Nat.sqrt b + 1 ≤ 2 * b := by
      have hsq : 1 ≤ Nat.sqrt b := Nat.sqrt_pos.mpr (by omega)
      have hle : Nat.sqrt b ≤ b := Nat.sqrt_le_self b
      omega
    dsimp only [R₀]
    nlinarith
  have hR₀_ge100 : 100 ≤ R₀ := by
    dsimp only [R₀]
    have h1 : 1 ≤ Nat.sqrt d + 1 := by omega
    have h2 : 1 ≤ Nat.sqrt b + 1 := by omega
    nlinarith
  have hu_ge1 : 1 ≤ u := by dsimp only [u]; omega
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu_ge1
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hu_ge1
  have hT_ge1 : 1 ≤ T := by
    dsimp only [T]; exact Nat.mul_pos (by decide) (pow_pos hu_ge1 2)
  have hKL_eq : K * L = 6 * R₀ ^ 2 * T := by dsimp only [K, L, T]; ring
  let δ_res : ℝ := (2 * (3 * M_Q) ^ q_deg)⁻¹
  let U₀ : ℝ := ((D₀ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) *
    ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀)
  let C_box : ℝ := 4 * U₀ / δ_res + 5
  let B_pigeon : ℕ := Nat.ceil (C_box ^ 2) + 1
  have hU₀_nn : 0 ≤ U₀ := by dsimp only [U₀]; positivity
  have hBp_ge1 : 1 ≤ B_pigeon := by dsimp only [B_pigeon]; omega
  obtain ⟨c, hc_ne, hc_bd, hvan⟩ := exists_pigeon_box_step hQ_ne hQs_prim hQs_irred hQs_deg hQs_dvd
    d_star R₀ T K L D₀ q_deg B_pigeon M_Q U₀ δ_res C_box
    rfl (by omega) hT_ge1 hK_ge1 hL_ge1 hKL_eq rfl rfl hMQ_ge1 rfl hM_prod rfl rfl hU₀_nn rfl rfl hBp_ge1
  have hB_exp : (B_pigeon : ℝ) ≤
      Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
        10 * (q_deg : ℝ) * (h_eff : ℝ)) :=
    exists_b_pigeon_exp_bound d d_star H h_eff b R₀ u T K L D₀ q_deg B_pigeon M_Q U₀ δ_res C_box
      hQ_deg hQs_deg_le hH_ge1 hh_eff_ge5 hb_ge15 hh_eff_bound hheff_le_exp_b hd_le_exp_b
      hR₀_lb hR₀_ub hR₀_ge100 rfl rfl rfl rfl rfl rfl hMQ_ge1 hMQ_le_H rfl rfl rfl rfl
  exact ⟨B_pigeon, c, hBp_ge1, hB_exp, hc_ne, hc_bd, hvan⟩

end ConjugatePigeonhole

/-! ## Section 4B: `diffList` + Resultant + Effective Irreducible Measure for `2^√2` -/

section IrredMeasureCore

private theorem two_pow_sqrt2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt 2 :=
  Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg 2)

private theorem two_pow_sqrt2_le4 : (2 : ℝ) ^ Real.sqrt 2 ≤ 4 := by
  have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq).trans (by norm_num)

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

/-- Grid point `(r + s √2 : ℂ)` inside `ℂ`. -/
noncomputable def z2GridPt (r s : ℕ) : ℂ :=
  ((r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ))

/-- Finite grid `z2GridPt r s` for `r < R, s < R`. -/
noncomputable def z2GridSet (R : ℕ) : Finset ℂ :=
  (Finset.range R ×ˢ Finset.range R).image (fun p => z2GridPt p.1 p.2)

private theorem z2GridPt_injective : Function.Injective (fun p : ℕ × ℕ => z2GridPt p.1 p.2) := by
  intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
  by_contra hne
  let R_bd : ℕ := max (max r₁ s₁) (max r₂ s₂) + 1
  have hsep := zsqrtd2_grid_sep R_bd (by omega)
    (by omega) (by omega) (by omega) (by omega) hne
  have hdiff0 : ((r₁ : ℂ) + (s₁ : ℂ) * (Real.sqrt 2 : ℂ)) -
      ((r₂ : ℂ) + (s₂ : ℂ) * (Real.sqrt 2 : ℂ)) = 0 := by
    change z2GridPt r₁ s₁ - z2GridPt r₂ s₂ = 0
    dsimp only at heq
    rw [heq, sub_self]
  rw [hdiff0, norm_zero] at hsep
  have hpos : (0 : ℝ) < 1 / (3 * (R_bd : ℝ)) := by positivity
  linarith

theorem z2GridSet_card (R : ℕ) : (z2GridSet R).card = R * R := by
  unfold z2GridSet
  rw [Finset.card_image_of_injective _ z2GridPt_injective, Finset.card_product, Finset.card_range]

theorem z2GridSet_nonempty {R : ℕ} (hR : 1 ≤ R) : (z2GridSet R).Nonempty := by
  refine ⟨z2GridPt 0 0, Finset.mem_image.mpr ⟨(0, 0), ?_, rfl⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨hR, hR⟩

theorem norm_z2GridPt_le (r s R : ℕ) (hr : r ≤ R) (hs : s ≤ R) :
    ‖z2GridPt r s‖ ≤ 3 * (R : ℝ) := by
  have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hreal : z2GridPt r s = (((r : ℝ) + (s : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by
    unfold z2GridPt; push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hrR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
  have hsR : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs
  nlinarith only [hsq, hrR, hsR]

theorem z2GridSet_sep {R : ℕ} (hR : 1 ≤ R) :
    ∀ a ∈ z2GridSet R, ∀ b ∈ z2GridSet R, a ≠ b → (6 * (R : ℝ))⁻¹ ≤ ‖a - b‖ := by
  intro a ha b hb hab
  obtain ⟨⟨r₁, s₁⟩, hmem₁, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨r₂, s₂⟩, hmem₂, rfl⟩ := Finset.mem_image.mp hb
  have hr₁ : r₁ < R := (Finset.mem_product.mp hmem₁).1 |> Finset.mem_range.mp
  have hs₁ : s₁ < R := (Finset.mem_product.mp hmem₁).2 |> Finset.mem_range.mp
  have hr₂ : r₂ < R := (Finset.mem_product.mp hmem₂).1 |> Finset.mem_range.mp
  have hs₂ : s₂ < R := (Finset.mem_product.mp hmem₂).2 |> Finset.mem_range.mp
  have hne : (r₁, s₁) ≠ (r₂, s₂) := by
    intro heq
    apply hab
    rw [show r₁ = r₂ from (Prod.mk.inj heq).1, show s₁ = s₂ from (Prod.mk.inj heq).2]
  have hsep := zsqrtd2_grid_sep R hR hr₁ hs₁ hr₂ hs₂ hne
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hinv_le : (6 * (R : ℝ))⁻¹ ≤ 1 / (3 * (R : ℝ)) := by
    rw [one_div]
    exact inv_anti₀ (by linarith only [hR_pos]) (by linarith only [hR_pos])
  exact hinv_le.trans hsep

theorem differentiable_auxFn (K L d : ℕ) (c : Fin K → Fin L → Fin d → ℤ) (α₀ : ℂ) :
    Differentiable ℂ (auxFn K L d c α₀) := by
  unfold auxFn
  refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ => ?_
  exact differentiable_const _ |>.mul (Complex.differentiable_exp.comp
    (differentiable_const _ |>.mul differentiable_id))

theorem norm_auxFn_le {K L d B_c : ℕ} (c : Fin K → Fin L → Fin d → ℤ)
    (hc : ∀ k l j, |(c k l j : ℝ)| ≤ (B_c : ℝ))
    {R_rad : ℝ} (hR : 0 ≤ R_rad) {w : ℂ} (hw : ‖w‖ ≤ R_rad) :
    ‖auxFn K L d c (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) w‖ ≤
      ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
        Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) := by
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  unfold auxFn
  refine (norm_sum_le _ _).trans ?_
  have hα₀_norm : ‖α₀‖ ≤ 4 := by
    dsimp only [α₀]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    exact two_pow_sqrt2_le4
  have hk_bd : ∀ k : Fin K,
      ‖∑ l : Fin L, (∑ j : Fin d, (c k l j : ℂ) * α₀ ^ (j : ℕ)) *
          Complex.exp (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w)‖ ≤
        (L : ℝ) * (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
          Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) := by
    intro k
    refine (norm_sum_le _ _).trans ?_
    have hl_bd : ∀ l : Fin L,
        ‖(∑ j : Fin d, (c k l j : ℂ) * α₀ ^ (j : ℕ)) *
            Complex.exp (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w)‖ ≤
          (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
            Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) := by
      intro l
      rw [norm_mul]
      have hcoeff : ‖∑ j : Fin d, (c k l j : ℂ) * α₀ ^ (j : ℕ)‖ ≤
          (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin d, ‖(c k l j : ℂ) * α₀ ^ (j : ℕ)‖
            ≤ ∑ _j : Fin d, (B_c : ℝ) * (4 : ℝ) ^ d := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, norm_pow, Complex.norm_intCast]
              have h1 : |(c k l j : ℝ)| ≤ (B_c : ℝ) := hc k l j
              have h2 : ‖α₀‖ ^ (j : ℕ) ≤ (4 : ℝ) ^ d :=
                (pow_le_pow_left₀ (norm_nonneg _) hα₀_norm _).trans (pow_le_pow_right₀ (by norm_num) j.isLt.le)
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hexp : ‖Complex.exp (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w)‖ ≤
          Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre_le : (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w).re ≤
            ‖((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        have hkl_norm : ‖((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ)‖ ≤
            ((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 := by
          have heq1 : ((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) =
              ((((k : ℝ) + (l : ℝ) * Real.sqrt 2) * Real.log 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [heq1, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le)]
          have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt.le
          have hlR : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast l.isLt.le
          have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
          exact mul_le_mul_of_nonneg_right (by nlinarith) hlog
        calc (((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w).re
            ≤ ‖((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ) * w‖ := hre_le
          _ = ‖((k : ℂ) + (l : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ)‖ * ‖w‖ := norm_mul _ _
          _ ≤ (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2) * R_rad :=
              mul_le_mul hkl_norm hw (norm_nonneg _) (mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
      exact mul_le_mul hcoeff hexp (by positivity) (by positivity)
    calc ∑ l : Fin L, _ ≤ ∑ _l : Fin L, (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
          Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) :=
        Finset.sum_le_sum fun l _ => hl_bd l
      _ = (L : ℝ) * (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
          Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∑ k : Fin K, _ ≤ ∑ _k : Fin K, (L : ℝ) * (d : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
        Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) :=
      Finset.sum_le_sum fun k _ => hk_bd k
    _ = ((K * L * d : ℕ) : ℝ) * (B_c : ℝ) * (4 : ℝ) ^ d *
        Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * R_rad) := by
        simp [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem norm_iteratedDeriv_auxFn_of_dvd {K L d B_c : ℕ}
    (c : Fin K → Fin L → Fin d → ℤ) (hc : ∀ k l j, |(c k l j : ℝ)| ≤ (B_c : ℝ))
    {Qs : Polynomial (ℤ√2)} (hQs_ne : Qs ≠ 0)
    (hQs_mahler : (1 / 3 : ℝ) ≤ (Qs.map z2ToComplexPos).mahlerMeasure)
    {R_grid T r s t D_grid : ℕ} (hr : r ≤ R_grid) (hs : s ≤ R_grid)
    (hD : K * s + L * r + d ≤ D_grid) (ht : t ≤ T) (hKL1 : 1 ≤ K + 2 * L)
    (hdvd : Qs ∣ derivPolyZ2 K L d c r s t) :
    ‖iteratedDeriv t (auxFn K L d c (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)) (z2GridPt r s)‖ ≤
      3 * ((D_grid : ℝ) + 1) ^ 2 *
        ((K : ℝ) * (L : ℝ) * (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
          (2 : ℝ) ^ (K * R_grid + 2 * L * R_grid) * (B_c : ℝ)) *
        (8 : ℝ) ^ D_grid *
        ‖(Qs.map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)‖ := by
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let P := derivPolyZ2 K L d c r s t
  let C_P : ℝ := (K : ℝ) * (L : ℝ) * (d : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
    (2 : ℝ) ^ (K * R_grid + 2 * L * R_grid) * (B_c : ℝ)
  have hCP_nn : 0 ≤ C_P := by positivity
  have hgrid_eq : z2GridPt r s = (r : ℂ) + (s : ℂ) * (Real.sqrt 2 : ℂ) := rfl
  rw [hgrid_eq, iteratedDeriv_auxFn_grid K L d c r s t]
  have hlog_pow : ‖((Real.log 2 : ℂ) ^ t)‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_pos (by norm_num)).le]
    exact pow_le_one₀ (Real.log_pos (by norm_num)).le log_two_le_one
  rcases hdvd with ⟨G, hG⟩
  change P = Qs * G at hG
  have hP_map : P.map z2ToComplexPos = Qs.map z2ToComplexPos * G.map z2ToComplexPos := by
    rw [hG, Polynomial.map_mul]
  have hP_eval : (P.map z2ToComplexPos).eval α₀ =
      (Qs.map z2ToComplexPos).eval α₀ * (G.map z2ToComplexPos).eval α₀ := by
    rw [hP_map, Polynomial.eval_mul]
  have hG_eval : ‖(G.map z2ToComplexPos).eval α₀‖ ≤
      3 * ((D_grid : ℝ) + 1) ^ 2 * C_P * (8 : ℝ) ^ D_grid := by
    by_cases hG0 : G = 0
    · rw [hG0, Polynomial.map_zero, Polynomial.eval_zero, norm_zero]
      positivity
    · have hP0 : P ≠ 0 := by
        intro h0; rw [h0] at hG; exact mul_ne_zero hQs_ne hG0 hG.symm
      have hP_deg : P.natDegree ≤ D_grid := (natDegree_derivPolyZ2_le K L d c r s t).trans hD
      have hG_deg : (G.map z2ToComplexPos).natDegree ≤ D_grid := by
        have h1 : G.natDegree ≤ P.natDegree := by
          rw [hG, Polynomial.natDegree_mul hQs_ne hG0]; omega
        exact Polynomial.natDegree_map_le.trans (h1.trans hP_deg)
      have hcoeff_P : ∀ m, z2Abs (P.coeff m) ≤ C_P := fun m => by
        refine (z2Abs_coeff_derivPolyZ2_le K L d B_c c hc r s t m).trans ?_
        dsimp only [C_P]
        have ht_le : ((K : ℝ) + 2 * (L : ℝ)) ^ t ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ T :=
          pow_le_pow_right₀ (by exact_mod_cast hKL1) ht
        have h2_le : (2 : ℝ) ^ (K * r + 2 * L * s) ≤ (2 : ℝ) ^ (K * R_grid + 2 * L * R_grid) :=
          pow_le_pow_right₀ (by norm_num) (by nlinarith)
        gcongr
      have hMP : (P.map z2ToComplexPos).mahlerMeasure ≤ ((D_grid : ℝ) + 1) * C_P := by
        have hm := (P.map z2ToComplexPos).mahlerMeasure_le_sum_norm_coeff
        have hdeg_lt : (P.map z2ToComplexPos).natDegree < D_grid + 1 :=
          Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hP_deg)
        have hsum_le : (P.map z2ToComplexPos).sum (fun _ a => ‖a‖) ≤ ((D_grid : ℝ) + 1) * C_P := by
          rw [Polynomial.sum_def]
          have hsub : (P.map z2ToComplexPos).support ⊆ Finset.range (D_grid + 1) := by
            intro m hm_supp
            exact Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp m hm_supp) hdeg_lt)
          calc ∑ m ∈ (P.map z2ToComplexPos).support, ‖(P.map z2ToComplexPos).coeff m‖
              ≤ ∑ m ∈ Finset.range (D_grid + 1), ‖(P.map z2ToComplexPos).coeff m‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
            _ ≤ ∑ _m ∈ Finset.range (D_grid + 1), C_P := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [Polynomial.coeff_map]
                exact (norm_z2ToComplexPos_le_z2Abs _).trans (hcoeff_P m)
            _ = ((D_grid : ℝ) + 1) * C_P := by simp [Finset.sum_const, nsmul_eq_mul]
        exact hm.trans hsum_le
      have hMG : (G.map z2ToComplexPos).mahlerMeasure ≤ 3 * ((D_grid : ℝ) + 1) * C_P := by
        have hmul_m : (P.map z2ToComplexPos).mahlerMeasure =
            (Qs.map z2ToComplexPos).mahlerMeasure * (G.map z2ToComplexPos).mahlerMeasure := by
          rw [hP_map, Polynomial.mahlerMeasure_mul]
        have h1 : (1 / 3 : ℝ) * (G.map z2ToComplexPos).mahlerMeasure ≤
            (P.map z2ToComplexPos).mahlerMeasure := by
          rw [hmul_m]
          exact mul_le_mul_of_nonneg_right hQs_mahler (Polynomial.mahlerMeasure_nonneg _)
        linarith only [h1, hMP]
      have hcoeff_G : ∀ m, ‖(G.map z2ToComplexPos).coeff m‖ ≤
          (2 : ℝ) ^ D_grid * (3 * ((D_grid : ℝ) + 1) * C_P) := by
        intro m
        have hm := (G.map z2ToComplexPos).norm_coeff_le_choose_mul_mahlerMeasure m
        have hch : ((G.map z2ToComplexPos).natDegree.choose m : ℝ) ≤ (2 : ℝ) ^ D_grid := by
          have h1 : (G.map z2ToComplexPos).natDegree.choose m ≤ 2 ^ (G.map z2ToComplexPos).natDegree := by
            calc (G.map z2ToComplexPos).natDegree.choose m
                ≤ ∑ k ∈ Finset.range ((G.map z2ToComplexPos).natDegree + 1),
                    (G.map z2ToComplexPos).natDegree.choose k := by
                  by_cases hm_le : m ≤ (G.map z2ToComplexPos).natDegree
                  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le))
                  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hm_le)]
                    exact Nat.zero_le _
              _ = 2 ^ (G.map z2ToComplexPos).natDegree := Nat.sum_range_choose _
          exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hG_deg)
        exact hm.trans (mul_le_mul hch hMG (Polynomial.mahlerMeasure_nonneg _) (by positivity))
      have hα_le4 : ‖α₀‖ ≤ 4 := by
        dsimp only [α₀]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
        exact two_pow_sqrt2_le4
      have hdegG_lt : (G.map z2ToComplexPos).natDegree < D_grid + 1 := Nat.lt_succ_of_le hG_deg
      rw [Polynomial.eval_eq_sum_range' hdegG_lt]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.range (D_grid + 1), ‖(G.map z2ToComplexPos).coeff m * α₀ ^ m‖
          ≤ ∑ _m ∈ Finset.range (D_grid + 1),
              ((2 : ℝ) ^ D_grid * (3 * ((D_grid : ℝ) + 1) * C_P)) * (4 : ℝ) ^ D_grid := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_le : m ≤ D_grid := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [norm_mul, norm_pow]
            have hpow : ‖α₀‖ ^ m ≤ (4 : ℝ) ^ D_grid :=
              (pow_le_pow_left₀ (norm_nonneg _) hα_le4 m).trans (pow_le_pow_right₀ (by norm_num) hm_le)
            exact mul_le_mul (hcoeff_G m) hpow (by positivity) (by positivity)
        _ = ((D_grid : ℝ) + 1) * ((2 : ℝ) ^ D_grid * (3 * ((D_grid : ℝ) + 1) * C_P)) * (4 : ℝ) ^ D_grid := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = 3 * ((D_grid : ℝ) + 1) ^ 2 * C_P * (8 : ℝ) ^ D_grid := by
            rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]; ring
  rw [norm_mul, hP_eval, norm_mul]
  calc ‖((Real.log 2 : ℂ) ^ t)‖ * (‖(Qs.map z2ToComplexPos).eval α₀‖ * ‖(G.map z2ToComplexPos).eval α₀‖)
      ≤ 1 * (‖(Qs.map z2ToComplexPos).eval α₀‖ *
          (3 * ((D_grid : ℝ) + 1) ^ 2 * C_P * (8 : ℝ) ^ D_grid)) := by gcongr
    _ = 3 * ((D_grid : ℝ) + 1) ^ 2 * C_P * (8 : ℝ) ^ D_grid * ‖(Qs.map z2ToComplexPos).eval α₀‖ := by ring

private theorem diffList_const_mul_exp (ls : List ℂ) (C₀ ω : ℂ) :
    diffList ls (fun z => C₀ * Complex.exp (ω * z)) =
      fun z => (ls.map (fun a => ω - a)).prod * C₀ * Complex.exp (ω * z) := by
  induction ls generalizing C₀ with
  | nil =>
    funext z
    simp [diffList]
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

private theorem nine_thirteenths_lt_log_two : (9 : ℝ) / 13 < Real.log 2 := by
  have he : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp9 : Real.exp 9 < (2 : ℝ) ^ 13 := by
    calc Real.exp 9 = Real.exp ((9 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 9 := Real.exp_nat_mul 1 9
      _ < ((272 : ℝ) / 100) ^ 9 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 13 := by norm_num
  have hlog9 : (9 : ℝ) < Real.log ((2 : ℝ) ^ 13) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp9
  rw [Real.log_pow] at hlog9
  norm_num at hlog9
  linarith only [hlog9]

private theorem log_two_le_three_quarters : Real.log 2 ≤ (3 : ℝ) / 4 := by
  have he : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hexp3 : (2 : ℝ) ^ 4 ≤ Real.exp 3 := by
    calc (2 : ℝ) ^ 4 ≤ ((27 : ℝ) / 10) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
      _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
      _ = Real.exp 3 := by norm_num
  have hlog3 : Real.log ((2 : ℝ) ^ 4) ≤ 3 := (Real.log_le_iff_le_exp (by positivity)).mpr hexp3
  rw [Real.log_pow] at hlog3
  norm_num at hlog3
  linarith only [hlog3]

theorem z2_eval_lower_bound_of_not_dvd
    {Qs : Polynomial (ℤ√2)} (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree)
    {M_Q : ℝ} (hMQ_ge1 : 1 ≤ M_Q)
    (hQs_pos_m : (Qs.map z2ToComplexPos).mahlerMeasure ≤ 3 * M_Q)
    (hQs_neg_m : (Qs.map z2ToComplexNeg).mahlerMeasure ≤ 3 * M_Q)
    {P : Polynomial (ℤ√2)} (hndvd : ¬ Qs ∣ P)
    {D_P : ℕ} (hP_deg : P.natDegree ≤ D_P)
    {C_P : ℝ} (hCP_ge1 : 1 ≤ C_P) (hP_coeff : ∀ m, z2Abs (P.coeff m) ≤ C_P)
    (hQs_small :
      (2 * ((max D_P Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ (max D_P Qs.natDegree) *
        (((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)) ^ (2 * D_P) *
        (((D_P : ℝ) + 1) * C_P) ^ (2 * Qs.natDegree)) *
      ‖(Qs.map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1) :
    (2 * ((max D_P Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ (max D_P Qs.natDegree) *
        (((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)) ^ (2 * D_P) *
        (((D_P : ℝ) + 1) * C_P) ^ (2 * Qs.natDegree))⁻¹ ≤
      ‖(P.map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)‖ := by
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let K_F := FractionRing (ℤ√2)
  let ιK : ℤ√2 →+* K_F := algebraMap (ℤ√2) K_F
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective (ℤ√2) K_F
  have hcopK : IsCoprime (Qs.map ιK) (P.map ιK) :=
    z2_isCoprime_K_of_irred_not_dvd hQs_prim hQs_irred hndvd
  let res : ℤ√2 := Qs.resultant P
  have hres_ne : res ≠ 0 := by
    intro h0
    have hresK : (Qs.map ιK).resultant (P.map ιK) = 0 := by
      dsimp only [res] at h0
      rw [Polynomial.resultant, Polynomial.natDegree_map_eq_of_injective hιK_inj,
        Polynomial.natDegree_map_eq_of_injective hιK_inj]
      change (Qs.map ιK).resultant (P.map ιK) Qs.natDegree P.natDegree = 0
      rw [Polynomial.resultant_map_map, h0, map_zero]
    exact (Polynomial.resultant_eq_zero_iff.mp hresK).2 hcopK
  have hres_mul : (1 : ℝ) ≤ ‖z2ToComplexPos res‖ * ‖z2ToComplexNeg res‖ :=
    one_le_norm_z2ToComplex_mul hres_ne
  let L_Qs : ℝ := ((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)
  let L_P : ℝ := ((D_P : ℝ) + 1) * C_P
  have hLQs_ge1 : 1 ≤ L_Qs := by
    dsimp only [L_Qs]
    have h1 : (1 : ℝ) ≤ (Qs.natDegree : ℝ) + 1 := by
      exact_mod_cast Nat.le_add_left 1 Qs.natDegree
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Qs.natDegree := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ 3 * M_Q := by linarith only [hMQ_ge1]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hLP_ge1 : 1 ≤ L_P := by
    dsimp only [L_P]
    have h1 : (1 : ℝ) ≤ (D_P : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D_P
    exact one_le_mul_of_one_le_of_one_le h1 hCP_ge1
  have hsup_Qs : ∀ f : ℤ√2 →+* ℂ,
      (Qs.map f).mahlerMeasure ≤ 3 * M_Q →
      (Qs.map f).supNorm ≤ (2 : ℝ) ^ Qs.natDegree * (3 * M_Q) := by
    intro f hm_le
    obtain ⟨m, hm⟩ := (Qs.map f).exists_eq_supNorm
    rw [hm]
    have h1 := (Qs.map f).norm_coeff_le_choose_mul_mahlerMeasure m
    have hch : (((Qs.map f).natDegree.choose m : ℕ) : ℝ) ≤ (2 : ℝ) ^ Qs.natDegree := by
      have hle : (Qs.map f).natDegree.choose m ≤ 2 ^ (Qs.map f).natDegree := by
        by_cases hm_d : m ≤ (Qs.map f).natDegree
        · calc (Qs.map f).natDegree.choose m
              ≤ ∑ k ∈ Finset.range ((Qs.map f).natDegree + 1), (Qs.map f).natDegree.choose k :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_d))
            _ = 2 ^ (Qs.map f).natDegree := Nat.sum_range_choose _
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hm_d)]; exact Nat.zero_le _
      exact_mod_cast hle.trans (Nat.pow_le_pow_right (by norm_num) Polynomial.natDegree_map_le)
    exact h1.trans (mul_le_mul hch hm_le (Polynomial.mahlerMeasure_nonneg _) (by positivity))
  have hl2_Qs : ∀ f : ℤ√2 →+* ℂ,
      (Qs.map f).mahlerMeasure ≤ 3 * M_Q →
      polyL2 (Qs.map f) Qs.natDegree ≤ L_Qs := by
    intro f hm_le
    have h1 := polyL2_le_sqrt_mul_supNorm (Qs.map f) Qs.natDegree
    have hsq : Real.sqrt ((Qs.natDegree : ℝ) + 1) ≤ (Qs.natDegree : ℝ) + 1 := by
      have hg1 : (1 : ℝ) ≤ (Qs.natDegree : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 Qs.natDegree
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hg1]⟩
    calc polyL2 (Qs.map f) Qs.natDegree
        ≤ Real.sqrt ((Qs.natDegree : ℝ) + 1) * (Qs.map f).supNorm := h1
      _ ≤ ((Qs.natDegree : ℝ) + 1) * ((2 : ℝ) ^ Qs.natDegree * (3 * M_Q)) :=
          mul_le_mul hsq (hsup_Qs f hm_le) (Polynomial.supNorm_nonneg _) (by positivity)
      _ = L_Qs := by dsimp only [L_Qs]; ring
  have hl2_P : ∀ f : ℤ√2 →+* ℂ, (∀ x, ‖f x‖ ≤ z2Abs x) →
      polyL2 (P.map f) P.natDegree ≤ L_P := by
    intro f hf_bd
    have hsupP : (P.map f).supNorm ≤ C_P := by
      obtain ⟨m, hm⟩ := (P.map f).exists_eq_supNorm
      rw [hm, Polynomial.coeff_map]
      exact (hf_bd (P.coeff m)).trans (hP_coeff m)
    have h1 := polyL2_le_sqrt_mul_supNorm (P.map f) P.natDegree
    have hsq : Real.sqrt ((P.natDegree : ℝ) + 1) ≤ (D_P : ℝ) + 1 := by
      have hg1 : (1 : ℝ) ≤ (D_P : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D_P
      have hle_D : (P.natDegree : ℝ) + 1 ≤ (D_P : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hP_deg 1
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_D.trans (by nlinarith only [hg1])⟩
    calc polyL2 (P.map f) P.natDegree
        ≤ Real.sqrt ((P.natDegree : ℝ) + 1) * (P.map f).supNorm := h1
      _ ≤ ((D_P : ℝ) + 1) * C_P :=
          mul_le_mul hsq hsupP (Polynomial.supNorm_nonneg _) (by positivity)
      _ = L_P := rfl
  have hneg_ub : ‖z2ToComplexNeg res‖ ≤ L_Qs ^ D_P * L_P ^ Qs.natDegree := by
    have hmap : z2ToComplexNeg res =
        (Qs.map z2ToComplexNeg).resultant (P.map z2ToComplexNeg) Qs.natDegree P.natDegree := by
      dsimp only [res]
      rw [Polynomial.resultant_map_map]
    rw [hmap]
    have h1 := norm_resultant_le_l2 (Qs.map z2ToComplexNeg) (P.map z2ToComplexNeg)
      Qs.natDegree P.natDegree
    have h2 : polyL2 (Qs.map z2ToComplexNeg) Qs.natDegree ^ P.natDegree ≤ L_Qs ^ D_P :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) (hl2_Qs z2ToComplexNeg hQs_neg_m) _).trans
        (pow_le_pow_right₀ hLQs_ge1 hP_deg)
    have h3 : polyL2 (P.map z2ToComplexNeg) P.natDegree ^ Qs.natDegree ≤ L_P ^ Qs.natDegree :=
      pow_le_pow_left₀ (polyL2_nonneg _ _)
        (hl2_P z2ToComplexNeg norm_z2ToComplexNeg_le_z2Abs) _
    exact h1.trans (mul_le_mul h2 h3 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
  have hpos_ub : ‖z2ToComplexPos res‖ ≤
      ((max D_P Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ (max D_P Qs.natDegree) *
        L_Qs ^ D_P * L_P ^ Qs.natDegree *
        (‖(Qs.map z2ToComplexPos).eval α₀‖ + ‖(P.map z2ToComplexPos).eval α₀‖) := by
    have hmap : z2ToComplexPos res =
        (Qs.map z2ToComplexPos).resultant (P.map z2ToComplexPos) Qs.natDegree P.natDegree := by
      dsimp only [res]
      rw [Polynomial.resultant_map_map]
    rw [hmap]
    have hev := norm_resultant_le_eval (Qs.map z2ToComplexPos) (P.map z2ToComplexPos)
      Polynomial.natDegree_map_le Polynomial.natDegree_map_le (Nat.add_pos_left hQs_deg _) α₀
    have hα_ge1 : (1 : ℝ) ≤ ‖α₀‖ := by
      dsimp only [α₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      exact two_pow_sqrt2_ge1
    have hα_le4 : ‖α₀‖ ≤ 4 := by
      dsimp only [α₀]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      exact two_pow_sqrt2_le4
    have hmax_α : max 1 ‖α₀‖ ≤ 4 := max_le (by norm_num) hα_le4
    have hLQs_pos : polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ≤ L_Qs := hl2_Qs z2ToComplexPos hQs_pos_m
    have hLP_pos : polyL2 (P.map z2ToComplexPos) P.natDegree ≤ L_P :=
      hl2_P z2ToComplexPos norm_z2ToComplexPos_le_z2Abs
    have hM_ge : (P.natDegree : ℝ) ≤ (max D_P Qs.natDegree : ℝ) + 1 := by
      have h1 : P.natDegree ≤ max D_P Qs.natDegree := hP_deg.trans (le_max_left _ _)
      exact_mod_cast h1.trans (Nat.le_succ _)
    have hQ_ge : (Qs.natDegree : ℝ) ≤ (max D_P Qs.natDegree : ℝ) + 1 := by
      have h1 : Qs.natDegree ≤ max D_P Qs.natDegree := le_max_right _ _
      exact_mod_cast h1.trans (Nat.le_succ _)
    have hpow_α1 : (max 1 ‖α₀‖) ^ (P.natDegree - 1) ≤ (4 : ℝ) ^ (max D_P Qs.natDegree) :=
      (pow_le_pow_left₀ (by positivity) hmax_α _).trans
        (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ 1).trans (hP_deg.trans (le_max_left _ _))))
    have hpow_α2 : (max 1 ‖α₀‖) ^ (Qs.natDegree - 1) ≤ (4 : ℝ) ^ (max D_P Qs.natDegree) :=
      (pow_le_pow_left₀ (by positivity) hmax_α _).trans
        (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ 1).trans (le_max_right _ _)))
    have hQs_p1 : polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ^ (P.natDegree - 1) ≤ L_Qs ^ D_P :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) hLQs_pos _).trans
        (pow_le_pow_right₀ hLQs_ge1 ((Nat.sub_le _ 1).trans hP_deg))
    have hQs_p2 : polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ^ P.natDegree ≤ L_Qs ^ D_P :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) hLQs_pos _).trans
        (pow_le_pow_right₀ hLQs_ge1 hP_deg)
    have hP_p1 : polyL2 (P.map z2ToComplexPos) P.natDegree ^ Qs.natDegree ≤ L_P ^ Qs.natDegree :=
      pow_le_pow_left₀ (polyL2_nonneg _ _) hLP_pos _
    have hP_p2 : polyL2 (P.map z2ToComplexPos) P.natDegree ^ (Qs.natDegree - 1) ≤ L_P ^ Qs.natDegree :=
      (pow_le_pow_left₀ (polyL2_nonneg _ _) hLP_pos _).trans
        (pow_le_pow_right₀ hLP_ge1 (Nat.sub_le _ 1))
    let K_M : ℝ := ((max D_P Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ (max D_P Qs.natDegree) *
        L_Qs ^ D_P * L_P ^ Qs.natDegree
    have ht1 : (P.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P.natDegree - 1) *
        polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ^ (P.natDegree - 1) *
        polyL2 (P.map z2ToComplexPos) P.natDegree ^ Qs.natDegree *
        ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ K_M * ‖(Qs.map z2ToComplexPos).eval α₀‖ := by
      have hsub : (P.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P.natDegree - 1) *
          polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ^ (P.natDegree - 1) *
          polyL2 (P.map z2ToComplexPos) P.natDegree ^ Qs.natDegree ≤ K_M := by
        dsimp only [K_M]
        refine mul_le_mul ?_ hP_p1 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        refine mul_le_mul ?_ hQs_p1 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        exact mul_le_mul hM_ge hpow_α1 (pow_nonneg (by positivity) _) (by positivity)
      exact mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
    have ht2 : (Qs.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (Qs.natDegree - 1) *
        polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ^ P.natDegree *
        polyL2 (P.map z2ToComplexPos) P.natDegree ^ (Qs.natDegree - 1) *
        ‖(P.map z2ToComplexPos).eval α₀‖ ≤ K_M * ‖(P.map z2ToComplexPos).eval α₀‖ := by
      have hsub : (Qs.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (Qs.natDegree - 1) *
          polyL2 (Qs.map z2ToComplexPos) Qs.natDegree ^ P.natDegree *
          polyL2 (P.map z2ToComplexPos) P.natDegree ^ (Qs.natDegree - 1) ≤ K_M := by
        dsimp only [K_M]
        refine mul_le_mul ?_ hP_p2 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        refine mul_le_mul ?_ hQs_p2 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
        exact mul_le_mul hQ_ge hpow_α2 (pow_nonneg (by positivity) _) (by positivity)
      exact mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
    have hsum := hev.trans (add_le_add ht1 ht2)
    have hrhs : K_M * ‖(Qs.map z2ToComplexPos).eval α₀‖ + K_M * ‖(P.map z2ToComplexPos).eval α₀‖ =
        K_M * (‖(Qs.map z2ToComplexPos).eval α₀‖ + ‖(P.map z2ToComplexPos).eval α₀‖) := by ring
    exact hsum.trans_eq hrhs
  let C_res : ℝ := 2 * ((max D_P Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ (max D_P Qs.natDegree) *
      L_Qs ^ (2 * D_P) * L_P ^ (2 * Qs.natDegree)
  have hCres_pos : 0 < C_res := by positivity
  have hmul_comb : ‖z2ToComplexPos res‖ * ‖z2ToComplexNeg res‖ ≤
      (C_res / 2) * (‖(Qs.map z2ToComplexPos).eval α₀‖ + ‖(P.map z2ToComplexPos).eval α₀‖) := by
    have h1 := mul_le_mul hpos_ub hneg_ub (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    dsimp only [C_res]
    rw [show 2 * D_P = D_P + D_P by ring, show 2 * Qs.natDegree = Qs.natDegree + Qs.natDegree by ring,
      pow_add, pow_add]
    ring
  have hcomb1 : (1 : ℝ) ≤ (C_res / 2) * ‖(Qs.map z2ToComplexPos).eval α₀‖ +
      (C_res / 2) * ‖(P.map z2ToComplexPos).eval α₀‖ := by
    have := hres_mul.trans hmul_comb
    linarith only [this]
  have hq_half : (C_res / 2) * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ 1 / 2 := by
    have hqs : C_res * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ 1 := hQs_small
    linarith only [hqs]
  have hp_half : (1 / 2 : ℝ) ≤ (C_res / 2) * ‖(P.map z2ToComplexPos).eval α₀‖ := by
    linarith only [hcomb1, hq_half]
  have h1_le_Cp : 1 ≤ C_res * ‖(P.map z2ToComplexPos).eval α₀‖ := by linarith only [hp_half]
  exact (inv_le_iff_one_le_mul₀' hCres_pos).mpr h1_le_Cp

theorem exists_norm_auxFn_closedBall_one_ge {K L d B_c : ℕ}
    (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hd1 : 1 ≤ d)
    (c : Fin K → Fin L → Fin d → ℤ) (hc_bd : ∀ k l j, |(c k l j : ℝ)| ≤ (B_c : ℝ))
    (k₀ : Fin K) (l₀ : Fin L) (j₀ : Fin d) (hc_ne : c k₀ l₀ j₀ ≠ 0)
    {Qs : Polynomial (ℤ√2)} (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree) (hd_eq : d = Qs.natDegree)
    {M_Q : ℝ} (hMQ_ge1 : 1 ≤ M_Q)
    (hQs_pos_m : (Qs.map z2ToComplexPos).mahlerMeasure ≤ 3 * M_Q)
    (hQs_neg_m : (Qs.map z2ToComplexNeg).mahlerMeasure ≤ 3 * M_Q)
    (hQs_small :
      (2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d *
        (((d : ℝ) + 1) * (2 : ℝ) ^ d * (3 * M_Q)) ^ (2 * d) *
        (((d : ℝ) + 1) * (B_c : ℝ)) ^ (2 * d)) *
      ‖(Qs.map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1) :
    ∃ zStar : ℂ, ‖zStar‖ ≤ 1 ∧
      (2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d *
        (((d : ℝ) + 1) * (2 : ℝ) ^ d * (3 * M_Q)) ^ (2 * d) *
        (((d : ℝ) + 1) * (B_c : ℝ)) ^ (2 * d))⁻¹ *
        (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L) ≤
      (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) *
        ‖auxFn K L d c (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) zStar‖ := by
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let P₀ : ℤ[X] := ∑ j : Fin d, Polynomial.C (c k₀ l₀ j) * Polynomial.X ^ (j : ℕ)
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hcf : P₀.coeff (j₀ : ℕ) = 0 := by rw [h0]; simp
    dsimp only [P₀] at hcf
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcf
    rw [Finset.sum_eq_single j₀ (fun y _ hy =>
      if_neg (fun h => hy (Fin.ext h.symm))) (fun h => (h (Finset.mem_univ _)).elim)] at hcf
    simp only [↓reduceIte] at hcf
    exact hc_ne hcf
  have hP₀_deg : P₀.natDegree ≤ d - 1 := by
    dsimp only [P₀]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let PZ2 : Polynomial (ℤ√2) := P₀.map (Int.castRingHom (ℤ√2))
  have hZ2_inj : Function.Injective (Int.castRingHom (ℤ√2)) := fun a b hab => by
    have := congrArg Zsqrtd.re hab; simpa using this
  have hPZ2_ne : PZ2 ≠ 0 := (Polynomial.map_ne_zero_iff hZ2_inj).mpr hP₀_ne
  have hPZ2_deg : PZ2.natDegree ≤ d := by
    rw [Polynomial.natDegree_map_eq_of_injective hZ2_inj]; omega
  have hPZ2_deg_lt : PZ2.natDegree < Qs.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hZ2_inj]; omega
  have hndvd : ¬ Qs ∣ PZ2 := by
    rintro ⟨G, hG⟩
    have hQs0 : Qs ≠ 0 := by intro h0; rw [h0] at hQs_deg; norm_num at hQs_deg
    have hG0 : G ≠ 0 := by intro h0; apply hPZ2_ne; rw [hG, h0, mul_zero]
    have hdeg_mul : PZ2.natDegree = Qs.natDegree + G.natDegree := by
      rw [hG, Polynomial.natDegree_mul hQs0 hG0]
    omega
  have hB_c1 : (1 : ℝ) ≤ (B_c : ℝ) := by
    have hc_abs : (1 : ℝ) ≤ |(c k₀ l₀ j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
    exact hc_abs.trans (hc_bd k₀ l₀ j₀)
  have hPZ2_coeff : ∀ m, z2Abs (PZ2.coeff m) ≤ (B_c : ℝ) := by
    intro m
    dsimp only [PZ2]
    rw [Polynomial.coeff_map, show Int.castRingHom (ℤ√2) (P₀.coeff m) = ((P₀.coeff m : ℤ) : ℤ√2) from rfl,
      z2Abs_intCast]
    dsimp only [P₀]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < d
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin d) (fun y _ hy =>
        ite_eq_right_iff.mpr (fun h => (hy (Fin.ext h.symm)).elim))
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte]
      exact hc_bd k₀ l₀ ⟨m, hm⟩
    · have hsum0 : (∑ x : Fin d, if m = (x : ℕ) then c k₀ l₀ x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr (fun h => (hm (h ▸ x.isLt)).elim)
      rw [hsum0, Int.cast_zero, abs_zero]
      exact Nat.cast_nonneg B_c
  let B_Q : ℝ := 2 * ((d : ℝ) + 1) * (4 : ℝ) ^ d *
      (((d : ℝ) + 1) * (2 : ℝ) ^ d * (3 * M_Q)) ^ (2 * d) *
      (((d : ℝ) + 1) * (B_c : ℝ)) ^ (2 * d)
  have hPZ2_pos : (PZ2.map z2ToComplexPos).eval α₀ = Polynomial.aeval α₀ P₀ := by
    dsimp only [PZ2]
    rw [Polynomial.map_map]
    have hcomp : z2ToComplexPos.comp (Int.castRingHom (ℤ√2)) = Int.castRingHom ℂ :=
      RingHom.ext fun n => by simp
    rw [hcomp]
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hQs_small' : (2 * ((max d Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ (max d Qs.natDegree) *
        (((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)) ^ (2 * d) *
        (((d : ℝ) + 1) * (B_c : ℝ)) ^ (2 * Qs.natDegree)) *
      ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ 1 := by
    simpa [← hd_eq, max_self, α₀] using hQs_small
  have hP₀_eval_ge : B_Q⁻¹ ≤ ‖Polynomial.aeval α₀ P₀‖ := by
    have hlb := z2_eval_lower_bound_of_not_dvd hQs_prim hQs_irred hQs_deg hMQ_ge1
      hQs_pos_m hQs_neg_m hndvd hPZ2_deg hB_c1 hPZ2_coeff hQs_small'
    rw [hPZ2_pos] at hlb
    simpa [B_Q, ← hd_eq, max_self] using hlb
  -- Obtain maximum of `‖auxFn K L d c α₀ ·‖` on `closedBall 0 1`
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one)
      (differentiable_auxFn K L d c α₀).continuous.norm.continuousOn
  have hzStar_norm : ‖zStar‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hzStar_mem
  refine ⟨zStar, hzStar_norm, ?_⟩
  -- Build `ls` over all frequencies `(k, l) ≠ (k₀, l₀)`
  let coeffC : Fin K × Fin L → ℂ := fun p => ∑ j : Fin d, (c p.1 p.2 j : ℂ) * α₀ ^ (j : ℕ)
  let freq : Fin K × Fin L → ℂ :=
    fun p => ((p.1 : ℂ) + (p.2 : ℂ) * (Real.sqrt 2 : ℂ)) * (Real.log 2 : ℂ)
  let rest : List (Fin K × Fin L) := ((Finset.univ : Finset (Fin K × Fin L)).erase (k₀, l₀)).toList
  let ls : List ℂ := rest.map freq
  have hls_len : ls.length ≤ K * L := by
    dsimp only [ls, rest]
    rw [List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    exact Nat.sub_le _ 1
  have haux_eq : auxFn K L d c α₀ =
      fun z => ∑ p : Fin K × Fin L, coeffC p * Complex.exp (freq p * z) := by
    funext z
    dsimp only [auxFn, coeffC, freq]
    rw [Fintype.sum_prod_type]
  have hdiff_terms : Differentiable ℂ (fun z => auxFn K L d c α₀ z) :=
    differentiable_auxFn K L d c α₀
  have hdiff_p : ∀ p : Fin K × Fin L,
      Differentiable ℂ (fun z => coeffC p * Complex.exp (freq p * z)) := fun p =>
    ((differentiable_id.const_mul (freq p)).cexp).const_mul (coeffC p)
  have hdiff_at_0 : diffList ls (auxFn K L d c α₀) 0 =
      (ls.map (fun a => freq (k₀, l₀) - a)).prod * Polynomial.aeval α₀ P₀ := by
    rw [haux_eq, diffList_finset_sum Finset.univ ls _ (fun p _ => hdiff_p p)]
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k₀, l₀))]
    have hother0 : ∑ p ∈ Finset.univ.erase (k₀, l₀),
        diffList ls (fun z => coeffC p * Complex.exp (freq p * z)) 0 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [diffList_const_mul_exp ls (coeffC p) (freq p)]
      have h0mem : (0 : ℂ) ∈ ls.map (fun a => freq p - a) := by
        refine List.mem_map.mpr ⟨freq p, List.mem_map.mpr ⟨p, ?_, rfl⟩, sub_self _⟩
        exact Finset.mem_toList.mpr hp
      rw [List.prod_eq_zero h0mem]
      simp
    rw [hother0, add_zero, diffList_const_mul_exp]
    have hcoeff_P₀ : coeffC (k₀, l₀) = Polynomial.aeval α₀ P₀ := by
      dsimp only [coeffC, P₀]
      simp [map_sum]
    rw [hcoeff_P₀]
    dsimp only
    rw [mul_zero, Complex.exp_zero, mul_one]
  -- Lower bound on `‖diffList ls (auxFn ...) 0‖`
  have hsep_delta_le1 : Real.log 2 / (3 * ((K : ℝ) + (L : ℝ))) ≤ 1 := by
    have hKL_pos : (0 : ℝ) < 3 * ((K : ℝ) + (L : ℝ)) := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      linarith
    rw [div_le_one hKL_pos]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith [log_two_le_one]
  have hsep_delta_nonneg : 0 ≤ Real.log 2 / (3 * ((K : ℝ) + (L : ℝ))) := by
    have hKL_pos : (0 : ℝ) < 3 * ((K : ℝ) + (L : ℝ)) := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      linarith
    exact div_nonneg (lt_trans (by norm_num) half_lt_log_two).le hKL_pos.le
  have hprod_lb : (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L) ≤
      ‖(ls.map (fun a => freq (k₀, l₀) - a)).prod‖ := by
    have hprod_norm : ‖(ls.map (fun a => freq (k₀, l₀) - a)).prod‖ =
        (ls.map (fun a => ‖freq (k₀, l₀) - a‖)).prod := by
      simpa [Function.comp_def] using (norm_list_prod (ls.map (fun a => freq (k₀, l₀) - a)))
    rw [hprod_norm]
    have hmem_lb : ∀ x ∈ ls.map (fun a => ‖freq (k₀, l₀) - a‖),
        Real.log 2 / (3 * ((K : ℝ) + (L : ℝ))) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      have hp_mem : p ∈ Finset.univ.erase (k₀, l₀) := Finset.mem_toList.mp hp
      have hKL1 : 1 ≤ K + L := by omega
      have hsep := zsqrtd2_grid_sep (K + L) hKL1
        (Nat.lt_of_lt_of_le k₀.isLt (Nat.le_add_right K L))
        (Nat.lt_of_lt_of_le l₀.isLt (Nat.le_add_left L K))
        (Nat.lt_of_lt_of_le p.1.isLt (Nat.le_add_right K L))
        (Nat.lt_of_lt_of_le p.2.isLt (Nat.le_add_left L K))
        (by
          intro heq
          apply (Finset.mem_erase.mp hp_mem).1
          ext
          · exact (Prod.mk.inj heq).1.symm
          · exact (Prod.mk.inj heq).2.symm)
      have hfreq_diff : freq (k₀, l₀) - freq p =
          (Real.log 2 : ℂ) * (((k₀.1 : ℂ) + (l₀.1 : ℂ) * (Real.sqrt 2 : ℂ)) -
            ((p.1.1 : ℂ) + (p.2.1 : ℂ) * (Real.sqrt 2 : ℂ))) := by
        dsimp only [freq]
        ring
      rw [hfreq_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_trans (by norm_num) half_lt_log_two)]
      have hdiv : Real.log 2 / (3 * ((K : ℝ) + (L : ℝ))) =
          Real.log 2 * (1 / (3 * ((K + L : ℕ) : ℝ))) := by
        push_cast; ring
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hsep (lt_trans (by norm_num) half_lt_log_two).le
    have hpow_le_prod : ∀ (L0 : List ℝ), (∀ x ∈ L0, Real.log 2 / (3 * ((K : ℝ) + (L : ℝ))) ≤ x) →
        (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ L0.length ≤ L0.prod := by
      intro L0
      induction L0 with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hx
        rw [List.length_cons, pow_succ', List.prod_cons]
        have hx1 := hx x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
        exact mul_le_mul hx1 hxs (pow_nonneg hsep_delta_nonneg _) (hsep_delta_nonneg.trans hx1)
    have h1 := hpow_le_prod (ls.map (fun a => ‖freq (k₀, l₀) - a‖)) hmem_lb
    rw [List.length_map] at h1
    exact (pow_le_pow_of_le_one hsep_delta_nonneg hsep_delta_le1 hls_len).trans h1
  have hdiff_lb : B_Q⁻¹ * (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L) ≤
      ‖diffList ls (auxFn K L d c α₀) 0‖ := by
    rw [hdiff_at_0, norm_mul, mul_comm B_Q⁻¹]
    exact mul_le_mul hprod_lb hP₀_eval_ge (by positivity) (norm_nonneg _)
  -- Upper bound on `‖diffList ls (auxFn ...) 0‖` via `diffOp_eq_sum_iteratedDeriv` + Cauchy on `sphere 0 1`
  let Ω : ℝ := ((K : ℝ) + 2 * (L : ℝ)) * Real.log 2
  have hΩ_ge1 : 1 ≤ Ω := by
    have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hlog := half_lt_log_two
    dsimp only [Ω]
    nlinarith only [hK_r, hL_r, hlog]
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
    have hlog_pos : 0 ≤ Real.log 2 := (lt_trans (by norm_num) half_lt_log_two).le
    have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsqrt_le2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hk_le : (p.1.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast p.1.isLt.le
    have hl_le : (p.2.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast p.2.isLt.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_pos]
    have hnorm1 : ‖(p.1.1 : ℂ) + (p.2.1 : ℂ) * (Real.sqrt 2 : ℂ)‖ ≤ (K : ℝ) + 2 * (L : ℝ) := by
      calc ‖(p.1.1 : ℂ) + (p.2.1 : ℂ) * (Real.sqrt 2 : ℂ)‖
          ≤ ‖(p.1.1 : ℂ)‖ + ‖(p.2.1 : ℂ) * (Real.sqrt 2 : ℂ)‖ := norm_add_le _ _
        _ = (p.1.1 : ℝ) + (p.2.1 : ℝ) * Real.sqrt 2 := by
            simp [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos]
        _ ≤ (K : ℝ) + (L : ℝ) * 2 := by
            refine add_le_add hk_le (mul_le_mul hl_le hsqrt_le2 hsqrt_pos (by positivity))
        _ = (K : ℝ) + 2 * (L : ℝ) := by ring
    exact mul_le_mul_of_nonneg_right hnorm1 hlog_pos
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖auxFn K L d c α₀ z‖ ≤ ‖auxFn K L d c α₀ zStar‖ :=
    fun z hz => hzStar_max (Metric.sphere_subset_closedBall hz)
  have hcauchy : ∀ s : ℕ, ‖iteratedDeriv s (auxFn K L d c α₀) 0‖ ≤
      (s.factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖ := by
    intro s
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s zero_lt_one
      hdiff_terms.differentiableOn.diffContOnCl hsphere
    simpa using hc
  have hdiff_ub : ‖diffList ls (auxFn K L d c α₀) 0‖ ≤
      (2 * Ω) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖ := by
    rw [diffList_eq_diffOp, diffOp_eq_sum_iteratedDeriv lam hdiff_terms]
    refine (norm_sum_le _ _).trans ?_
    have hsum_bd : ∑ s ∈ Finset.range (M + 1),
          ‖diffOpCoeff lam M s * iteratedDeriv s (auxFn K L d c α₀) 0‖ ≤
        ∑ s ∈ Finset.range (M + 1),
          (M.choose s : ℝ) * Ω ^ M * ((M.factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [norm_mul]
      have h1 : ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * Ω ^ M := by
        calc ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * Ω ^ (M - s) :=
              norm_diffOpCoeff_le lam (zero_le_one.trans hΩ_ge1) M hlam_norm s
          _ ≤ (M.choose s : ℝ) * Ω ^ M :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΩ_ge1 (Nat.sub_le M s)) (Nat.cast_nonneg _)
      have h2 : ‖iteratedDeriv s (auxFn K L d c α₀) 0‖ ≤
          (M.factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖ :=
        (hcauchy s).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hsM) (norm_nonneg _))
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine hsum_bd.trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hchoose : ∑ s ∈ Finset.range (M + 1), (M.choose s : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [hchoose]
    have h2Ω1 : (1 : ℝ) ≤ 2 * Ω := by linarith
    have hfac : (M.factorial : ℝ) ≤ ((K * L).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hls_len
    have hpow2 : (2 * Ω) ^ M ≤ (2 * Ω) ^ (K * L) := pow_le_pow_right₀ h2Ω1 hls_len
    calc (2 : ℝ) ^ M * Ω ^ M * ((M.factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖)
        = (2 * Ω) ^ M * (M.factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖ := by
            rw [mul_pow (2 : ℝ) Ω M]; ring
      _ ≤ (2 * Ω) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxFn K L d c α₀ zStar‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hpow2 hfac (by positivity) (by positivity))
            (norm_nonneg _)
  exact hdiff_lb.trans hdiff_ub

private theorem nat_sqrt_add_one_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
  have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
  have h1 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
  calc (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 4 * (Nat.sqrt n) ^ 2 := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sqrt_le' n)

private theorem lt_nat_sqrt_add_one_sq (n : ℕ) :
    n ≤ (Nat.sqrt n + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' n
  rw [Nat.succ_eq_add_one] at this
  exact le_of_lt this

private theorem sq_add_hundred_le_exp_of_five_le (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ) ^ 2 + 100 ≤ Real.exp (n : ℝ) := by
  refine Nat.le_induction ?_ (fun k hk ih => ?_) n hn
  · have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    calc ((5 : ℕ) : ℝ) ^ 2 + 100 = 125 := by norm_num
      _ ≤ ((27 : ℝ) / 10) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
      _ = Real.exp ((5 : ℕ) * 1) := (Real.exp_nat_mul 1 5).symm
      _ = Real.exp ((5 : ℕ) : ℝ) := by norm_num
  · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hpoly : ((k + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (27 / 10 : ℝ) * ((k : ℝ) ^ 2 + 100) := by
      push_cast
      nlinarith only [hk5]
    calc ((k + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (27 / 10 : ℝ) * ((k : ℝ) ^ 2 + 100) := hpoly
      _ ≤ Real.exp 1 * Real.exp (k : ℝ) := mul_le_mul h27 ih (by positivity) (by positivity)
      _ = Real.exp ((k + 1 : ℕ) : ℝ) := by rw [← Real.exp_add]; push_cast; ring_nf

private theorem two_pow_sqrt2_basic_param_ineq
    (d d_star H h_eff b R₀ R₁ u T K L D₀ D₁ q_deg : ℕ)
    (M_Q : ℝ)
    (hd1 : 1 ≤ d) (hd_star1 : 1 ≤ d_star) (hd_star_le : d_star ≤ d) (hH1 : 1 ≤ H)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 1000 * h_eff)
    (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hMQ_ge1 : 1 ≤ M_Q) (hMQ_le : M_Q ≤ ((d : ℝ) + 1) * (H : ℝ)) :
    5 ≤ h_eff ∧ 15 ≤ b ∧ 100 ≤ R₀ ∧ 5000 ≤ u ∧ d ≤ h_eff - 2 ∧ d_star ≤ h_eff - 2 ∧
    b ≤ 3 * h_eff ∧ R₀ ≤ u ∧ 10000 * d * b ≤ R₀ ^ 2 ∧
    (h_eff : ℝ) ≤ 3 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ∧
    (b : ℝ) ≤ 4 * Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ∧
    (u : ℝ) ≤ Real.exp (2 * (b : ℝ)) ∧
    10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
      (2 * 10 ^ 18 : ℝ) * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 ∧
    ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * (3 * M_Q) ≤ Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ)) := by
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
      by_contra hlt
      push Not at hlt
      have hle2 : Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) ≤ 2 := by omega
      have h1 : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ 2 :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle2)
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
  have hd_star_le_heff2 : d_star ≤ h_eff - 2 := hd_star_le.trans hd_le_heff2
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
      by_contra hlt
      push Not at hlt
      have hle4 : Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ 4 := by omega
      have h1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ 4 :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle4)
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
      have hexp := sq_add_hundred_le_exp_of_five_le h_eff hh_eff_ge5
      linarith only [hprod, hexp]
    have hlog_le_heff : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤ (h_eff : ℝ) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr harg_le
    have hceil_le : Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ h_eff :=
      Nat.ceil_le.mpr hlog_le_heff
    omega
  have hR₀_lb : 10000 * d * b ≤ R₀ ^ 2 := by
    rw [hR₀_eq]
    have hd_sq := lt_nat_sqrt_add_one_sq d
    have hb_sq := lt_nat_sqrt_add_one_sq b
    calc 10000 * d * b ≤ 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by gcongr
      _ = (100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)) ^ 2 := by ring
  have hR₀_sq_ub : R₀ ^ 2 ≤ 160000 * d * b := by
    rw [hR₀_eq]
    have hd_sq := nat_sqrt_add_one_sq_le hd1
    have hb_sq := nat_sqrt_add_one_sq_le (by omega : 1 ≤ b)
    calc (100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)) ^ 2
        = 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by ring
      _ ≤ 10000 * (4 * d) * (4 * b) := by gcongr
      _ = 160000 * d * b := by ring
  have hR₀_le_u : R₀ ≤ u := by
    have hsq : R₀ ^ 2 ≤ u ^ 2 := by
      calc R₀ ^ 2 ≤ 160000 * d * b := hR₀_sq_ub
        _ ≤ 160000 * h_eff * (3 * h_eff) := by
            have hd_h : d ≤ h_eff := by omega
            gcongr
        _ = 480000 * h_eff ^ 2 := by ring
        _ ≤ (1000 * h_eff) ^ 2 := by nlinarith only
        _ = u ^ 2 := by rw [hu_eq]
    nlinarith only [hsq]
  have hR₀_ge100 : 100 ≤ R₀ := by
    have hdb1 : 1 ≤ d * b := Nat.mul_pos hd1 (by omega)
    have h1 : 100 * 100 ≤ 10000 * d * b := by nlinarith only [hdb1]
    have h2 : 100 * 100 ≤ R₀ ^ 2 := h1.trans hR₀_lb
    nlinarith only [h2]
  have hu_ge5000 : 5000 ≤ u := by rw [hu_eq]; omega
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
        have hb10_n : Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ≤ b := by
          rw [hb_eq]; exact Nat.le_add_right _ _
        have hb10 : (Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast hb10_n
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
    have h1000_expb : (1000 : ℝ) ≤ Real.exp (b : ℝ) := by
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (1000 : ℝ) ≤ ((27 : ℝ) / 10) ^ 15 := by norm_num
        _ ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) h27 15
        _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr (by linarith only [hb15])
    calc (u : ℝ) = 1000 * (h_eff : ℝ) := by rw [hu_eq]; push_cast; ring
      _ ≤ Real.exp (b : ℝ) * Real.exp (b : ℝ) := mul_le_mul h1000_expb hheff_le_expb (by positivity) (by positivity)
      _ = Real.exp (2 * (b : ℝ)) := by rw [← Real.exp_add, two_mul]
  have hE_bound : 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
      (2 * 10 ^ 18 : ℝ) * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
    have hR₀_r : (R₀ : ℝ) ^ 2 ≤ 160000 * (d : ℝ) * (b : ℝ) := by exact_mod_cast hR₀_sq_ub
    have hT_r : (T : ℝ) = 6000000 * (h_eff : ℝ) ^ 2 := by
      rw [hT_eq, hu_eq]; push_cast; ring
    have hh_sq : (h_eff : ℝ) ^ 2 ≤ 9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 := by
      calc (h_eff : ℝ) ^ 2 ≤ (3 * (Real.log ((H : ℝ) + 2) + (d : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hheff_le_3sum 2
        _ = 9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 := by ring
    have hb_sq : (b : ℝ) ^ 2 ≤ 16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
      calc (b : ℝ) ^ 2 ≤ (4 * Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le_4log 2
        _ = 16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by ring
    calc 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)
        ≤ 10000 * (160000 * (d : ℝ) * (b : ℝ)) * (6000000 * (h_eff : ℝ) ^ 2) * (b : ℝ) := by
          rw [hT_r]; gcongr
      _ = 9600000000000000 * (d : ℝ) * (h_eff : ℝ) ^ 2 * (b : ℝ) ^ 2 := by ring
      _ ≤ 9600000000000000 * (d : ℝ) * (9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2) *
            (16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) := by gcongr
      _ ≤ (2 * 10 ^ 18 : ℝ) * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
            (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
          have hnn1 : 0 ≤ (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
              (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by positivity
          calc 9600000000000000 * (d : ℝ) * (9 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2) *
                (16 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2)
              = 1382400000000000000 * ((d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
                  (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) := by ring
            _ ≤ (2 * 10 ^ 18 : ℝ) * ((d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
                  (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn1
            _ = _ := by ring
  have hLQs_bound : ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * (3 * M_Q) ≤
      Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ)) := by
    have hd_plus : d_star + 1 ≤ 2 ^ d_star := by
      refine Nat.le_induction (by norm_num) (fun k hk ih => ?_) d_star hd_star1
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      calc (k + 1) + 1 ≤ 2 ^ k + 1 := by omega
        _ ≤ 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
    have h2pow_le : ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * 3 ≤ (2 : ℝ) ^ (2 * h_eff) := by
      have h1 : ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * 3 ≤ (2 : ℝ) ^ d_star * (2 : ℝ) ^ d_star * (2 : ℝ) ^ 2 := by
        have hdp : ((d_star : ℝ) + 1) ≤ (2 : ℝ) ^ d_star := by exact_mod_cast hd_plus
        gcongr; norm_num
      have h2 : (2 : ℝ) ^ d_star * (2 : ℝ) ^ d_star * (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 * d_star + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h3 : 2 * d_star + 2 ≤ 2 * h_eff := by omega
      exact h1.trans (h2 ▸ pow_le_pow_right₀ (by norm_num) h3)
    have h2pow_exp : (2 : ℝ) ^ (2 * h_eff) ≤ Real.exp ((3 : ℝ) / 2 * (h_eff : ℝ)) := by
      have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      calc (2 : ℝ) ^ (2 * h_eff) = (Real.exp (Real.log 2)) ^ (2 * h_eff) := by rw [← h2eq]
        _ = Real.exp ((2 * h_eff : ℕ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((3 : ℝ) / 2 * (h_eff : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hl := log_two_le_three_quarters
            push_cast
            calc 2 * (h_eff : ℝ) * Real.log 2 ≤ 2 * (h_eff : ℝ) * (3 / 4) := by gcongr
              _ = (3 : ℝ) / 2 * (h_eff : ℝ) := by ring
    have hMQ_exp : M_Q ≤ Real.exp (h_eff : ℝ) := by
      have hd1_exp : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := Real.add_one_le_exp _
      have hH_exp : (H : ℝ) ≤ Real.exp (Real.log ((H : ℝ) + 2)) := by
        have h1 : (H : ℝ) ≤ (H : ℝ) + 2 := by linarith
        exact h1.trans_eq (Real.exp_log (by positivity)).symm
      calc M_Q ≤ ((d : ℝ) + 1) * (H : ℝ) := hMQ_le
        _ ≤ Real.exp (d : ℝ) * Real.exp (Real.log ((H : ℝ) + 2)) :=
            mul_le_mul hd1_exp hH_exp (Nat.cast_nonneg H) (by positivity)
        _ = Real.exp ((d : ℝ) + Real.log ((H : ℝ) + 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (h_eff : ℝ) := Real.exp_le_exp.mpr (by linarith only [hh_eff_ub_raw])
    calc ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * (3 * M_Q)
        = (((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * 3) * M_Q := by ring
      _ ≤ Real.exp ((3 : ℝ) / 2 * (h_eff : ℝ)) * Real.exp (h_eff : ℝ) :=
          mul_le_mul (h2pow_le.trans h2pow_exp) hMQ_exp (by linarith only [hMQ_ge1]) (by positivity)
      _ = Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ)) := by rw [← Real.exp_add]; ring_nf
  exact ⟨hh_eff_ge5, hb_ge15, hR₀_ge100, hu_ge5000, hd_le_heff2, hd_star_le_heff2,
    hb_le_3heff, hR₀_le_u, hR₀_lb, hheff_le_3sum, hb_le_4log, hu_le_exp2b, hE_bound, hLQs_bound⟩

private theorem two_pow_sqrt2_b_pigeon_pow_dstar
    (d d_star h_eff b R₀ u T K L D₀ q_deg B_pigeon : ℕ)
    (hd_star1 : 1 ≤ d_star) (hd_star_le : d_star ≤ d)
    (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hd_le_heff : d ≤ h_eff - 2)
    (hR₀_ge100 : 100 ≤ R₀) (hR₀_le_u : R₀ ≤ u)
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hu_eq : u = 1000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hB_bd : (B_pigeon : ℝ) ≤
      Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
        10 * (q_deg : ℝ) * (h_eff : ℝ))) :
    (K : ℝ) + 2 * (L : ℝ) ≤ Real.exp (5 * (b : ℝ)) ∧
    (T : ℝ) ≤ Real.exp (5 * (b : ℝ)) ∧
    (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    (B_pigeon : ℝ) ^ (2 * d_star) ≤ Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
  have hu_ge5000 : 5000 ≤ u := by rw [hu_eq]; omega
  have h18_expb : (18 : ℝ) ≤ Real.exp (b : ℝ) := by
    have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
    have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    calc (18 : ℝ) ≤ ((27 : ℝ) / 10) ^ 15 := by norm_num
      _ ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) h27 15
      _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr (by linarith only [hb15])
  have hKL_exp : (K : ℝ) + 2 * (L : ℝ) ≤ Real.exp (5 * (b : ℝ)) := by
    have h1 : (K : ℝ) + 2 * (L : ℝ) ≤ 18 * (u : ℝ) ^ 2 := by
      have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
      calc (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := by
            rw [hK_eq, hL_eq]; push_cast; ring
        _ ≤ 18 * (u : ℝ) * (u : ℝ) := by gcongr
        _ = 18 * (u : ℝ) ^ 2 := by ring
    have h2 : (u : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
      calc (u : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 2
        _ = Real.exp ((2 : ℕ) * (2 * (b : ℝ))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (4 * (b : ℝ)) := by ring_nf
    calc (K : ℝ) + 2 * (L : ℝ) ≤ 18 * (u : ℝ) ^ 2 := h1
      _ ≤ Real.exp (b : ℝ) * Real.exp (4 * (b : ℝ)) :=
          mul_le_mul h18_expb h2 (by positivity) (by positivity)
      _ = Real.exp (5 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hT_exp : (T : ℝ) ≤ Real.exp (5 * (b : ℝ)) := by
    have h1 : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hT_eq]; push_cast; ring
    have h2 : (u : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
      calc (u : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 2
        _ = Real.exp ((2 : ℕ) * (2 * (b : ℝ))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (4 * (b : ℝ)) := by ring_nf
    have h6 : (6 : ℝ) ≤ Real.exp (b : ℝ) := by linarith only [h18_expb]
    calc (T : ℝ) = 6 * (u : ℝ) ^ 2 := h1
      _ ≤ Real.exp (b : ℝ) * Real.exp (4 * (b : ℝ)) :=
          mul_le_mul h6 h2 (by positivity) (by positivity)
      _ = Real.exp (5 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hT_eq_6000 : (T : ℝ) = 6000 * (h_eff : ℝ) * (u : ℝ) := by
    rw [hT_eq, hu_eq]; push_cast; ring
  have hT_ge_30000u : 30000 * (u : ℝ) ≤ (T : ℝ) := by
    have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
    calc 30000 * (u : ℝ) = 6000 * 5 * (u : ℝ) := by ring
      _ ≤ 6000 * (h_eff : ℝ) * (u : ℝ) := by gcongr
      _ = (T : ℝ) := hT_eq_6000.symm
  have hd_star_le_heff : (d_star : ℝ) ≤ (h_eff : ℝ) := by
    exact_mod_cast (hd_star_le.trans (hd_le_heff.trans (Nat.sub_le h_eff 2)))
  have hd_star_q : (d_star : ℝ) * (q_deg : ℝ) ≤ 14 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hd_R : d_star ≤ R₀ ^ 2 := by
      have hdb1 : 1 ≤ d * b := Nat.mul_pos (hd_star1.trans hd_star_le) (by omega)
      have h1 : d ≤ 10000 * d * b := by
        have : d = d * 1 := (Nat.mul_one d).symm
        calc d = d * 1 := this
          _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
          _ = 10000 * d * b := by ring
      exact hd_star_le.trans (h1.trans hR₀_lb)
    have hD₀_ub : D₀ ≤ 13 * R₀ ^ 2 * u := by
      have h1 : D₀ = 12 * (R₀ ^ 2 * u) + d_star := by rw [hD₀_eq, hK_eq, hL_eq]; ring
      have hu1 : 1 ≤ u := by omega
      have h2 : d_star ≤ R₀ ^ 2 * u := calc
        d_star ≤ R₀ ^ 2 := hd_R
        _ = R₀ ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ R₀ ^ 2 * u := Nat.mul_le_mul_left _ hu1
      calc D₀ = 12 * (R₀ ^ 2 * u) + d_star := h1
        _ ≤ 12 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := by omega
        _ = 13 * R₀ ^ 2 * u := by ring
    have hdiv : d_star * (D₀ / d_star) ≤ D₀ := Nat.mul_div_le D₀ d_star
    have hnat : d_star * q_deg ≤ 14 * R₀ ^ 2 * u := by
      rw [hq_eq, mul_add, mul_one]
      have h2 : d_star ≤ R₀ ^ 2 * u := calc
        d_star ≤ R₀ ^ 2 := hd_R
        _ = R₀ ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ R₀ ^ 2 * u := Nat.mul_le_mul_left _ (by omega)
      calc d_star * (D₀ / d_star) + d_star ≤ D₀ + d_star := by omega
        _ ≤ 13 * R₀ ^ 2 * u + R₀ ^ 2 * u := by omega
        _ = 14 * R₀ ^ 2 * u := by ring
    exact_mod_cast hnat
  have hq_ub : (q_deg : ℝ) ≤ 14 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have h1 : (q_deg : ℝ) ≤ (d_star : ℝ) * (q_deg : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hd_star1
      calc (q_deg : ℝ) = 1 * (q_deg : ℝ) := (one_mul _).symm
        _ ≤ (d_star : ℝ) * (q_deg : ℝ) := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg _)
    exact h1.trans hd_star_q
  have h10000_db : 10000 * (d_star : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have h1 : 10000 * d_star * b ≤ 10000 * d * b := by gcongr
    exact_mod_cast h1.trans hR₀_lb
  have h10000_b : 10000 * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hd_star1
    calc 10000 * (b : ℝ) = 10000 * 1 * (b : ℝ) := by ring
      _ ≤ 10000 * (d_star : ℝ) * (b : ℝ) := by gcongr
      _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
  have hB_exp_1 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    refine hB_bd.trans (Real.exp_le_exp.mpr ?_)
    have hR0_nn : 0 ≤ (R₀ : ℝ) ^ 2 := by positivity
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have ht1 : 60 * (R₀ : ℝ) ^ 2 * (u : ℝ) ≤ (1 : ℝ) / 500 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 60 * (R₀ : ℝ) ^ 2 * (u : ℝ)
          = (1 : ℝ) / 500 * ((R₀ : ℝ) ^ 2 * (30000 * (u : ℝ))) := by ring
        _ ≤ (1 : ℝ) / 500 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
    have ht2 : 15 * (b : ℝ) * (T : ℝ) ≤ (15 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 15 * (b : ℝ) * (T : ℝ) = (15 : ℝ) / 10000 * ((10000 * (b : ℝ)) * (T : ℝ)) := by ring
        _ ≤ (15 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
    have ht3 : 10 * (q_deg : ℝ) * (h_eff : ℝ) ≤ (1 : ℝ) / 40 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 10 * (q_deg : ℝ) * (h_eff : ℝ)
          ≤ 10 * (14 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
        _ = (140 : ℝ) / 6000 * ((R₀ : ℝ) ^ 2 * (6000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (140 : ℝ) / 6000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_6000]
        _ ≤ (1 : ℝ) / 40 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) + 10 * (q_deg : ℝ) * (h_eff : ℝ)
        ≤ (1 : ℝ) / 500 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) + (15 : ℝ) / 10000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) +
            (1 : ℝ) / 40 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by linarith only [ht1, ht2, ht3]
      _ = ((1 : ℝ) / 500 + 15 / 10000 + 1 / 40) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
      _ ≤ (1 : ℝ) / 30 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hB_exp_2d : (B_pigeon : ℝ) ^ (2 * d_star) ≤ Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hpow : (B_pigeon : ℝ) ^ (2 * d_star) ≤
        Real.exp ((2 * d_star : ℕ) * (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
          10 * (q_deg : ℝ) * (h_eff : ℝ))) := by
      calc (B_pigeon : ℝ) ^ (2 * d_star)
          ≤ (Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
              10 * (q_deg : ℝ) * (h_eff : ℝ))) ^ (2 * d_star) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hB_bd _
        _ = Real.exp _ := (Real.exp_nat_mul _ _).symm
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    have hR0T_nn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    have ht1 : 2 * (d_star : ℝ) * (60 * (R₀ : ℝ) ^ 2 * (u : ℝ)) ≤
        (1 : ℝ) / 50 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 2 * (d_star : ℝ) * (60 * (R₀ : ℝ) ^ 2 * (u : ℝ))
          ≤ 2 * (h_eff : ℝ) * (60 * (R₀ : ℝ) ^ 2 * (u : ℝ)) := by gcongr
        _ = (1 : ℝ) / 50 * ((R₀ : ℝ) ^ 2 * (6000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (1 : ℝ) / 50 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_6000]
    have ht2 : 2 * (d_star : ℝ) * (15 * (b : ℝ) * (T : ℝ)) ≤
        (3 : ℝ) / 1000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 2 * (d_star : ℝ) * (15 * (b : ℝ) * (T : ℝ))
          = (3 : ℝ) / 1000 * ((10000 * (d_star : ℝ) * (b : ℝ)) * (T : ℝ)) := by ring
        _ ≤ (3 : ℝ) / 1000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
    have ht3 : 2 * (d_star : ℝ) * (10 * (q_deg : ℝ) * (h_eff : ℝ)) ≤
        (1 : ℝ) / 20 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc 2 * (d_star : ℝ) * (10 * (q_deg : ℝ) * (h_eff : ℝ))
          = 20 * ((d_star : ℝ) * (q_deg : ℝ)) * (h_eff : ℝ) := by ring
        _ ≤ 20 * (14 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
        _ = (280 : ℝ) / 6000 * ((R₀ : ℝ) ^ 2 * (6000 * (h_eff : ℝ) * (u : ℝ))) := by ring
        _ = (280 : ℝ) / 6000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_6000]
        _ ≤ (1 : ℝ) / 20 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 2 * (d_star : ℝ) * (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
          10 * (q_deg : ℝ) * (h_eff : ℝ))
        = 2 * (d_star : ℝ) * (60 * (R₀ : ℝ) ^ 2 * (u : ℝ)) +
            2 * (d_star : ℝ) * (15 * (b : ℝ) * (T : ℝ)) +
            2 * (d_star : ℝ) * (10 * (q_deg : ℝ) * (h_eff : ℝ)) := by ring
      _ ≤ ((1 : ℝ) / 50 + 3 / 1000 + 1 / 20) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          linarith only [ht1, ht2, ht3]
      _ ≤ (2 : ℝ) / 25 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hR0T_nn
      _ = (2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  exact ⟨hKL_exp, hT_exp, hB_exp_1, hB_exp_2d⟩

private theorem two_pow_sqrt2_case1_ineq
    (d d_star h_eff b R₀ R₁ u T K L D₀ D₁ B_pigeon : ℕ)
    (L_Qs : ℝ)
    (hd_star1 : 1 ≤ d_star) (hd_star_le : d_star ≤ d)
    (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hd_le_heff : d ≤ h_eff - 2)
    (hR₀_ge100 : 100 ≤ R₀) (hR₀_le_u : R₀ ≤ u)
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 1000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d_star)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hKL_exp : (K : ℝ) + 2 * (L : ℝ) ≤ Real.exp (5 * (b : ℝ)))
    (hT_exp : (T : ℝ) ≤ Real.exp (5 * (b : ℝ)))
    (hB_exp1 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hB_exp2 : (B_pigeon : ℝ) ^ (2 * d_star) ≤ Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hLQs_ge1 : 1 ≤ L_Qs) (hLQs_bd : L_Qs ≤ Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ))) :
    let C_P1 : ℝ := (K : ℝ) * (L : ℝ) * (d_star : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
      (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ)
    let C_P0 : ℝ := (K : ℝ) * (L : ℝ) * (d_star : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
      (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) * (B_pigeon : ℝ)
    let C_res1 : ℝ := 2 * ((D₁ : ℝ) + 1) * (4 : ℝ) ^ D₁ * L_Qs ^ (2 * D₁) *
      (((D₁ : ℝ) + 1) * C_P1) ^ (2 * d_star)
    let C_dvd0 : ℝ := 3 * ((D₀ : ℝ) + 1) ^ 2 * C_P0 * (8 : ℝ) ^ D₀
    (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
      (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
        Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
      (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) < 1 / 2) ∧
    (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
      (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2) := by
  intro C_P1 C_P0 C_res1 C_dvd0
  have hu_ge5000 : 5000 ≤ u := by rw [hu_eq]; omega
  have hT_eq_6000 : (T : ℝ) = 6000 * (h_eff : ℝ) * (u : ℝ) := by
    rw [hT_eq, hu_eq]; push_cast; ring
  have hT_ge_30000u : 30000 * (u : ℝ) ≤ (T : ℝ) := by
    have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
    calc 30000 * (u : ℝ) = 6000 * 5 * (u : ℝ) := by ring
      _ ≤ 6000 * (h_eff : ℝ) * (u : ℝ) := by gcongr
      _ = (T : ℝ) := hT_eq_6000.symm
  have hd_star_le_heff : (d_star : ℝ) ≤ (h_eff : ℝ) := by
    exact_mod_cast (hd_star_le.trans (hd_le_heff.trans (Nat.sub_le h_eff 2)))
  have hT_pos_n : 1 ≤ T := by
    rw [hT_eq]
    have : 1 ≤ u := by omega
    exact Nat.mul_pos (by norm_num) (pow_pos this 2)
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
  have hD₁_pos_n : 1 ≤ D₁ := by
    rw [hD₁_eq]
    exact hd_star1.trans (Nat.le_add_left d_star (K * R₁ + L * R₁))
  have hK1_n : 2 ≤ K := by
    rw [hK_eq]
    have hRu1 : 1 ≤ R₀ * u := Nat.mul_pos (by omega) (by omega)
    nlinarith only [hRu1]
  have hL1_n : 1 ≤ L := by
    rw [hL_eq]
    have hRu1 : 1 ≤ R₀ * u := Nat.mul_pos (by omega) (by omega)
    nlinarith only [hRu1]
  have h10000_db : 10000 * (d_star : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have h1 : 10000 * d_star * b ≤ 10000 * d * b := by gcongr
    exact_mod_cast h1.trans hR₀_lb
  have h10000_b : 10000 * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hd_star1
    calc 10000 * (b : ℝ) = 10000 * 1 * (b : ℝ) := by ring
      _ ≤ 10000 * (d_star : ℝ) * (b : ℝ) := by gcongr
      _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
  have hbT_le : (b : ℝ) * (T : ℝ) ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    calc (b : ℝ) * (T : ℝ) = (1 : ℝ) / 10000 * (10000 * (b : ℝ)) * (T : ℝ) := by ring
      _ ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
  have hdbT_le : (d_star : ℝ) * (b : ℝ) * (T : ℝ) ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    calc (d_star : ℝ) * (b : ℝ) * (T : ℝ)
        = (1 : ℝ) / 10000 * (10000 * (d_star : ℝ) * (b : ℝ)) * (T : ℝ) := by ring
      _ ≤ (1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
  have hR₀T_ge : (250000 : ℝ) * 5000 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
    have hT2 : (6 * 5000 ^ 2 : ℝ) ≤ (T : ℝ) := by
      rw [hT_eq]; push_cast
      have hu_r : (5000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge5000
      nlinarith only [hu_r]
    calc (250000 : ℝ) * 5000 ≤ (10000 : ℝ) * (6 * 5000 ^ 2) := by norm_num
      _ ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := mul_le_mul hR2 hT2 (by norm_num) (by positivity)
  have hD₁_ub : (D₁ : ℝ) ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    have hd_R : d_star ≤ R₀ ^ 2 * u := by
      have hdb1 : 1 ≤ d * b := Nat.mul_pos (hd_star1.trans hd_star_le) (by omega)
      have h1 : d ≤ 10000 * d * b := by
        calc d = d * 1 := (Nat.mul_one d).symm
          _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
          _ = 10000 * d * b := by ring
      have h2 : d_star ≤ R₀ ^ 2 := hd_star_le.trans (h1.trans hR₀_lb)
      calc d_star ≤ R₀ ^ 2 := h2
        _ = R₀ ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ R₀ ^ 2 * u := Nat.mul_le_mul_left _ (by omega)
    have hnat : D₁ ≤ 193 * R₀ ^ 2 * u := by
      have heq : D₁ = 192 * (R₀ ^ 2 * u) + d_star := by
        rw [hD₁_eq, hK_eq, hL_eq, hR₁_eq]; ring
      calc D₁ = 192 * (R₀ ^ 2 * u) + d_star := heq
        _ ≤ 192 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := by omega
        _ = 193 * R₀ ^ 2 * u := by ring
    exact_mod_cast hnat
  have hD₀_le_D₁ : D₀ ≤ D₁ := by
    rw [hD₀_eq, hD₁_eq, hR₁_eq]
    have : R₀ ≤ 16 * R₀ := by omega
    gcongr
  -- Bound `C_res1`
  have hLQs_pow : L_Qs ^ (2 * D₁) ≤ Real.exp ((1 : ℝ) / 6 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    calc L_Qs ^ (2 * D₁) ≤ (Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ))) ^ (2 * D₁) :=
          pow_le_pow_left₀ (by linarith only [hLQs_ge1]) hLQs_bd _
      _ = Real.exp ((2 * D₁ : ℕ) * ((5 : ℝ) / 2 * (h_eff : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((1 : ℝ) / 6 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc 2 * (D₁ : ℝ) * (5 / 2 * (h_eff : ℝ))
              = 5 * (D₁ : ℝ) * (h_eff : ℝ) := by ring
            _ ≤ 5 * (193 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
            _ = (965 : ℝ) / 6000 * (R₀ : ℝ) ^ 2 * (6000 * (h_eff : ℝ) * (u : ℝ)) := by ring
            _ = ((965 : ℝ) / 6000) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_6000]; ring
            _ ≤ ((1 : ℝ) / 6) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = (1 : ℝ) / 6 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have h4_pow : (4 : ℝ) ^ D₁ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h4e : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      have h2 := log_two_le_three_quarters
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ = (Real.exp (Real.log 2)) ^ 2 := by rw [Real.exp_log (by norm_num)]
        _ = Real.exp ((2 : ℕ) * Real.log 2) := (Real.exp_nat_mul _ 2).symm
        _ ≤ Real.exp (3 / 2 : ℝ) := Real.exp_le_exp.mpr (by push_cast; linarith only [h2])
    calc (4 : ℝ) ^ D₁ ≤ (Real.exp (3 / 2 : ℝ)) ^ D₁ := pow_le_pow_left₀ (by norm_num) h4e _
      _ = Real.exp ((D₁ : ℕ) * (3 / 2 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc (D₁ : ℝ) * (3 / 2) ≤ (193 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (3 / 2) := by gcongr
            _ = ((579 : ℝ) / 60000) * ((R₀ : ℝ) ^ 2 * (30000 * (u : ℝ))) := by ring
            _ ≤ ((1 : ℝ) / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_30000u (by positivity))
                  (by positivity) (by positivity)
            _ = (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have h2KR1 : (2 : ℝ) ^ ((K * R₁ + 2 * L * R₁) * (2 * d_star)) ≤
      Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp ((3 : ℝ) / 4) := by
      have h2 := log_two_le_three_quarters
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (3 / 4 : ℝ) := Real.exp_le_exp.mpr h2
    calc (2 : ℝ) ^ ((K * R₁ + 2 * L * R₁) * (2 * d_star))
        ≤ (Real.exp (3 / 4 : ℝ)) ^ ((K * R₁ + 2 * L * R₁) * (2 * d_star)) :=
          pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (((K * R₁ + 2 * L * R₁) * (2 * d_star) : ℕ) * (3 / 4 : ℝ)) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hKR_eq : K * R₁ + 2 * L * R₁ = 288 * R₀ ^ 2 * u := by
            rw [hK_eq, hL_eq, hR₁_eq]; ring
          rw [hKR_eq]; push_cast
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc 288 * (R₀ : ℝ) ^ 2 * (u : ℝ) * (2 * (d_star : ℝ)) * (3 / 4)
              ≤ 288 * (R₀ : ℝ) ^ 2 * (u : ℝ) * (2 * (h_eff : ℝ)) * (3 / 4) := by gcongr
            _ = (432 : ℝ) / 6000 * ((R₀ : ℝ) ^ 2 * (6000 * (h_eff : ℝ) * (u : ℝ))) := by ring
            _ = (432 : ℝ) / 6000 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← hT_eq_6000]
            _ ≤ (2 : ℝ) / 25 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = (2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hKL_pow_2d : ((K : ℝ) + 2 * (L : ℝ)) ^ (T * (2 * d_star)) ≤
      Real.exp ((1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    calc ((K : ℝ) + 2 * (L : ℝ)) ^ (T * (2 * d_star))
        ≤ (Real.exp (5 * (b : ℝ))) ^ (T * (2 * d_star)) :=
          pow_le_pow_left₀ (by positivity) hKL_exp _
      _ = Real.exp ((T * (2 * d_star) : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          calc (T : ℝ) * (2 * (d_star : ℝ)) * (5 * (b : ℝ))
              = 10 * ((d_star : ℝ) * (b : ℝ) * (T : ℝ)) := by ring
            _ ≤ 10 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
            _ = (1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hpoly_D₁ : ((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ≤
      Real.exp (20 * (b : ℝ)) := by
    have hD1_u : (D₁ : ℝ) + 1 ≤ 194 * (u : ℝ) ^ 3 := by
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
      have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
      calc (D₁ : ℝ) + 1 ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 1 := by linarith only [hD₁_ub]
        _ ≤ 193 * (u : ℝ) ^ 2 * (u : ℝ) + (u : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hu1
        _ = 194 * (u : ℝ) ^ 3 := by ring
    have hKLd_u : (K : ℝ) * (L : ℝ) * (d_star : ℝ) ≤ 36 * (u : ℝ) ^ 5 := by
      have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
      have hdu : (d_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_star_le.trans (by omega))
      calc (K : ℝ) * (L : ℝ) * (d_star : ℝ)
          = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d_star : ℝ) := by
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
      calc (u : ℝ) ^ 8 ≤ (Real.exp (2 * (b : ℝ))) ^ 8 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 8
        _ = Real.exp ((8 : ℕ) * (2 * (b : ℝ))) := (Real.exp_nat_mul _ 8).symm
        _ = Real.exp (16 * (b : ℝ)) := by ring_nf
    calc ((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))
        ≤ (194 * (u : ℝ) ^ 3) * (36 * (u : ℝ) ^ 5) :=
          mul_le_mul hD1_u hKLd_u (by positivity) (by positivity)
      _ = (194 * 36) * (u : ℝ) ^ 8 := by ring
      _ ≤ Real.exp (4 * (b : ℝ)) * Real.exp (16 * (b : ℝ)) :=
          mul_le_mul h7000 hu8 (by positivity) (by positivity)
      _ = Real.exp (20 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hpoly_2d : (((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) ^ (2 * d_star) ≤
      Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    calc (((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) ^ (2 * d_star)
        ≤ (Real.exp (20 * (b : ℝ))) ^ (2 * d_star) :=
          pow_le_pow_left₀ (by positivity) hpoly_D₁ _
      _ = Real.exp ((2 * d_star : ℕ) * (20 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
          calc 2 * (d_star : ℝ) * (20 * (b : ℝ))
              = (40 : ℝ) / 10000 * (10000 * (d_star : ℝ) * (b : ℝ)) * 1 := by ring
            _ ≤ (40 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
            _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hCres1_bd : C_res1 ≤ Real.exp ((9 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hpre_small : 2 * ((D₁ : ℝ) + 1) ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hprod : 2 * ((D₁ : ℝ) + 1) ≤ ((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) := by
        have h2KL : (2 : ℝ) ≤ ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) := by
          exact_mod_cast (calc 2 ≤ K * 1 * 1 := by omega
            _ ≤ K * L * d_star := by gcongr)
        calc 2 * ((D₁ : ℝ) + 1) = ((D₁ : ℝ) + 1) * 2 := by ring
          _ ≤ ((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) := by gcongr
      calc 2 * ((D₁ : ℝ) + 1) ≤ Real.exp (20 * (b : ℝ)) := hprod.trans hpoly_D₁
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            calc 20 * (b : ℝ) = (20 : ℝ) / 10000 * (10000 * (b : ℝ)) * 1 := by ring
              _ ≤ (20 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
              _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    have hCP_pow_eq : (((D₁ : ℝ) + 1) * C_P1) ^ (2 * d_star) =
        (((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) ^ (2 * d_star) *
        ((K : ℝ) + 2 * (L : ℝ)) ^ (T * (2 * d_star)) *
        (2 : ℝ) ^ ((K * R₁ + 2 * L * R₁) * (2 * d_star)) *
        (B_pigeon : ℝ) ^ (2 * d_star) := by
      have hbase_eq : ((D₁ : ℝ) + 1) * C_P1 =
          (((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) *
          ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ) := by
        dsimp only [C_P1]; ring
      rw [hbase_eq, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc C_res1
        = (2 * ((D₁ : ℝ) + 1)) * (4 : ℝ) ^ D₁ * L_Qs ^ (2 * D₁) *
            ((((D₁ : ℝ) + 1) * C_P1) ^ (2 * d_star)) := by dsimp only [C_res1]
      _ = (2 * ((D₁ : ℝ) + 1)) * (4 : ℝ) ^ D₁ * L_Qs ^ (2 * D₁) *
            ((((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) ^ (2 * d_star) *
              ((K : ℝ) + 2 * (L : ℝ)) ^ (T * (2 * d_star)) *
              (2 : ℝ) ^ ((K * R₁ + 2 * L * R₁) * (2 * d_star)) *
              (B_pigeon : ℝ) ^ (2 * d_star)) := by rw [hCP_pow_eq]
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 6 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            (Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((1 : ℝ) / 1000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ))) := by gcongr
      _ = Real.exp (((1 : ℝ) / 100 + 1 / 100 + 1 / 6 + 1 / 100 + 1 / 1000 + 2 / 25 + 2 / 25) *
            (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((9 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc ((1 : ℝ) / 100 + 1 / 100 + 1 / 6 + 1 / 100 + 1 / 1000 + 2 / 25 + 2 / 25) *
                (R₀ : ℝ) ^ 2 * (T : ℝ)
              = ((1 : ℝ) / 100 + 1 / 100 + 1 / 6 + 1 / 100 + 1 / 1000 + 2 / 25 + 2 / 25) *
                  ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
            _ ≤ ((9 : ℝ) / 25) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have h2T_Tfac : (2 : ℝ) ^ T * (T.factorial : ℝ) ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hT_fac : (T.factorial : ℝ) ≤ (T : ℝ) ^ T := by
      exact_mod_cast factorial_le_pow_self T
    have h2T : (2 : ℝ) ^ T * (T : ℝ) ^ T ≤ (Real.exp (6 * (b : ℝ))) ^ T := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ T
      have h2b : (2 : ℝ) ≤ Real.exp (b : ℝ) := by
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        have := Real.add_one_le_exp (b : ℝ)
        linarith only [hb15, this]
      calc (2 : ℝ) * (T : ℝ) ≤ Real.exp (b : ℝ) * Real.exp (5 * (b : ℝ)) :=
            mul_le_mul h2b hT_exp (by positivity) (by positivity)
        _ = Real.exp (6 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have h6T : (Real.exp (6 * (b : ℝ))) ^ T ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      calc (T : ℝ) * (6 * (b : ℝ)) = 6 * ((b : ℝ) * (T : ℝ)) := by ring
        _ ≤ 6 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
        _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
            calc 6 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ))
                = (6 / 10000 : ℝ) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
              _ ≤ ((1 : ℝ) / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hT_fac (by positivity)).trans (h2T.trans h6T)
  have hM1_pre : 2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star) ≤
      Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hKLd4 : 2 * ((K * L * d_star : ℕ) : ℝ) * (4 : ℝ) ^ d_star ≤
        Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h4_le : (4 : ℝ) ^ d_star ≤ Real.exp (2 * (d_star : ℝ)) := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (4 : ℝ) ≤ ((27 : ℝ) / 10) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27 2
            _ = Real.exp ((2 : ℕ) * 1) := (Real.exp_nat_mul 1 2).symm
            _ = Real.exp 2 := by norm_num
        calc (4 : ℝ) ^ d_star ≤ (Real.exp 2) ^ d_star := pow_le_pow_left₀ (by norm_num) h4e _
          _ = Real.exp ((d_star : ℕ) * 2) := (Real.exp_nat_mul 2 _).symm
          _ = Real.exp (2 * (d_star : ℝ)) := by ring_nf
      have hKLd_le : 2 * ((K * L * d_star : ℕ) : ℝ) ≤ Real.exp (20 * (b : ℝ)) := by
        have h1 : 2 * ((K * L * d_star : ℕ) : ℝ) ≤
            ((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) := by
          have hD1 : (2 : ℝ) ≤ (D₁ : ℝ) + 1 := by
            have : 1 ≤ D₁ := by rw [hD₁_eq]; omega
            exact_mod_cast (by omega : 2 ≤ D₁ + 1)
          have hprod : 2 * ((K * L * d_star : ℕ) : ℝ) = ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) * 2 := by
            push_cast; ring
          rw [hprod]
          calc ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) * 2
              ≤ ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) * ((D₁ : ℝ) + 1) := by gcongr
            _ = _ := by ring
        exact h1.trans hpoly_D₁
      calc 2 * ((K * L * d_star : ℕ) : ℝ) * (4 : ℝ) ^ d_star
          ≤ Real.exp (20 * (b : ℝ)) * Real.exp (2 * (d_star : ℝ)) :=
            mul_le_mul hKLd_le h4_le (by positivity) (by positivity)
        _ = Real.exp (20 * (b : ℝ) + 2 * (d_star : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            have hd_R : 2 * (d_star : ℝ) ≤ 2 * (R₀ : ℝ) ^ 2 / 10000 := by
              have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
              have h2 : 10000 * (d_star : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
                calc 10000 * (d_star : ℝ) = 10000 * (d_star : ℝ) * 1 := by ring
                  _ ≤ 10000 * (d_star : ℝ) * (b : ℝ) := by gcongr
                  _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
              linarith only [h2]
            have hb_R : 20 * (b : ℝ) ≤ 20 * (R₀ : ℝ) ^ 2 / 10000 := by linarith only [h10000_b]
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 := by positivity
            calc 20 * (b : ℝ) + 2 * (d_star : ℝ)
                ≤ 22 * ((R₀ : ℝ) ^ 2 / 10000) * 1 := by linarith only [hd_R, hb_R]
              _ ≤ 22 * ((R₀ : ℝ) ^ 2 / 10000) * (T : ℝ) := by gcongr
              _ ≤ (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
                  have hnn2 : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
                  calc 22 * ((R₀ : ℝ) ^ 2 / 10000) * (T : ℝ)
                      = (22 / 10000 : ℝ) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
                    _ ≤ ((1 : ℝ) / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                        mul_le_mul_of_nonneg_right (by norm_num) hnn2
                    _ = _ := by ring
    calc 2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star)
        = (2 * ((K * L * d_star : ℕ) : ℝ) * (4 : ℝ) ^ d_star) * (B_pigeon : ℝ) := by ring
      _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul hKLd4 hB_exp1 (by positivity) (by positivity)
      _ = Real.exp (((1 : ℝ) / 100 + 1 / 30) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc ((1 : ℝ) / 100 + 1 / 30) * (R₀ : ℝ) ^ 2 * (T : ℝ)
              = ((1 : ℝ) / 100 + 1 / 30) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
            _ ≤ ((1 : ℝ) / 20) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hM1_exp : Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))) ≤
      Real.exp ((3 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := by
      rw [hK_eq, hL_eq]; push_cast; ring
    have hlog := log_two_le_three_quarters
    have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    calc ((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))
        ≤ (18 * (R₀ : ℝ) * (u : ℝ)) * (3 / 4) * (245 * (R₀ : ℝ)) := by
          rw [h1]; gcongr
      _ = (33075 : ℝ) / 10 / 30000 * ((R₀ : ℝ) ^ 2 * (30000 * (u : ℝ))) := by ring
      _ ≤ (3 : ℝ) / 25 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_30000u (by positivity))
            (by positivity) (by positivity)
      _ = (3 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hhalf_pow : (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) ≤
      Real.exp (-(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    calc (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)
        = (Real.exp (-Real.log 2)) ^ (R₀ ^ 2 * T) := by rw [h12]
      _ = Real.exp ((R₀ ^ 2 * T : ℕ) * (-Real.log 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h9 := nine_thirteenths_lt_log_two
          push_cast
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc (R₀ : ℝ) ^ 2 * (T : ℝ) * (-Real.log 2)
              ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (-(9 : ℝ) / 13) :=
                mul_le_mul_of_nonneg_left (by linarith only [h9]) hnn
            _ = -(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
  have hpart1 : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
      (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
        Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
      (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) < 1 / 2 := by
    calc C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
          (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
            Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
          (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)
        = C_res1 * ((2 : ℝ) ^ T * (T.factorial : ℝ)) *
            (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star)) *
            Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))) *
            (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) := by ring
      _ ≤ Real.exp ((9 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((3 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp (-(9 : ℝ) / 13 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
      _ = Real.exp (((9 : ℝ) / 25 + 1 / 100 + 1 / 20 + 3 / 25 - 9 / 13) *
            ((R₀ : ℝ) ^ 2 * (T : ℝ))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.mpr ?_
          calc ((9 : ℝ) / 25 + 1 / 100 + 1 / 20 + 3 / 25 - 9 / 13) * ((R₀ : ℝ) ^ 2 * (T : ℝ))
              ≤ (-(1 : ℝ) / 10) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ (-(1 : ℝ) / 10) * (250000 * 5000) := by linarith only [hR₀T_ge]
            _ ≤ -1 := by norm_num
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  -- Part 2 (error term in Case 1)
  have hCdvd0_bd : C_dvd0 ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hCP0_le : C_P0 ≤ C_P1 := by
      dsimp only [C_P0, C_P1]
      have h1 : K * R₀ + 2 * L * R₀ ≤ K * R₁ + 2 * L * R₁ := by
        rw [hR₁_eq]
        have hR : R₀ ≤ 16 * R₀ := by omega
        gcongr
      have h2base : (1 : ℝ) ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2base h1) (by positivity)) (by positivity)
    have h8D0 : (8 : ℝ) ^ D₀ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h8e : (8 : ℝ) ≤ Real.exp 3 := by
        have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        calc (8 : ℝ) ≤ ((27 : ℝ) / 10) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h27 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      calc (8 : ℝ) ^ D₀ ≤ (Real.exp 3) ^ D₀ := pow_le_pow_left₀ (by norm_num) h8e _
        _ = Real.exp ((D₀ : ℕ) * 3) := (Real.exp_nat_mul 3 _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hD₀_ub : (D₀ : ℝ) ≤ 13 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
              have hd_R : d_star ≤ R₀ ^ 2 * u := by
                have hdb1 : 1 ≤ d * b := Nat.mul_pos (hd_star1.trans hd_star_le) (by omega)
                have h1' : d ≤ 10000 * d * b := by
                  calc d = d * 1 := (Nat.mul_one d).symm
                    _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
                    _ = 10000 * d * b := by ring
                have h2' : d_star ≤ R₀ ^ 2 := hd_star_le.trans (h1'.trans hR₀_lb)
                calc d_star ≤ R₀ ^ 2 := h2'
                  _ = R₀ ^ 2 * 1 := (Nat.mul_one _).symm
                  _ ≤ R₀ ^ 2 * u := Nat.mul_le_mul_left _ (by omega)
              have h2 : D₀ = 12 * (R₀ ^ 2 * u) + d_star := by rw [hD₀_eq, hK_eq, hL_eq]; ring
              exact_mod_cast (calc D₀ = 12 * (R₀ ^ 2 * u) + d_star := h2
                _ ≤ 12 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := by omega
                _ = 13 * R₀ ^ 2 * u := by ring)
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
            calc (D₀ : ℝ) * 3 ≤ (13 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * 3 := by gcongr
              _ = ((39 : ℝ) / 30000) * ((R₀ : ℝ) ^ 2 * (30000 * (u : ℝ))) := by ring
              _ ≤ ((1 : ℝ) / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                  mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_30000u (by positivity))
                    (by positivity) (by positivity)
              _ = (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
    have hpre0 : 3 * ((D₀ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ≤
        Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hD0_le : (D₀ : ℝ) + 1 ≤ (D₁ : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hD₀_le_D₁ 1)
      have h1 : 3 * ((D₀ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ≤
          3 * (((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) ^ 2 := by
        have hKLd1 : (1 : ℝ) ≤ (K : ℝ) * (L : ℝ) * (d_star : ℝ) := by
          have h1 : 1 ≤ K * L * d_star := Nat.mul_pos (Nat.mul_pos (by omega) hL1_n) hd_star1
          exact_mod_cast h1
        calc 3 * ((D₀ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))
            ≤ 3 * ((D₁ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ^ 2 := by
              gcongr
              exact le_self_pow₀ hKLd1 (by norm_num)
          _ = 3 * (((D₁ : ℝ) + 1) * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) ^ 2 := by ring
      have h3e : (3 : ℝ) ≤ Real.exp (b : ℝ) := by
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        linarith only [hb15, Real.add_one_le_exp (b : ℝ)]
      calc 3 * ((D₀ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))
          ≤ Real.exp (b : ℝ) * (Real.exp (20 * (b : ℝ))) ^ 2 :=
            h1.trans (mul_le_mul h3e (pow_le_pow_left₀ (by positivity) hpoly_D₁ 2)
              (by positivity) (by positivity))
        _ = Real.exp (41 * (b : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            calc 41 * (b : ℝ) = (41 : ℝ) / 10000 * (10000 * (b : ℝ)) * 1 := by ring
              _ ≤ (41 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by gcongr
              _ ≤ (1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    have hCP0_fac : 3 * ((D₀ : ℝ) + 1) ^ 2 * C_P0 =
        (3 * ((D₀ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) *
          ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) * (B_pigeon : ℝ) := by
      dsimp only [C_P0]; ring
    have hKLT : ((K : ℝ) + 2 * (L : ℝ)) ^ T ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc ((K : ℝ) + 2 * (L : ℝ)) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T :=
            pow_le_pow_left₀ (by positivity) hKL_exp T
        _ = Real.exp ((T : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
            calc (T : ℝ) * (5 * (b : ℝ)) = 5 * ((b : ℝ) * (T : ℝ)) := by ring
              _ ≤ 5 * ((1 : ℝ) / 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
              _ = ((5 : ℝ) / 10000) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by ring
              _ ≤ ((1 : ℝ) / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = (1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
    have h2KR0 : (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) ≤ (Real.exp 1) ^ (K * R₀ + 2 * L * R₀) :=
            pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((K * R₀ + 2 * L * R₀ : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 _).symm
        _ ≤ Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : K * R₀ + 2 * L * R₀ = 18 * R₀ ^ 2 * u := by rw [hK_eq, hL_eq]; ring
            rw [h1]; push_cast
            calc 18 * (R₀ : ℝ) ^ 2 * (u : ℝ) * 1
                = (18 : ℝ) / 30000 * ((R₀ : ℝ) ^ 2 * (30000 * (u : ℝ))) := by ring
              _ ≤ (1 : ℝ) / 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                  mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hT_ge_30000u (by positivity))
                    (by positivity) (by positivity)
              _ = _ := by ring
    calc C_dvd0 = (3 * ((D₀ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) *
            ((K : ℝ) + 2 * (L : ℝ)) ^ T * (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) *
            (B_pigeon : ℝ) * (8 : ℝ) ^ D₀ := by dsimp only [C_dvd0, C_P0]; ring
      _ ≤ Real.exp ((1 : ℝ) / 20 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by gcongr
      _ = Real.exp (((1 : ℝ) / 20 + 1 / 100 + 1 / 100 + 1 / 30 + 1 / 100) *
            ((R₀ : ℝ) ^ 2 * (T : ℝ))) := by simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
          calc ((1 : ℝ) / 20 + 1 / 100 + 1 / 100 + 1 / 30 + 1 / 100) * ((R₀ : ℝ) ^ 2 * (T : ℝ))
              ≤ ((1 : ℝ) / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hgrid_err_bd : 2 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
      (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T) ≤
      Real.exp (20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    have hR0_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
    have hbase : 2 * (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ≤ Real.exp (6 * (b : ℝ)) := by
      have heq : 2 * (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) = 3528 * (R₀ : ℝ) ^ 2 := by
        field_simp [hR0_pos.ne']; ring
      rw [heq]
      have hRu : (R₀ : ℝ) ^ 2 ≤ Real.exp (4 * (b : ℝ)) := by
        have hRu1 : (R₀ : ℝ) ≤ Real.exp (2 * (b : ℝ)) :=
          (by exact_mod_cast hR₀_le_u : (R₀ : ℝ) ≤ (u : ℝ)).trans hu_exp
        calc (R₀ : ℝ) ^ 2 ≤ (Real.exp (2 * (b : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hRu1 2
          _ = Real.exp ((2 : ℕ) * (2 * (b : ℝ))) := (Real.exp_nat_mul _ 2).symm
          _ = Real.exp (4 * (b : ℝ)) := by ring_nf
      have h3528 : (3528 : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
        have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
        have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        calc (3528 : ℝ) ≤ ((27 : ℝ) / 10) ^ 9 := by norm_num
          _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h27 9
          _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (2 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb15])
      calc 3528 * (R₀ : ℝ) ^ 2 ≤ Real.exp (2 * (b : ℝ)) * Real.exp (4 * (b : ℝ)) :=
            mul_le_mul h3528 hRu (by positivity) (by positivity)
        _ = Real.exp (6 * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hR0sq_le : 2 * (R₀ ^ 2 : ℝ) ≤ Real.exp (6 * (b : ℝ)) := by
      have h1 : 2 * (R₀ ^ 2 : ℝ) ≤ 2 * (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) := by
        have heq : 2 * (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) = 3528 * (R₀ : ℝ) ^ 2 := by
          field_simp [hR0_pos.ne']; ring
        rw [heq]
        have hnn : 0 ≤ (R₀ : ℝ) ^ 2 := by positivity
        linarith only [hnn]
      exact h1.trans hbase
    have hpow : (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T) ≤
        (Real.exp (6 * (b : ℝ))) ^ ((R₀ ^ 2 + 2) * T) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase _
    calc 2 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
          (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)
        = (2 * (R₀ ^ 2 : ℝ)) * ((2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) := by ring
      _ ≤ Real.exp (6 * (b : ℝ)) * (Real.exp (6 * (b : ℝ))) ^ ((R₀ ^ 2 + 2) * T) :=
          mul_le_mul hR0sq_le hpow (by positivity) (by positivity)
      _ = Real.exp (6 * (b : ℝ) + ((R₀ ^ 2 + 2) * T : ℕ) * (6 * (b : ℝ))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp (20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
          have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          have hR2T : (R₀ : ℝ) ^ 2 + 2 ≤ 2 * (R₀ : ℝ) ^ 2 := by linarith only [hR2]
          have h6b : 6 * (b : ℝ) ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            have h1 : (6 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR2, hT1]
            calc 6 * (b : ℝ) ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := mul_le_mul_of_nonneg_right h1 hb_nn
              _ = 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
          calc 6 * (b : ℝ) + ((R₀ : ℝ) ^ 2 + 2) * (T : ℝ) * (6 * (b : ℝ))
              ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) +
                  (2 * (R₀ : ℝ) ^ 2) * (T : ℝ) * (6 * (b : ℝ)) := by gcongr
            _ = 13 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
            _ ≤ 20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
                linarith only [hnn]
  have hpart2 : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
      (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2 := by
    have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
    have hR0T_nn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
    have hRT_le_RTb : (R₀ : ℝ) ^ 2 * (T : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
      calc (R₀ : ℝ) ^ 2 * (T : ℝ) = ((R₀ : ℝ) ^ 2 * (T : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := by gcongr; linarith only [hb15]
    calc C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
          (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))
        = (C_res1 * ((2 : ℝ) ^ T * (T.factorial : ℝ))) * C_dvd0 *
            (2 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
              (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
      _ ≤ (Real.exp ((9 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
              Real.exp ((1 : ℝ) / 100 * (R₀ : ℝ) ^ 2 * (T : ℝ))) *
            Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
            Real.exp (20 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by gcongr
      _ = Real.exp (((9 : ℝ) / 25 + 1 / 100 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) +
            (-4980) * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.mpr ?_
          calc ((9 : ℝ) / 25 + 1 / 100 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) +
                (-4980) * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))
              ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) +
                  (-4980) * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
                have h1 : ((9 : ℝ) / 25 + 1 / 100 + 1 / 2) * ((R₀ : ℝ) ^ 2 * (T : ℝ)) ≤
                    1 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
                  (mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) / 25 + 1 / 100 + 1 / 2 ≤ 1)
                    hR0T_nn).trans (by simpa using hRT_le_RTb)
                linarith only [h1]
            _ = (-4979) * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
            _ ≤ (-4979) * ((250000 * 5000) * 1) := by
                have h1 : (250000 : ℝ) * 5000 * 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                  calc (250000 : ℝ) * 5000 * 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * 1 := by linarith only [hR₀T_ge]
                    _ ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by gcongr; linarith only [hb15]
                linarith only [h1]
            _ ≤ -1 := by norm_num
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  exact ⟨hpart1, hpart2⟩

set_option maxHeartbeats 800000 in
private theorem two_pow_sqrt2_case2_ineq
    (d d_star h_eff b R₀ R₁ u T K L D₁ B_pigeon : ℕ)
    (L_Qs : ℝ)
    (hd_star1 : 1 ≤ d_star) (hd_star_le : d_star ≤ d)
    (hh_eff_ge5 : 5 ≤ h_eff) (hb_ge15 : 15 ≤ b)
    (hd_le_heff : d ≤ h_eff - 2)
    (hR₀_ge100 : 100 ≤ R₀) (hR₀_le_u : R₀ ≤ u)
    (hR₀_lb : 10000 * d * b ≤ R₀ ^ 2)
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 1000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d_star)
    (hu_exp : (u : ℝ) ≤ Real.exp (2 * (b : ℝ)))
    (hKL_exp : (K : ℝ) + 2 * (L : ℝ) ≤ Real.exp (5 * (b : ℝ)))
    (hB_exp1 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hB_exp2 : (B_pigeon : ℝ) ^ (2 * d_star) ≤ Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hLQs_ge1 : 1 ≤ L_Qs) (hLQs_bd : L_Qs ≤ Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ))) :
    let B_Q : ℝ := 2 * ((d_star : ℝ) + 1) * (4 : ℝ) ^ d_star *
      L_Qs ^ (2 * d_star) * (((d_star : ℝ) + 1) * (B_pigeon : ℝ)) ^ (2 * d_star)
    let C_P1 : ℝ := (K : ℝ) * (L : ℝ) * (d_star : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
      (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ)
    let C_dvd1 : ℝ := 3 * ((D₁ : ℝ) + 1) ^ 2 * C_P1 * (8 : ℝ) ^ D₁
    let M_rad : ℝ := (u : ℝ) / 4
    let r_c2 : ℝ := 3 * (R₁ : ℝ)
    let M_R2 : ℝ := ((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
      Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (M_rad * r_c2))
    let F_pre : ℝ := B_Q * (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
      (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ)
    (F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) < 1 / 2) ∧
    (F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2) := by
  intro B_Q C_P1 C_dvd1 M_rad r_c2 M_R2 F_pre
  have hu_ge5000 : 5000 ≤ u := by rw [hu_eq]; omega
  have hu_r : (5000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge5000
  have hT_eq_6000 : (T : ℝ) = 6000 * (h_eff : ℝ) * (u : ℝ) := by
    rw [hT_eq, hu_eq]; push_cast; ring
  have hT_ge_30000u : 30000 * (u : ℝ) ≤ (T : ℝ) := by
    have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hh_eff_ge5
    calc 30000 * (u : ℝ) = 6000 * 5 * (u : ℝ) := by ring
      _ ≤ 6000 * (h_eff : ℝ) * (u : ℝ) := by gcongr
      _ = (T : ℝ) := hT_eq_6000.symm
  have hd_star_le_heff : (d_star : ℝ) ≤ (h_eff : ℝ) := by
    exact_mod_cast (hd_star_le.trans (hd_le_heff.trans (Nat.sub_le h_eff 2)))
  have hT_pos_n : 1 ≤ T := by
    rw [hT_eq]
    have : 1 ≤ u := by omega
    exact Nat.mul_pos (by norm_num) (pow_pos this 2)
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
  have hMrad_pos : 0 < M_rad - 1 := by dsimp only [M_rad]; linarith only [hu_r]
  have h10000_db : 10000 * (d_star : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have h1 : 10000 * d_star * b ≤ 10000 * d * b := by gcongr
    exact_mod_cast h1.trans hR₀_lb
  have h10000_b : 10000 * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hd_star1
    calc 10000 * (b : ℝ) = 10000 * 1 * (b : ℝ) := by ring
      _ ≤ 10000 * (d_star : ℝ) * (b : ℝ) := by gcongr
      _ ≤ (R₀ : ℝ) ^ 2 := h10000_db
  have hT_r_eq : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hT_eq]; push_cast; ring
  have hR0u_ge1 : (10000 : ℝ) * 5000 ^ 2 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
    have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
    have hu2 : (5000 : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hu_r 2
    exact mul_le_mul hR2 hu2 (by positivity) (by positivity)
  have hBQ_bd : B_Q ≤ Real.exp ((1 : ℝ) * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
    have hT_to_u2 : (R₀ : ℝ) ^ 2 * (T : ℝ) = 6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
      rw [hT_r_eq]; ring
    have h1 : 2 * ((d_star : ℝ) + 1) * (4 : ℝ) ^ d_star ≤
        Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      have hd1_exp : 2 * ((d_star : ℝ) + 1) ≤ Real.exp (2 * (d_star : ℝ) + 1) := by
        have h2d : 2 * (d_star + 1) ≤ 2 ^ (d_star + 2) := by
          refine Nat.le_induction (by norm_num) (fun k hk ih => ?_) d_star hd_star1
          have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
          calc 2 * ((k + 1) + 1) = 2 * (k + 1) + 2 := by ring
            _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := by omega
            _ = 2 ^ ((k + 1) + 2) := by ring
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * ((d_star : ℝ) + 1) ≤ (2 : ℝ) ^ (d_star + 2) := by exact_mod_cast h2d
          _ ≤ (Real.exp 1) ^ (d_star + 2) := pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp ((d_star + 2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 _).symm
          _ ≤ Real.exp (2 * (d_star : ℝ) + 1) := by
              refine Real.exp_le_exp.mpr ?_
              have hd1 : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hd_star1
              push_cast; linarith only [hd1]
      have h4_exp : (4 : ℝ) ^ d_star ≤ Real.exp (2 * (d_star : ℝ)) := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (4 : ℝ) ≤ ((27 : ℝ) / 10) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27 2
            _ = Real.exp ((2 : ℕ) * 1) := (Real.exp_nat_mul 1 2).symm
            _ = Real.exp 2 := by norm_num
        calc (4 : ℝ) ^ d_star ≤ (Real.exp 2) ^ d_star := pow_le_pow_left₀ (by norm_num) h4e _
          _ = Real.exp ((d_star : ℕ) * 2) := (Real.exp_nat_mul 2 _).symm
          _ = Real.exp (2 * (d_star : ℝ)) := by ring_nf
      calc 2 * ((d_star : ℝ) + 1) * (4 : ℝ) ^ d_star
          ≤ Real.exp (2 * (d_star : ℝ) + 1) * Real.exp (2 * (d_star : ℝ)) :=
            mul_le_mul hd1_exp h4_exp (by positivity) (by positivity)
        _ = Real.exp (4 * (d_star : ℝ) + 1) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hd_u : (d_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_star_le.trans (by omega))
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have h1u : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith only [hu_r]
            have hdu : (d_star : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith only [hd_u, hu_r]
            nlinarith only [hR2, h1u, hdu]
    have h2 : L_Qs ^ (2 * d_star) ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      calc L_Qs ^ (2 * d_star) ≤ (Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ))) ^ (2 * d_star) :=
            pow_le_pow_left₀ (by linarith only [hLQs_ge1]) hLQs_bd _
        _ = Real.exp ((2 * d_star : ℕ) * ((5 : ℝ) / 2 * (h_eff : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            push_cast
            have hh_u : 1000 * (h_eff : ℝ) = (u : ℝ) := by rw [hu_eq]; push_cast; ring
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
            calc 2 * (d_star : ℝ) * (5 / 2 * (h_eff : ℝ))
                = 5 * (d_star : ℝ) * (h_eff : ℝ) := by ring
              _ ≤ 5 * (h_eff : ℝ) * (h_eff : ℝ) := by gcongr
              _ = (5 : ℝ) / 1000000 * (1000 * (h_eff : ℝ)) ^ 2 := by ring
              _ = (5 : ℝ) / 1000000 * (u : ℝ) ^ 2 := by rw [hh_u]
              _ ≤ (1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
                  have h1 : (5 : ℝ) / 1000000 ≤ (1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 := by linarith only [hR2]
                  calc (5 : ℝ) / 1000000 * (u : ℝ) ^ 2
                      ≤ ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2) * (u : ℝ) ^ 2 :=
                        mul_le_mul_of_nonneg_right h1 (by positivity)
                    _ = _ := by ring
    have h3 : ((d_star : ℝ) + 1) ^ (2 * d_star) ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      have hd1_le : (d_star : ℝ) + 1 ≤ Real.exp (d_star : ℝ) := Real.add_one_le_exp _
      calc ((d_star : ℝ) + 1) ^ (2 * d_star) ≤ (Real.exp (d_star : ℝ)) ^ (2 * d_star) :=
            pow_le_pow_left₀ (by positivity) hd1_le _
        _ = Real.exp ((2 * d_star : ℕ) * (d_star : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            push_cast
            have hdu : (d_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_star_le.trans (by omega))
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have hdsq : (d_star : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hdu 2
            calc 2 * (d_star : ℝ) * (d_star : ℝ) = 2 * (d_star : ℝ) ^ 2 := by ring
              _ ≤ 2 * (u : ℝ) ^ 2 := by gcongr
              _ ≤ ((1 : ℝ) / 10 * (R₀ : ℝ) ^ 2) * (u : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith only [hR2]) (by positivity)
              _ = _ := by ring
    have h4 : (B_pigeon : ℝ) ^ (2 * d_star) ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      refine hB_exp2.trans (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc (2 / 25 : ℝ), hT_to_u2]
      have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
      calc (2 : ℝ) / 25 * (6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)
          = (12 : ℝ) / 25 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by ring
        _ ≤ (1 : ℝ) / 2 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = _ := by ring
    calc B_Q = (2 * ((d_star : ℝ) + 1) * (4 : ℝ) ^ d_star) * L_Qs ^ (2 * d_star) *
            ((d_star : ℝ) + 1) ^ (2 * d_star) * (B_pigeon : ℝ) ^ (2 * d_star) := by
          dsimp only [B_Q]; rw [mul_pow]; ring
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
              ≤ 1 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = _ := by ring
  have hMR2_bd : M_R2 ≤ Real.exp (163 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
    have hT_to_u2 : (R₀ : ℝ) ^ 2 * (T : ℝ) = 6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
      rw [hT_r_eq]; ring
    have hKLd_le : ((K * L * d_star : ℕ) : ℝ) * (4 : ℝ) ^ d_star ≤
        Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      have hKLd : ((K * L * d_star : ℕ) : ℝ) ≤ 36 * (u : ℝ) ^ 5 := by
        have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
        have hdu : (d_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_star_le.trans (by omega))
        calc ((K * L * d_star : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d_star : ℝ) := by
              rw [hK_eq, hL_eq]; push_cast; ring
          _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 * (u : ℝ) := by gcongr
          _ = 36 * (u : ℝ) ^ 5 := by ring
      have hKLd_exp : ((K * L * d_star : ℕ) : ℝ) ≤ Real.exp (5 + 5 * (u : ℝ)) := by
        have h36 : (36 : ℝ) ≤ Real.exp 5 := by
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (36 : ℝ) ≤ ((27 : ℝ) / 10) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
            _ = Real.exp ((5 : ℕ) * 1) := (Real.exp_nat_mul 1 5).symm
            _ = Real.exp 5 := by norm_num
        have hu5 : (u : ℝ) ^ 5 ≤ (Real.exp (u : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [Real.add_one_le_exp (u : ℝ)]) 5
        have heq : (Real.exp (u : ℝ)) ^ 5 = Real.exp (5 * (u : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        exact hKLd.trans ((mul_le_mul h36 (hu5.trans_eq heq) (by positivity) (by positivity)).trans_eq
          (Real.exp_add 5 (5 * (u : ℝ))).symm)
      have h4_exp : (4 : ℝ) ^ d_star ≤ Real.exp (2 * (d_star : ℝ)) := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (4 : ℝ) ≤ ((27 : ℝ) / 10) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27 2
            _ = Real.exp ((2 : ℕ) * 1) := (Real.exp_nat_mul 1 2).symm
            _ = Real.exp 2 := by norm_num
        calc (4 : ℝ) ^ d_star ≤ (Real.exp 2) ^ d_star := pow_le_pow_left₀ (by norm_num) h4e _
          _ = Real.exp ((d_star : ℕ) * 2) := (Real.exp_nat_mul 2 _).symm
          _ = Real.exp (2 * (d_star : ℝ)) := by ring_nf
      calc ((K * L * d_star : ℕ) : ℝ) * (4 : ℝ) ^ d_star
          ≤ Real.exp (5 + 5 * (u : ℝ)) * Real.exp (2 * (d_star : ℝ)) :=
            mul_le_mul hKLd_exp h4_exp (by positivity) (by positivity)
        _ = Real.exp (5 + 5 * (u : ℝ) + 2 * (d_star : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hdu : (d_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_star_le.trans (by omega))
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have hu2 : (5000 : ℝ) ≤ (u : ℝ) := hu_r
            have h1 : 5 + 5 * (u : ℝ) + 2 * (d_star : ℝ) ≤ 8 * (u : ℝ) := by linarith only [hdu, hu2]
            have h2 : 8 * (u : ℝ) ≤ (1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
              have h3 : (8 : ℝ) ≤ (1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by nlinarith only [hR2, hu2]
              calc 8 * (u : ℝ) ≤ ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (u : ℝ) :=
                    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
                _ = _ := by ring
            exact h1.trans h2
    have hB_u2 : (B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      refine hB_exp1.trans (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc (1 / 30 : ℝ), hT_to_u2]
      have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by positivity
      calc (1 : ℝ) / 30 * (6 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)
          = (1 : ℝ) / 5 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by ring
        _ ≤ (1 : ℝ) / 2 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = _ := by ring
    have hexp_162 : Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (M_rad * r_c2)) ≤
        Real.exp (162 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := by
        rw [hK_eq, hL_eq]; push_cast; ring
      have h2 : M_rad * r_c2 = 12 * (R₀ : ℝ) * (u : ℝ) := by
        dsimp only [M_rad, r_c2]; rw [hR₁_eq]; push_cast; ring
      rw [h1, h2]
      have hlog := log_two_le_three_quarters
      calc 18 * (R₀ : ℝ) * (u : ℝ) * Real.log 2 * (12 * (R₀ : ℝ) * (u : ℝ))
          ≤ 18 * (R₀ : ℝ) * (u : ℝ) * (3 / 4) * (12 * (R₀ : ℝ) * (u : ℝ)) := by gcongr
        _ = 162 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by ring
    calc M_R2 = (((K * L * d_star : ℕ) : ℝ) * (4 : ℝ) ^ d_star) * (B_pigeon : ℝ) *
            Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (M_rad * r_c2)) := by
          dsimp only [M_R2]; ring
      _ ≤ Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp ((1 : ℝ) / 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
            Real.exp (162 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by gcongr
      _ = Real.exp (163 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
          simp only [← Real.exp_add]; ring_nf
  -- Combine `F_pre / B_Q` and `(2 / (M_rad - 1)) ^ (R₁^2 * T)` in terms of powers of `u`
  have hu_pow_part : (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
      (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) *
      (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) ≤
      Real.exp (-5024 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by
    have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
    have h3KL_u : 3 * ((K : ℝ) + (L : ℝ)) / Real.log 2 ≤ (u : ℝ) ^ 3 := by
      have h1 : 3 * ((K : ℝ) + (L : ℝ)) / Real.log 2 ≤ 72 * (u : ℝ) ^ 2 := by
        have hKL_eq : (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by
          rw [hK_eq, hL_eq]; push_cast; ring
        have hlog := half_lt_log_two
        rw [hKL_eq]
        calc 3 * (12 * (R₀ : ℝ) * (u : ℝ)) / Real.log 2
            ≤ 3 * (12 * (u : ℝ) * (u : ℝ)) / (1 / 2) :=
              div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith only [hlog])
          _ = 72 * (u : ℝ) ^ 2 := by ring
      calc 3 * ((K : ℝ) + (L : ℝ)) / Real.log 2 ≤ 72 * (u : ℝ) ^ 2 := h1
        _ ≤ (u : ℝ) * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hu_r]) (by positivity)
        _ = (u : ℝ) ^ 3 := by ring
    have h2Om_u : 2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2) ≤ (u : ℝ) ^ 3 := by
      have h1 : 2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2) ≤ 36 * (u : ℝ) ^ 2 := by
        have hKL_eq : (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := by
          rw [hK_eq, hL_eq]; push_cast; ring
        have hlog := log_two_le_one
        rw [hKL_eq]
        calc 2 * ((18 * (R₀ : ℝ) * (u : ℝ)) * Real.log 2)
            ≤ 2 * ((18 * (u : ℝ) * (u : ℝ)) * 1) := by gcongr
          _ = 36 * (u : ℝ) ^ 2 := by ring
      calc 2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2) ≤ 36 * (u : ℝ) ^ 2 := h1
        _ ≤ (u : ℝ) * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hu_r]) (by positivity)
        _ = (u : ℝ) ^ 3 := by ring
    have hKL_u5 : (K * L : ℝ) ≤ (u : ℝ) ^ 5 := by
      have h1 : (K * L : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
        rw [hK_eq, hL_eq]; push_cast; ring
      calc (K * L : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := h1
        _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 := by gcongr
        _ ≤ (u : ℝ) * (u : ℝ) ^ 4 := by
            have : (36 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
            calc 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 = 36 * (u : ℝ) ^ 4 := by ring
              _ ≤ (u : ℝ) * (u : ℝ) ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (u : ℝ) ^ 5 := by ring
    have hKL_fac_u : ((K * L).factorial : ℝ) ≤ ((u : ℝ) ^ 5) ^ (K * L) := by
      have h1 : ((K * L).factorial : ℝ) ≤ ((K * L : ℕ) : ℝ) ^ (K * L) := by
        exact_mod_cast factorial_le_pow_self (K * L)
      refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ (K * L))
      simpa using hKL_u5
    have hnum_u : (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
        (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) ≤
        (u : ℝ) ^ (396 * R₀ ^ 2 * u ^ 2) := by
      have hKL_nat : K * L = 36 * R₀ ^ 2 * u ^ 2 := by rw [hK_eq, hL_eq]; ring
      have hpow_396 : ((u : ℝ) ^ 11) ^ (K * L) = (u : ℝ) ^ (396 * R₀ ^ 2 * u ^ 2) := by
        rw [← pow_mul, hKL_nat]; ring_nf
      calc (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
            (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ)
          ≤ ((u : ℝ) ^ 3) ^ (K * L) * ((u : ℝ) ^ 3) ^ (K * L) * ((u : ℝ) ^ 5) ^ (K * L) := by
            have hnn1 : 0 ≤ 3 * ((K : ℝ) + (L : ℝ)) / Real.log 2 := div_nonneg (by positivity) hlog_pos.le
            have hnn2 : 0 ≤ 2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2) :=
              mul_nonneg (by norm_num) (mul_nonneg (by positivity) hlog_pos.le)
            gcongr
        _ = ((u : ℝ) ^ 11) ^ (K * L) := by
            rw [← mul_pow, ← mul_pow, show (u : ℝ) ^ 3 * (u : ℝ) ^ 3 * (u : ℝ) ^ 5 = (u : ℝ) ^ 11 by ring]
        _ = (u : ℝ) ^ (396 * R₀ ^ 2 * u ^ 2) := hpow_396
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
          ≤ (9 / (u : ℝ)) ^ (1536 * R₀ ^ 2 * u ^ 2) := by
            rw [hR1T]; exact pow_le_pow_left₀ hM_nn hMrad_sub _
        _ = (9 : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) / (u : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) := by
            rw [div_pow]
        _ ≤ (u : ℝ) ^ (512 * R₀ ^ 2 * u ^ 2) / (u : ℝ) ^ (1536 * R₀ ^ 2 * u ^ 2) := by
            gcongr
        _ = (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) := by
            rw [show 1536 * R₀ ^ 2 * u ^ 2 = 512 * R₀ ^ 2 * u ^ 2 + 1024 * (R₀ ^ 2 * u ^ 2) by ring,
              pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hu_ne), zpow_neg, zpow_natCast]
    have hu_exp8 : Real.exp 8 ≤ (u : ℝ) := by
      have he : Real.exp 1 ≤ (272 : ℝ) / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      calc Real.exp 8 = Real.exp ((8 : ℕ) * 1) := by norm_num
        _ = (Real.exp 1) ^ 8 := Real.exp_nat_mul 1 8
        _ ≤ ((272 : ℝ) / 100) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le he 8
        _ ≤ 5000 := by norm_num
        _ ≤ (u : ℝ) := hu_r
    have hcomb_u : (u : ℝ) ^ (396 * R₀ ^ 2 * u ^ 2) *
        (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) =
        ((u : ℝ)⁻¹) ^ (628 * R₀ ^ 2 * u ^ 2) := by
      have hu_ne : (u : ℝ) ≠ 0 := by linarith only [hu_r]
      rw [← zpow_natCast (u : ℝ), ← zpow_add₀ hu_ne]
      have hz : ((396 * R₀ ^ 2 * u ^ 2 : ℕ) : ℤ) + -((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ) =
          -((628 * R₀ ^ 2 * u ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hz, zpow_neg, zpow_natCast, ← inv_pow]
    calc (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
          (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) *
          (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)
        ≤ (u : ℝ) ^ (396 * R₀ ^ 2 * u ^ 2) *
            (u : ℝ) ^ (-((1024 * (R₀ ^ 2 * u ^ 2) : ℕ) : ℤ)) :=
          mul_le_mul hnum_u hden_u (by positivity) (by positivity)
      _ = ((u : ℝ)⁻¹) ^ (628 * R₀ ^ 2 * u ^ 2) := hcomb_u
      _ ≤ (Real.exp (-8)) ^ (628 * R₀ ^ 2 * u ^ 2) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos 8) hu_exp8
      _ = Real.exp ((628 * R₀ ^ 2 * u ^ 2 : ℕ) * (-8 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-5024 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) := by push_cast; ring_nf
  have hpart1 : F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) < 1 / 2 := by
    have hnn_log : 0 ≤ (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
        (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) *
        (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (div_nonneg (by positivity) hlog_pos.le) _)
        (pow_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hlog_pos.le)) _))
        (by positivity)) (pow_nonneg (div_nonneg (by norm_num) hMrad_pos.le) _)
    calc F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T))
        = B_Q * M_R2 *
            ((3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
              (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) *
              ((K * L).factorial : ℝ) * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) := by
          dsimp only [F_pre]; ring
      _ ≤ (Real.exp ((1 : ℝ) * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) *
              Real.exp (163 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)) *
            Real.exp (-5024 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul hBQ_bd hMR2_bd (by positivity) (by positivity))
            hu_pow_part hnn_log (by positivity)
      _ = Real.exp (-4860 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.mpr ?_
          linarith only [hR0u_ge1]
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  -- Part 2 (error term in Case 2)
  have hpart2 : F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
      ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2 := by
    have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hR₀_le_u
    have hF_le : F_pre ≤ Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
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
      have h3KL_u : 3 * ((K : ℝ) + (L : ℝ)) / Real.log 2 ≤ (u : ℝ) ^ 3 := by
        have hKL_eq : (K : ℝ) + (L : ℝ) = 12 * (R₀ : ℝ) * (u : ℝ) := by
          rw [hK_eq, hL_eq]; push_cast; ring
        have hlog := half_lt_log_two
        rw [hKL_eq]
        have hnum : 3 * (12 * (R₀ : ℝ) * (u : ℝ)) ≤ 3 * (12 * (u : ℝ) * (u : ℝ)) := by gcongr
        have hdiv : 3 * (12 * (R₀ : ℝ) * (u : ℝ)) / Real.log 2 ≤
            3 * (12 * (u : ℝ) * (u : ℝ)) / ((1 : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) (by linarith only [hlog])
        have h1 : 3 * (12 * (R₀ : ℝ) * (u : ℝ)) / Real.log 2 ≤ 72 * (u : ℝ) ^ 2 :=
          hdiv.trans_eq (by ring)
        exact h1.trans (by
          have : (72 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
          calc 72 * (u : ℝ) ^ 2 ≤ (u : ℝ) * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (u : ℝ) ^ 3 := by ring)
      have h2Om_u : 2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2) ≤ (u : ℝ) ^ 3 := by
        have hKL_eq : (K : ℝ) + 2 * (L : ℝ) = 18 * (R₀ : ℝ) * (u : ℝ) := by
          rw [hK_eq, hL_eq]; push_cast; ring
        have hlog := log_two_le_one
        rw [hKL_eq]
        have h1 : 2 * (18 * (R₀ : ℝ) * (u : ℝ) * Real.log 2) ≤ 36 * (u : ℝ) ^ 2 := by
          have hru : 18 * (R₀ : ℝ) * (u : ℝ) ≤ 18 * (u : ℝ) * (u : ℝ) := by gcongr
          calc 2 * (18 * (R₀ : ℝ) * (u : ℝ) * Real.log 2)
              ≤ 2 * (18 * (u : ℝ) * (u : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hru hlog hlog_pos.le (by positivity)) (by norm_num)
            _ = 36 * (u : ℝ) ^ 2 := by ring
        exact h1.trans (by
          have : (36 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
          calc 36 * (u : ℝ) ^ 2 ≤ (u : ℝ) * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (u : ℝ) ^ 3 := by ring)
      have hu11 : ((u : ℝ) ^ 11) ^ (K * L) ≤ Real.exp (140 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have h1 : ((u : ℝ) ^ 11) ^ (K * L) ≤ Real.exp ((22 * (b : ℝ)) * ((K * L : ℕ) : ℝ)) := by
          have hu11_exp : (u : ℝ) ^ 11 ≤ Real.exp (22 * (b : ℝ)) := by
            calc (u : ℝ) ^ 11 ≤ (Real.exp (2 * (b : ℝ))) ^ 11 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 11
              _ = Real.exp ((11 : ℕ) * (2 * (b : ℝ))) := (Real.exp_nat_mul _ 11).symm
              _ = Real.exp (22 * (b : ℝ)) := by ring_nf
          calc ((u : ℝ) ^ 11) ^ (K * L) ≤ (Real.exp (22 * (b : ℝ))) ^ (K * L) :=
                pow_le_pow_left₀ (by positivity) hu11_exp _
            _ = Real.exp (((K * L : ℕ) : ℝ) * (22 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp ((22 * (b : ℝ)) * ((K * L : ℕ) : ℝ)) := by ring_nf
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
      calc F_pre = B_Q * ((3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
              (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) *
              ((K * L).factorial : ℝ)) := by dsimp only [F_pre]; ring
        _ ≤ B_Q * (((u : ℝ) ^ 3) ^ (K * L) * ((u : ℝ) ^ 3) ^ (K * L) * ((u : ℝ) ^ 5) ^ (K * L)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul
                (mul_le_mul (pow_le_pow_left₀ (by positivity) h3KL_u _)
                  (pow_le_pow_left₀ (by positivity) h2Om_u _) (by positivity) (by positivity))
                hKL_fac_u (by positivity) (by positivity))
              hBQ_nn
        _ = B_Q * ((u : ℝ) ^ 11) ^ (K * L) := by
            rw [← mul_pow, ← mul_pow, show (u : ℝ) ^ 3 * (u : ℝ) ^ 3 * (u : ℝ) ^ 5 = (u : ℝ) ^ 11 by ring]
        _ ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (140 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
            mul_le_mul hBQ_t hu11 (by positivity) (by positivity)
        _ = Real.exp (141 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
            linarith only [hnn]
    have hCdvd1_le : C_dvd1 ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hD₁_ub : (D₁ : ℝ) ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
        have hd_R : d_star ≤ R₀ ^ 2 := by
          have hdb1 : 1 ≤ d * b := Nat.mul_pos (hd_star1.trans hd_star_le) (by omega)
          have h1 : d ≤ 10000 * d * b := by
            calc d = d * 1 := (Nat.mul_one d).symm
              _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d (by omega)
              _ = 10000 * d * b := by ring
          exact hd_star_le.trans (h1.trans hR₀_lb)
        have h1 : D₁ = 192 * (R₀ ^ 2 * u) + d_star := by rw [hD₁_eq, hK_eq, hL_eq, hR₁_eq]; ring
        have h2 : d_star ≤ R₀ ^ 2 * u := hd_R.trans (Nat.le_mul_of_pos_right _ (by omega))
        exact_mod_cast (calc D₁ = 192 * (R₀ ^ 2 * u) + d_star := h1
          _ ≤ 192 * (R₀ ^ 2 * u) + R₀ ^ 2 * u := by omega
          _ = 193 * R₀ ^ 2 * u := by ring)
      have hD₁_u3 : (D₁ : ℝ) + 1 ≤ 194 * (u : ℝ) ^ 3 := by
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by linarith only [hu_r]
        calc (D₁ : ℝ) + 1 ≤ 193 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 1 := by linarith only [hD₁_ub]
          _ ≤ 193 * (u : ℝ) ^ 2 * (u : ℝ) + (u : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hu1
          _ = 194 * (u : ℝ) ^ 3 := by ring
      have h3D1 : 3 * ((D₁ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ)) ≤
          Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have hKLd : (K : ℝ) * (L : ℝ) * (d_star : ℝ) ≤ 36 * (u : ℝ) ^ 5 := by
          have hdu : (d_star : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hd_star_le.trans (by omega))
          calc (K : ℝ) * (L : ℝ) * (d_star : ℝ)
              = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d_star : ℝ) := by rw [hK_eq, hL_eq]; push_cast; ring
            _ ≤ 36 * (u : ℝ) ^ 2 * (u : ℝ) ^ 2 * (u : ℝ) := by gcongr
            _ = 36 * (u : ℝ) ^ 5 := by ring
        have hc : (3 * 194 ^ 2 * 36 : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
          have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
          have h27 : (27 : ℝ) / 10 ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          calc (3 * 194 ^ 2 * 36 : ℝ) ≤ ((27 : ℝ) / 10) ^ 16 := by norm_num
            _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h27 16
            _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (2 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb15])
        have hu11 : (u : ℝ) ^ 11 ≤ Real.exp (22 * (b : ℝ)) := by
          calc (u : ℝ) ^ 11 ≤ (Real.exp (2 * (b : ℝ))) ^ 11 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 11
            _ = Real.exp (22 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        calc 3 * ((D₁ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))
            ≤ 3 * (194 * (u : ℝ) ^ 3) ^ 2 * (36 * (u : ℝ) ^ 5) := by gcongr
          _ = (3 * 194 ^ 2 * 36) * (u : ℝ) ^ 11 := by ring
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
      have hKLT : ((K : ℝ) + 2 * (L : ℝ)) ^ T ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        calc ((K : ℝ) + 2 * (L : ℝ)) ^ T ≤ (Real.exp (5 * (b : ℝ))) ^ T :=
              pow_le_pow_left₀ (by positivity) hKL_exp T
          _ = Real.exp ((T : ℕ) * (5 * (b : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hR2 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
              push_cast
              have hnn : 0 ≤ (T : ℝ) * (b : ℝ) := by positivity
              calc (T : ℝ) * (5 * (b : ℝ)) = 5 * 1 * ((T : ℝ) * (b : ℝ)) := by ring
                _ ≤ 5 * (R₀ : ℝ) ^ 2 * ((T : ℝ) * (b : ℝ)) := by gcongr
                _ = _ := by ring
      have h2KR1 : (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (8 : ℝ) ^ D₁ ≤
          Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have h2KR_eq : K * R₁ + 2 * L * R₁ = 288 * R₀ ^ 2 * u := by rw [hK_eq, hL_eq, hR₁_eq]; ring
        have h8D1_eq : (8 : ℝ) ^ D₁ = (2 : ℝ) ^ (3 * D₁) := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (8 : ℝ) ^ D₁
            = (2 : ℝ) ^ (288 * R₀ ^ 2 * u + 3 * D₁) := by rw [h2KR_eq, h8D1_eq, ← pow_add]
          _ ≤ (Real.exp 1) ^ (288 * R₀ ^ 2 * u + 3 * D₁) := pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp ((288 * R₀ ^ 2 * u + 3 * D₁ : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 _).symm
          _ ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              push_cast
              have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
              have hR2_nn : 0 ≤ (R₀ : ℝ) ^ 2 := by positivity
              have h_sum_le : (288 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 3 * (D₁ : ℝ)) * 1 ≤
                  2 * (R₀ : ℝ) ^ 2 * (30000 * (u : ℝ)) * 1 := by
                have h3D : 3 * (D₁ : ℝ) ≤ 579 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by linarith only [hD₁_ub]
                have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by positivity
                linarith only [h3D, hnn]
              calc (288 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 3 * (D₁ : ℝ)) * 1
                  ≤ 2 * (R₀ : ℝ) ^ 2 * (30000 * (u : ℝ)) * 1 := h_sum_le
                _ ≤ 2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hT_ge_30000u (by positivity))
                      hb1 (by positivity) (by positivity)
      have hB_t : (B_pigeon : ℝ) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        refine hB_exp1.trans (Real.exp_le_exp.mpr ?_)
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by positivity
        calc (1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ)
            ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) * 1 := by linarith only [hnn]
          _ ≤ 1 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := by gcongr
          _ = _ := by ring
      calc C_dvd1 = (3 * ((D₁ : ℝ) + 1) ^ 2 * ((K : ℝ) * (L : ℝ) * (d_star : ℝ))) *
              ((K : ℝ) + 2 * (L : ℝ)) ^ T * ((2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (8 : ℝ) ^ D₁) *
              (B_pigeon : ℝ) := by dsimp only [C_dvd1, C_P1]; ring
        _ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by gcongr
        _ = Real.exp (9 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            simp only [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
            linarith only [hnn]
    have hgrid_bd : 2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) ≤
        Real.exp (3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hbase_u : 2 * ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ≤ Real.exp (10 * (b : ℝ)) := by
        have hM1 : M_rad + 1 ≤ (u : ℝ) := by dsimp only [M_rad]; linarith only [hu_r]
        have hr_le : r_c2 ≤ 48 * (u : ℝ) := by
          dsimp only [r_c2]; rw [hR₁_eq]; push_cast; linarith only [hRu]
        have hinv_le : ((6 * (R₁ : ℝ))⁻¹)⁻¹ ≤ 96 * (u : ℝ) := by
          rw [inv_inv, hR₁_eq]; push_cast; linarith only [hRu]
        have h9216 : (9216 : ℝ) ≤ (u : ℝ) ^ 2 := by
          have hu2 : (5000 : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hu_r 2
          linarith only [hu2]
        have hu5_exp : (u : ℝ) ^ 5 ≤ Real.exp (10 * (b : ℝ)) := by
          calc (u : ℝ) ^ 5 ≤ (Real.exp (2 * (b : ℝ))) ^ 5 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hu_exp 5
            _ = Real.exp ((5 : ℕ) * (2 * (b : ℝ))) := (Real.exp_nat_mul _ 5).symm
            _ = Real.exp (10 * (b : ℝ)) := by ring_nf
        calc 2 * ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹)
            = 2 * (M_rad + 1) * r_c2 * ((6 * (R₁ : ℝ))⁻¹)⁻¹ := by rw [div_eq_mul_inv]; ring
          _ ≤ 2 * (u : ℝ) * (48 * (u : ℝ)) * (96 * (u : ℝ)) := by gcongr
          _ = 9216 * (u : ℝ) ^ 3 := by ring
          _ ≤ (u : ℝ) ^ 2 * (u : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h9216 (by positivity)
          _ = (u : ℝ) ^ 5 := by ring
          _ ≤ Real.exp (10 * (b : ℝ)) := hu5_exp
      have hR1_le : 2 * (R₁ ^ 2 : ℝ) ≤ Real.exp (10 * (b : ℝ)) := by
        have h1 : 2 * (R₁ ^ 2 : ℝ) ≤ 2 * ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) := by
          have hM1 : 1 ≤ M_rad + 1 := by dsimp only [M_rad]; linarith only [hu_r]
          have hR1_nn : (0 : ℝ) ≤ (R₁ : ℝ) := Nat.cast_nonneg R₁
          have hR1_le_3 : (R₁ : ℝ) ≤ 3 * (R₁ : ℝ) := by linarith only [hR1_nn]
          have hR1_le_6 : (R₁ : ℝ) ≤ 6 * (R₁ : ℝ) := by linarith only [hR1_nn]
          calc 2 * (R₁ ^ 2 : ℝ) = 2 * 1 * (R₁ : ℝ) * (R₁ : ℝ) := by ring
            _ ≤ 2 * (M_rad + 1) * (3 * (R₁ : ℝ)) * (6 * (R₁ : ℝ)) := by
                gcongr
            _ = 2 * ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) := by
                dsimp only [r_c2]; rw [div_eq_mul_inv, inv_inv]; ring
        exact h1.trans hbase_u
      have hpow : (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) ≤
          (Real.exp (10 * (b : ℝ))) ^ ((R₁ ^ 2 + 2) * T) := by
        have hbase_nn : 0 ≤ 2 * ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) := by
          dsimp only [M_rad, r_c2]; positivity
        rw [← mul_pow]
        exact pow_le_pow_left₀ hbase_nn hbase_u _
      calc 2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
            ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)
          = (2 * (R₁ ^ 2 : ℝ)) * ((2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
              ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) := by ring
        _ ≤ Real.exp (10 * (b : ℝ)) * (Real.exp (10 * (b : ℝ))) ^ ((R₁ ^ 2 + 2) * T) :=
            mul_le_mul hR1_le hpow (by positivity) (by positivity)
        _ = Real.exp (10 * (b : ℝ) + ((R₁ ^ 2 + 2) * T : ℕ) * (10 * (b : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            push_cast
            have hR1_sq : (R₁ : ℝ) ^ 2 = 256 * (R₀ : ℝ) ^ 2 := by rw [hR₁_eq]; push_cast; ring
            have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
            have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos_n
            have h1 : (R₁ : ℝ) ^ 2 + 2 ≤ 257 * (R₀ : ℝ) ^ 2 := by rw [hR1_sq]; linarith only [hR2]
            have h10b : 10 * (b : ℝ) ≤ 10 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              have hRT1 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR2, hT1]
              have hRTb : (b : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                simpa only [one_mul] using mul_le_mul_of_nonneg_right hRT1 (Nat.cast_nonneg b)
              linarith only [hRTb]
            have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
            have h2nd : ((R₁ : ℝ) ^ 2 + 2) * (T : ℝ) * (10 * (b : ℝ)) ≤
                (257 * (R₀ : ℝ) ^ 2) * (T : ℝ) * (10 * (b : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg T))
                (by positivity)
            calc 10 * (b : ℝ) + ((R₁ : ℝ) ^ 2 + 2) * (T : ℝ) * (10 * (b : ℝ))
                ≤ 10 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) +
                    (257 * (R₀ : ℝ) ^ 2) * (T : ℝ) * (10 * (b : ℝ)) := add_le_add h10b h2nd
              _ = 2580 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
              _ ≤ 3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
                  have hnn : 0 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
                  linarith only [hnn]
    have hR0Tb_ge : (10000 : ℝ) * (6 * 5000 ^ 2) * 15 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
      have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith only [hR₀_ge100])
      have hT2 : (6 * 5000 ^ 2 : ℝ) ≤ (T : ℝ) := by
        rw [hT_r_eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu_r 2) (by norm_num)
      have hb15 : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge15
      have h1 := mul_le_mul hR2 hT2 (by positivity) (by positivity)
      exact mul_le_mul h1 hb15 (by positivity) (by positivity)
    have hd1_nn : (0 : ℝ) ≤ (d_star : ℝ) + 1 := add_nonneg (Nat.cast_nonneg d_star) zero_le_one
    have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) + 1 := add_nonneg (Nat.cast_nonneg D₁) zero_le_one
    have hF_nn : 0 ≤ F_pre := by
      have hLQs_nn : 0 ≤ L_Qs := zero_le_one.trans hLQs_ge1
      have hlog_nn : 0 ≤ Real.log 2 := (lt_trans (by norm_num) half_lt_log_two).le
      have hBQ_nn : 0 ≤ B_Q := by
        dsimp only [B_Q]
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd1_nn)
          (pow_nonneg (by norm_num) d_star)) (pow_nonneg hLQs_nn (2 * d_star)))
          (pow_nonneg (mul_nonneg hd1_nn (Nat.cast_nonneg B_pigeon)) (2 * d_star))
      dsimp only [F_pre]
      exact mul_nonneg (mul_nonneg (mul_nonneg hBQ_nn
        (pow_nonneg (div_nonneg (mul_nonneg (by norm_num)
          (add_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg L))) hlog_nn) _))
        (pow_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (add_nonneg (Nat.cast_nonneg K)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg L))) hlog_nn)) _))
        (Nat.cast_nonneg _)
    have hC_nn : 0 ≤ C_dvd1 := by
      have hCP1_nn : 0 ≤ C_P1 := by
        dsimp only [C_P1]
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (Nat.cast_nonneg K) (Nat.cast_nonneg L)) (Nat.cast_nonneg d_star))
          (pow_nonneg (add_nonneg (Nat.cast_nonneg K) (mul_nonneg (by norm_num) (Nat.cast_nonneg L))) _))
          (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg B_pigeon)
      dsimp only [C_dvd1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hD1_nn 2))
        hCP1_nn) (pow_nonneg (by norm_num) _)
    have hM_nn : 0 ≤ 2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) := by
      have hM1_nn : 0 ≤ M_rad + 1 := by
        dsimp only [M_rad]; exact add_nonneg (div_nonneg (Nat.cast_nonneg u) (by norm_num)) zero_le_one
      have hrc2_nn : 0 ≤ r_c2 := by
        dsimp only [r_c2]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg R₁)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg R₁) 2))
        (pow_nonneg (by norm_num) _))
        (pow_nonneg (div_nonneg (mul_nonneg hM1_nn hrc2_nn)
          (inv_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg R₁)))) _)
    calc F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
            ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))
        = F_pre * C_dvd1 *
            (2 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
              ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
      _ ≤ (Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (3000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) *
            Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hF_le hCdvd1_le hC_nn (Real.exp_pos _).le) hgrid_bd hM_nn
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ = Real.exp (-1840 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.mpr ?_
          linarith only [hR0Tb_ge]
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by linarith only [h2e]) (by norm_num)]
          linarith only [h2e]
  exact ⟨hpart1, hpart2⟩

end IrredMeasureCore

/-! ## Part 2E: Case 1, Case 2, and Irreducible Zero-Threshold Measure for `2^√2` -/

section IrreducibleTwoPowSqrt2Measure

private theorem two_pow_sqrt2_param_bridge
    (d d_star H h_eff b R₀ R₁ u T K L D₀ D₁ q_deg B_pigeon : ℕ)
    (M_Q L_Qs : ℝ)
    (hd1 : 1 ≤ d) (hd_star1 : 1 ≤ d_star) (hd_star_le : d_star ≤ d) (hH1 : 1 ≤ H)
    (hB1 : 1 ≤ B_pigeon)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 1000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hMQ_ge1 : 1 ≤ M_Q) (hMQ_le : M_Q ≤ ((d : ℝ) + 1) * (H : ℝ))
    (hB_bd : (B_pigeon : ℝ) ≤
      Real.exp (60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) +
        10 * (q_deg : ℝ) * (h_eff : ℝ)))
    (hLQs_eq : L_Qs = ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * (3 * M_Q)) :
    5 ≤ h_eff ∧ 15 ≤ b ∧ 100 ≤ R₀ ∧ 5000 ≤ u ∧ d ≤ h_eff - 2 ∧ d_star ≤ h_eff - 2 ∧
    R₀ ≤ u ∧ 10000 * d * b ≤ R₀ ^ 2 ∧
    (u : ℝ) ≤ Real.exp (2 * (b : ℝ)) ∧
    10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
      (2 * 10 ^ 18 : ℝ) * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 ∧
    ((K : ℝ) + 2 * (L : ℝ) ≤ Real.exp (5 * (b : ℝ))) ∧
    ((T : ℝ) ≤ Real.exp (5 * (b : ℝ))) ∧
    ((B_pigeon : ℝ) ≤ Real.exp ((1 : ℝ) / 30 * (R₀ : ℝ) ^ 2 * (T : ℝ))) ∧
    ((B_pigeon : ℝ) ^ (2 * d_star) ≤ Real.exp ((2 : ℝ) / 25 * (R₀ : ℝ) ^ 2 * (T : ℝ))) ∧
    1 ≤ L_Qs ∧ L_Qs ≤ Real.exp ((5 : ℝ) / 2 * (h_eff : ℝ)) := by
  obtain ⟨hh5, hb15, hR₀_ge, hu_ge, hd_heff, hdstar_heff, _, hRu, hR₀_lb, _, _,
      hu_exp, hE_le, hLQs_bd⟩ :=
    two_pow_sqrt2_basic_param_ineq d d_star H h_eff b R₀ R₁ u T K L D₀ D₁ q_deg M_Q
      hd1 hd_star1 hd_star_le hH1 hh_eff_eq hb_eq hR₀_eq hR₁_eq hu_eq hT_eq hK_eq hL_eq
      hD₀_eq hD₁_eq hq_eq hMQ_ge1 hMQ_le
  obtain ⟨hKL_exp, hT_exp, hB_exp1, hB_exp2⟩ :=
    two_pow_sqrt2_b_pigeon_pow_dstar d d_star h_eff b R₀ u T K L D₀ q_deg B_pigeon
      hd_star1 hd_star_le hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hu_eq hT_eq hK_eq hL_eq
      hD₀_eq hq_eq hu_exp hB_bd
  have hLQs_ge1 : 1 ≤ L_Qs := by
    rw [hLQs_eq]
    have hd1_r : (1 : ℝ) ≤ (d_star : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 d_star
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d_star := one_le_pow₀ (by norm_num)
    have h3M_ge1 : (1 : ℝ) ≤ 3 * M_Q := by linarith only [hMQ_ge1]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ ((d_star : ℝ) + 1) * (2 : ℝ) ^ d_star * (3 * M_Q) := by gcongr
  rw [← hLQs_eq] at hLQs_bd
  exact ⟨hh5, hb15, hR₀_ge, hu_ge, hd_heff, hdstar_heff, hRu, hR₀_lb, hu_exp, hE_le,
    hKL_exp, hT_exp, hB_exp1, hB_exp2, hLQs_ge1, hLQs_bd⟩

private theorem irreducible_two_pow_sqrt2_case1
    (Q : ℤ[X]) (hQ_ne : Q ≠ 0) (hQ_deg : 1 ≤ Q.natDegree)
    (Qs : Polynomial (ℤ√2)) (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree) (hQs_deg_le : Qs.natDegree ≤ Q.natDegree)
    (hQs_pos_lb : (1 / 3 : ℝ) ≤ (Qs.map z2ToComplexPos).mahlerMeasure)
    (hQs_pos_ub : (Qs.map z2ToComplexPos).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hQs_neg_ub : (Qs.map z2ToComplexNeg).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure)
    (d d_star H h_eff b R₀ R₁ u T K L D₀ D₁ q_deg B_pigeon : ℕ)
    (hd_eq : d = Q.natDegree) (hd_star_eq : d_star = Qs.natDegree)
    (hH_eq : H = PiTower.Round8BivariateGelfondResultant.polyNorm Q)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 1000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hB1 : 1 ≤ B_pigeon)
    (c : Fin K → Fin L → Fin d_star → ℤ)
    (hB_bd : (B_pigeon : ℝ) ≤ Real.exp (
      60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) + 10 * (q_deg : ℝ) * (h_eff : ℝ)))
    (hc_bd : ∀ k l j, |(c k l j : ℝ)| ≤ (B_pigeon : ℝ))
    (hvanish0 : ∀ r s t, r < R₀ → s < R₀ → t < T →
      Qs ∣ derivPolyZ2 K L d_star c r s t)
    (hndvd : ∃ r₁ s₁ t₁, r₁ < R₁ ∧ s₁ < R₁ ∧ t₁ < T ∧
      ¬ Qs ∣ derivPolyZ2 K L d_star c r₁ s₁ t₁)
    (hQs_small : ‖(Qs.map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)‖ ≤
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) :
    False := by
  subst hd_eq hd_star_eq hH_eq
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let d_star : ℕ := Qs.natDegree
  let M_Q : ℝ := (Q.map (Int.castRingHom ℂ)).mahlerMeasure
  let L_Qs : ℝ := ((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)
  have hH1 : 1 ≤ PiTower.Round8BivariateGelfondResultant.polyNorm Q :=
    PiTower.Round8BivariateGelfondResultant.one_le_polyNorm_of_ne_zero hQ_ne
  have hMQ_ge1 : 1 ≤ M_Q := by
    have hlc := (Q.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    have h1 : (1 : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact h1.trans hlc
  have hMQ_le : M_Q ≤ ((Q.natDegree : ℝ) + 1) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
    have hm := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sum_norm_coeff
    have hsum_le : (Q.map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) ≤
        ((Q.natDegree : ℝ) + 1) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
      rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ Int.cast_injective]
      have hterm : ∀ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖ ≤
          (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
        intro i hi
        rw [Polynomial.coeff_map]
        change ‖((Q.coeff i : ℤ) : ℂ)‖ ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hi
      have hcard : Q.support.card ≤ Q.natDegree + 1 := by
        have hsub : Q.support ⊆ Finset.range (Q.natDegree + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      calc ∑ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖
          ≤ ∑ _i ∈ Q.support, (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := Finset.sum_le_sum hterm
        _ = (Q.support.card : ℝ) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ((Q.natDegree : ℝ) + 1) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
            gcongr; exact_mod_cast hcard
    exact hm.trans hsum_le
  obtain ⟨hh5, hb15, hR₀_ge, hu_ge, hd_heff, hdstar_heff, hRu, hR₀_lb, hu_exp, _,
      hKL_exp, hT_exp, hB_exp1, hB_exp2, hLQs_ge1, hLQs_bd⟩ :=
    two_pow_sqrt2_param_bridge Q.natDegree Qs.natDegree
      (PiTower.Round8BivariateGelfondResultant.polyNorm Q) h_eff b R₀ R₁ u T K L D₀ D₁ q_deg B_pigeon M_Q L_Qs
      hQ_deg hQs_deg hQs_deg_le hH1 hB1 hh_eff_eq hb_eq hR₀_eq hR₁_eq hu_eq hT_eq hK_eq hL_eq
      hD₀_eq hD₁_eq hq_eq hMQ_ge1 hMQ_le hB_bd rfl
  let C_P1 : ℝ := (K : ℝ) * (L : ℝ) * (Qs.natDegree : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
    (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ)
  let C_P0 : ℝ := (K : ℝ) * (L : ℝ) * (Qs.natDegree : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
    (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) * (B_pigeon : ℝ)
  let C_res1 : ℝ := 2 * ((D₁ : ℝ) + 1) * (4 : ℝ) ^ D₁ * L_Qs ^ (2 * D₁) *
    (((D₁ : ℝ) + 1) * C_P1) ^ (2 * Qs.natDegree)
  let C_dvd0 : ℝ := 3 * ((D₀ : ℝ) + 1) ^ 2 * C_P0 * (8 : ℝ) ^ D₀
  obtain ⟨hineq1, hineq2⟩ := two_pow_sqrt2_case1_ineq Q.natDegree Qs.natDegree h_eff b R₀ R₁ u T K L D₀ D₁ B_pigeon L_Qs
    hQs_deg hQs_deg_le hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hR₁_eq hu_eq hT_eq hK_eq hL_eq hD₀_eq hD₁_eq
    hu_exp hKL_exp hT_exp hB_exp1 hB_exp2 hLQs_ge1 hLQs_bd
  change (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
      (2 * (((K * L * Qs.natDegree : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ Qs.natDegree *
        Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
      (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) < 1 / 2) at hineq1
  change (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
      (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2) at hineq2
  have hR₀_ge1 : 1 ≤ R₀ := by linarith only [hR₀_ge]
  have hu_ge1 : 1 ≤ u := by linarith only [hu_ge]
  have hR₁_ge1 : 1 ≤ R₁ := by rw [hR₁_eq]; linarith only [hR₀_ge1]
  have hK1 : 1 ≤ K := by
    have : 1 ≤ R₀ * u := Nat.mul_pos hR₀_ge1 hu_ge1
    rw [hK_eq]; nlinarith only [this]
  have hL1 : 1 ≤ L := by
    have : 1 ≤ R₀ * u := Nat.mul_pos hR₀_ge1 hu_ge1
    rw [hL_eq]; nlinarith only [this]
  have hT1 : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by norm_num) (pow_pos hu_ge1 2)
  have hKL1 : 1 ≤ K + 2 * L := by omega
  have hCP1_ge1 : 1 ≤ C_P1 := by
    have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hl : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hd : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hQs_deg
    have hkl : (1 : ℝ) ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ T := one_le_pow₀ (by linarith only [hk, hl])
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) := one_le_pow₀ (by norm_num)
    have hbp : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    dsimp only [C_P1]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ (K : ℝ) * (L : ℝ) * (d_star : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
          (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ) := by gcongr
  have hCP0_ge1 : 1 ≤ C_P0 := by
    have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hl : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hd : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hQs_deg
    have hkl : (1 : ℝ) ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ T := one_le_pow₀ (by linarith only [hk, hl])
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) := one_le_pow₀ (by norm_num)
    have hbp : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    dsimp only [C_P0]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ (K : ℝ) * (L : ℝ) * (d_star : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
          (2 : ℝ) ^ (K * R₀ + 2 * L * R₀) * (B_pigeon : ℝ) := by gcongr
  have hCdvd0_ge1 : 1 ≤ C_dvd0 := by
    have hD1 : (1 : ℝ) ≤ (D₀ : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D₀
    have hD2 : (1 : ℝ) ≤ ((D₀ : ℝ) + 1) ^ 2 := one_le_pow₀ hD1
    have h8p : (1 : ℝ) ≤ (8 : ℝ) ^ D₀ := one_le_pow₀ (by norm_num)
    dsimp only [C_dvd0]
    have h3 : (1 : ℝ) ≤ 3 := by norm_num
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 3 * ((D₀ : ℝ) + 1) ^ 2 * C_P0 * (8 : ℝ) ^ D₀ := by gcongr
  have hCres1_nn : 0 ≤ C_res1 := by
    have hD1 : (0 : ℝ) ≤ (D₁ : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hLQs_nn : 0 ≤ L_Qs := zero_le_one.trans hLQs_ge1
    have hCP1_nn : 0 ≤ C_P1 := zero_le_one.trans hCP1_ge1
    dsimp only [C_res1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD1) (pow_nonneg (by norm_num) _))
      (pow_nonneg hLQs_nn _)) (pow_nonneg (mul_nonneg hD1 hCP1_nn) _)
  have hCres1_small : C_res1 * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ 1 := by
    have h2T_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ T * (T.factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (T.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos T
      nlinarith only [h1, h2]
    have hR0_r1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge1
    have hbase_ge1 : (1 : ℝ) ≤ 6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹ := by
      have heq : 6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹ = 1764 * (R₀ : ℝ) ^ 2 := by
        rw [div_eq_mul_inv, inv_inv]; ring
      rw [heq]; nlinarith only [hR0_r1]
    have htail_ge1 : (1 : ℝ) ≤ 2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
        (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T) := by
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) := one_le_pow₀ (by norm_num)
      have hbp : (1 : ℝ) ≤ (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T) :=
        one_le_pow₀ hbase_ge1
      have hR2 : (1 : ℝ) ≤ (R₀ ^ 2 : ℝ) := one_le_pow₀ hR0_r1
      have h1 : 1 ≤ 2 * C_dvd0 * (R₀ ^ 2 : ℝ) := by nlinarith only [hCdvd0_ge1, hR2]
      have h2 : 1 ≤ 2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) := by
        nlinarith only [h1, h2p]
      nlinarith only [h2, hbp]
    have h1 : C_res1 * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤
        C_res1 * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
      mul_le_mul_of_nonneg_left hQs_small hCres1_nn
    have hpre : C_res1 ≤ C_res1 * ((2 : ℝ) ^ T * (T.factorial : ℝ)) *
        (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
          (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) := by
      have ha : C_res1 ≤ C_res1 * ((2 : ℝ) ^ T * (T.factorial : ℝ)) :=
        le_mul_of_one_le_right hCres1_nn h2T_ge1
      exact ha.trans (le_mul_of_one_le_right (mul_nonneg hCres1_nn (by linarith only [h2T_ge1])) htail_ge1)
    have h2' : C_res1 * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤
        C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
          (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hpre (Real.exp_pos (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))).le
      simpa only [mul_assoc] using hm
    linarith only [h1, h2', hineq2]
  rcases hndvd with ⟨r₁, s₁, t₁, hr₁, hs₁, ht₁, hnot⟩
  let P₁ := derivPolyZ2 K L d_star c r₁ s₁ t₁
  have hP₁_deg : P₁.natDegree ≤ D₁ := (natDegree_derivPolyZ2_le K L d_star c r₁ s₁ t₁).trans (by
    have h1 : K * s₁ + L * r₁ ≤ K * R₁ + L * R₁ := by gcongr
    rw [hD₁_eq]; omega)
  have hP₁_coeff : ∀ m, z2Abs (P₁.coeff m) ≤ C_P1 := fun m => by
    refine (z2Abs_coeff_derivPolyZ2_le K L d_star B_pigeon c hc_bd r₁ s₁ t₁ m).trans ?_
    dsimp only [C_P1]
    have ht_le : ((K : ℝ) + 2 * (L : ℝ)) ^ t₁ ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ T :=
      pow_le_pow_right₀ (by exact_mod_cast hKL1) ht₁.le
    have h2_le : (2 : ℝ) ^ (K * r₁ + 2 * L * s₁) ≤ (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) :=
      pow_le_pow_right₀ (by norm_num) (by gcongr)
    gcongr
  have hP₁_eval_lb : C_res1⁻¹ ≤ ‖(P₁.map z2ToComplexPos).eval α₀‖ := by
    have hd_le_D1 : d_star ≤ D₁ := by rw [hD₁_eq]; exact Nat.le_add_left _ _
    have hsmall : 2 * (max (D₁ : ℝ) (Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ max D₁ Qs.natDegree *
        (((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)) ^ (2 * D₁) *
        (((D₁ : ℝ) + 1) * C_P1) ^ (2 * Qs.natDegree) * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ 1 := by
      rw [max_eq_left hd_le_D1, max_eq_left (by exact_mod_cast hd_le_D1 : (Qs.natDegree : ℝ) ≤ D₁)]
      simpa only [C_res1, L_Qs] using hCres1_small
    have hlow := z2_eval_lower_bound_of_not_dvd hQs_prim hQs_irred hQs_deg hMQ_ge1
      hQs_pos_ub hQs_neg_ub hnot hP₁_deg hCP1_ge1 hP₁_coeff hsmall
    rw [max_eq_left hd_le_D1, max_eq_left (by exact_mod_cast hd_le_D1 : (Qs.natDegree : ℝ) ≤ D₁)] at hlow
    simpa only [C_res1, L_Qs] using hlow
  have hderiv_lb : (C_res1 * (2 : ℝ) ^ T)⁻¹ ≤
      ‖iteratedDeriv t₁ (auxFn K L d_star c α₀) (z2GridPt r₁ s₁)‖ := by
    have hgrid_eq : z2GridPt r₁ s₁ = (r₁ : ℂ) + (s₁ : ℂ) * (Real.sqrt 2 : ℂ) := rfl
    rw [hgrid_eq, iteratedDeriv_auxFn_grid K L d_star c r₁ s₁ t₁, norm_mul]
    have hlog_lb : ((2 : ℝ) ^ T)⁻¹ ≤ ‖(Real.log 2 : ℂ) ^ t₁‖ := by
      have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_pos.le]
      have h1 : (2 : ℝ)⁻¹ ^ T ≤ (2 : ℝ)⁻¹ ^ t₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht₁.le
      have h2 : (2 : ℝ)⁻¹ ^ t₁ ≤ (Real.log 2) ^ t₁ :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [half_lt_log_two]) t₁
      rw [inv_pow] at h1
      exact h1.trans h2
    calc (C_res1 * (2 : ℝ) ^ T)⁻¹ = ((2 : ℝ) ^ T)⁻¹ * C_res1⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ ‖(Real.log 2 : ℂ) ^ t₁‖ * ‖(P₁.map z2ToComplexPos).eval α₀‖ :=
          mul_le_mul hlog_lb hP₁_eval_lb (by positivity) (norm_nonneg _)
  let M_R1 : ℝ := ((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
    Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (5 * (49 * (R₀ : ℝ))))
  let ε₁ : ℝ := C_dvd0 * ‖(Qs.map z2ToComplexPos).eval α₀‖
  let M_sup1 : ℝ := M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) +
    2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
      (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)
  have hSchwarz1 : ∀ w : ℂ, ‖w‖ ≤ 49 * (R₀ : ℝ) →
      ‖auxFn K L d_star c α₀ w‖ ≤ M_sup1 := by
    intro w hw
    have hZ_card : (z2GridSet R₀).card = R₀ ^ 2 := by rw [z2GridSet_card]; ring
    have hr_pos : 0 < 49 * (R₀ : ℝ) := by positivity
    have hδ_pos : 0 < (6 * (R₀ : ℝ))⁻¹ := by positivity
    have hδ_le1 : (6 * (R₀ : ℝ))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      exact_mod_cast (by linarith only [hR₀_ge1] : 1 ≤ 6 * R₀)
    have hδr : (6 * (R₀ : ℝ))⁻¹ ≤ 6 * (49 * (R₀ : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 6 * (R₀ : ℝ) := by exact_mod_cast (by linarith only [hR₀_ge1] : 1 ≤ 6 * R₀)
      have h2 : 1 ≤ 6 * (49 * (R₀ : ℝ)) := by exact_mod_cast (by linarith only [hR₀_ge1] : 1 ≤ 6 * (49 * R₀))
      exact hδ_le1.trans h2
    have hZ_norm : ∀ a ∈ z2GridSet R₀, ‖a‖ ≤ 49 * (R₀ : ℝ) := by
      intro a ha
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r ≤ R₀ := ((Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp).le
      have hs : s ≤ R₀ := ((Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp).le
      exact (norm_z2GridPt_le r s R₀ hr hs).trans (by linarith only [Nat.cast_nonneg (α := ℝ) R₀])
    have hderiv_van : ∀ a ∈ z2GridSet R₀, ∀ t < T,
        ‖iteratedDeriv t (auxFn K L d_star c α₀) a‖ ≤ ε₁ := by
      intro a ha t ht
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r < R₀ := (Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp
      have hs : s < R₀ := (Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp
      have hQs_ne : Qs ≠ 0 := by intro h0; rw [h0] at hQs_deg; norm_num at hQs_deg
      have hD : K * s + L * r + d_star ≤ D₀ := by
        have : K * s + L * r ≤ K * R₀ + L * R₀ := by gcongr
        rw [hD₀_eq]; omega
      exact norm_iteratedDeriv_auxFn_of_dvd c hc_bd hQs_ne hQs_pos_lb hr.le hs.le hD ht.le
        hKL1 (hvanish0 r s t hr hs ht)
    have hcircle : ∀ u_pt : ℂ, ‖u_pt‖ = 5 * (49 * (R₀ : ℝ)) →
        ‖auxFn K L d_star c α₀ u_pt‖ ≤ M_R1 := fun u_pt hu_pt =>
      norm_auxFn_le c hc_bd (by positivity) hu_pt.le
    have hMR_nn : 0 ≤ M_R1 := by dsimp only [M_R1]; positivity
    have hε_nn : 0 ≤ ε₁ := mul_nonneg (zero_le_one.trans hCdvd0_ge1) (norm_nonneg _)
    have h := approx_schwarz_interpolation_bound_mult_sep (differentiable_auxFn K L d_star c α₀)
      (z2GridSet R₀) (z2GridSet_nonempty hR₀_ge1) hT1 hr_pos hδ_pos hδ_le1 hδr
      hZ_norm (z2GridSet_sep hR₀_ge1) hMR_nn hε_nn hderiv_van hcircle hw
    simpa only [hZ_card, Nat.cast_pow] using h
  have hderiv_ub : ‖iteratedDeriv t₁ (auxFn K L d_star c α₀) (z2GridPt r₁ s₁)‖ ≤
      (T.factorial : ℝ) * M_sup1 := by
    have hsphere : ∀ w ∈ Metric.sphere (z2GridPt r₁ s₁) 1, ‖auxFn K L d_star c α₀ w‖ ≤ M_sup1 := by
      intro w hw
      have hw_dist : ‖w - z2GridPt r₁ s₁‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hz_norm : ‖z2GridPt r₁ s₁‖ ≤ 48 * (R₀ : ℝ) := by
        have h1 := norm_z2GridPt_le r₁ s₁ R₁ hr₁.le hs₁.le
        have hR : (R₁ : ℝ) = 16 * (R₀ : ℝ) := by rw [hR₁_eq]; push_cast; ring
        linarith only [h1, hR]
      have hw_norm : ‖w‖ ≤ 49 * (R₀ : ℝ) := by
        have hR : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_ge1
        calc ‖w‖ = ‖(w - z2GridPt r₁ s₁) + z2GridPt r₁ s₁‖ := by ring_nf
          _ ≤ ‖w - z2GridPt r₁ s₁‖ + ‖z2GridPt r₁ s₁‖ := norm_add_le _ _
          _ ≤ 1 + 48 * (R₀ : ℝ) := by linarith only [hw_dist, hz_norm]
          _ ≤ 49 * (R₀ : ℝ) := by linarith only [hR]
      exact hSchwarz1 w hw_norm
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₁ zero_lt_one
      (differentiable_auxFn K L d_star c α₀).differentiableOn.diffContOnCl hsphere
    have hM_nn : 0 ≤ M_sup1 := by
      have hε_nn : 0 ≤ ε₁ := mul_nonneg (zero_le_one.trans hCdvd0_ge1) (norm_nonneg _)
      dsimp only [M_sup1, M_R1]
      positivity
    have htf : (t₁.factorial : ℝ) ≤ (T.factorial : ℝ) := by exact_mod_cast Nat.factorial_le ht₁.le
    calc ‖iteratedDeriv t₁ (auxFn K L d_star c α₀) (z2GridPt r₁ s₁)‖
        ≤ (t₁.factorial : ℝ) * M_sup1 := by simpa using hc
      _ ≤ (T.factorial : ℝ) * M_sup1 := mul_le_mul_of_nonneg_right htf hM_nn
  have h1_le : 1 ≤ C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * M_sup1 := by
    have hC_pos : 0 < C_res1 * (2 : ℝ) ^ T := by
      have hC1 : 1 ≤ C_res1 := by
        have hD1 : (1 : ℝ) ≤ (D₁ : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D₁
        have hL1_r : (1 : ℝ) ≤ L_Qs := hLQs_ge1
        have h4p : (1 : ℝ) ≤ (4 : ℝ) ^ D₁ := one_le_pow₀ (by norm_num)
        have hLp : (1 : ℝ) ≤ L_Qs ^ (2 * D₁) := one_le_pow₀ hL1_r
        have hDp : (1 : ℝ) ≤ (((D₁ : ℝ) + 1) * C_P1) ^ (2 * Qs.natDegree) := by
          refine one_le_pow₀ ?_
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ ((D₁ : ℝ) + 1) * C_P1 := mul_le_mul hD1 hCP1_ge1 zero_le_one (by positivity)
        dsimp only [C_res1]
        have ha : (1 : ℝ) ≤ 2 * ((D₁ : ℝ) + 1) := by linarith only [hD1]
        calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
          _ ≤ 2 * ((D₁ : ℝ) + 1) * (4 : ℝ) ^ D₁ * L_Qs ^ (2 * D₁) *
              (((D₁ : ℝ) + 1) * C_P1) ^ (2 * d_star) := by gcongr
      positivity
    calc (1 : ℝ) = (C_res1 * (2 : ℝ) ^ T) * (C_res1 * (2 : ℝ) ^ T)⁻¹ := (mul_inv_cancel₀ hC_pos.ne').symm
      _ ≤ (C_res1 * (2 : ℝ) ^ T) * ((T.factorial : ℝ) * M_sup1) :=
          mul_le_mul_of_nonneg_left (hderiv_lb.trans hderiv_ub) hC_pos.le
      _ = C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * M_sup1 := by ring
  have hlt1 : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * M_sup1 < 1 := by
    have hsplit : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * M_sup1 =
        C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * (M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)) +
        C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
          (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) := by
      dsimp only [M_sup1]; ring
    have hp1 : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * (M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)) < 1 / 2 := by
      have hMR1_le : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * (M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T)) ≤
          C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
            (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
              Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
            (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) := by
        have hmr : M_R1 ≤ 2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
            Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ)))) := by
          dsimp only [M_R1]
          have h5 : (5 : ℝ) * (49 * (R₀ : ℝ)) = 245 * (R₀ : ℝ) := by ring
          rw [h5]
          linarith only [show (0 : ℝ) ≤ ((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
              Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))) by positivity]
        calc C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) * (M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T))
            = (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ)) * M_R1 * (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) := by ring
          _ ≤ (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ)) *
                (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
                  Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
                (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) := by gcongr
          _ = C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
                (2 * (((K * L * d_star : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ d_star *
                  Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (245 * (R₀ : ℝ))))) *
                (1 / 2 : ℝ) ^ (R₀ ^ 2 * T) := by ring
      exact hMR1_le.trans_lt (by simpa only [d_star] using hineq1)
    have hp2 : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
        (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
          (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) < 1 / 2 := by
      have heq_fac : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
          (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) ≤
        C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
          (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
            (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have heq_lhs : C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
            (2 * ε₁ * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
              (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T)) =
          (C_res1 * (2 : ℝ) ^ T * (T.factorial : ℝ) *
            (2 * C_dvd0 * (R₀ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₀ ^ 2 + 2) * T) *
              (6 * (49 * (R₀ : ℝ)) / (6 * (R₀ : ℝ))⁻¹) ^ ((R₀ ^ 2 + 2) * T))) *
            ‖(Qs.map z2ToComplexPos).eval α₀‖ := by dsimp only [ε₁]; ring
        rw [heq_lhs]
        exact mul_le_mul_of_nonneg_left hQs_small (by positivity)
      exact heq_fac.trans_lt hineq2
    linarith only [hsplit, hp1, hp2]
  linarith only [h1_le, hlt1]

private theorem irreducible_two_pow_sqrt2_case2
    (Q : ℤ[X]) (hQ_ne : Q ≠ 0) (hQ_deg : 1 ≤ Q.natDegree)
    (Qs : Polynomial (ℤ√2)) (hQs_prim : Qs.IsPrimitive)
    (hQs_irred : Irreducible (Qs.map (algebraMap (ℤ√2) (FractionRing (ℤ√2)))))
    (hQs_deg : 1 ≤ Qs.natDegree) (hQs_deg_le : Qs.natDegree ≤ Q.natDegree)
    (hQs_pos_lb : (1 / 3 : ℝ) ≤ (Qs.map z2ToComplexPos).mahlerMeasure)
    (hQs_pos_ub : (Qs.map z2ToComplexPos).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hQs_neg_ub : (Qs.map z2ToComplexNeg).mahlerMeasure ≤ 3 * (Q.map (Int.castRingHom ℂ)).mahlerMeasure)
    (d d_star H h_eff b R₀ R₁ u T K L D₀ D₁ q_deg B_pigeon : ℕ)
    (hd_eq : d = Q.natDegree) (hd_star_eq : d_star = Qs.natDegree)
    (hH_eq : H = PiTower.Round8BivariateGelfondResultant.polyNorm Q)
    (hh_eff_eq : h_eff = Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2)
    (hb_eq : b = Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10)
    (hR₀_eq : R₀ = 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1))
    (hR₁_eq : R₁ = 16 * R₀)
    (hu_eq : u = 1000 * h_eff) (hT_eq : T = 6 * u ^ 2)
    (hK_eq : K = 6 * R₀ * u) (hL_eq : L = 6 * R₀ * u)
    (hD₀_eq : D₀ = K * R₀ + L * R₀ + d_star)
    (hD₁_eq : D₁ = K * R₁ + L * R₁ + d_star)
    (hq_eq : q_deg = D₀ / d_star + 1)
    (hB1 : 1 ≤ B_pigeon)
    (c : Fin K → Fin L → Fin d_star → ℤ)
    (hB_bd : (B_pigeon : ℝ) ≤ Real.exp (
      60 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 15 * (b : ℝ) * (T : ℝ) + 10 * (q_deg : ℝ) * (h_eff : ℝ)))
    (hc_ne : ∃ k l j, c k l j ≠ 0)
    (hc_bd : ∀ k l j, |(c k l j : ℝ)| ≤ (B_pigeon : ℝ))
    (hvanish1 : ∀ r₁ s₁ t₁, r₁ < R₁ → s₁ < R₁ → t₁ < T →
      Qs ∣ derivPolyZ2 K L d_star c r₁ s₁ t₁)
    (hQs_small : ‖(Qs.map z2ToComplexPos).eval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)‖ ≤
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) :
    False := by
  subst hd_eq hd_star_eq hH_eq
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let d_star : ℕ := Qs.natDegree
  let M_Q : ℝ := (Q.map (Int.castRingHom ℂ)).mahlerMeasure
  let L_Qs : ℝ := ((Qs.natDegree : ℝ) + 1) * (2 : ℝ) ^ Qs.natDegree * (3 * M_Q)
  have hH1 : 1 ≤ PiTower.Round8BivariateGelfondResultant.polyNorm Q :=
    PiTower.Round8BivariateGelfondResultant.one_le_polyNorm_of_ne_zero hQ_ne
  have hMQ_ge1 : 1 ≤ M_Q := by
    have hlc := (Q.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    have h1 : (1 : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact h1.trans hlc
  have hMQ_le : M_Q ≤ ((Q.natDegree : ℝ) + 1) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
    have hm := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sum_norm_coeff
    have hsum_le : (Q.map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) ≤
        ((Q.natDegree : ℝ) + 1) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
      rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ Int.cast_injective]
      have hterm : ∀ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖ ≤
          (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
        intro i hi
        rw [Polynomial.coeff_map]
        change ‖((Q.coeff i : ℤ) : ℂ)‖ ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hi
      have hcard : Q.support.card ≤ Q.natDegree + 1 := by
        have hsub : Q.support ⊆ Finset.range (Q.natDegree + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      calc ∑ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖
          ≤ ∑ _i ∈ Q.support, (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := Finset.sum_le_sum hterm
        _ = (Q.support.card : ℝ) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ((Q.natDegree : ℝ) + 1) * (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ) := by
            gcongr; exact_mod_cast hcard
    exact hm.trans hsum_le
  obtain ⟨hh5, hb15, hR₀_ge, hu_ge, hd_heff, hdstar_heff, hRu, hR₀_lb, hu_exp, _,
      hKL_exp, hT_exp, hB_exp1, hB_exp2, hLQs_ge1, hLQs_bd⟩ :=
    two_pow_sqrt2_param_bridge Q.natDegree Qs.natDegree
      (PiTower.Round8BivariateGelfondResultant.polyNorm Q) h_eff b R₀ R₁ u T K L D₀ D₁ q_deg B_pigeon M_Q L_Qs
      hQ_deg hQs_deg hQs_deg_le hH1 hB1 hh_eff_eq hb_eq hR₀_eq hR₁_eq hu_eq hT_eq hK_eq hL_eq
      hD₀_eq hD₁_eq hq_eq hMQ_ge1 hMQ_le hB_bd rfl
  let B_Q : ℝ := 2 * ((Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ Qs.natDegree *
    L_Qs ^ (2 * Qs.natDegree) * (((Qs.natDegree : ℝ) + 1) * (B_pigeon : ℝ)) ^ (2 * Qs.natDegree)
  let C_P1 : ℝ := (K : ℝ) * (L : ℝ) * (Qs.natDegree : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
    (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ)
  let C_dvd1 : ℝ := 3 * ((D₁ : ℝ) + 1) ^ 2 * C_P1 * (8 : ℝ) ^ D₁
  let M_rad : ℝ := (u : ℝ) / 4
  let r_c2 : ℝ := 3 * (R₁ : ℝ)
  let M_R2 : ℝ := ((K * L * Qs.natDegree : ℕ) : ℝ) * (B_pigeon : ℝ) * (4 : ℝ) ^ Qs.natDegree *
    Real.exp (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2 * (M_rad * r_c2))
  let F_pre : ℝ := B_Q * (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
    (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ)
  obtain ⟨hineq1, hineq2⟩ := two_pow_sqrt2_case2_ineq Q.natDegree Qs.natDegree h_eff b R₀ R₁ u T K L D₁ B_pigeon L_Qs
    hQs_deg hQs_deg_le hh5 hb15 hd_heff hR₀_ge hRu hR₀_lb hR₁_eq hu_eq hT_eq hK_eq hL_eq hD₁_eq
    hu_exp hKL_exp hB_exp1 hB_exp2 hLQs_ge1 hLQs_bd
  change (F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) < 1 / 2) at hineq1
  change (F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
      ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
    Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) < 1 / 2) at hineq2
  have hR₀_ge1 : 1 ≤ R₀ := by linarith only [hR₀_ge]
  have hu_ge1 : 1 ≤ u := by linarith only [hu_ge]
  have hR₁_ge1 : 1 ≤ R₁ := by rw [hR₁_eq]; linarith only [hR₀_ge1]
  have hK1 : 1 ≤ K := by
    have : 1 ≤ R₀ * u := Nat.mul_pos hR₀_ge1 hu_ge1
    rw [hK_eq]; nlinarith only [this]
  have hL1 : 1 ≤ L := by
    have : 1 ≤ R₀ * u := Nat.mul_pos hR₀_ge1 hu_ge1
    rw [hL_eq]; nlinarith only [this]
  have hT1 : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by norm_num) (pow_pos hu_ge1 2)
  have hKL1 : 1 ≤ K + 2 * L := by omega
  have hBQ_ge1 : 1 ≤ B_Q := by
    have hd1 : (1 : ℝ) ≤ (Qs.natDegree : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 Qs.natDegree
    have h4p : (1 : ℝ) ≤ (4 : ℝ) ^ Qs.natDegree := one_le_pow₀ (by norm_num)
    have hLp : (1 : ℝ) ≤ L_Qs ^ (2 * Qs.natDegree) := one_le_pow₀ hLQs_ge1
    have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    have hBp : (1 : ℝ) ≤ (((Qs.natDegree : ℝ) + 1) * (B_pigeon : ℝ)) ^ (2 * Qs.natDegree) := by
      refine one_le_pow₀ ?_
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ ((Qs.natDegree : ℝ) + 1) * (B_pigeon : ℝ) := mul_le_mul hd1 hBp1 zero_le_one (by positivity)
    dsimp only [B_Q]
    have ha : (1 : ℝ) ≤ 2 * ((Qs.natDegree : ℝ) + 1) := by linarith only [hd1]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * ((Qs.natDegree : ℝ) + 1) * (4 : ℝ) ^ Qs.natDegree * L_Qs ^ (2 * Qs.natDegree) *
          (((Qs.natDegree : ℝ) + 1) * (B_pigeon : ℝ)) ^ (2 * Qs.natDegree) := by gcongr
  have hCP1_ge1 : 1 ≤ C_P1 := by
    have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hl : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hd : (1 : ℝ) ≤ (d_star : ℝ) := by exact_mod_cast hQs_deg
    have hkl : (1 : ℝ) ≤ ((K : ℝ) + 2 * (L : ℝ)) ^ T := one_le_pow₀ (by linarith only [hk, hl])
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) := one_le_pow₀ (by norm_num)
    have hbp : (1 : ℝ) ≤ (B_pigeon : ℝ) := by exact_mod_cast hB1
    dsimp only [C_P1]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ (K : ℝ) * (L : ℝ) * (d_star : ℝ) * ((K : ℝ) + 2 * (L : ℝ)) ^ T *
          (2 : ℝ) ^ (K * R₁ + 2 * L * R₁) * (B_pigeon : ℝ) := by gcongr
  have hCdvd1_ge1 : 1 ≤ C_dvd1 := by
    have hD1 : (1 : ℝ) ≤ (D₁ : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 D₁
    have hD2 : (1 : ℝ) ≤ ((D₁ : ℝ) + 1) ^ 2 := one_le_pow₀ hD1
    have h8p : (1 : ℝ) ≤ (8 : ℝ) ^ D₁ := one_le_pow₀ (by norm_num)
    dsimp only [C_dvd1]
    have h3 : (1 : ℝ) ≤ 3 := by norm_num
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 3 * ((D₁ : ℝ) + 1) ^ 2 * C_P1 * (8 : ℝ) ^ D₁ := by gcongr
  have hFpre_ge_BQ : B_Q ≤ F_pre := by
    have hlog := half_lt_log_two
    have hlog1 := log_two_le_one
    have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog
    have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hl : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hnum_ge1 : (1 : ℝ) ≤ (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) := by
      refine one_le_pow₀ ?_
      rw [le_div_iff₀ hlog_pos]
      linarith only [hk, hl, hlog1]
    have hom_ge1 : (1 : ℝ) ≤ (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) := by
      refine one_le_pow₀ ?_
      have hKL3 : (3 : ℝ) ≤ (K : ℝ) + 2 * (L : ℝ) := by linarith only [hk, hl]
      nlinarith only [hKL3, hlog]
    have hfac_ge1 : (1 : ℝ) ≤ ((K * L).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (K * L)
    dsimp only [F_pre]
    have hprod : (1 : ℝ) ≤ (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
        (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) := by
      have h12 : (1 : ℝ) ≤ (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
          (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) := by nlinarith only [hnum_ge1, hom_ge1]
      nlinarith only [h12, hfac_ge1]
    calc B_Q = B_Q * 1 := (mul_one B_Q).symm
      _ ≤ B_Q * ((3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) *
          (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (zero_le_one.trans hBQ_ge1)
      _ = _ := by ring
  have hBQ_small : B_Q * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤ 1 := by
    have hF_nn : 0 ≤ F_pre := zero_le_one.trans (hBQ_ge1.trans hFpre_ge_BQ)
    have htail_ge1 : (1 : ℝ) ≤ 2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) := by
      have hR1_r1 : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁_ge1
      have hR2 : (1 : ℝ) ≤ (R₁ ^ 2 : ℝ) := one_le_pow₀ hR1_r1
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) := one_le_pow₀ (by norm_num)
      have hM1 : (1 : ℝ) ≤ M_rad + 1 := by
        have : (20 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by linarith only [hu_ge] : 20 ≤ u)
        dsimp only [M_rad]; linarith only [this]
      have hrc1 : (1 : ℝ) ≤ r_c2 := by dsimp only [r_c2]; linarith only [hR1_r1]
      have h6R1 : (1 : ℝ) ≤ ((6 * (R₁ : ℝ))⁻¹)⁻¹ := by rw [inv_inv]; linarith only [hR1_r1]
      have hdiv1 : (1 : ℝ) ≤ (M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹ := by
        rw [div_eq_mul_inv]
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ (M_rad + 1) * r_c2 * ((6 * (R₁ : ℝ))⁻¹)⁻¹ := by gcongr
      have hbp : (1 : ℝ) ≤ ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) :=
        one_le_pow₀ hdiv1
      have h1 : 1 ≤ 2 * C_dvd1 * (R₁ ^ 2 : ℝ) := by nlinarith only [hCdvd1_ge1, hR2]
      have h2 : 1 ≤ 2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) := by
        nlinarith only [h1, h2p]
      nlinarith only [h2, hbp]
    have h1 : B_Q * ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤
        F_pre * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
      mul_le_mul hFpre_ge_BQ hQs_small (norm_nonneg _) hF_nn
    have h2 : F_pre * Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤
        F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      rw [mul_assoc F_pre]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_pos _).le htail_ge1) hF_nn |>.trans_eq (by ring)
    linarith only [h1, h2, hineq2]
  obtain ⟨k₀, l₀, j₀, hklj_ne⟩ := hc_ne
  obtain ⟨zStar, hzStar_norm, hzStar_lb⟩ := exists_norm_auxFn_closedBall_one_ge
    hK1 hL1 hQs_deg c hc_bd k₀ l₀ j₀ hklj_ne hQs_prim hQs_irred hQs_deg rfl
    hMQ_ge1 hQs_pos_ub hQs_neg_ub hBQ_small
  have h1_le : 1 ≤ F_pre * ‖auxFn K L d_star c α₀ zStar‖ := by
    have hlog := half_lt_log_two
    have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog
    have hk : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hl : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hpre_pos : 0 < (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) := by
      exact pow_pos (div_pos (by positivity) hlog_pos) _
    have hBQ_pos : 0 < B_Q := lt_of_lt_of_le zero_lt_one hBQ_ge1
    have hmul_pos : 0 < B_Q⁻¹ * (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L) :=
      mul_pos (inv_pos.mpr hBQ_pos) (pow_pos (div_pos hlog_pos (by positivity)) _)
    have hcancel : F_pre * (B_Q⁻¹ * (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L)) =
        (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ) := by
      have hdiv_ne : (3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L) ≠ 0 := hpre_pos.ne'
      have heq_inv : (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L) =
          ((3 * ((K : ℝ) + (L : ℝ)) / Real.log 2) ^ (K * L))⁻¹ := by
        rw [← inv_pow, inv_div]
      dsimp only [F_pre]
      rw [heq_inv]
      field_simp [hBQ_pos.ne', hdiv_ne]
    calc (1 : ℝ) = 1 := rfl
      _ ≤ (F_pre * (B_Q⁻¹ * (Real.log 2 / (3 * ((K : ℝ) + (L : ℝ)))) ^ (K * L))) *
          ((2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ))⁻¹ := by
            have hden_pos : 0 < (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) *
                ((K * L).factorial : ℝ) := by
              have hfac_pos : (0 : ℝ) < ((K * L).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
              exact mul_pos (pow_pos (by positivity) _) hfac_pos
            rw [hcancel, mul_inv_cancel₀ hden_pos.ne']
      _ ≤ (F_pre * (((2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) *
            ((K * L).factorial : ℝ)) * ‖auxFn K L d_star c α₀ zStar‖)) *
          ((2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) * ((K * L).factorial : ℝ))⁻¹ := by
            have hF_nn : 0 ≤ F_pre := zero_le_one.trans (hBQ_ge1.trans hFpre_ge_BQ)
            have hden_pos : 0 < (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) *
                ((K * L).factorial : ℝ) := by
              have hfac_pos : (0 : ℝ) < ((K * L).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
              exact mul_pos (pow_pos (by positivity) _) hfac_pos
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzStar_lb hF_nn) (inv_nonneg.mpr hden_pos.le)
      _ = F_pre * ‖auxFn K L d_star c α₀ zStar‖ := by
            have hden_pos : 0 < (2 * (((K : ℝ) + 2 * (L : ℝ)) * Real.log 2)) ^ (K * L) *
                ((K * L).factorial : ℝ) := by
              have hfac_pos : (0 : ℝ) < ((K * L).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
              exact mul_pos (pow_pos (by positivity) _) hfac_pos
            field_simp [hden_pos.ne']
  let ε₂ : ℝ := C_dvd1 * ‖(Qs.map z2ToComplexPos).eval α₀‖
  have hSchwarz2 : ‖auxFn K L d_star c α₀ zStar‖ ≤
      M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) +
      2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) := by
    have hZ_card : (z2GridSet R₁).card = R₁ ^ 2 := by rw [z2GridSet_card]; ring
    have hr_pos : 0 < r_c2 := by dsimp only [r_c2]; positivity
    have hδ_pos : 0 < (6 * (R₁ : ℝ))⁻¹ := by positivity
    have hδ_le1 : (6 * (R₁ : ℝ))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      exact_mod_cast (by linarith only [hR₁_ge1] : 1 ≤ 6 * R₁)
    have hδr : (6 * (R₁ : ℝ))⁻¹ ≤ 6 * r_c2 := by
      have h1 : 1 ≤ 6 * r_c2 := by
        dsimp only [r_c2]; exact_mod_cast (by linarith only [hR₁_ge1] : 1 ≤ 6 * (3 * R₁))
      exact hδ_le1.trans h1
    have hM_rad : 5 ≤ M_rad := by
      have hu20 : (20 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by linarith only [hu_ge] : 20 ≤ u)
      dsimp only [M_rad]; linarith only [hu20]
    have hZ_norm : ∀ a ∈ z2GridSet R₁, ‖a‖ ≤ r_c2 := by
      intro a ha
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r ≤ R₁ := ((Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp).le
      have hs : s ≤ R₁ := ((Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp).le
      exact norm_z2GridPt_le r s R₁ hr hs
    have hderiv_van : ∀ a ∈ z2GridSet R₁, ∀ t < T,
        ‖iteratedDeriv t (auxFn K L d_star c α₀) a‖ ≤ ε₂ := by
      intro a ha t ht
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      have hr : r < R₁ := (Finset.mem_product.mp hmem).1 |> Finset.mem_range.mp
      have hs : s < R₁ := (Finset.mem_product.mp hmem).2 |> Finset.mem_range.mp
      have hQs_ne : Qs ≠ 0 := by intro h0; rw [h0] at hQs_deg; norm_num at hQs_deg
      have hD : K * s + L * r + d_star ≤ D₁ := by
        have : K * s + L * r ≤ K * R₁ + L * R₁ := by gcongr
        rw [hD₁_eq]; omega
      exact norm_iteratedDeriv_auxFn_of_dvd c hc_bd hQs_ne hQs_pos_lb hr.le hs.le hD ht.le
        hKL1 (hvanish1 r s t hr hs ht)
    have hcircle : ∀ w : ℂ, ‖w‖ = M_rad * r_c2 → ‖auxFn K L d_star c α₀ w‖ ≤ M_R2 := by
      intro w hw
      have hMR_nn : 0 ≤ M_rad * r_c2 := by dsimp only [M_rad, r_c2]; positivity
      exact norm_auxFn_le c hc_bd hMR_nn hw.le
    have hMR_nn : 0 ≤ M_R2 := by dsimp only [M_R2]; positivity
    have hε_nn : 0 ≤ ε₂ := mul_nonneg (zero_le_one.trans hCdvd1_ge1) (norm_nonneg _)
    have hzStar_r : ‖zStar‖ ≤ r_c2 := by
      have hrc1 : (1 : ℝ) ≤ r_c2 := by
        dsimp only [r_c2]; exact_mod_cast (by linarith only [hR₁_ge1] : 1 ≤ 3 * R₁)
      exact hzStar_norm.trans hrc1
    have h := approx_schwarz_interpolation_bound_mult_sep_rad
      (differentiable_auxFn K L d_star c α₀)
      (z2GridSet R₁) (z2GridSet_nonempty hR₁_ge1) hT1 hr_pos hδ_pos hδ_le1 hδr
      hM_rad hZ_norm (z2GridSet_sep hR₁_ge1) hMR_nn hε_nn hderiv_van hcircle hzStar_r
    simpa only [hZ_card, Nat.cast_pow] using h
  have hlt1 : F_pre * ‖auxFn K L d_star c α₀ zStar‖ < 1 := by
    have hF_nn : 0 ≤ F_pre := zero_le_one.trans (hBQ_ge1.trans hFpre_ge_BQ)
    have hup := mul_le_mul_of_nonneg_left hSchwarz2 hF_nn
    have hsplit : F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T) +
        2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) =
        F_pre * (M_R2 * (2 / (M_rad - 1)) ^ (R₁ ^ 2 * T)) +
        F_pre * (2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) := by ring
    have hp2 : F_pre * (2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
        ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) < 1 / 2 := by
      have heq_lhs : F_pre * (2 * ε₂ * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) =
        (F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T))) *
          ‖(Qs.map z2ToComplexPos).eval α₀‖ := by dsimp only [ε₂]; ring
      have hfac_nn : 0 ≤ F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) := by
        have hM_nn : 0 ≤ ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T) := by
          dsimp only [M_rad, r_c2]; positivity
        have h1 : 0 ≤ 2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hCdvd1_ge1))
            (pow_nonneg (Nat.cast_nonneg _) 2)) (pow_nonneg (by norm_num) _)
        exact mul_nonneg hF_nn (mul_nonneg h1 hM_nn)
      have hmul : (F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T))) *
          ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤
        F_pre * (2 * C_dvd1 * (R₁ ^ 2 : ℝ) * (2 : ℝ) ^ ((R₁ ^ 2 + 2) * T) *
          ((M_rad + 1) * r_c2 / (6 * (R₁ : ℝ))⁻¹) ^ ((R₁ ^ 2 + 2) * T)) *
          Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hQs_small hfac_nn
      rw [heq_lhs]
      exact hmul.trans_lt hineq2
    linarith only [hup, hsplit, hineq1, hp2]
  linarith only [h1_le, hlt1]

/-- Core effective transcendence measure for primitive irreducible `Q : ℤ[X]` at `2^√2`. -/
theorem irreducible_two_pow_sqrt2_measure_core {Q : ℤ[X]}
    (hQ_prim : Q.IsPrimitive) (hQ_irred : Irreducible Q) (hQ_deg : 1 ≤ Q.natDegree) :
    let d : ℝ := (Q.natDegree : ℝ)
    let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
    Real.exp (-(2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q‖ := by
  intro d_r H_r
  by_contra hlt
  push Not at hlt
  let α₀ : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
  let d : ℕ := Q.natDegree
  let H : ℕ := PiTower.Round8BivariateGelfondResultant.polyNorm Q
  let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 2
  let b : ℕ := Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + 10
  let R₀ : ℕ := 100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)
  let R₁ : ℕ := 16 * R₀
  let u : ℕ := 1000 * h_eff
  let T : ℕ := 6 * u ^ 2
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  have hH1 : 1 ≤ H := PiTower.Round8BivariateGelfondResultant.one_le_polyNorm_of_ne_zero hQ_ne
  have hMQ_ge1 : (1 : ℝ) ≤ (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
    have hlc := (Q.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure
    have h1 : (1 : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
      change (1 : ℝ) ≤ ‖((Q.leadingCoeff : ℤ) : ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
    exact h1.trans hlc
  have hMQ_le : (Q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((d : ℝ) + 1) * (H : ℝ) := by
    have hm := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sum_norm_coeff
    have hsum_le : (Q.map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) ≤ ((d : ℝ) + 1) * (H : ℝ) := by
      rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ Int.cast_injective]
      have hterm : ∀ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖ ≤ (H : ℝ) := by
        intro i hi
        rw [Polynomial.coeff_map]
        change ‖((Q.coeff i : ℤ) : ℂ)‖ ≤ (H : ℝ)
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hi
      have hcard : Q.support.card ≤ d + 1 := by
        have hsub : Q.support ⊆ Finset.range (d + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      calc ∑ i ∈ Q.support, ‖(Q.map (Int.castRingHom ℂ)).coeff i‖
          ≤ ∑ _i ∈ Q.support, (H : ℝ) := Finset.sum_le_sum hterm
        _ = (Q.support.card : ℝ) * (H : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (H : ℝ) := by gcongr; exact_mod_cast hcard
    exact hm.trans hsum_le
  have hE_le := (two_pow_sqrt2_basic_param_ineq d 1 H h_eff b R₀ R₁ u T (6 * R₀ * u) (6 * R₀ * u)
    (6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + 1) (6 * R₀ * u * R₁ + 6 * R₀ * u * R₁ + 1)
    ((6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + 1) / 1 + 1) (Q.map (Int.castRingHom ℂ)).mahlerMeasure
    hQ_deg (le_refl 1) hQ_deg hH1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hMQ_ge1 hMQ_le).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ_exp : ‖Polynomial.aeval α₀ Q‖ < Real.exp (-10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    refine hlt.trans_le (Real.exp_le_exp.mpr ?_)
    have hE' : 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
        (2 * 10 ^ 18 : ℝ) * d_r * (Real.log (H_r + 2) + d_r) ^ 2 *
          (Real.log (d_r * Real.log (H_r + 2) + 100)) ^ 2 := hE_le
    linarith only [hE']
  have hQ_small1 : ‖Polynomial.aeval α₀ Q‖ ≤ 1 := by
    have hnn : 0 ≤ 10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by positivity
    exact hQ_exp.le.trans (Real.exp_le_one_iff.mpr (by linarith only [hnn]))
  obtain ⟨Qs, hQs_prim, hQs_irred, hQs_deg, hQs_deg_le, hQs_dvd, hQs_norm_sq,
      hQs_pos_lb, _, hQs_pos_ub, hQs_neg_ub, hM_prod⟩ :=
    exists_zsqrtd_prim_irred_factor_of_int_irred Q hQ_prim hQ_irred hQ_deg α₀ hQ_small1
  have hQs_small : ‖(Qs.map z2ToComplexPos).eval α₀‖ ≤
      Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    have hsq : ‖(Qs.map z2ToComplexPos).eval α₀‖ ^ 2 ≤
        (Real.exp (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]
      calc ‖(Qs.map z2ToComplexPos).eval α₀‖ ^ 2 ≤ ‖Polynomial.aeval α₀ Q‖ := hQs_norm_sq
        _ ≤ Real.exp (-10000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := hQ_exp.le
        _ = Real.exp ((2 : ℕ) * (-5000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) := by ring_nf
    exact (abs_le_of_sq_le_sq' hsq (Real.exp_pos _).le).2
  obtain ⟨B_pigeon, c, hB1, hB_bd, hc_ne, hc_bd, hvanish0⟩ :=
    exists_nonzero_coeff_vanish_grid Q hQ_ne hQ_deg Qs hQs_prim hQs_irred hQs_deg hQs_deg_le
      hQs_dvd hM_prod
  by_cases hgrid : ∀ r₁ s₁ t₁, r₁ < R₁ → s₁ < R₁ → t₁ < T →
      Qs ∣ derivPolyZ2 (6 * R₀ * u) (6 * R₀ * u) Qs.natDegree c r₁ s₁ t₁
  · exact irreducible_two_pow_sqrt2_case2 Q hQ_ne hQ_deg Qs hQs_prim hQs_irred hQs_deg hQs_deg_le
      hQs_pos_lb hQs_pos_ub hQs_neg_ub d Qs.natDegree H h_eff b R₀ R₁ u T (6 * R₀ * u) (6 * R₀ * u)
      (6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + Qs.natDegree)
      (6 * R₀ * u * R₁ + 6 * R₀ * u * R₁ + Qs.natDegree)
      ((6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + Qs.natDegree) / Qs.natDegree + 1)
      B_pigeon rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hB1 c hB_bd hc_ne hc_bd hgrid hQs_small
  · push Not at hgrid
    exact irreducible_two_pow_sqrt2_case1 Q hQ_ne hQ_deg Qs hQs_prim hQs_irred hQs_deg hQs_deg_le
      hQs_pos_lb hQs_pos_ub hQs_neg_ub d Qs.natDegree H h_eff b R₀ R₁ u T (6 * R₀ * u) (6 * R₀ * u)
      (6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + Qs.natDegree)
      (6 * R₀ * u * R₁ + 6 * R₀ * u * R₁ + Qs.natDegree)
      ((6 * R₀ * u * R₀ + 6 * R₀ * u * R₀ + Qs.natDegree) / Qs.natDegree + 1)
      B_pigeon rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hB1 c hB_bd hc_bd hvanish0 hgrid hQs_small

/-- Unconditional zero-threshold effective transcendence measure for irreducible `Q : ℤ[X]` over `ℚ`
evaluated at `2^√2`. -/
theorem irreducible_two_pow_sqrt2_measure {Q : ℤ[X]}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ))) :
    let d : ℝ := (Q.natDegree : ℝ)
    let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
    Real.exp (-(2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q‖ := by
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
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    have hu : IsUnit (Polynomial.C (Q.content : ℚ)) :=
      Polynomial.isUnit_C.mpr (Ne.isUnit (Int.cast_ne_zero.mpr hcont_ne))
    rw [hmap] at hQ_irred
    exact (irreducible_isUnit_mul hu).mp hQ_irred
  have hQ₀_irred : Irreducible Q₀ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hQ₀_prim).mpr hQ₀_irred_rat
  have hpolyNorm_le : PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ ≤
      PiTower.Round8BivariateGelfondResultant.polyNorm Q := by
    unfold PiTower.Round8BivariateGelfondResultant.polyNorm
    refine Finset.sup_le fun i _ => ?_
    have hcoeff : Q.coeff i = Q.content * Q₀.coeff i := by
      conv_lhs => rw [← hQ_eq]
      rw [Polynomial.coeff_C_mul]
    have h1 : (Q₀.coeff i).natAbs ≤ (Q.coeff i).natAbs := by
      rw [hcoeff, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hcont_ne)
    by_cases h0 : Q.coeff i = 0
    · have hQ₀_c0 : Q₀.coeff i = 0 := by
        rw [h0] at hcoeff
        exact (mul_eq_zero.mp hcoeff.symm).resolve_left hcont_ne
      simp [hQ₀_c0]
    · have hi_mem : i ∈ Q.support := Polynomial.mem_support_iff.mpr h0
      exact h1.trans (Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hi_mem)
  have hcore := irreducible_two_pow_sqrt2_measure_core hQ₀_prim hQ₀_irred hQ₀_deg
  have heval_le : ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q₀‖ ≤
      ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q‖ := by
    have hev : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q =
        ((Q.content : ℤ) : ℂ) * Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q₀ := by
      conv_lhs => rw [← hQ_eq]
      rw [map_mul, Polynomial.aeval_C]
      rfl
    have hc1 : (1 : ℝ) ≤ ‖((Q.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc1
  have hH₀_le : (PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) ≤ H := by
    dsimp only [H]; exact_mod_cast hpolyNorm_le
  have hH₀_nn : (0 : ℝ) ≤ (PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) :=
    Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hlog_le : Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) ≤
      Real.log (H + 2) := Real.log_le_log (by linarith only [hH₀_nn]) (by linarith only [hH₀_le])
  have hlog0_nn : 0 ≤ Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [hH₀_nn])
  have hlogH_nn : 0 ≤ Real.log (H + 2) := hlog0_nn.trans hlog_le
  have harg0_nn : 0 ≤ d * Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) :=
    mul_nonneg hd_nn hlog0_nn
  have hlogB_le :
      Real.log (d * Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + 100) ≤
      Real.log (d * Real.log (H + 2) + 100) := by
    refine Real.log_le_log (by linarith only [harg0_nn]) ?_
    gcongr
  have hlogB0_nn :
      0 ≤ Real.log (d * Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + 100) :=
    Real.log_nonneg (by linarith only [harg0_nn])
  have hexp_mono : -(2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
      -(2 * 10 ^ 18 : ℝ) * (Q₀.natDegree : ℝ) *
        (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) +
          (Q₀.natDegree : ℝ)) ^ 2 *
        (Real.log ((Q₀.natDegree : ℝ) *
          Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2 := by
    rw [hQ₀_deg_eq]
    change -(2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
      -(2 * 10 ^ 18 : ℝ) * d *
        (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + d) ^ 2 *
        (Real.log (d *
          Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2
    have h1 : (Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + d) ^ 2 *
        (Real.log (d *
          Real.log ((PiTower.Round8BivariateGelfondResultant.polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2 ≤
        (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg hlog0_nn hd_nn) (add_le_add hlog_le (le_refl d)) 2)
        (pow_le_pow_left₀ hlogB0_nn hlogB_le 2) (pow_nonneg hlogB0_nn 2)
        (pow_nonneg (add_nonneg hlogH_nn hd_nn) 2)
    have hpref : 0 ≤ (2 * 10 ^ 18 : ℝ) * d := mul_nonneg (by positivity) hd_nn
    have h2 := mul_le_mul_of_nonneg_left h1 hpref
    linarith only [h2]
  exact ((Real.exp_le_exp.mpr hexp_mono).trans hcore).trans heval_le

end IrreducibleTwoPowSqrt2Measure

/-! ### Section 4C: Mahler-Size Reduction & `HasPolyTranscendenceMeasureGenExp` (`A_d = 1, A_H = 2, B = 2`) -/

section TwoPowSqrt2MahlerReduction

private noncomputable def c_irred_twosqrt2 : ℝ := 2 * 10 ^ 20

private noncomputable def c_mahler_twosqrt2 : ℝ :=
  c_irred_twosqrt2 +
    PiTower.SylvesterResultantAndGelfond.gelfondConst (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)

private theorem one_le_log_hundred_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) ≤ Real.log (x + 100) := by
  have h1 : Real.exp 1 ≤ x + 100 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith only [he3, hx]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (x + 100) := Real.log_le_log (Real.exp_pos 1) h1

/-- Mahler-size effective transcendence measure for irreducible `Q : ℤ[X]` at `2^√2`. -/
theorem irreducible_two_pow_sqrt2_measure_polySizeInt {Q : ℤ[X]}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ))) :
    Real.exp (-c_irred_twosqrt2 * (Q.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt Q) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt Q + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q‖ := by
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  let d : ℝ := (Q.natDegree : ℝ)
  let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm Q : ℝ)
  let tQ : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt Q
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hQ_deg
  have ht1 : 1 ≤ tQ := PiTower.SylvesterResultantAndGelfond.one_le_polySizeInt_of_pos_deg hQ_deg
  have hdt_nn : 0 ≤ d * tQ := by positivity
  have hd_le_tQ : d ≤ tQ := PiTower.SylvesterResultantAndGelfond.natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hnorm_le : H ≤ Real.exp tQ :=
    PiTower.Round8ElementaryEMeasure.polyNorm_le_exp_polySizeInt hQ_ne
  have hlogH2_le : Real.log (H + 2) ≤ 2 * tQ := by
    have h2e : (2 : ℝ) ≤ Real.exp tQ := by
      have h21 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact h21.trans (Real.exp_le_exp.mpr ht1)
    have hH2_le : H + 2 ≤ Real.exp (tQ + 1) := by
      rw [Real.exp_add]
      have h21 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      calc H + 2 ≤ Real.exp tQ + Real.exp tQ := by linarith only [hnorm_le, h2e]
        _ = Real.exp tQ * 2 := by ring
        _ ≤ Real.exp tQ * Real.exp 1 := mul_le_mul_of_nonneg_left h21 (Real.exp_pos tQ).le
    have h1 : Real.log (H + 2) ≤ tQ + 1 := by
      calc Real.log (H + 2) ≤ Real.log (Real.exp (tQ + 1)) :=
            Real.log_le_log (by positivity) hH2_le
        _ = tQ + 1 := Real.log_exp _
    linarith only [h1, ht1]
  have hlogH_nn : 0 ≤ Real.log (H + 2) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ H := Nat.cast_nonneg _
    linarith only [this]
  have hsum_le : Real.log (H + 2) + d ≤ 3 * tQ := by linarith only [hlogH2_le, hd_le_tQ]
  have hsum_sq : (Real.log (H + 2) + d) ^ 2 ≤ 9 * tQ ^ 2 := by
    have hsq : (Real.log (H + 2) + d) ^ 2 ≤ (3 * tQ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlogH_nn, hd1]) hsum_le 2
    linarith only [hsq]
  have hlogB_le : Real.log (d * Real.log (H + 2) + 100) ≤
      2 * Real.log (d * tQ + 100) := by
    have hin : d * Real.log (H + 2) + 100 ≤ (d * tQ + 100) ^ 2 := by
      have h1 : d * Real.log (H + 2) + 100 ≤ 2 * (d * tQ) + 100 := by
        have := mul_le_mul_of_nonneg_left hlogH2_le (by linarith only [hd1])
        linarith only [this]
      have h2 : 2 * (d * tQ) + 100 ≤ (d * tQ + 100) ^ 2 := by
        nlinarith only [hdt_nn]
      exact h1.trans h2
    calc Real.log (d * Real.log (H + 2) + 100)
        ≤ Real.log ((d * tQ + 100) ^ 2) :=
          Real.log_le_log (by positivity) hin
      _ = 2 * Real.log (d * tQ + 100) := by rw [Real.log_pow]; norm_num
  have hlogB_nn : 0 ≤ Real.log (d * Real.log (H + 2) + 100) :=
    Real.log_nonneg (by nlinarith only [hd1, hlogH_nn])
  have hlogB_sq : (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
      4 * (Real.log (d * tQ + 100)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlogB_nn hlogB_le 2
    linarith only [hsq]
  have hexp_le : -c_irred_twosqrt2 * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 ≤
      -(2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 := by
    have hprod : (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by
      calc (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2
          ≤ (9 * tQ ^ 2) * (4 * (Real.log (d * tQ + 100)) ^ 2) :=
            mul_le_mul hsum_sq hlogB_sq (pow_nonneg hlogB_nn 2) (by positivity)
        _ = 36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by ring
    have h36 : 36 * (2 * 10 ^ 18 : ℝ) ≤ c_irred_twosqrt2 := by
      dsimp only [c_irred_twosqrt2]; norm_num
    have hmain : (2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
          (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        c_irred_twosqrt2 * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by
      calc (2 * 10 ^ 18 : ℝ) * d * (Real.log (H + 2) + d) ^ 2 *
            (Real.log (d * Real.log (H + 2) + 100)) ^ 2
          = ((2 * 10 ^ 18 : ℝ) * d) *
              ((Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2) := by ring
        _ ≤ ((2 * 10 ^ 18 : ℝ) * d) * (36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (36 * (2 * 10 ^ 18 : ℝ)) * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by ring
        _ ≤ c_irred_twosqrt2 * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by gcongr
    linarith only [hmain]
  have hirred := irreducible_two_pow_sqrt2_measure hQ_deg hQ_irred
  dsimp only at hirred
  exact (Real.exp_le_exp.mpr hexp_le).trans hirred

private theorem norm_aeval_primPart_const_eq_one {B : ℤ[X]}
    (hB_prim : B.IsPrimitive) (hB_deg : B.natDegree = 0) (ω : ℂ) :
    ‖Polynomial.aeval ω B‖ = 1 := by
  have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB_deg
  have hcont : B.content = 1 := hB_prim.content_eq_one
  have hu : IsUnit (B.coeff 0) := by
    rw [hB_eq, Polynomial.content_C] at hcont
    exact normalize_eq_one.mp hcont
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · rw [hB_eq, h1, Polynomial.aeval_C, eq_intCast]; norm_num
  · rw [hB_eq, hm1, Polynomial.aeval_C, eq_intCast]; norm_num

private theorem primitive_two_pow_sqrt2_measure_polySizeInt :
    ∀ n : ℕ, ∀ P : ℤ[X], P.IsPrimitive → 1 ≤ P.natDegree → P.natDegree ≤ n →
      Real.exp (-c_mahler_twosqrt2 * (P.natDegree : ℝ) *
          (PiTower.SylvesterResultantAndGelfond.polySizeInt P) ^ 2 *
          (Real.log ((P.natDegree : ℝ) *
            PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100)) ^ 2) ≤
        ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) P‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_prim hP_deg hP_le
    let ω : ℂ := ((2 : ℝ) ^ Real.sqrt 2 : ℝ)
    have hP_ne : P ≠ 0 := hP_prim.ne_zero
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hPB, hcop⟩ :=
      PiTower.SylvesterResultantAndGelfond.exists_primitive_irreducible_primary_split hP_prim hP_deg
    have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
    have hB_ne : B ≠ 0 := hB_prim.ne_zero
    let A : ℤ[X] := Q ^ e
    have hA_ne : A ≠ 0 := pow_ne_zero e hQ_ne
    have hA_deg_eq : A.natDegree = e * Q.natDegree := by
      dsimp only [A]; rw [Polynomial.natDegree_pow]
    have hA_deg1 : 1 ≤ A.natDegree := by
      rw [hA_deg_eq]; exact Nat.mul_pos he1 hQ_deg
    have hP_deg_eq : P.natDegree = A.natDegree + B.natDegree := by
      rw [hPB]; exact Polynomial.natDegree_mul hA_ne hB_ne
    let tP : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt P
    let tQ : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt Q
    let tA : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt A
    let tB : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt B
    have htA_eq : tA = (e : ℝ) * tQ := by
      dsimp only [tA, A]; exact PiTower.SylvesterResultantAndGelfond.polySizeInt_pow hQ_ne e
    have htP_eq : tP = tA + tB := by
      dsimp only [tP, tA, tB]
      rw [hPB]
      exact PiTower.SylvesterResultantAndGelfond.polySizeInt_mul hA_ne hB_ne
    have htQ_nn : 0 ≤ tQ := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hQ_ne
    have htA_nn : 0 ≤ tA := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hA_ne
    have htB_nn : 0 ≤ tB := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hB_ne
    have htP1 : 1 ≤ tP := PiTower.SylvesterResultantAndGelfond.one_le_polySizeInt_of_pos_deg hP_deg
    have hLP_ge1 : 1 ≤ Real.log ((P.natDegree : ℝ) * tP + 100) :=
      one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans htP1))
    have hcm_pos : 0 < c_mahler_twosqrt2 := by
      dsimp only [c_mahler_twosqrt2, c_irred_twosqrt2]
      have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos ω
      positivity
    have hci_le_cm : c_irred_twosqrt2 ≤ c_mahler_twosqrt2 := by
      dsimp only [c_mahler_twosqrt2]
      linarith only [PiTower.SylvesterResultantAndGelfond.gelfondConst_pos ω]
    have hg_le_cm : PiTower.SylvesterResultantAndGelfond.gelfondConst ω ≤ c_mahler_twosqrt2 := by
      dsimp only [c_mahler_twosqrt2, c_irred_twosqrt2]; linarith
    have hA_lb : Real.exp (-c_irred_twosqrt2 * (Q.natDegree : ℝ) * tA * tQ *
        (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2) ≤ ‖Polynomial.aeval ω A‖ := by
      have hQ_lb := irreducible_two_pow_sqrt2_measure_polySizeInt hQ_deg hQ_irr
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hQ_lb e
      rw [← Real.exp_nat_mul] at hpow
      have hev : ‖Polynomial.aeval ω A‖ = ‖Polynomial.aeval ω Q‖ ^ e := by
        dsimp only [A]; rw [map_pow, norm_pow]
      rw [hev]
      refine le_trans (Real.exp_le_exp.mpr (le_of_eq ?_)) hpow
      rw [htA_eq]
      ring
    have hA_deg_le_P : Q.natDegree ≤ P.natDegree := by
      rw [hP_deg_eq, hA_deg_eq]
      have : Q.natDegree ≤ e * Q.natDegree := Nat.le_mul_of_pos_left Q.natDegree (by omega)
      omega
    have htQ_le_tA : tQ ≤ tA := by
      rw [htA_eq]
      have he_r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      exact le_mul_of_one_le_left htQ_nn he_r
    have htA_le_tP : tA ≤ tP := by linarith only [htP_eq, htB_nn]
    have htB_le_tP : tB ≤ tP := by linarith only [htP_eq, htA_nn]
    have hLQ_le_LP : Real.log ((Q.natDegree : ℝ) * tQ + 100) ≤
        Real.log ((P.natDegree : ℝ) * tP + 100) := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : (Q.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hA_deg_le_P
      have h2 : tQ ≤ tP := htQ_le_tA.trans htA_le_tP
      gcongr
    have hLQ_sq : (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2 ≤
        (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
      pow_le_pow_left₀ (one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) htQ_nn) |> le_trans zero_le_one)
        hLQ_le_LP 2
    have hA_lb_P : Real.exp (-c_irred_twosqrt2 * (A.natDegree : ℝ) * tA ^ 2 *
        (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) ≤ ‖Polynomial.aeval ω A‖ := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hA_lb
      have hQ_le_A : (Q.natDegree : ℝ) ≤ (A.natDegree : ℝ) := by
        rw [hA_deg_eq]
        exact_mod_cast Nat.le_mul_of_pos_left Q.natDegree (by omega)
      have h1 : c_irred_twosqrt2 * (Q.natDegree : ℝ) * tA * tQ *
            (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2 ≤
          c_irred_twosqrt2 * (A.natDegree : ℝ) * tA * tA *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        have hci_nn : 0 ≤ c_irred_twosqrt2 := by dsimp only [c_irred_twosqrt2]; norm_num
        gcongr
      linarith only [h1]
    have hP_eval : ‖Polynomial.aeval ω P‖ = ‖Polynomial.aeval ω A‖ * ‖Polynomial.aeval ω B‖ := by
      rw [hPB, map_mul, norm_mul]
    by_cases hB_deg0 : B.natDegree = 0
    · have hB1 : ‖Polynomial.aeval ω B‖ = 1 := norm_aeval_primPart_const_eq_one hB_prim hB_deg0 ω
      rw [hP_eval, hB1, mul_one]
      refine le_trans (Real.exp_le_exp.mpr ?_) hA_lb_P
      have hA_le_P : (A.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
        rw [hP_deg_eq]; exact_mod_cast Nat.le_add_right A.natDegree B.natDegree
      have hci_nn : 0 ≤ c_irred_twosqrt2 := by dsimp only [c_irred_twosqrt2]; norm_num
      have h1 : c_irred_twosqrt2 * (A.natDegree : ℝ) * tA ^ 2 *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
          c_mahler_twosqrt2 * (P.natDegree : ℝ) * tP ^ 2 *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        gcongr
      linarith only [h1]
    · have hB_deg1 : 1 ≤ B.natDegree := Nat.pos_of_ne_zero hB_deg0
      have hB_lt_n : B.natDegree < n := by
        have : B.natDegree < P.natDegree := by rw [hP_deg_eq]; omega
        omega
      have hB_lb := ih B.natDegree hB_lt_n B hB_prim hB_deg1 le_rfl
      have hLB_le_LP : Real.log ((B.natDegree : ℝ) * tB + 100) ≤
          Real.log ((P.natDegree : ℝ) * tP + 100) := by
        refine Real.log_le_log (by positivity) ?_
        have h1 : (B.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_left B.natDegree A.natDegree
        gcongr
      have hLB_sq : (Real.log ((B.natDegree : ℝ) * tB + 100)) ^ 2 ≤
          (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
        pow_le_pow_left₀ (one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) htB_nn) |> le_trans zero_le_one)
          hLB_le_LP 2
      have hB_lb_P : Real.exp (-c_mahler_twosqrt2 * (B.natDegree : ℝ) * tB ^ 2 *
          (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) ≤ ‖Polynomial.aeval ω B‖ := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hB_lb
        have h1 : c_mahler_twosqrt2 * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((B.natDegree : ℝ) * tB + 100)) ^ 2 ≤
            c_mahler_twosqrt2 * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          gcongr
        linarith only [h1]
      have hmax := PiTower.SylvesterResultantAndGelfond.coprime_max_eval_ge_exp_neg_polySize
        hA_deg1 hB_deg1 hcop ω
      have hP1_r : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_deg
      have hLP_sq1 : 1 ≤ (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 :=
        one_le_pow₀ hLP_ge1
      have hg_cross : PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB ≤
          c_mahler_twosqrt2 * (P.natDegree : ℝ) * (2 * tA * tB) *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        have h1 : PiTower.SylvesterResultantAndGelfond.gelfondConst ω * (tA * tB) ≤
            c_mahler_twosqrt2 * (2 * (tA * tB)) := by
          have : (tA * tB) ≤ 2 * (tA * tB) := by linarith only [mul_nonneg htA_nn htB_nn]
          exact mul_le_mul hg_le_cm this (mul_nonneg htA_nn htB_nn) hcm_pos.le
        have h2 : c_mahler_twosqrt2 * (2 * (tA * tB)) ≤
            c_mahler_twosqrt2 * (2 * (tA * tB)) * ((P.natDegree : ℝ) *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact one_le_mul_of_one_le_of_one_le hP1_r hLP_sq1
        calc PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB
            = PiTower.SylvesterResultantAndGelfond.gelfondConst ω * (tA * tB) := by ring
          _ ≤ c_mahler_twosqrt2 * (2 * (tA * tB)) * ((P.natDegree : ℝ) *
                (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) := h1.trans h2
          _ = c_mahler_twosqrt2 * (P.natDegree : ℝ) * (2 * tA * tB) *
                (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
      rcases le_total ‖Polynomial.aeval ω A‖ ‖Polynomial.aeval ω B‖ with hAB | hBA
      · have hB_ge : Real.exp (-(PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB)) ≤
            ‖Polynomial.aeval ω B‖ := by
          rwa [max_eq_right hAB] at hmax
        have hprod_lb := mul_le_mul hA_lb_P hB_ge (Real.exp_pos _).le (norm_nonneg _)
        rw [← Real.exp_add, ← hP_eval] at hprod_lb
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lb
        have hA_le_P : (A.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_right A.natDegree B.natDegree
        have hterm1 : c_irred_twosqrt2 * (A.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            c_mahler_twosqrt2 * (P.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          have hci_nn : 0 ≤ c_irred_twosqrt2 := by dsimp only [c_irred_twosqrt2]; norm_num
          gcongr
        have hsum_sq_eq : tA ^ 2 + 2 * tA * tB ≤ tP ^ 2 := by
          rw [htP_eq]; nlinarith only [sq_nonneg tB]
        have hcomb : c_irred_twosqrt2 * (A.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
            PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB ≤
            c_mahler_twosqrt2 * (P.natDegree : ℝ) * tP ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          calc c_irred_twosqrt2 * (A.natDegree : ℝ) * tA ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB
              ≤ c_mahler_twosqrt2 * (P.natDegree : ℝ) * tA ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                c_mahler_twosqrt2 * (P.natDegree : ℝ) * (2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := add_le_add hterm1 hg_cross
            _ = c_mahler_twosqrt2 * (P.natDegree : ℝ) * (tA ^ 2 + 2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
            _ ≤ c_mahler_twosqrt2 * (P.natDegree : ℝ) * tP ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        linarith only [hcomb]
      · have hA_ge : Real.exp (-(PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB)) ≤
            ‖Polynomial.aeval ω A‖ := by
          rwa [max_eq_left hBA] at hmax
        have hprod_lb := mul_le_mul hA_ge hB_lb_P (Real.exp_pos _).le (norm_nonneg _)
        rw [← Real.exp_add, ← hP_eval] at hprod_lb
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lb
        have hB_le_P : (B.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_left B.natDegree A.natDegree
        have hterm1 : c_mahler_twosqrt2 * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            c_mahler_twosqrt2 * (P.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          gcongr
        have hsum_sq_eq : tB ^ 2 + 2 * tA * tB ≤ tP ^ 2 := by
          rw [htP_eq]; nlinarith only [sq_nonneg tA]
        have hcomb : PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB +
            c_mahler_twosqrt2 * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            c_mahler_twosqrt2 * (P.natDegree : ℝ) * tP ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          calc PiTower.SylvesterResultantAndGelfond.gelfondConst ω * tA * tB +
                c_mahler_twosqrt2 * (B.natDegree : ℝ) * tB ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2
              ≤ c_mahler_twosqrt2 * (P.natDegree : ℝ) * (2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                c_mahler_twosqrt2 * (P.natDegree : ℝ) * tB ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := add_le_add hg_cross hterm1
            _ = c_mahler_twosqrt2 * (P.natDegree : ℝ) * (tB ^ 2 + 2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
            _ ≤ c_mahler_twosqrt2 * (P.natDegree : ℝ) * tP ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        linarith only [hcomb]

/-- General Mahler-size effective transcendence measure for any nonzero `R : ℤ[X]` of positive
degree evaluated at `2^√2`. -/
theorem general_two_pow_sqrt2_measure_polySizeInt {R : ℤ[X]} (hR_deg : 1 ≤ R.natDegree) :
    Real.exp (-c_mahler_twosqrt2 * (R.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt R) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * PiTower.SylvesterResultantAndGelfond.polySizeInt R + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R‖ := by
  have hR_ne : R ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)
  let P := R.primPart
  have hP_prim : P.IsPrimitive := R.isPrimitive_primPart
  have hP_deg_eq : P.natDegree = R.natDegree := R.natDegree_primPart
  have hP_deg : 1 ≤ P.natDegree := by omega
  have hR_eq : Polynomial.C R.content * P = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR_ne
  have hev_le : ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) P‖ ≤
      ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R‖ := by
    have hev : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R =
        ((R.content : ℤ) : ℂ) * Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) P := by
      conv_lhs => rw [← hR_eq]
      rw [map_mul, Polynomial.aeval_C]; rfl
    have hc1 : (1 : ℝ) ≤ ‖((R.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hcont_ne
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc1
  have htP_le : PiTower.SylvesterResultantAndGelfond.polySizeInt P ≤
      PiTower.SylvesterResultantAndGelfond.polySizeInt R :=
    PiTower.SylvesterResultantAndGelfond.polySizeInt_primPart_le hR_ne
  have htP_nn : 0 ≤ PiTower.SylvesterResultantAndGelfond.polySizeInt P :=
    PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hP_prim.ne_zero
  have hLP_le : Real.log ((P.natDegree : ℝ) *
        PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100) ≤
      Real.log ((R.natDegree : ℝ) *
        PiTower.SylvesterResultantAndGelfond.polySizeInt R + 100) := by
    refine Real.log_le_log (by positivity) ?_
    rw [hP_deg_eq]
    gcongr
  have hLP_nn : 0 ≤ Real.log ((P.natDegree : ℝ) *
      PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100) :=
    (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
  have hprim := primitive_two_pow_sqrt2_measure_polySizeInt P.natDegree P hP_prim hP_deg le_rfl
  refine le_trans (Real.exp_le_exp.mpr ?_) (hprim.trans hev_le)
  have hcm_nn : 0 ≤ c_mahler_twosqrt2 := by
    dsimp only [c_mahler_twosqrt2, c_irred_twosqrt2]
    have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos
      (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
    positivity
  have h1 : c_mahler_twosqrt2 * (P.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt P) ^ 2 *
        (Real.log ((P.natDegree : ℝ) *
          PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100)) ^ 2 ≤
      c_mahler_twosqrt2 * (R.natDegree : ℝ) *
        (PiTower.SylvesterResultantAndGelfond.polySizeInt R) ^ 2 *
        (Real.log ((R.natDegree : ℝ) *
          PiTower.SylvesterResultantAndGelfond.polySizeInt R + 100)) ^ 2 := by
    have hlog_mid_nn : 0 ≤ Real.log ((R.natDegree : ℝ) *
        PiTower.SylvesterResultantAndGelfond.polySizeInt P + 100) :=
      (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
    rw [hP_deg_eq]
    gcongr
  linarith only [h1]

/-- **Main Effective Transcendence Measure Theorem for `2^√2`:**
unconditional, zero-threshold effective polynomial transcendence measure with
`(A_d, A_H, B) = (1, 2, 2)`. -/
theorem effective_two_pow_sqrt2_measure_exp :
    HasPolyTranscendenceMeasureGenExp (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) 1 2 2 := by
  have hcm_pos : 0 < c_mahler_twosqrt2 := by
    dsimp only [c_mahler_twosqrt2, c_irred_twosqrt2]
    have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos
      (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
    positivity
  refine ⟨(81 / 4 : ℝ) * c_mahler_twosqrt2, by positivity, fun R hR_ne hR_deg => ?_⟩
  dsimp only
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (PiTower.Round8BivariateGelfondResultant.polyNorm R : ℝ)
  let tR : ℝ := PiTower.SylvesterResultantAndGelfond.polySizeInt R
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : 1 ≤ H := by
    dsimp only [H]
    exact_mod_cast PiTower.Round8BivariateGelfondResultant.one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_ge1 : 1 ≤ Real.log (H + 2) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith only [he3, hH1])
  have hsup_le : PiTower.SylvesterResultantAndGelfond.polySupNormInt R ≤ H + 2 := by
    rw [PiTower.Round8BivariateGelfondResultant.polySupNormInt_eq_polyNorm]
    dsimp only [H]
    linarith only
  have hnaive_le : PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt R ≤
      Real.log (H + 2) + d := by
    unfold PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt
    have hsup_pos : 0 < PiTower.SylvesterResultantAndGelfond.polySupNormInt R :=
      lt_of_lt_of_le one_pos
        (PiTower.SylvesterResultantAndGelfond.one_le_polySupNormInt_of_ne_zero hR_ne)
    have hlog := Real.log_le_log hsup_pos hsup_le
    change (d + Real.log (PiTower.SylvesterResultantAndGelfond.polySupNormInt R)) ≤
      Real.log (H + 2) + d
    linarith only [hlog]
  have ht_le : tR ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) := by
    calc tR ≤ (3 / 2 : ℝ) * PiTower.SylvesterResultantAndGelfond.polyNaiveSizeInt R :=
          PiTower.SylvesterResultantAndGelfond.polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne
      _ ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) := by gcongr
  have ht_nn : 0 ≤ tR := PiTower.SylvesterResultantAndGelfond.polySizeInt_nonneg_of_ne_zero hR_ne
  have ht_sq : tR ^ 2 ≤ (9 / 4 : ℝ) * (Real.log (H + 2) + d) ^ 2 := by
    have h1 := pow_le_pow_left₀ ht_nn ht_le 2
    linarith only [h1]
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
  have hlogB_nn : 0 ≤ Real.log (d * tR + 100) :=
    (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
  have hlogB_sq : (Real.log (d * tR + 100)) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
    have h1 := pow_le_pow_left₀ hlogB_nn hlogB_le 2
    linarith only [h1]
  have hgen := general_two_pow_sqrt2_measure_polySizeInt hR_deg
  refine le_trans (Real.exp_le_exp.mpr ?_) hgen
  have hmain : c_mahler_twosqrt2 * d * tR ^ 2 * (Real.log (d * tR + 100)) ^ 2 ≤
      ((81 / 4 : ℝ) * c_mahler_twosqrt2) * d ^ 1 * (Real.log (H + 2) + d) ^ 2 * (Real.log x) ^ 2 := by
    calc c_mahler_twosqrt2 * d * tR ^ 2 * (Real.log (d * tR + 100)) ^ 2
        = (c_mahler_twosqrt2 * d) * (tR ^ 2 * (Real.log (d * tR + 100)) ^ 2) := by ring
      _ ≤ (c_mahler_twosqrt2 * d) * (((9 / 4 : ℝ) * (Real.log (H + 2) + d) ^ 2) * (9 * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ht_sq hlogB_sq (pow_nonneg hlogB_nn 2) (by positivity))
            (by positivity)
      _ = ((81 / 4 : ℝ) * c_mahler_twosqrt2) * d ^ 1 * (Real.log (H + 2) + d) ^ 2 * (Real.log x) ^ 2 := by
          ring
  linarith only [hmain]

end TwoPowSqrt2MahlerReduction

/-! ## Part 3: First Zero-`e`, Zero-`log 2` `3 ≤ Algebra.trdeg ℚ K` Theorem & O3 Controls -/

section ZeroEZeroLog2TrdegThree

/-- The 24-generator real `2^√2` tower set: `{2^√2} ∪ {2^(2^(k√2)) | k ∈ [-11, 12] \ {0}}`. -/
noncomputable def twoPowSqrt2TowerSetReal : Set ℝ :=
  { (2 : ℝ) ^ Real.sqrt 2 } ∪
    { y : ℝ | ∃ k ∈ (Finset.Icc (-11 : ℤ) 12).erase 0,
      y = (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2)) }

/-- Complex image of `twoPowSqrt2TowerSetReal`. -/
noncomputable def twoPowSqrt2TowerSet : Set ℂ :=
  ((↑) : ℝ → ℂ) '' twoPowSqrt2TowerSetReal

private noncomputable def ratOfRealAlgHom : ℝ →ₐ[ℚ] ℂ where
  toRingHom := Complex.ofRealHom
  commutes' q := by simp

private theorem trdeg_adjoin_real_eq_complex (S : Set ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (((↑) : ℝ → ℂ) '' S)) := by
  let KR := IntermediateField.adjoin ℚ S
  let KC := IntermediateField.adjoin ℚ (((↑) : ℝ → ℂ) '' S)
  let toKC : KR →ₐ[ℚ] KC :=
    { toFun := fun x => ⟨(x.1 : ℂ), by
        have hle : KR ≤ IntermediateField.comap ratOfRealAlgHom KC := by
          refine IntermediateField.adjoin_le_iff.mpr fun s hs => ?_
          exact IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
        exact hle x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  have h_inj1 : Function.Injective toKC := fun x y h =>
    Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
  have hle1 : Algebra.trdeg ℚ KR ≤ Algebra.trdeg ℚ KC :=
    trdeg_le_of_injective toKC h_inj1
  let mapKR := KR.map ratOfRealAlgHom
  have hKC_le : KC ≤ mapKR := by
    refine IntermediateField.adjoin_le_iff.mpr fun z hz => ?_
    rcases hz with ⟨s, hs, rfl⟩
    exact ⟨s, IntermediateField.subset_adjoin _ _ hs, rfl⟩
  have hle2 : Algebra.trdeg ℚ KC ≤ Algebra.trdeg ℚ mapKR :=
    trdeg_le_of_injective (IntermediateField.inclusion hKC_le)
      (IntermediateField.inclusion_injective hKC_le)
  let eqv : KR ≃ₐ[ℚ] mapKR := AlgEquiv.ofBijective
    { toFun := fun x => ⟨ratOfRealAlgHom x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
    ⟨fun x y h => Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h)),
     fun ⟨_, x, hx, hzx⟩ => ⟨⟨x, hx⟩, Subtype.ext hzx⟩⟩
  have hle3 : Algebra.trdeg ℚ mapKR ≤ Algebra.trdeg ℚ KR :=
    trdeg_le_of_injective eqv.symm.toAlgHom eqv.symm.injective
  exact le_antisymm hle1 (hle2.trans hle3)

private theorem linearIndependent_pow_of_transcendental {α : ℂ}
    (htrans : Transcendental ℚ α) (n : ℕ) :
    LinearIndependent ℚ (fun i : Fin n => α ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let P : Polynomial ℚ := ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hev : Polynomial.aeval α P = 0 := by
    dsimp only [P]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    simpa [Algebra.smul_def] using hc
  have hP0 : P = 0 := by
    by_contra hne
    exact htrans ⟨P, hne, hev⟩
  have hcoeff : P.coeff (i : ℕ) = c i := by
    change (Polynomial.lcoeff ℚ (i : ℕ)) P = c i
    dsimp only [P]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hP0, Polynomial.coeff_zero] at hcoeff
  exact hcoeff.symm

/-- **First Zero-`e`, Zero-`log 2` `3 ≤ Algebra.trdeg ℚ K` Theorem (Complex Form):**
no `e` and no `log 2` appear anywhere in the generating set `twoPowSqrt2TowerSet`. -/
theorem three_le_trdeg_zero_e_zero_log2_two_pow_sqrt2_tower_complex :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ twoPowSqrt2TowerSet) := by
  let K := IntermediateField.adjoin ℚ twoPowSqrt2TowerSet
  let α : ℂ := ((2 : ℝ) ^ Real.sqrt 2 : ℝ)
  have hαK : α ∈ K :=
    IntermediateField.subset_adjoin _ _ ⟨(2 : ℝ) ^ Real.sqrt 2, Or.inl rfl, rfl⟩
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    have h7 := PiTower.Round8PureGmTrdegTwo.two_le_trdeg_pure_two_pow_two_sqrt2_scaled_seven
      (1 : ℤ) one_ne_zero
    let S7 : Set ℝ :=
      {(2 : ℝ) ^ ((2 : ℝ) ^ (-3 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-2 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (-((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (2 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (3 * ((1 : ℤ) : ℝ) * Real.sqrt 2)),
       (2 : ℝ) ^ ((2 : ℝ) ^ (4 * ((1 : ℤ) : ℝ) * Real.sqrt 2))}
    have hS7_sub : S7 ⊆ twoPowSqrt2TowerSetReal := by
      intro y hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨-3, by decide, by push_cast; ring_nf⟩
      · exact Or.inr ⟨-2, by decide, by push_cast; ring_nf⟩
      · exact Or.inr ⟨-1, by decide, by push_cast; ring_nf⟩
      · exact Or.inr ⟨1, by decide, by push_cast; ring_nf⟩
      · exact Or.inr ⟨2, by decide, by push_cast; ring_nf⟩
      · exact Or.inr ⟨3, by decide, by push_cast; ring_nf⟩
      · exact Or.inr ⟨4, by decide, by push_cast; ring_nf⟩
    have hinc : IntermediateField.adjoin ℚ S7 ≤ IntermediateField.adjoin ℚ twoPowSqrt2TowerSetReal :=
      IntermediateField.adjoin.mono ℚ S7 twoPowSqrt2TowerSetReal hS7_sub
    have htr_real : (2 : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ twoPowSqrt2TowerSetReal) := by
      have h7c : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S7) := by
        exact_mod_cast h7
      exact h7c.trans (trdeg_le_of_injective (IntermediateField.inclusion hinc)
        (IntermediateField.inclusion_injective hinc))
    calc (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ twoPowSqrt2TowerSetReal) := htr_real
      _ = Algebra.trdeg ℚ K := trdeg_adjoin_real_eq_complex twoPowSqrt2TowerSetReal
  have htrans : Transcendental ℚ α :=
    transcendental_of_hasPolyTranscendenceMeasureGenExp effective_two_pow_sqrt2_measure_exp
  refine three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine K hαK htr2
    effective_two_pow_sqrt2_measure_exp (by norm_num : 1 ≤ 25) (by norm_num : 1 ≤ 1 + 2)
    (by norm_num : 2 * (1 + 2) * 25 < 156) fun β _hβ hind halg => ?_
  let x : Fin 13 → ℂ := fun i => α ^ (i : ℕ)
  let u₀ : ℂ := (Real.log 2 : ℂ) * α ^ (-11 : ℤ)
  let y : Fin 12 → ℂ := fun j => u₀ * α ^ (j : ℕ)
  have hx : LinearIndependent ℚ x := linearIndependent_pow_of_transcendental htrans 13
  have hy_base : LinearIndependent ℚ (fun j : Fin 12 => α ^ (j : ℕ)) :=
    linearIndependent_pow_of_transcendental htrans 12
  have hα_ne : α ≠ 0 := by
    have hr : 0 < (2 : ℝ) ^ Real.sqrt 2 := Real.rpow_pos_of_pos zero_lt_two _
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := by
    have hl : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
    exact Complex.ofReal_ne_zero.mpr hl.ne'
  have hu₀_ne : u₀ ≠ 0 := mul_ne_zero hlog2_ne (zpow_ne_zero (-11) hα_ne)
  have hy : LinearIndependent ℚ y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc' : ∑ i : Fin 12, c i • α ^ (i : ℕ) = 0 := by
      have hsum : u₀ * ∑ i : Fin 12, c i • α ^ (i : ℕ) = ∑ i : Fin 12, c i • y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [y]
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
      rw [hc] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hu₀_ne
    exact (Fintype.linearIndependent_iff.mp hy_base) c hc' j
  have hexp_alg : ∀ (i : Fin 13) (j : Fin 12),
      IsAlgebraic (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) (Complex.exp (x i * y j)) := by
    intro i j
    let k : ℤ := (i : ℤ) + (j : ℤ) - 11
    have hk_lo : -11 ≤ k := by omega
    have hk_hi : k ≤ 12 := by have hi := i.isLt; have hj := j.isLt; omega
    have hexp_eq : Complex.exp (x i * y j) =
        (((2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2)) : ℝ) : ℂ) := by
      have hxy : x i * y j = ((Real.log 2 * (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
        have hpow_z : α ^ k = (((2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
          have hr : ((2 : ℝ) ^ Real.sqrt 2) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) := by
            rw [← Real.rpow_intCast ((2 : ℝ) ^ Real.sqrt 2) k, ← Real.rpow_mul zero_le_two]
            ring_nf
          rw [← hr]
          push_cast [α]
          rfl
        have hk_eq : α ^ (i : ℕ) * (α ^ (-11 : ℤ) * α ^ (j : ℕ)) = α ^ k := by
          rw [← zpow_natCast α (i : ℕ), ← zpow_natCast α (j : ℕ),
            ← zpow_add₀ hα_ne, ← zpow_add₀ hα_ne]
          have hex : (i : ℤ) + (-11 + (j : ℤ)) = k := by dsimp only [k]; ring
          rw [hex]
        calc x i * y j = (Real.log 2 : ℂ) * (α ^ (i : ℕ) * (α ^ (-11 : ℤ) * α ^ (j : ℕ))) := by
              dsimp only [x, y, u₀]; ring
          _ = (Real.log 2 : ℂ) * α ^ k := by rw [hk_eq]
          _ = ((Real.log 2 * (2 : ℝ) ^ ((k : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
              rw [hpow_z]; push_cast; rfl
      rw [hxy, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos zero_lt_two]
    rw [hexp_eq]
    by_cases hk0 : k = 0
    · rw [hk0]
      have hval : (((2 : ℝ) ^ ((2 : ℝ) ^ (((0 : ℤ) : ℝ) * Real.sqrt 2)) : ℝ) : ℂ) = (2 : ℂ) := by
        simp
      rw [hval]
      exact isAlgebraic_algebraMap (2 : ↥(IntermediateField.adjoin ℚ ({α, β} : Set ℂ)))
    · have hk_mem : k ∈ (Finset.Icc (-11 : ℤ) 12).erase 0 :=
        Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩
      exact halg _ (IntermediateField.subset_adjoin _ _
        ⟨_, Or.inr ⟨k, hk_mem, rfl⟩, rfl⟩)
  exact PiTower.Round8BivarSiegelGmGeneral.bivar_gm_13_12_exists_small_poly_seq hind hx hy hexp_alg

/-- **First Zero-`e`, Zero-`log 2` `3 ≤ Algebra.trdeg ℚ K` Theorem (Real Form):**
the real field generated by `2^√2` and `{2^(2^(k√2)) | k ∈ [-11, 12] \ {0}}` has
transcendence degree at least `3` over `ℚ`. -/
theorem three_le_trdeg_zero_e_zero_log2_two_pow_sqrt2_tower :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ twoPowSqrt2TowerSetReal) := by
  rw [trdeg_adjoin_real_eq_complex]
  exact three_le_trdeg_zero_e_zero_log2_two_pow_sqrt2_tower_complex

end ZeroEZeroLog2TrdegThree

/-! ## Part 4: O3 Falsification & Tightness Controls -/

section O3Controls

/-- **O3 Control 1 (Concrete nonzero `2^√2` measure):** `X - 2 : ℤ[X]` witnesses an explicit
non-trivial lower bound `exp(-(2 * 10^18) * (log 4 + 1)^2 * (log(log 4 + 100))^2) ≤ ‖2^√2 - 2‖`
and rules out `2^√2 = 2`. -/
theorem o3_two_pow_sqrt2_measure_concrete :
    Real.exp (-(2 * 10 ^ 18 : ℝ) * (Real.log 4 + 1) ^ 2 *
        (Real.log (Real.log 4 + 100)) ^ 2) ≤
      ‖(((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) - 2‖ := by
  let Q : ℤ[X] := Polynomial.X - Polynomial.C 2
  have hQ_deg : Q.natDegree = 1 := Polynomial.natDegree_X_sub_C (2 : ℤ)
  have hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    have hm : Q.map (Int.castRingHom ℚ) = Polynomial.X - Polynomial.C (2 : ℚ) := by
      dsimp only [Q]
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      norm_num
    rw [hm]
    exact Polynomial.irreducible_X_sub_C (2 : ℚ)
  have hnorm : PiTower.Round8BivariateGelfondResultant.polyNorm Q = 2 := by
    unfold PiTower.Round8BivariateGelfondResultant.polyNorm
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      have hc0 : Q.coeff 0 = -2 := by simp [Q]
      have hc1 : Q.coeff 1 = 1 := by simp [Q]
      rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
      · have : i = 0 := by omega
        subst this; simp [hc0]
      · simp [hc1]
      · have h0 : Q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
    · have hc0 : Q.coeff 0 = -2 := by simp [Q]
      have h0_mem : 0 ∈ Q.support := Polynomial.mem_support_iff.mpr (by rw [hc0]; decide)
      calc (2 : ℕ) = (Q.coeff 0).natAbs := by rw [hc0]; decide
        _ ≤ Q.support.sup (fun i => (Q.coeff i).natAbs) :=
          Finset.le_sup (f := fun i => (Q.coeff i).natAbs) h0_mem
  have hm := irreducible_two_pow_sqrt2_measure (by omega : 1 ≤ Q.natDegree) hQ_irred
  dsimp only at hm
  rw [hQ_deg, hnorm] at hm
  have hev : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) Q =
      (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) - 2 := by
    dsimp only [Q]
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    norm_num
  rw [hev] at hm
  have h4 : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
  have h1s : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h4, h1s] at hm
  simpa using hm

/-- **O3 Control 2:** Algebraic numbers such as `2 : ℂ` fail `HasPolyTranscendenceMeasureGenExp`
for all `(A_d, A_H, B)` (cannot be cheated via `Real.log 0 = 0`). -/
theorem o3_not_hasPolyTranscendenceMeasureGenExp_two (A_d A_H B : ℕ) :
    ¬ HasPolyTranscendenceMeasureGenExp (2 : ℂ) A_d A_H B := by
  intro hmeas
  have halg : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  exact transcendental_of_hasPolyTranscendenceMeasureGenExp hmeas halg

/-- **O3 Control 3:** Total-degree exponent condition `2 * (A_d + A_H) * σ < E` is tight on `13 × 12`
(`σ = 25, E = 156`): passes for `(A_d, A_H) = (1, 2)` and fails for `(2, 2)` or `σ = 26`. -/
theorem o3_gen_exponent_condition_tight :
    2 * (1 + 2) * 25 < 156 ∧
    2 * (1 + 1) * 25 < 156 ∧
    ¬ (2 * (2 + 2) * 25 < 156) ∧
    ¬ (2 * (1 + 2) * 26 < 156) := by
  omega

end O3Controls

end

end PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
