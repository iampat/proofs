import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PiTower.Verified.Round8EffectivePiAndLogTwoMeasures
import PiTower.Verified.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
import PiTower.Verified.Round8BivarSiegelGmGeneral
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8PureGmTrdegTwo

/-!
# Unified Zero-Threshold Effective Transcendence Measures for ALL Rational Logarithms `log r`
# AND ALL Quadratic-Exponent Gel'fond–Schneider Numbers `a^{√D}` + Zero-`e` `trdeg ≥ 3` Families
(`PiTower.Staging.W12A3GeneralLogRatAndQuadGS`)

1. **Part 1 — Rational Logarithms (`log r`, `r : ℚ, 0 < r, r ≠ 1`):**
   - Generalizes `Round8EffectivePiAndLogTwoMeasures.effective_exp_int_log_measure_exp` to
     `Complex.exp ω = (r : ℂ)` (`ω ≠ 0, r ≠ 0`) by clearing denominators `(r.den : ℤ) ^ (L * s)`
     inside `derivTermPolyRat m q L t k s r_idx`:
     - `effective_exp_rat_log_measure_exp`: `HasPolyTranscendenceMeasureExp ω 2 B` for all `5 ≤ B`.
     - `effective_log_rat_transcendence_measure_exp`, `effective_log_rat_transcendence_measure_real`.
     - Concrete corollaries for `log 3`, `log 5`, `log (3 / 2)`, plus the zero-`e` `trdeg ≥ 3` theorem
       `three_le_trdeg_zero_e_log_rat_and_rat_powers`.

2. **Part 2 — Quadratic Gel'fond–Schneider (`a^{√D}`, `a ≥ 2`, `¬ IsSquare D`):**
   - Pure `ℤ[X]` norm-polynomial extrapolation `W = U ^ 2 - C (D : ℤ) * V ^ 2`, Pell-norm
     separation `((D + 1) * R)⁻¹ ≤ ‖gridPt D r₁ s₁ - gridPt D r₂ s₂‖`, conjugate pigeonhole
     on `(derivPolyU, derivPolyV)` in `ℤ[X]`, and Mahler-size reduction:
     - `effective_nat_pow_sqrt_measure_exp`: `HasPolyTranscendenceMeasureGenExp ((a : ℝ) ^ √D : ℂ) 1 2 2`.
     - `effective_nat_pow_sqrt_measure_real`.
     - `three_le_trdeg_zero_e_zero_log_nat_pow_sqrt_tower`.

3. **Part 3 — O3 Hypothesis-Necessity Controls:**
   - `o3_log_one_fails_measure`, `o3_square_D_fails_measure`, `o3_base_one_fails_measure`.
-/

namespace PiTower.Staging.W12A3GeneralLogRatAndQuadGS

open scoped Cardinal Polynomial BigOperators Real Nat
open Polynomial Complex Finset Metric
open PiTower.Round8BivariateGelfondResultant
open PiTower.SylvesterResultantAndGelfond
open PiTower.SiegelAndSubharmonicBounds
open PiTower.TijdemanZeroEstimate
open PiTower.PiTowerTrdegTwo
open PiTower.Round8ElementaryEMeasure
open PiTower.Round8BivarSiegelGmGeneral
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8PureGmTrdegTwo
open PiTower.Round8EffectivePiAndLogTwoMeasures
open PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree

noncomputable section

/-! ## Part 1: Zero-Threshold `A = 2` Effective Measure for ALL Rational Logarithms `log r` -/

section RatLogDerivAndBounds

/-- Rational-denominator-cleared derivative polynomial factor for
`(q : ℂ)^(L * s) * (d/dz)^t ((ω z)^k exp(l ω z)) |_{z = s}` after factoring `ω^t`,
when `exp ω = m / q`. -/
def derivTermPolyRat (m q : ℤ) (L t k s r_idx : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (t + 1),
    C ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) *
      (r_idx : ℤ) ^ (t - r) * m ^ (r_idx * s) * q ^ ((L - r_idx) * s)) * X ^ (k - r)

/-- Full integer polynomial `U_{t, s}(X) ∈ ℤ[X]` satisfying
`(q : ℂ) ^ (L * s) * iteratedDeriv t (auxOmegaFun ω c) (s : ℂ) = ω ^ t * aeval ω U_{t, s}`. -/
def derivEvalPolyRat (m q : ℤ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (t s : ℕ) : Polynomial ℤ :=
  ∑ l : Fin L, ∑ k : Fin K, coeffPolyZ c k l * derivTermPolyRat m q L t k.1 s l.1

theorem derivEvalPolyRat_sub (m q : ℤ) {K L d : ℕ} (c₁ c₂ : Fin K × Fin L × Fin d → ℤ)
    (t s : ℕ) :
    derivEvalPolyRat m q (fun p => c₁ p - c₂ p) t s =
      derivEvalPolyRat m q c₁ t s - derivEvalPolyRat m q c₂ t s := by
  unfold derivEvalPolyRat
  simp_rw [coeffPolyZ_sub, sub_mul, Finset.sum_sub_distrib]

theorem natDegree_derivTermPolyRat_le (m q : ℤ) (L t k s l : ℕ) :
    (derivTermPolyRat m q L t k s l).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le k r)

theorem natDegree_derivEvalPolyRat_le (m q : ℤ) {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ)
    (t s : ℕ) :
    (derivEvalPolyRat m q c t s).natDegree ≤ K + d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := natDegree_coeffPolyZ_le c k l
  have h2 := (natDegree_derivTermPolyRat_le m q L t k.1 s l.1).trans k.2.le
  omega

theorem polyLen_derivTermPolyRat_le {m q : ℤ} (hm : m ≠ 0) (hq : q ≠ 0)
    {t k s l T K S_bd L : ℕ}
    (ht : t < T) (hk : k < K) (hs : s ≤ S_bd) (hl : l < L)
    (hS : 1 ≤ S_bd) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    polyLen (derivTermPolyRat m q L t k s l) ≤
      (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) := by
  unfold derivTermPolyRat
  refine (polyLen_sum_le _ _).trans ?_
  let mq : ℕ := max m.natAbs q.natAbs
  have hmq1 : 1 ≤ mq := le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)) (le_max_left _ _)
  have _ : 1 ≤ q.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hq)
  have hterm : ∀ r ∈ Finset.range (t + 1),
      polyLen (C ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) *
        (l : ℤ) ^ (t - r) * m ^ (l * s) * q ^ ((L - l) * s)) * X ^ (k - r)) ≤
      2 ^ T * K ^ T * S_bd ^ K * L ^ T * mq ^ (L * S_bd) := by
    intro r hr
    have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [polyLen_C_mul_X_pow]
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have h1 : t.choose r ≤ 2 ^ T := by
      calc t.choose r ≤ ∑ j ∈ Finset.range (t + 1), t.choose j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le))
        _ = 2 ^ t := Nat.sum_range_choose t
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) ht.le
    have h2 : k.descFactorial r ≤ K ^ T := by
      calc k.descFactorial r ≤ k ^ r := Nat.descFactorial_le_pow k r
        _ ≤ K ^ r := Nat.pow_le_pow_left hk.le r
        _ ≤ K ^ T := Nat.pow_le_pow_right hK (hr_le.trans ht.le)
    have h3 : s ^ (k - r) ≤ S_bd ^ K := by
      calc s ^ (k - r) ≤ S_bd ^ (k - r) := Nat.pow_le_pow_left hs _
        _ ≤ S_bd ^ K := Nat.pow_le_pow_right hS ((Nat.sub_le k r).trans hk.le)
    have h4 : l ^ (t - r) ≤ L ^ T := by
      calc l ^ (t - r) ≤ L ^ (t - r) := Nat.pow_le_pow_left hl.le _
        _ ≤ L ^ T := Nat.pow_le_pow_right hL ((Nat.sub_le t r).trans ht.le)
    have h5 : m.natAbs ^ (l * s) * q.natAbs ^ ((L - l) * s) ≤ mq ^ (L * S_bd) := by
      have hm_le : m.natAbs ^ (l * s) ≤ mq ^ (l * s) := Nat.pow_le_pow_left (le_max_left _ _) _
      have hq_le : q.natAbs ^ ((L - l) * s) ≤ mq ^ ((L - l) * s) :=
        Nat.pow_le_pow_left (le_max_right _ _) _
      have hexp_eq : l * s + (L - l) * s = L * s := by
        rw [← add_mul, Nat.add_sub_of_le hl.le]
      calc m.natAbs ^ (l * s) * q.natAbs ^ ((L - l) * s)
          ≤ mq ^ (l * s) * mq ^ ((L - l) * s) := Nat.mul_le_mul hm_le hq_le
        _ = mq ^ (l * s + (L - l) * s) := (pow_add mq _ _).symm
        _ = mq ^ (L * s) := by rw [hexp_eq]
        _ ≤ mq ^ (L * S_bd) := Nat.pow_le_pow_right hmq1 (Nat.mul_le_mul_left L hs)
    rw [mul_assoc (t.choose r * k.descFactorial r * s ^ (k - r) * l ^ (t - r))]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hT_le_pow : t + 1 ≤ 2 ^ T := by
    calc t + 1 ≤ T := ht
      _ ≤ 2 ^ T := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  calc ∑ r ∈ Finset.range (t + 1),
        polyLen (C ((t.choose r : ℤ) * (k.descFactorial r : ℤ) * (s : ℤ) ^ (k - r) *
          (l : ℤ) ^ (t - r) * m ^ (l * s) * q ^ ((L - l) * s)) * X ^ (k - r))
      ≤ ∑ _r ∈ Finset.range (t + 1),
          (2 ^ T * K ^ T * S_bd ^ K * L ^ T * mq ^ (L * S_bd)) :=
        Finset.sum_le_sum hterm
    _ = (t + 1) * (2 ^ T * K ^ T * S_bd ^ K * L ^ T * mq ^ (L * S_bd)) := by simp
    _ ≤ 2 ^ T * (2 ^ T * K ^ T * S_bd ^ K * L ^ T * mq ^ (L * S_bd)) :=
        Nat.mul_le_mul_right _ hT_le_pow
    _ = (4 * K * L) ^ T * S_bd ^ K * mq ^ (L * S_bd) := by
        rw [mul_pow, mul_pow, show (4 : ℕ) ^ T = (2 * 2) ^ T from rfl, mul_pow]
        ring

theorem polyLen_derivEvalPolyRat_le {m q : ℤ} (hm : m ≠ 0) (hq : q ≠ 0)
    {K L d T S_bd Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S_bd) (hS : 1 ≤ S_bd) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    polyLen (derivEvalPolyRat m q c t s) ≤
      K * L * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc := by
  unfold derivEvalPolyRat
  refine (polyLen_sum_le _ _).trans ?_
  have hinner : ∀ l : Fin L,
      polyLen (∑ k : Fin K, coeffPolyZ c k l * derivTermPolyRat m q L t k.1 s l.1) ≤
        K * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc := by
    intro l
    refine (polyLen_sum_le _ _).trans ?_
    calc ∑ k : Fin K, polyLen (coeffPolyZ c k l * derivTermPolyRat m q L t k.1 s l.1)
        ≤ ∑ k : Fin K, polyLen (coeffPolyZ c k l) * polyLen (derivTermPolyRat m q L t k.1 s l.1) :=
          Finset.sum_le_sum fun k _ => polyLen_mul_le _ _
      _ ≤ ∑ _k : Fin K, (d * Hc) * ((4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd)) := by
          refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul
            (polyLen_coeffPolyZ_le c hc k l)
            (polyLen_derivTermPolyRat_le hm hq ht k.2 hs l.2 hS hK hL)
      _ = K * ((d * Hc) * ((4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd))) := by simp
      _ = K * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc := by ring
  calc ∑ l : Fin L, polyLen (∑ k : Fin K, coeffPolyZ c k l * derivTermPolyRat m q L t k.1 s l.1)
      ≤ ∑ _l : Fin L, (K * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc) :=
        Finset.sum_le_sum fun l _ => hinner l
    _ = L * (K * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc) := by simp
    _ = K * L * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc := by ring

theorem polyNorm_derivEvalPolyRat_le {m q : ℤ} (hm : m ≠ 0) (hq : q ≠ 0)
    {K L d T S_bd Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {t s : ℕ} (ht : t < T) (hs : s ≤ S_bd) (hS : 1 ≤ S_bd) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    polyNorm (derivEvalPolyRat m q c t s) ≤
      K * L * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc :=
  (polyNorm_le_polyLen _).trans (polyLen_derivEvalPolyRat_le hm hq c hc ht hs hS hK hL)

private lemma omega_pow_mul_descFactorial_eq' (ω : ℂ) {r t k l : ℕ} (hrt : r ≤ t) :
    ω ^ k * ((k.descFactorial r : ℂ) * ((l : ℂ) * ω) ^ (t - r)) =
      ω ^ t * ((k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * ω ^ (k - r)) := by
  by_cases hrk : r ≤ k
  · rw [mul_pow]
    have hpow : ω ^ k * ω ^ (t - r) = ω ^ t * ω ^ (k - r) := by
      rw [← pow_add, ← pow_add, show k + (t - r) = t + (k - r) by omega]
    calc ω ^ k * ((k.descFactorial r : ℂ) * ((l : ℂ) ^ (t - r) * ω ^ (t - r)))
        = (k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * (ω ^ k * ω ^ (t - r)) := by ring
      _ = (k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * (ω ^ t * ω ^ (k - r)) := by rw [hpow]
      _ = ω ^ t * ((k.descFactorial r : ℂ) * (l : ℂ) ^ (t - r) * ω ^ (k - r)) := by ring
  · have hklt : k < r := Nat.lt_of_not_ge hrk
    simp [Nat.descFactorial_of_lt hklt]

private lemma aeval_derivTermPolyRat (ω : ℂ) (m q : ℤ) (L t k s l : ℕ) :
    Polynomial.aeval ω (derivTermPolyRat m q L t k s l) =
      ∑ r ∈ Finset.range (t + 1),
        (t.choose r : ℂ) * (k.descFactorial r : ℂ) * (s : ℂ) ^ (k - r) *
          (l : ℂ) ^ (t - r) * (m : ℂ) ^ (l * s) * (q : ℂ) ^ ((L - l) * s) * ω ^ (k - r) := by
  unfold derivTermPolyRat
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, Polynomial.aeval_C, eq_intCast, map_pow, Polynomial.aeval_X]
  push_cast
  ring

/-- Exact derivative identity with denominator clearing `(q : ℂ) ^ (L * s)` and `ω ^ t` factored out:
`(q : ℂ) ^ (L * s) * iteratedDeriv t (auxOmegaFun ω c) (s : ℂ) = ω ^ t * aeval ω (derivEvalPolyRat m q c t s)`. -/
theorem iteratedDeriv_auxOmegaFun_nat_rat {ω : ℂ} {m q : ℤ} (hq : q ≠ 0)
    (hexp : Complex.exp ω = (m : ℂ) / (q : ℂ))
    {K L d : ℕ} (c : Fin K × Fin L × Fin d → ℤ) (t s : ℕ) :
    (q : ℂ) ^ (L * s) * iteratedDeriv t (auxOmegaFun ω c) (s : ℂ) =
      ω ^ t * Polynomial.aeval ω (derivEvalPolyRat m q c t s) := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hfun : auxOmegaFun ω c = fun z : ℂ =>
      ∑ l : Fin L, ∑ k : Fin K,
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) := by
    funext z
    rw [auxOmegaFun_eq_double_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  have hsmooth_inner : ∀ (l : Fin L) (k : Fin K),
      ContDiffAt ℂ t (fun z : ℂ =>
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z))) (s : ℂ) := by
    intro l k
    have h1 : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) :=
      ((((analyticAt_id (𝕜 := ℂ)).pow k.1).mul
        ((analyticAt_const.mul (analyticAt_id (𝕜 := ℂ))).cexp)).contDiffAt).of_le le_top
    exact contDiffAt_const.mul h1
  have hsmooth_outer : ∀ l : Fin L,
      ContDiffAt ℂ t (fun z : ℂ => ∑ k : Fin K,
        (Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
          (z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z))) (s : ℂ) := fun l =>
    ContDiffAt.sum fun k _ => hsmooth_inner l k
  rw [hfun, iteratedDeriv_fun_sum (fun l _ => hsmooth_outer l), Finset.mul_sum]
  unfold derivEvalPolyRat
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_fun_sum (fun k _ => hsmooth_inner l k), Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) :=
    ((((analyticAt_id (𝕜 := ℂ)).pow k.1).mul
      ((analyticAt_const.mul (analyticAt_id (𝕜 := ℂ))).cexp)).contDiffAt).of_le le_top
  rw [iteratedDeriv_const_mul _ hsm]
  have hf : ContDiffAt ℂ t (fun z : ℂ => z ^ k.1) (s : ℂ) :=
    ((analyticAt_id (𝕜 := ℂ)).pow k.1).contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ t (fun z : ℂ => Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) :=
    (((analyticAt_const (v := (l.1 : ℂ) * ω)).mul analyticAt_id).cexp).contDiffAt.of_le le_top
  have hexp_clear : (q : ℂ) ^ (L * s) * Complex.exp ((l.1 : ℂ) * ω * (s : ℂ)) =
      (m : ℂ) ^ (l.1 * s) * (q : ℂ) ^ ((L - l.1) * s) := by
    have h1 : (l.1 : ℂ) * ω * (s : ℂ) = ((l.1 * s : ℕ) : ℂ) * ω := by push_cast; ring
    have hexp_mul : Complex.exp ((l.1 : ℂ) * ω * (s : ℂ)) =
        (m : ℂ) ^ (l.1 * s) / (q : ℂ) ^ (l.1 * s) := by
      rw [h1, Complex.exp_nat_mul, hexp, div_pow]
    have hL_eq : L * s = (L - l.1) * s + l.1 * s := by
      rw [← add_mul, Nat.sub_add_cancel l.2.le]
    rw [hexp_mul, hL_eq, pow_add]
    have hqs : (q : ℂ) ^ (l.1 * s) ≠ 0 := pow_ne_zero _ hqC
    field_simp [hqs]
  have hmonom :
      iteratedDeriv t (fun z : ℂ => z ^ k.1 * Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) =
      ∑ r ∈ Finset.range (t + 1),
        (t.choose r : ℂ) * ((k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r)) *
          (((l.1 : ℂ) * ω) ^ (t - r) * Complex.exp ((l.1 : ℂ) * ω * (s : ℂ))) := by
    change iteratedDeriv t ((fun z : ℂ => z ^ k.1) * fun z : ℂ =>
      Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) = _
    rw [iteratedDeriv_mul (n := t) (x := (s : ℂ)) hf hg]
    have hpoly_eq : (fun z : ℂ => z ^ k.1) = fun z : ℂ => (Polynomial.X ^ k.1 : ℂ[X]).eval z := by
      funext z; simp
    have hderiv_pow : ∀ r : ℕ,
        iteratedDeriv r (fun z : ℂ => z ^ k.1) (s : ℂ) =
          (k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r) := by
      intro r
      rw [hpoly_eq, PiTower.BorelDworkRationality.iteratedDeriv_polynomial_eval,
        Polynomial.iterate_derivative_X_pow_eq_C_mul]
      simp
    have hderiv_exp : ∀ n : ℕ,
        iteratedDeriv n (fun z : ℂ => Complex.exp ((l.1 : ℂ) * ω * z)) (s : ℂ) =
          ((l.1 : ℂ) * ω) ^ n * Complex.exp ((l.1 : ℂ) * ω * (s : ℂ)) := by
      intro n
      rw [iteratedDeriv_cexp_const_mul]
    simp_rw [hderiv_pow, hderiv_exp]
  rw [hmonom, map_mul, aeval_derivTermPolyRat]
  conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfac := omega_pow_mul_descFactorial_eq' ω (k := k.1) (l := l.1) hrt
  calc (q : ℂ) ^ (L * s) * ((Polynomial.aeval ω (coeffPolyZ c k l) * ω ^ k.1) *
        ((t.choose r : ℂ) * ((k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r)) *
          (((l.1 : ℂ) * ω) ^ (t - r) * Complex.exp ((l.1 : ℂ) * ω * (s : ℂ)))))
      = Polynomial.aeval ω (coeffPolyZ c k l) * (t.choose r : ℂ) * (s : ℂ) ^ (k.1 - r) *
          ((q : ℂ) ^ (L * s) * Complex.exp ((l.1 : ℂ) * ω * (s : ℂ))) *
          (ω ^ k.1 * ((k.1.descFactorial r : ℂ) * ((l.1 : ℂ) * ω) ^ (t - r))) := by ring
    _ = Polynomial.aeval ω (coeffPolyZ c k l) * (t.choose r : ℂ) * (s : ℂ) ^ (k.1 - r) *
          ((m : ℂ) ^ (l.1 * s) * (q : ℂ) ^ ((L - l.1) * s)) *
          (ω ^ t * ((k.1.descFactorial r : ℂ) * (l.1 : ℂ) ^ (t - r) * ω ^ (k.1 - r))) := by
        rw [hexp_clear, hfac]
    _ = ω ^ t * (Polynomial.aeval ω (coeffPolyZ c k l) *
          ((t.choose r : ℂ) * (k.1.descFactorial r : ℂ) * (s : ℂ) ^ (k.1 - r) *
            (l.1 : ℂ) ^ (t - r) * (m : ℂ) ^ (l.1 * s) * (q : ℂ) ^ ((L - l.1) * s) * ω ^ (k.1 - r))) := by
        ring

end RatLogDerivAndBounds

section RatLogPigeonholeAndMeasure

private lemma cellIndex_eq_imp_abs_sub_le' {M : ℝ} (hM : 0 < M) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hcell : min (N₀ - 1) ⌊(u + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
      min (N₀ - 1) ⌊(v + M) * (N₀ : ℝ) / (2 * M)⌋₊) :
    |u - v| ≤ 2 * M / (N₀ : ℝ) := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  let idx := min (N₀ - 1) ⌊(u + M) * (N₀ : ℝ) / (2 * M)⌋₊
  have hub : ∀ x : ℝ, |x| ≤ M →
      min (N₀ - 1) ⌊(x + M) * (N₀ : ℝ) / (2 * M)⌋₊ = idx →
      (idx : ℝ) * (2 * M) / (N₀ : ℝ) ≤ x + M ∧
        x + M ≤ ((idx : ℝ) + 1) * (2 * M) / (N₀ : ℝ) := by
    intro x hx hix
    have hx_bounds := abs_le.mp hx
    have hxM : 0 ≤ x + M := by linarith [hx_bounds.1]
    have h0 : 0 ≤ (x + M) * (N₀ : ℝ) / (2 * M) := by positivity
    let fx : ℕ := ⌊(x + M) * (N₀ : ℝ) / (2 * M)⌋₊
    have hfx_le : (fx : ℝ) ≤ (x + M) * (N₀ : ℝ) / (2 * M) := Nat.floor_le h0
    have hfx_lt : (x + M) * (N₀ : ℝ) / (2 * M) < (fx : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hcap : fx ≤ N₀ - 1
    · have hid : idx = fx := by rw [← hix]; exact min_eq_right hcap
      rw [hid]
      constructor
      · rw [div_le_iff₀ hN₀_pos]
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp hfx_le
        linarith
      · rw [le_div_iff₀ hN₀_pos]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * M)).mp hfx_lt
        linarith
    · have hid : idx = N₀ - 1 := by rw [← hix]; exact min_eq_left (by omega)
      have hN_cast : ((N₀ - 1 : ℕ) : ℝ) + 1 = (N₀ : ℝ) := by
        rw [Nat.cast_sub hN₀, Nat.cast_one]; ring
      rw [hid]
      constructor
      · have hle_f : ((N₀ - 1 : ℕ) : ℝ) ≤ (fx : ℝ) := by exact_mod_cast (by omega : N₀ - 1 ≤ fx)
        have h1 : ((N₀ - 1 : ℕ) : ℝ) ≤ (x + M) * (N₀ : ℝ) / (2 * M) := hle_f.trans hfx_le
        rw [div_le_iff₀ hN₀_pos]
        exact (le_div_iff₀ (by positivity : 0 < 2 * M)).mp h1
      · rw [hN_cast, le_div_iff₀ hN₀_pos]
        nlinarith [hx_bounds.2]
  obtain ⟨hu1, hu2⟩ := hub u hu rfl
  obtain ⟨hv1, hv2⟩ := hub v hv hcell.symm
  have hspan : ((idx : ℝ) + 1) * (2 * M) / (N₀ : ℝ) - (idx : ℝ) * (2 * M) / (N₀ : ℝ) =
      2 * M / (N₀ : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

theorem exists_aux_coeffs_dvd_rat {Q : Polynomial ℤ}
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) {m q : ℤ} (hm : m ≠ 0) (hq : q ≠ 0)
    {K L S T q_deg : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (hKL : K * L = 3 * S * T) (hNq : Q.natDegree * q_deg = K + Q.natDegree) :
    let d : ℕ := Q.natDegree
    let mq : ℕ := max m.natAbs q.natAbs
    let M_coeff : ℕ := K * L * d * (4 * K * L) ^ T * S ^ K * mq ^ (L * S)
    let M_Q : ℕ := ((d + 1) * polyNorm Q) ^ q_deg
    let C₀ : ℕ := 4 * M_coeff * M_Q + 1
    let Hc : ℕ := C₀ ^ 2
    ∃ c : Fin K × Fin L × Fin d → ℤ,
      (∃ p, c p ≠ 0) ∧ (∀ p, (c p).natAbs ≤ Hc) ∧
      ∀ t < T, ∀ s < S, Q ∣ derivEvalPolyRat m q c t s := by
  classical
  intro d mq M_coeff M_Q C₀ Hc
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hm1 : 1 ≤ mq := le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)) (le_max_left _ _)
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ_ne
  have hMcoeff1 : 1 ≤ M_coeff := by
    dsimp only [M_coeff]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hL) hQ_deg)
      (Nat.pow_pos (by positivity))) (Nat.pow_pos hS)) (Nat.pow_pos hm1)
  have hMQ1 : 1 ≤ M_Q := by
    dsimp only [M_Q]
    exact Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) hH1)
  have hC₀_pos : 1 ≤ C₀ := by dsimp only [C₀]; omega
  have hHc1 : 1 ≤ Hc := by dsimp only [Hc]; exact Nat.pow_pos hC₀_pos
  let N₀ : ℕ := C₀ * Hc
  have hN₀1 : 1 ≤ N₀ := Nat.mul_pos hC₀_pos hHc1
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQC_deg : QC.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  have hQC_splits : QC.Splits := IsAlgClosed.splits QC
  have hroots_card : QC.roots.card = d := by
    rw [← hQC_deg, hQC_splits.natDegree_eq_card_roots]
  let r_vec : Fin d → ℂ := fun i =>
    QC.roots.toList.get ⟨i.1, by simp [Multiset.length_toList, hroots_card, i.2]⟩
  have hr_vec_mem : ∀ a ∈ QC.roots, ∃ i : Fin d, r_vec i = a := by
    intro a ha
    have ha_list : a ∈ QC.roots.toList := Multiset.mem_toList.mpr ha
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp ha_list
    have hi : idx.1 < d := by simpa [Multiset.length_toList, hroots_card] using idx.2
    exact ⟨⟨idx.1, hi⟩, hidx_eq⟩
  let w : Fin d → ℝ := fun i => (max 1 ‖r_vec i‖) ^ (K + d)
  have hw1 : ∀ i : Fin d, 1 ≤ w i := fun i => one_le_pow₀ (le_max_left 1 _)
  have hw_pos : ∀ i : Fin d, 0 < w i := fun i => lt_of_lt_of_le one_pos (hw1 i)
  let M : ℝ := (M_coeff * Hc : ℕ)
  have hM_pos : 0 < M := by
    have : 1 ≤ M_coeff * Hc := Nat.mul_pos hMcoeff1 hHc1
    dsimp only [M]
    exact_mod_cast this
  let z_val : (Fin K × Fin L × Fin d → Fin (Hc + 1)) → Fin S × Fin T × Fin d → ℂ :=
    fun f ⟨s, t, i⟩ =>
      Polynomial.aeval (r_vec i) (derivEvalPolyRat m q (fun p => ((f p : ℕ) : ℤ)) t.1 s.1) /
        (w i : ℂ)
  have hz_bound : ∀ f s t i, ‖z_val f (s, t, i)‖ ≤ M := by
    intro f s t i
    dsimp only [z_val]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i),
      div_le_iff₀ (hw_pos i)]
    have hc_f : ∀ p, (((f p : ℕ) : ℤ)).natAbs ≤ Hc := fun p => by
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_iff.mp (f p).2
    have hlen := polyLen_derivEvalPolyRat_le hm hq (fun p => ((f p : ℕ) : ℤ)) hc_f t.2 s.2.le
      hS hK hL
    have hdeg := natDegree_derivEvalPolyRat_le m q (fun p => ((f p : ℕ) : ℤ)) t.1 s.1
    have heval := norm_aeval_le_polyLen (r_vec i) (derivEvalPolyRat m q (fun p => ((f p : ℕ) : ℤ)) t.1 s.1)
      (le_max_left 1 ‖r_vec i‖) (le_max_right 1 ‖r_vec i‖) hdeg
    refine heval.trans ?_
    have hcast : ((polyLen (derivEvalPolyRat m q (fun p => ((f p : ℕ) : ℤ)) t.1 s.1) : ℕ) : ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right hcast (hw_pos i).le
  let box : (Fin K × Fin L × Fin d → Fin (Hc + 1)) →
      Fin S × Fin T × Fin d → Fin N₀ × Fin N₀ :=
    fun f qp =>
      (⟨min (N₀ - 1) ⌊((z_val f qp).re + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩,
       ⟨min (N₀ - 1) ⌊((z_val f qp).im + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩)
  have hcard_lt :
      Fintype.card (Fin S × Fin T × Fin d → Fin N₀ × Fin N₀) <
      Fintype.card (Fin K × Fin L × Fin d → Fin (Hc + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hlhs : (N₀ * N₀) ^ (S * (T * d)) = (C₀ ^ 2) ^ (3 * S * T * d) := by
      have hN₀_eq : N₀ * N₀ = (C₀ ^ 2) ^ 3 := by dsimp only [N₀, Hc]; ring
      rw [hN₀_eq, ← pow_mul]
      congr 1
      ring
    have hrhs : (Hc + 1) ^ (K * (L * d)) = (C₀ ^ 2 + 1) ^ (3 * S * T * d) := by
      congr 1
      rw [← mul_assoc, hKL]
    rw [hlhs, hrhs]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by positivity)
  obtain ⟨f₁, f₂, hne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  let c : Fin K × Fin L × Fin d → ℤ := fun p => ((f₁ p : ℕ) : ℤ) - ((f₂ p : ℕ) : ℤ)
  refine ⟨c, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    refine ⟨p, ?_⟩
    have : (f₁ p : ℕ) ≠ (f₂ p : ℕ) := Fin.val_ne_of_ne hp
    dsimp only [c]
    omega
  · intro p
    have h1 := (f₁ p).isLt
    have h2 := (f₂ p).isLt
    dsimp only [c]
    omega
  · intro t ht s hs
    refine dvd_of_eval_roots_small hQ_prim hQ_irr hQ_deg
      (natDegree_derivEvalPolyRat_le m q c t s) hNq fun a ha => ?_
    obtain ⟨i, rfl⟩ := hr_vec_mem a ha
    have hq_eq := congrFun hbox_eq (⟨s, hs⟩, ⟨t, ht⟩, i)
    have hre_cell :
        min (N₀ - 1) ⌊((z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
        min (N₀ - 1) ⌊((z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ :=
      congrArg (fun p : Fin N₀ × Fin N₀ => p.1.1) hq_eq
    have him_cell :
        min (N₀ - 1) ⌊((z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
        min (N₀ - 1) ⌊((z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ :=
      congrArg (fun p : Fin N₀ × Fin N₀ => p.2.1) hq_eq
    have hre1 : |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| ≤ M :=
      (Complex.abs_re_le_norm _).trans (hz_bound f₁ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have hre2 : |(z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| ≤ M :=
      (Complex.abs_re_le_norm _).trans (hz_bound f₂ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have him1 : |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| ≤ M :=
      (Complex.abs_im_le_norm _).trans (hz_bound f₁ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have him2 : |(z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| ≤ M :=
      (Complex.abs_im_le_norm _).trans (hz_bound f₂ ⟨s, hs⟩ ⟨t, ht⟩ i)
    have hre_diff := cellIndex_eq_imp_abs_sub_le' hM_pos hN₀1 hre1 hre2 hre_cell
    have him_diff := cellIndex_eq_imp_abs_sub_le' hM_pos hN₀1 him1 him2 him_cell
    have hsub_z :
        Polynomial.aeval (r_vec i) (derivEvalPolyRat m q c t s) / (w i : ℂ) =
        z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i) := by
      dsimp only [z_val, c]
      rw [derivEvalPolyRat_sub, map_sub, sub_div]
    have hnorm_z : ‖Polynomial.aeval (r_vec i) (derivEvalPolyRat m q c t s)‖ / w i ≤
        4 * M / (N₀ : ℝ) := by
      have h1 : ‖Polynomial.aeval (r_vec i) (derivEvalPolyRat m q c t s)‖ / w i =
          ‖z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)‖ := by
        rw [← hsub_z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i)]
      rw [h1]
      calc ‖z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)‖
          ≤ |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
            |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i) - z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).re - (z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
            |(z_val f₁ (⟨s, hs⟩, ⟨t, ht⟩, i)).im - (z_val f₂ (⟨s, hs⟩, ⟨t, ht⟩, i)).im| := by
            simp
        _ ≤ 2 * M / (N₀ : ℝ) + 2 * M / (N₀ : ℝ) := add_le_add hre_diff him_diff
        _ = 4 * M / (N₀ : ℝ) := by ring
    have hmQ_le : (polyMahlerInt Q) ^ q_deg ≤ (M_Q : ℝ) := by
      have h1 : polyMahlerInt Q ≤ Real.sqrt ((d : ℝ) + 1) * polySupNormInt Q := by
        have h := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
        rwa [hQC_deg] at h
      have hsq : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
          (by norm_num)⟩
      have hsup : polySupNormInt Q = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
      have hm_le : polyMahlerInt Q ≤ (((d + 1) * polyNorm Q : ℕ) : ℝ) := by
        calc polyMahlerInt Q ≤ Real.sqrt ((d : ℝ) + 1) * polySupNormInt Q := h1
          _ ≤ ((d : ℝ) + 1) * (polyNorm Q : ℝ) := by
              rw [hsup]
              exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
          _ = (((d + 1) * polyNorm Q : ℕ) : ℝ) := by push_cast; ring
      exact (pow_le_pow_left₀ (polyMahlerInt_pos_of_ne_zero hQ_ne).le hm_le q_deg).trans_eq
        (by dsimp only [M_Q]; push_cast; rfl)
    have h4M_lt : 4 * M / (N₀ : ℝ) < ((polyMahlerInt Q) ^ q_deg)⁻¹ := by
      have hmQ_pow_pos : 0 < (polyMahlerInt Q) ^ q_deg := pow_pos (polyMahlerInt_pos_of_ne_zero hQ_ne) q_deg
      rw [← one_div, lt_div_iff₀ hmQ_pow_pos]
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
      rw [div_mul_eq_mul_div, div_lt_one hN₀_pos]
      have hnat_lt : 4 * (M_coeff * Hc) * M_Q < C₀ * Hc := by
        dsimp only [C₀]
        calc 4 * (M_coeff * Hc) * M_Q = (4 * M_coeff * M_Q) * Hc := by ring
          _ < (4 * M_coeff * M_Q + 1) * Hc := by nlinarith [hHc1]
      calc 4 * M * (polyMahlerInt Q) ^ q_deg
          ≤ 4 * M * (M_Q : ℝ) := mul_le_mul_of_nonneg_left hmQ_le (by positivity)
        _ = ((4 * (M_coeff * Hc) * M_Q : ℕ) : ℝ) := by dsimp only [M]; push_cast; ring
        _ < (N₀ : ℝ) := by exact_mod_cast hnat_lt
    have hlt_eval := lt_of_le_of_lt hnorm_z h4M_lt
    exact (div_lt_iff₀ (hw_pos i)).mp hlt_eval

private lemma polyL2_Q_le_two_pow' {Q : Polynomial ℤ} {d h_eff : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hd_le_heff : d ≤ h_eff)
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff)) :
    polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ (2 : ℝ) ^ (3 * h_eff) := by
  have h1 := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
  have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
  have hd2 : d + 1 ≤ 2 ^ d := by
    refine Nat.le_induction (by norm_num) (fun k _ ih => ?_) d hd1
    calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
      _ = 2 ^ (k + 1) := by ring
  have hsq : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (2 : ℝ) ^ d := by
    have hle1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree]
    have hsq1 : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (Q.natDegree : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hle1 (by norm_num)⟩
    rw [← hd_eq] at hsq1 ⊢
    exact hsq1.trans (by exact_mod_cast hd2)
  rw [hsup] at h1
  calc polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree
      ≤ Real.sqrt ((Q.natDegree : ℝ) + 1) * (polyNorm Q : ℝ) := h1
    _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * h_eff) := by
        gcongr; exact_mod_cast (Nat.le_add_right _ 2).trans hH2_le
    _ ≤ (2 : ℝ) ^ h_eff * (2 : ℝ) ^ (2 * h_eff) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd_le_heff) (by positivity)
    _ = (2 : ℝ) ^ (3 * h_eff) := by rw [← pow_add]; congr 1; ring

private theorem resultant_cofactor_bounds' {ω : ℂ} {Q U : Polynomial ℤ}
    (_hQ_deg : 1 ≤ Q.natDegree) (_hU_ne : U ≠ 0)
    {d h_eff b w K_bd E_U : ℕ}
    (hd_eq : d = Q.natDegree) (hU_deg : U.natDegree ≤ K_bd)
    (_hK_bd1 : 1 ≤ K_bd) (_hd_le_K : d ≤ K_bd)
    (_hw_ge1 : (1 : ℝ) ≤ (w : ℝ)) (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ))
    (hw_2pow : w ≤ 2 ^ (2 * b)) (hd_2pow : d ≤ 2 ^ (2 * b))
    (hK_2pow : K_bd + 1 ≤ 2 ^ (25 * b))
    (hL2Q : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ (2 : ℝ) ^ (3 * h_eff))
    (hNormU : (polyNorm U : ℝ) ≤ (2 : ℝ) ^ E_U) :
    let W : ℝ := max 1 ‖ω‖
    let cofQ : ℝ := (U.natDegree : ℝ) * W ^ (U.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1) *
      (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ Q.natDegree
    let cofU : ℝ := (Q.natDegree : ℝ) * W ^ (Q.natDegree - 1) *
      (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree *
      (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (Q.natDegree - 1)
    cofQ ≤ (2 : ℝ) ^ (25 * b + 2 * K_bd * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) ∧
    cofU ≤ (2 : ℝ) ^ (2 * b + 2 * d * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) := by
  intro W cofQ cofU
  have hW_2pow : W ≤ (2 : ℝ) ^ (2 * b) := hω_le_w.trans (by exact_mod_cast hw_2pow)
  have hL2U_2pow : polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree ≤ (2 : ℝ) ^ (25 * b + E_U) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (U.map (Int.castRingHom ℂ)) U.natDegree
    have hsup : (U.map (Int.castRingHom ℂ)).supNorm = (polyNorm U : ℝ) := polySupNormInt_eq_polyNorm U
    have hsq : Real.sqrt ((U.natDegree : ℝ) + 1) ≤ (2 : ℝ) ^ (25 * b) := by
      have hle1 : (1 : ℝ) ≤ (U.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) U.natDegree]
      have hsq1 : Real.sqrt ((U.natDegree : ℝ) + 1) ≤ (U.natDegree : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hle1 (by norm_num)⟩
      exact hsq1.trans (by exact_mod_cast (Nat.add_le_add_right hU_deg 1).trans hK_2pow)
    rw [hsup] at h1
    calc polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree
        ≤ Real.sqrt ((U.natDegree : ℝ) + 1) * (polyNorm U : ℝ) := h1
      _ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ E_U :=
          mul_le_mul hsq hNormU (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (25 * b + E_U) := (pow_add 2 (25 * b) E_U).symm
  constructor
  · have hUdeg_R : (U.natDegree : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
      exact_mod_cast (hU_deg.trans (Nat.le_succ K_bd)).trans hK_2pow
    have hW_pow : W ^ (U.natDegree - 1) ≤ (2 : ℝ) ^ (2 * K_bd * b) := by
      calc W ^ (U.natDegree - 1) ≤ ((2 : ℝ) ^ (2 * b)) ^ (U.natDegree - 1) :=
            pow_le_pow_left₀ (by linarith [le_max_left 1 ‖ω‖]) hW_2pow _
        _ ≤ ((2 : ℝ) ^ (2 * b)) ^ K_bd :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hU_deg)
        _ = (2 : ℝ) ^ (2 * K_bd * b) := by rw [← pow_mul]; congr 1; ring
    have hQ_pow : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1) ≤
        (2 : ℝ) ^ (3 * K_bd * h_eff) := by
      calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (U.natDegree - 1)
          ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ (U.natDegree - 1) :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hL2Q _
        _ ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ K_bd :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ((Nat.sub_le _ _).trans hU_deg)
        _ = (2 : ℝ) ^ (3 * K_bd * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hU_pow : (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ Q.natDegree ≤
        (2 : ℝ) ^ (d * (25 * b + E_U)) := by
      rw [← hd_eq]
      calc (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ d
          ≤ ((2 : ℝ) ^ (25 * b + E_U)) ^ d := pow_le_pow_left₀ (polyL2_nonneg _ _) hL2U_2pow _
        _ = (2 : ℝ) ^ (d * (25 * b + E_U)) := by rw [← pow_mul]; congr 1; ring
    calc cofQ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ (2 * K_bd * b) * (2 : ℝ) ^ (3 * K_bd * h_eff) *
            (2 : ℝ) ^ (d * (25 * b + E_U)) := by
          dsimp only [cofQ]
          refine mul_le_mul (mul_le_mul (mul_le_mul hUdeg_R hW_pow (by positivity) (by positivity))
            hQ_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
            hU_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
      _ = (2 : ℝ) ^ (25 * b + 2 * K_bd * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
  · have hd_R : (Q.natDegree : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
      rw [← hd_eq]; exact_mod_cast hd_2pow
    have hW_pow : W ^ (Q.natDegree - 1) ≤ (2 : ℝ) ^ (2 * d * b) := by
      rw [← hd_eq]
      calc W ^ (d - 1) ≤ ((2 : ℝ) ^ (2 * b)) ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith [le_max_left 1 ‖ω‖]) hW_2pow _
        _ ≤ ((2 : ℝ) ^ (2 * b)) ^ d :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le d 1)
        _ = (2 : ℝ) ^ (2 * d * b) := by rw [← pow_mul]; congr 1; ring
    have hQ_pow : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree ≤
        (2 : ℝ) ^ (3 * K_bd * h_eff) := by
      calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ U.natDegree
          ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ U.natDegree :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hL2Q _
        _ ≤ ((2 : ℝ) ^ (3 * h_eff)) ^ K_bd :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hU_deg
        _ = (2 : ℝ) ^ (3 * K_bd * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hU_pow : (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (Q.natDegree - 1) ≤
        (2 : ℝ) ^ (d * (25 * b + E_U)) := by
      rw [← hd_eq]
      calc (polyL2 (U.map (Int.castRingHom ℂ)) U.natDegree) ^ (d - 1)
          ≤ ((2 : ℝ) ^ (25 * b + E_U)) ^ (d - 1) :=
            pow_le_pow_left₀ (polyL2_nonneg _ _) hL2U_2pow _
        _ ≤ ((2 : ℝ) ^ (25 * b + E_U)) ^ d :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le d 1)
        _ = (2 : ℝ) ^ (d * (25 * b + E_U)) := by rw [← pow_mul]; congr 1; ring
    calc cofU ≤ (2 : ℝ) ^ (2 * b) * (2 : ℝ) ^ (2 * d * b) * (2 : ℝ) ^ (3 * K_bd * h_eff) *
            (2 : ℝ) ^ (d * (25 * b + E_U)) := by
          dsimp only [cofU]
          refine mul_le_mul (mul_le_mul (mul_le_mul hd_R hW_pow (by positivity) (by positivity))
            hQ_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity))
            hU_pow (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
      _ = (2 : ℝ) ^ (2 * b + 2 * d * b + 3 * K_bd * h_eff + d * (25 * b + E_U)) := by
          rw [← pow_add, ← pow_add, ← pow_add]

private lemma omega_two_pow_domination_helpers' {b w d h_eff S L S₁ T K q_deg : ℕ}
    (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (_hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S)
    (_hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b)) :
    4 * K * L ≤ 2 ^ (25 * b) ∧
    K * L * d ≤ 2 ^ (25 * b) ∧
    5 * w * S₁ ≤ 2 ^ (25 * b) ∧
    16 * (S₁ + 1) ≤ 2 ^ (25 * b) ∧
    L * S₁ + 1 ≤ 2 ^ (25 * b) ∧
    K + d + 1 ≤ 2 ^ (25 * b) ∧
    2 * L * w ^ 2 ≤ 2 ^ (25 * b) ∧
    3 * (K * L) + 12 * S₁ * L * w + 1 ≤ S₁ * T := by
  have hb_pow : b ≤ 2 ^ b := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have h1 : 4 * K * L ≤ 2 ^ (25 * b) := by
    have hpow : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
      rw [hK, hL, hS]; ring
    have hconst : 12 * 10 ^ 12 ≤ 2 ^ 44 := by norm_num
    have hw3 : w ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hw_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have hd2 : d ^ 2 ≤ 2 ^ (4 * b) := (Nat.pow_le_pow_left hd_2pow 2).trans_eq (by rw [← pow_mul]; ring_nf)
    have hb3 : b ^ 3 ≤ 2 ^ (3 * b) := (Nat.pow_le_pow_left hb_pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    rw [hpow]
    calc 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3
        ≤ 2 ^ 44 * 2 ^ (6 * b) * 2 ^ (4 * b) * 2 ^ (3 * b) * 2 ^ (3 * b) := by
          gcongr
      _ = 2 ^ (44 + 6 * b + 4 * b + 3 * b + 3 * b) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : K * L * d ≤ 2 ^ (25 * b) := by
    have hpow : K * L * d = 3 * 10 ^ 12 * w ^ 3 * d ^ 3 * h_eff * b ^ 3 := by
      rw [hK, hL, hS]; ring
    have hconst : 3 * 10 ^ 12 ≤ 2 ^ 42 := by norm_num
    have hw3 : w ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hw_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have hd3 : d ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hd_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have hb3 : b ^ 3 ≤ 2 ^ (3 * b) := (Nat.pow_le_pow_left hb_pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    rw [hpow]
    calc 3 * 10 ^ 12 * w ^ 3 * d ^ 3 * h_eff * b ^ 3
        ≤ 2 ^ 42 * 2 ^ (6 * b) * 2 ^ (6 * b) * 2 ^ (3 * b) * 2 ^ (3 * b) := by
          gcongr
      _ = 2 ^ (42 + 6 * b + 6 * b + 3 * b + 3 * b) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb1 : 1 ≤ b := by omega
  have h3 : 5 * w * S₁ ≤ 2 ^ (25 * b) := by
    have hle : 5 * w * S₁ ≤ 4 * K * L := by
      have hKL_eq : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
        rw [hK, hL, hS]; ring
      have h5_eq : 5 * w * S₁ = 5 * 10 ^ 6 * w ^ 2 * d * b ^ 2 := by rw [hS₁, hS]; ring
      rw [hKL_eq, h5_eq]
      have hc : 5 * 10 ^ 6 ≤ 12 * 10 ^ 12 := by norm_num
      have hw_pos : 1 ≤ w := by omega
      have hdb : 1 ≤ w * (d * h_eff * b) :=
        Nat.succ_le_of_lt (Nat.mul_pos hw_pos (Nat.mul_pos (Nat.mul_pos hd1 (by omega : 0 < h_eff)) hb1))
      calc 5 * 10 ^ 6 * w ^ 2 * d * b ^ 2
          = (5 * 10 ^ 6) * ((w ^ 2 * d * b ^ 2) * 1) := by ring
        _ ≤ (12 * 10 ^ 12) * ((w ^ 2 * d * b ^ 2) * (w * (d * h_eff * b))) :=
            Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hdb)
        _ = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
    exact hle.trans h1
  have h4 : 16 * (S₁ + 1) ≤ 2 ^ (25 * b) := by
    have hle : 16 * (S₁ + 1) ≤ 4 * K * L := by
      have hS₁1 : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁, hS]; positivity)
      have h16 : 16 * (S₁ + 1) ≤ 32 * S₁ := by omega
      have hKL_eq : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
        rw [hK, hL, hS]; ring
      have h32_eq : 32 * S₁ = 32 * 10 ^ 6 * w * d * b ^ 2 := by rw [hS₁, hS]; ring
      have hmul : 32 * S₁ ≤ 4 * K * L := by
        rw [hKL_eq, h32_eq]
        have hc : 32 * 10 ^ 6 ≤ 12 * 10 ^ 12 := by norm_num
        have hw2 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hrest : 1 ≤ w ^ 2 * d * h_eff * b :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hw2 hd1) (by omega : 0 < h_eff)) hb1)
        calc 32 * 10 ^ 6 * w * d * b ^ 2
            = (32 * 10 ^ 6) * ((w * d * b ^ 2) * 1) := by ring
          _ ≤ (12 * 10 ^ 12) * ((w * d * b ^ 2) * (w ^ 2 * d * h_eff * b)) :=
              Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hrest)
          _ = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
      exact h16.trans hmul
    exact hle.trans h1
  have h5 : L * S₁ + 1 ≤ 2 ^ (25 * b) := by
    have hle : L * S₁ + 1 ≤ 4 * K * L := by
      have hLS1 : 1 ≤ L * S₁ := Nat.succ_le_of_lt (by rw [hL, hS₁, hS]; positivity)
      have h2LS : L * S₁ + 1 ≤ 2 * (L * S₁) := by omega
      have hKL_eq : 4 * K * L = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by
        rw [hK, hL, hS]; ring
      have hLS_eq : 2 * (L * S₁) = 2 * 10 ^ 9 * w ^ 2 * d * h_eff * b ^ 3 := by
        rw [hL, hS₁, hS]; ring
      have hmul : 2 * (L * S₁) ≤ 4 * K * L := by
        rw [hKL_eq, hLS_eq]
        have hc : 2 * 10 ^ 9 ≤ 12 * 10 ^ 12 := by norm_num
        have hwd : 1 ≤ w * d := Nat.mul_pos (by omega : 0 < w) hd1
        calc 2 * 10 ^ 9 * w ^ 2 * d * h_eff * b ^ 3
            = (2 * 10 ^ 9) * (w ^ 2 * d * h_eff * b ^ 3) * 1 := by ring
          _ ≤ (12 * 10 ^ 12) * (w ^ 2 * d * h_eff * b ^ 3) * (w * d) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hwd
          _ = 12 * 10 ^ 12 * w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
      exact h2LS.trans hmul
    exact hle.trans h1
  have h6 : K + d + 1 ≤ 2 ^ (25 * b) := by
    have hle : K + d + 1 ≤ 4 * K * L := by
      have hL1 : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
      have hw_pos : 1 ≤ w := by omega
      have hwb : 0 < 1000 * w * b := Nat.mul_pos (Nat.mul_pos (by norm_num) hw_pos) hb1
      have hd_le_S : d ≤ S := by
        rw [hS, show 1000 * w * d * b = (1000 * w * b) * d by ring]
        exact Nat.le_mul_of_pos_left d hwb
      have hS_le_K : S ≤ K := by
        rw [hK]
        exact Nat.le_mul_of_pos_left S (by positivity)
      have hd_le_K : d ≤ K := hd_le_S.trans hS_le_K
      have hK1 : 1 ≤ K := hd1.trans hd_le_K
      have h3K : K + d + 1 ≤ 4 * K := by omega
      calc K + d + 1 ≤ 4 * K := h3K
        _ = (4 * K) * 1 := by ring
        _ ≤ (4 * K) * L := Nat.mul_le_mul_left _ hL1
    exact hle.trans h1
  have h7 : 2 * L * w ^ 2 ≤ 2 ^ (25 * b) := by
    have hpow : 2 * L * w ^ 2 = 2000 * w ^ 3 * h_eff * b := by rw [hL]; ring
    have hc : 2000 ≤ 2 ^ 11 := by norm_num
    have hw3 : w ^ 3 ≤ 2 ^ (6 * b) := (Nat.pow_le_pow_left hw_2pow 3).trans_eq (by rw [← pow_mul]; ring_nf)
    rw [hpow]
    calc 2000 * w ^ 3 * h_eff * b
        ≤ 2 ^ 11 * 2 ^ (6 * b) * 2 ^ (3 * b) * 2 ^ b := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hw3) hh_2pow) hb_pow
      _ = 2 ^ (11 + 6 * b + 3 * b + b) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 3 * (K * L) + 12 * S₁ * L * w + 1 ≤ S₁ * T := by
    have hKL_ST : K * L = 3 * S * T := by rw [hK, hT]; ring
    have hKL_S1T : 3 * (K * L) = 9 * (S * T) := by rw [hKL_ST]; ring
    have hS1_eq : S₁ * T = 1000 * b * (S * T) := by rw [hS₁]; ring
    have h9ST : 9 * (S * T) ≤ 500 * b * (S * T) :=
      Nat.mul_le_mul_right _ (by omega : 9 ≤ 500 * b)
    have h12 : 12 * S₁ * L * w + 1 ≤ 500 * b * (S * T) := by
      have h500_eq : 500 * b * (S * T) = 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by
        rw [hT]; ring
      have hc : 12000 ≤ 500 * 10 ^ 6 := by norm_num
      have hdb : 1 ≤ d * b := Nat.mul_pos hd1 hb1
      have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
      have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
      have hw_pos : 1 ≤ w := by omega
      rw [h500_eq]
      have hmul_lt : 12 * S₁ * L * w < 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by
        have hposX : 0 < S * b * L * w :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS_pos hb1) hL_pos) hw_pos
        calc 12 * S₁ * L * w = 12000 * (S * b * L * w) := by rw [hS₁]; ring
          _ < 500 * 10 ^ 6 * (S * b * L * w) := by omega
          _ = 500 * 10 ^ 6 * (S * b * L * w) * 1 := by ring
          _ ≤ 500 * 10 ^ 6 * (S * b * L * w) * (d * b) := Nat.mul_le_mul_left _ hdb
          _ = 500 * 10 ^ 6 * (S * b * L * w * (d * b)) := by ring
      omega
    linarith only [hKL_S1T, hS1_eq, h9ST, h12]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma omega_exponent_arith_helpers_rat {w d h_eff b S L S₁ T K q_deg E_Hc : ℕ}
    (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w) (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) :
    let E_quot_S := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S + 6 * q_deg * h_eff
    let E_quot_S1 := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff
    let E_cofQ := 25 * b + 2 * (K + d) * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S1)
    let E_cofV := 2 * b + 2 * d * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S1)
    let E_MR := 25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁
    let E_copQ := 25 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc)
    let E_copP := 2 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc)
    E_cofQ + 2 ≤ 300 * S₁ * T * b ∧
    E_cofV + (2 * T * b + w * L * S₁) + 25 * T * b + E_MR + 2 ≤ S * T ∧
    E_cofV + (2 * T * b + w * L * S₁) + 25 * T * b + 1 + 25 * b + 50 * S * T * b +
      (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S) + 2 ≤ 300 * S₁ * T * b ∧
    E_copQ + 2 ≤ 300 * S₁ * T * b ∧
    E_copP + 1 ≤ S * T ∧
    50 * b * (K * L) + E_MR + (S * T + 1) + 2 ≤ S₁ * T ∧
    50 * b * (K * L) + (S * T + 1) + 1 + 25 * b + 50 * S₁ * T * b +
      (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S1) + 2 ≤ 300 * S₁ * T * b := by
  intro E_quot_S E_quot_S1 E_cofQ E_cofV E_MR E_copQ E_copP
  let U : ℕ := w ^ 3 * d ^ 2 * h_eff * b ^ 3
  have hw1 : 1 ≤ w := by omega
  have hb1 : 1 ≤ b := by omega
  have hh1 : 1 ≤ h_eff := by omega
  have hU_pos : 1 ≤ U := Nat.succ_le_of_lt (by dsimp only [U]; positivity)
  have hST_eq : S * T = 10 ^ 12 * U := by
    dsimp only [U]; rw [hS, hT, hL]; ring
  have hT_eq : T = 10 ^ 9 * w ^ 2 * d * h_eff * b ^ 2 := by rw [hT, hL]; ring
  have hK_eq : K = 3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2 := by rw [hK, hS]; ring
  have hS1_eq : S₁ = 10 ^ 6 * w * d * b ^ 2 := by rw [hS₁, hS]; ring
  have hq_le : d * q_deg ≤ 2 * K := by
    rw [hq, hK]
    have hS1 : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
    have h3 : 1 ≤ 3 * 10 ^ 6 * w * b * S := Nat.succ_le_of_lt (by positivity)
    have h1 : d ≤ 3 * 10 ^ 6 * w * d * b * S := by
      rw [show 3 * 10 ^ 6 * w * d * b * S = (3 * 10 ^ 6 * w * b * S) * d by ring]
      exact Nat.le_mul_of_pos_left d h3
    have h2 : d * (3 * 10 ^ 6 * w * b * S + 1) ≤ (3 * 10 ^ 6 * w * d * b * S) + d := by
      rw [mul_add, mul_one]
      have hd_eq_mul : d * (3 * 10 ^ 6 * w * b * S) = 3 * 10 ^ 6 * w * d * b * S := by ring
      rw [hd_eq_mul]
    omega
  have hw3_ge1 : 1 ≤ w ^ 3 := Nat.one_le_pow 3 w hw1
  have hd2_ge1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd1
  have hb2_ge1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
  have hb3_ge1 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb1
  have h_bU : b ≤ U := by
    dsimp only [U]
    have hwd : 1 ≤ w ^ 3 * d ^ 2 * h_eff := Nat.mul_pos (Nat.mul_pos hw3_ge1 hd2_ge1) hh1
    calc b = 1 * (b * 1) := by ring
      _ ≤ (w ^ 3 * d ^ 2 * h_eff) * (b * b ^ 2) :=
          Nat.mul_le_mul hwd (Nat.mul_le_mul_left b hb2_ge1)
      _ = w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
  have h_dbU : d * b ≤ U := by
    dsimp only [U]
    have hwh : 1 ≤ w ^ 3 * h_eff := Nat.mul_pos hw3_ge1 hh1
    calc d * b = 1 * (d * 1) * (b * 1) := by ring
      _ ≤ (w ^ 3 * h_eff) * (d * d) * (b * b ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hwh (Nat.mul_le_mul_left d hd1)) (Nat.mul_le_mul_left b hb2_ge1)
      _ = w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
  have h_dhU : d * h_eff ≤ U := by
    dsimp only [U]
    calc d * h_eff = 1 * (d * 1) * h_eff * 1 := by ring
      _ ≤ w ^ 3 * (d * d) * h_eff * b ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right h_eff (Nat.mul_le_mul hw3_ge1 (Nat.mul_le_mul_left d hd1))) hb3_ge1
      _ = w ^ 3 * d ^ 2 * h_eff * b ^ 3 := by ring
  have h_Tb : T * b ≤ 10 ^ 9 * U := by
    rw [hT_eq]; dsimp only [U]
    have hwd : 1 ≤ w * d := Nat.mul_pos hw1 hd1
    calc (10 ^ 9 * w ^ 2 * d * h_eff * b ^ 2) * b
        = 10 ^ 9 * (w ^ 2 * d * h_eff * b ^ 3) * 1 := by ring
      _ ≤ 10 ^ 9 * (w ^ 2 * d * h_eff * b ^ 3) * (w * d) := Nat.mul_le_mul_left _ hwd
      _ = 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dTb : d * T * b ≤ 10 ^ 9 * U := by
    rw [hT_eq]; dsimp only [U]
    calc d * (10 ^ 9 * w ^ 2 * d * h_eff * b ^ 2) * b
        = 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 3) * 1 := by ring
      _ ≤ 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 3) * w := Nat.mul_le_mul_left _ hw1
      _ = 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_Kb : K * b ≤ 3 * 10 ^ 9 * U := by
    rw [hK_eq]; dsimp only [U]
    have hwh : 1 ≤ w * h_eff := Nat.mul_pos hw1 hh1
    calc (3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2) * b
        = 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * 1 := by ring
      _ ≤ 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * (w * h_eff) := Nat.mul_le_mul_left _ hwh
      _ = 3 * 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dKb : d * K * b ≤ 3 * 10 ^ 9 * U := by
    rw [hK_eq]; dsimp only [U]
    calc d * (3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2) * b
        = 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * (1 * d) := by ring
      _ ≤ 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * b ^ 3) * (w * h_eff) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hw1 hd_le_heff)
      _ = 3 * 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_Kh : K * h_eff ≤ 3 * 10 ^ 9 * U := by
    rw [hK_eq]; dsimp only [U]
    have hwb : 1 ≤ w * b := Nat.mul_pos hw1 hb1
    calc (3 * 10 ^ 9 * w ^ 2 * d ^ 2 * b ^ 2) * h_eff
        = 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 2) * 1 := by ring
      _ ≤ 3 * 10 ^ 9 * (w ^ 2 * d ^ 2 * h_eff * b ^ 2) * (w * b) := Nat.mul_le_mul_left _ hwb
      _ = 3 * 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_wLS : w * L * S ≤ 10 ^ 6 * U := by
    rw [hL, hS]; dsimp only [U]
    have hdb : 1 ≤ d * b := Nat.mul_pos hd1 hb1
    calc w * (1000 * w * h_eff * b) * (1000 * w * d * b)
        = 10 ^ 6 * (w ^ 3 * d * h_eff * b ^ 2) * 1 := by ring
      _ ≤ 10 ^ 6 * (w ^ 3 * d * h_eff * b ^ 2) * (d * b) := Nat.mul_le_mul_left _ hdb
      _ = 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dwLS : d * w * L * S ≤ 10 ^ 6 * U := by
    rw [hL, hS]; dsimp only [U]
    calc d * w * (1000 * w * h_eff * b) * (1000 * w * d * b)
        = 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 2) * 1 := by ring
      _ ≤ 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 2) * b := Nat.mul_le_mul_left _ hb1
      _ = 10 ^ 6 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_wLS1 : w * L * S₁ ≤ 10 ^ 9 * U := by
    rw [hL, hS1_eq]; dsimp only [U]
    calc w * (1000 * w * h_eff * b) * (10 ^ 6 * w * d * b ^ 2)
        = 10 ^ 9 * (w ^ 3 * d * h_eff * b ^ 3) * 1 := by ring
      _ ≤ 10 ^ 9 * (w ^ 3 * d * h_eff * b ^ 3) * d := Nat.mul_le_mul_left _ hd1
      _ = 10 ^ 9 * (w ^ 3 * d ^ 2 * h_eff * b ^ 3) := by ring
  have h_dwLS1 : d * w * L * S₁ ≤ 10 ^ 9 * U := by
    rw [hL, hS1_eq]; dsimp only [U]; ring_nf; exact le_rfl
  have h_dqh : d * q_deg * h_eff ≤ 6 * 10 ^ 9 * U := by
    calc d * q_deg * h_eff ≤ (2 * K) * h_eff := Nat.mul_le_mul_right h_eff hq_le
      _ = 2 * (K * h_eff) := by ring
      _ ≤ 2 * (3 * 10 ^ 9 * U) := Nat.mul_le_mul_left 2 h_Kh
      _ = 6 * 10 ^ 9 * U := by ring
  have h_qh : q_deg * h_eff ≤ 6 * 10 ^ 9 * U :=
    (Nat.le_mul_of_pos_left _ hd1).trans (by simpa [mul_assoc] using h_dqh)
  have h_S_le_S1 : S ≤ S₁ := by
    rw [hS₁]
    have h1000b : 1 ≤ 1000 * b := by omega
    calc S = S * 1 := by ring
      _ ≤ S * (1000 * b) := Nat.mul_le_mul_left S h1000b
      _ = 1000 * S * b := by ring
  have h_EHc : E_Hc ≤ 280 * 10 ^ 9 * U := by
    rw [hE_Hc]
    linarith only [h_bU, h_Tb, h_Kb, h_wLS, h_qh]
  have h_dEHc : d * E_Hc ≤ 280 * 10 ^ 9 * U := by
    rw [hE_Hc]
    have hmul : d * (60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) =
        60 * (d * b) + 60 * (d * T * b) + 60 * (d * K * b) + 2 * (d * w * L * S) + 6 * (d * q_deg * h_eff) := by ring
    rw [hmul]
    linarith only [h_dbU, h_dTb, h_dKb, h_dwLS, h_dqh]
  have h_dEquotS1 : d * E_quot_S1 ≤ 400 * 10 ^ 9 * U := by
    dsimp only [E_quot_S1]
    have hmul : d * (90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff) =
        90 * (d * b) + 90 * (d * T * b) + 90 * (d * K * b) + 2 * (d * w * L * S) +
          (d * w * L * S₁) + 6 * (d * q_deg * h_eff) := by ring
    rw [hmul]
    linarith only [h_dbU, h_dTb, h_dKb, h_dwLS, h_dwLS1, h_dqh]
  have h_EquotS1 : E_quot_S1 ≤ 400 * 10 ^ 9 * U :=
    (Nat.le_mul_of_pos_left _ hd1).trans h_dEquotS1
  have h_EquotS : E_quot_S ≤ E_quot_S1 := by
    dsimp only [E_quot_S, E_quot_S1]
    have hle : w * L * S ≤ w * L * S₁ := Nat.mul_le_mul_left _ h_S_le_S1
    linarith only [hle]
  have h_cofQ_U : E_cofQ ≤ 420 * 10 ^ 9 * U := by
    dsimp only [E_cofQ]
    have h1 : 2 * (K + d) * b = 2 * (K * b) + 2 * (d * b) := by ring
    have h2 : 3 * (K + d) * h_eff = 3 * (K * h_eff) + 3 * (d * h_eff) := by ring
    have h3 : d * (25 * b + E_quot_S1) = 25 * (d * b) + d * E_quot_S1 := by ring
    rw [h1, h2, h3]
    linarith only [h_bU, h_dbU, h_dhU, h_Kb, h_Kh, h_dEquotS1]
  have h_cofV_U : E_cofV ≤ 420 * 10 ^ 9 * U := by
    dsimp only [E_cofV]
    have h2 : 3 * (K + d) * h_eff = 3 * (K * h_eff) + 3 * (d * h_eff) := by ring
    have h3 : d * (25 * b + E_quot_S1) = 25 * (d * b) + d * E_quot_S1 := by ring
    rw [h2, h3]
    linarith only [h_bU, h_dbU, h_dhU, h_Kh, h_dEquotS1]
  have h_MR_U : E_MR ≤ 370 * 10 ^ 9 * U := by
    dsimp only [E_MR]
    linarith only [h_bU, h_dbU, h_Kb, h_EHc, h_wLS1]
  have h_copQ_U : E_copQ ≤ 300 * 10 ^ 9 * U := by
    dsimp only [E_copQ]
    have h1 : d * (25 * b + E_Hc) = 25 * (d * b) + d * E_Hc := by ring
    rw [h1]
    linarith only [h_bU, h_dbU, h_dhU, h_dEHc]
  have h_copP_U : E_copP ≤ 300 * 10 ^ 9 * U := by
    have : E_copP ≤ E_copQ := by dsimp only [E_copP, E_copQ]; linarith only [h_bU]
    exact this.trans h_copQ_U
  let STb : ℕ := S * T * b
  let S1T : ℕ := S₁ * T
  let S1Tb : ℕ := S₁ * T * b
  have h_ST_le_S1Tb : S * T ≤ S1Tb := by
    have hS_S1 : S ≤ S₁ * b := by
      rw [hS₁]
      have h1000b2 : 1 ≤ 1000 * b * b := Nat.mul_pos (by omega) hb1
      calc S = S * 1 := by ring
        _ ≤ S * (1000 * b * b) := Nat.mul_le_mul_left S h1000b2
        _ = 1000 * S * b * b := by ring
    dsimp only [S1Tb]
    calc S * T ≤ (S₁ * b) * T := Nat.mul_le_mul_right T hS_S1
      _ = S₁ * T * b := by ring
  have h_KL : K * L = 3 * S * T := by rw [hK, hT]; ring
  have h_STb_S1T : 1000 * STb = S1T := by dsimp only [STb, S1T]; rw [hS₁]; ring
  have h_S1T_S1Tb : S1T ≤ S1Tb := by dsimp only [S1T, S1Tb]; exact Nat.le_mul_of_pos_right _ hb1
  have h2Tb : 2 * T * b ≤ 2 * 10 ^ 9 * U := by
    calc 2 * T * b = 2 * (T * b) := by ring
      _ ≤ 2 * (10 ^ 9 * U) := Nat.mul_le_mul_left 2 h_Tb
      _ = 2 * 10 ^ 9 * U := by ring
  have h25Tb : 25 * T * b ≤ 25 * 10 ^ 9 * U := by
    calc 25 * T * b = 25 * (T * b) := by ring
      _ ≤ 25 * (10 ^ 9 * U) := Nat.mul_le_mul_left 25 h_Tb
      _ = 25 * 10 ^ 9 * U := by ring
  have h50STb : 50 * S * T * b ≤ 50 * S1Tb := by
    dsimp only [S1Tb]
    calc 50 * S * T * b = S * (50 * T * b) := by ring
      _ ≤ S₁ * (50 * T * b) := Nat.mul_le_mul_right _ h_S_le_S1
      _ = 50 * (S₁ * T * b) := by ring
  have h50S1Tb : 50 * S₁ * T * b = 50 * S1Tb := by dsimp only [S1Tb]; ring
  have h300 : 300 * S₁ * T * b = 300 * S1Tb := by dsimp only [S1Tb]; ring
  have h150 : 50 * b * (K * L) = 150 * STb := by rw [h_KL]; dsimp only [STb]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h300]; linarith only [h_cofQ_U, hST_eq, h_ST_le_S1Tb, hU_pos]
  · linarith only [h_cofV_U, h2Tb, h_wLS1, h25Tb, h_MR_U, hST_eq, hU_pos]
  · have h3Kb : 3 * (K + d) * b = 3 * (K * b) + 3 * (d * b) := by ring
    have hrest : E_cofV + (2 * T * b + w * L * S₁) + 25 * T * b + 1 + 25 * b +
        (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S) + 2 ≤ S * T := by
      rw [h3Kb]
      linarith only [h_cofV_U, h2Tb, h_wLS1, h25Tb, h_bU, h_Kb, h_dbU, h_EquotS, h_EquotS1, hST_eq, hU_pos]
    rw [h300]
    linarith only [hrest, h50STb, h_ST_le_S1Tb]
  · rw [h300]; linarith only [h_copQ_U, hST_eq, h_ST_le_S1Tb, hU_pos]
  · linarith only [h_copP_U, hST_eq, hU_pos]
  · have hMR_ST : E_MR ≤ S * T := by linarith only [h_MR_U, hST_eq]
    have hST_le_STb : S * T ≤ STb := by dsimp only [STb]; exact Nat.le_mul_of_pos_right _ hb1
    change 50 * b * (K * L) + E_MR + (S * T + 1) + 2 ≤ S1T
    rw [h150]
    linarith only [hMR_ST, hST_le_STb, h_STb_S1T, hU_pos, hST_eq]
  · have h3Kb : 3 * (K + d) * b = 3 * (K * b) + 3 * (d * b) := by ring
    have hrest : E_quot_S1 + 2 * T * b + 75 * b + 3 * (K + d) * b + 4 ≤ S * T := by
      rw [h3Kb]
      linarith only [h_EquotS1, h2Tb, h_bU, h_Kb, h_dbU, hST_eq, hU_pos]
    have h150_le : 150 * STb ≤ S1Tb := by linarith only [h_STb_S1T, h_S1T_S1Tb]
    have hST_small : 2 * (S * T) ≤ S1Tb := by
      calc 2 * (S * T) ≤ 1000 * (S * T * b) := by
            have h2 : 2 ≤ 1000 * b := by omega
            calc 2 * (S * T) ≤ (1000 * b) * (S * T) := Nat.mul_le_mul_right _ h2
              _ = 1000 * (S * T * b) := by ring
        _ = S1T := h_STb_S1T
        _ ≤ S1Tb := h_S1T_S1Tb
    rw [h150, h50S1Tb, h300]
    linarith only [hrest, h150_le, hST_small, hU_pos]

private lemma coprime_small_eval_lower_bound_rat {ω : ℂ} {Q P : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP_ne : P ≠ 0) (hP_lt : P.natDegree < Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg Hc E_Hc : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (_hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ))
    (hP_norm : polyNorm P ≤ Hc) (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b)) :
    (1 / 2 : ℝ) ^ (S * T + 1) ≤ ‖Polynomial.aeval ω P‖ := by
  by_cases hP_deg0 : P.natDegree = 0
  · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
    have hc_ne : P.coeff 0 ≠ 0 := by
      intro h0; apply hP_ne; rw [hPC, h0, Polynomial.C_0]
    have hge1 : (1 : ℝ) ≤ ‖Polynomial.aeval ω P‖ := by
      rw [hPC, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hc_ne
    exact (pow_le_one₀ (by positivity) (by norm_num)).trans hge1
  · have hP_deg1 : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_deg0
    have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) := by
      refine hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hPmap_ne : P.map (Int.castRingHom ℚ) ≠ 0 :=
        (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hP_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hPmap_ne
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hle
      omega
    have hL2Q := polyL2_Q_le_two_pow' hd_eq hd1 hd_le_heff hH2_le
    have hd_25b : d + 1 ≤ 2 ^ (25 * b) := by
      have hd2' : d + 1 ≤ 2 * d := by omega
      calc d + 1 ≤ 2 * 2 ^ (2 * b) := hd2'.trans (Nat.mul_le_mul_left 2 hd_2pow)
        _ = 2 ^ (2 * b + 1) := (pow_succ' 2 (2 * b)).symm
        _ ≤ 2 ^ (25 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hP_le : P.natDegree ≤ d := hd_eq ▸ hP_lt.le
    obtain ⟨hcofQ, hcofP⟩ := resultant_cofactor_bounds' hQ_deg hP_ne hd_eq hP_le hd1 le_rfl
      (by exact_mod_cast (by omega : 1 ≤ w)) hω_le_w hw_2pow hd_2pow hd_25b hL2Q
      (by exact_mod_cast hP_norm.trans hHc_2pow)
    obtain ⟨_, _, _, hE_le, hE_le2, _, _⟩ :=
      omega_exponent_arith_helpers_rat hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq hE_Hc
    have hE_le' : 25 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc) + 1 ≤ 300 * S₁ * T * b := by
      omega
    have hE_le2' : 2 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc) ≤ S * T := by
      omega
    have htermQ :
        (P.natDegree : ℝ) * (max 1 ‖ω‖) ^ (P.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P.natDegree - 1) *
            (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ Q.natDegree *
          ‖Polynomial.aeval ω Q‖ ≤ 1 / 2 := by
      calc _ ≤ (2 : ℝ) ^ (25 * b + 2 * d * b + 3 * d * h_eff + d * (25 * b + E_Hc)) *
              (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ 1 := two_pow_mul_half_pow_le hE_le'
        _ = 1 / 2 := pow_one _
    have hnot_lt : ¬ (
        (P.natDegree : ℝ) * (max 1 ‖ω‖) ^ (P.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P.natDegree - 1) *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ Q.natDegree *
          ‖Polynomial.aeval ω Q‖ +
        (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) *
          ‖Polynomial.aeval ω P‖ < 1) := by
      intro hlt
      exact two_poly_elimination_not_isCoprime (by omega) ω hlt hcop
    have hge1 : 1 / 2 ≤
        (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
          (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) *
          ‖Polynomial.aeval ω P‖ := by
      linarith [not_lt.mp hnot_lt, htermQ]
    have hpow_ge : 1 / 2 ≤ (2 : ℝ) ^ (S * T) * ‖Polynomial.aeval ω P‖ := by
      refine hge1.trans ?_
      have hcofP' : (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
            (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) ≤
          (2 : ℝ) ^ (S * T) :=
        hcofP.trans (pow_le_pow_right₀ (by norm_num) hE_le2')
      exact mul_le_mul_of_nonneg_right hcofP' (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S * T))
    have hcancel : (1 / 2 : ℝ) ^ (S * T) * (2 : ℝ) ^ (S * T) = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (S * T + 1)
        = (1 / 2 : ℝ) ^ (S * T) * (1 / 2) := pow_succ _ _
      _ ≤ (1 / 2 : ℝ) ^ (S * T) * ((2 : ℝ) ^ (S * T) * ‖Polynomial.aeval ω P‖) := hmul
      _ = ((1 / 2 : ℝ) ^ (S * T) * (2 : ℝ) ^ (S * T)) * ‖Polynomial.aeval ω P‖ := by ring
      _ = ‖Polynomial.aeval ω P‖ := by rw [hcancel, one_mul]

private lemma auxOmegaFun_circle_bound_rat {ω : ℂ}
    {d b w L S₁ K Hc E_Hc : ℕ}
    (_hw4 : 4 ≤ w) (hS₁_pos : 1 ≤ S₁)
    (hw_2pow : w ≤ 2 ^ (2 * b))
    (hKLd_2pow : K * L * d ≤ 2 ^ (25 * b)) (h5wS₁_2pow : 5 * w * S₁ ≤ 2 ^ (25 * b))
    (hω_norm : ‖ω‖ ≤ (w : ℝ))
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    {z : ℂ} (hz : ‖z‖ ≤ 5 * (S₁ : ℝ)) :
    ‖auxOmegaFun ω c z‖ ≤ (2 : ℝ) ^ (25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁) := by
  rw [auxOmegaFun_eq_double_sum]
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have h5wS₁_ge1 : (1 : ℝ) ≤ 5 * (w : ℝ) * (S₁ : ℝ) := by
    have : 1 ≤ 5 * w * S₁ := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hS₁_pos)
    exact_mod_cast this
  have hcoeff_bd : ∀ (k : Fin K) (l : Fin L),
      ‖Polynomial.aeval ω (coeffPolyZ c k l)‖ ≤ (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d := by
    intro k l
    unfold coeffPolyZ
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ‖Polynomial.aeval ω (Polynomial.C (c (k, l, j)) * Polynomial.X ^ j.1)‖ ≤
          (Hc : ℝ) * (w : ℝ) ^ d := by
      intro j _
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
        norm_mul, Complex.norm_intCast, norm_pow]
      have hcj : (|(c (k, l, j) : ℝ)| : ℝ) ≤ (Hc : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hc_bound (k, l, j)
      have hωj : ‖ω‖ ^ j.1 ≤ (w : ℝ) ^ d := by
        calc ‖ω‖ ^ j.1 ≤ (w : ℝ) ^ j.1 := pow_le_pow_left₀ (norm_nonneg _) hω_norm _
          _ ≤ (w : ℝ) ^ d := pow_le_pow_right₀ hw_ge1 j.2.le
      exact mul_le_mul hcj hωj (by positivity) (by positivity)
    calc ∑ j : Fin d, ‖Polynomial.aeval ω (Polynomial.C (c (k, l, j)) * Polynomial.X ^ j.1)‖
        ≤ ∑ _j : Fin d, (Hc : ℝ) * (w : ℝ) ^ d := Finset.sum_le_sum hterm
      _ = (d : ℝ) * ((Hc : ℝ) * (w : ℝ) ^ d) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d := by ring
  have hdouble :
      ∀ l ∈ (Finset.univ : Finset (Fin L)), ∀ k ∈ (Finset.univ : Finset (Fin K)),
        ‖Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖ ≤
          (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d * (5 * (w : ℝ) * (S₁ : ℝ)) ^ K *
            (2 : ℝ) ^ (10 * w * L * S₁) := by
    intro l _ k _
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_exp]
    have h1 := hcoeff_bd k l
    have h2 : (‖ω‖ * ‖z‖) ^ k.1 ≤ (5 * (w : ℝ) * (S₁ : ℝ)) ^ K := by
      have hle : ‖ω‖ * ‖z‖ ≤ 5 * (w : ℝ) * (S₁ : ℝ) := by
        calc ‖ω‖ * ‖z‖ ≤ (w : ℝ) * (5 * (S₁ : ℝ)) :=
              mul_le_mul hω_norm hz (norm_nonneg _) (by positivity)
          _ = 5 * (w : ℝ) * (S₁ : ℝ) := by ring
      calc (‖ω‖ * ‖z‖) ^ k.1 ≤ (5 * (w : ℝ) * (S₁ : ℝ)) ^ k.1 :=
            pow_le_pow_left₀ (by positivity) hle _
        _ ≤ (5 * (w : ℝ) * (S₁ : ℝ)) ^ K := pow_le_pow_right₀ h5wS₁_ge1 k.2.le
    have h3 : Real.exp ((↑l.1 * ω * z).re) ≤ (2 : ℝ) ^ (10 * w * L * S₁) := by
      have hre : ((↑l.1 * ω * z).re) ≤ ((5 * w * L * S₁ : ℕ) : ℝ) := by
        calc ((↑l.1 * ω * z).re) ≤ ‖↑l.1 * ω * z‖ := Complex.re_le_norm _
          _ = (l.1 : ℝ) * ‖ω‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_natCast]
          _ ≤ (L : ℝ) * (w : ℝ) * (5 * (S₁ : ℝ)) := by
              gcongr
              exact_mod_cast l.2.le
          _ = ((5 * w * L * S₁ : ℕ) : ℝ) := by push_cast; ring
      exact (exp_real_le_two_pow hre).trans_eq (by congr 1; ring)
    calc ‖Polynomial.aeval ω (coeffPolyZ c k l)‖ *
          ((‖ω‖ * ‖z‖) ^ k.1 * Real.exp ((↑l.1 * ω * z).re))
        = ‖Polynomial.aeval ω (coeffPolyZ c k l)‖ * (‖ω‖ * ‖z‖) ^ k.1 *
            Real.exp ((↑l.1 * ω * z).re) := by ring
      _ ≤ (d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d * (5 * (w : ℝ) * (S₁ : ℝ)) ^ K *
            (2 : ℝ) ^ (10 * w * L * S₁) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
  calc ‖∑ l : Fin L, ∑ k : Fin K, Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖
      ≤ ∑ l : Fin L, ‖∑ k : Fin K, Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin L, ∑ k : Fin K, ‖Polynomial.aeval ω (coeffPolyZ c k l) * ((ω * z) ^ k.1 *
          Complex.exp ((l.1 : ℂ) * ω * z))‖ :=
        Finset.sum_le_sum fun l _ => norm_sum_le _ _
    _ ≤ ∑ _l : Fin L, ∑ _k : Fin K,
          ((d : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d * (5 * (w : ℝ) * (S₁ : ℝ)) ^ K *
            (2 : ℝ) ^ (10 * w * L * S₁)) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun k hk => hdouble l hl k hk
    _ = ((K * L * d : ℕ) : ℝ) * (Hc : ℝ) * (w : ℝ) ^ d *
          ((5 * w * S₁ : ℕ) : ℝ) ^ K * (2 : ℝ) ^ (10 * w * L * S₁) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ E_Hc * ((2 : ℝ) ^ (2 * b)) ^ d *
          ((2 : ℝ) ^ (25 * b)) ^ K * (2 : ℝ) ^ (10 * w * L * S₁) := by
        gcongr
        · exact_mod_cast hKLd_2pow
        · exact_mod_cast hHc_2pow
        · exact_mod_cast hw_2pow
        · exact_mod_cast h5wS₁_2pow
    _ = (2 : ℝ) ^ (25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁) := by
        rw [← pow_mul, ← pow_mul]
        calc (2 : ℝ) ^ (25 * b) * (2 : ℝ) ^ E_Hc * (2 : ℝ) ^ (2 * b * d) *
              (2 : ℝ) ^ (25 * b * K) * (2 : ℝ) ^ (10 * w * L * S₁)
            = (2 : ℝ) ^ (25 * b + E_Hc + 2 * b * d + 25 * b * K + 10 * w * L * S₁) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          _ = (2 : ℝ) ^ (25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁) := by
              congr 1; ring

private lemma auxOmegaFun_deriv_bound_rat {ω : ℂ} {m q : ℤ} (hm : m ≠ 0) (hq : q ≠ 0)
    {Q : Polynomial ℤ}
    (hQ_ne : Q ≠ 0) {d h_eff b w S L S₁ T K q_deg Hc E_Hc S_bd : ℕ}
    (_hd1 : 1 ≤ d) (_hb25 : 25 ≤ b) (_hw4 : 4 ≤ w)
    (_hS₁_pos : 1 ≤ S₁) (hL_pos : 1 ≤ L) (hK_pos : 1 ≤ K) (hS_bd1 : 1 ≤ S_bd) (hS_bd_le : S_bd ≤ S₁)
    (h4KL_2pow : 4 * K * L ≤ 2 ^ (25 * b)) (_hKLd_2pow : K * L * d ≤ 2 ^ (25 * b))
    (h16S₁_2pow : 16 * (S₁ + 1) ≤ 2 ^ (25 * b)) (hKd_2pow : K + d + 1 ≤ 2 ^ (25 * b))
    (hw_2pow : w ≤ 2 ^ (2 * b)) (hmq_le_w : max m.natAbs q.natAbs ≤ w)
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hHex : Complex.exp ω = (m : ℂ) / (q : ℂ))
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hdvd : ∀ t < T, ∀ s < S_bd, Q ∣ derivEvalPolyRat m q c t s) :
    let E_quot := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S_bd + 6 * q_deg * h_eff
    ∀ s < S_bd, ∀ t < T,
      ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤
        (2 : ℝ) ^ (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot) * ‖Polynomial.aeval ω Q‖ := by
  intro E_quot s hs t ht
  have hq1 : (1 : ℝ) ≤ ‖(q : ℂ) ^ (L * s)‖ := by
    rw [norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hq))
  have hiter_le : ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤
      ‖ω‖ ^ t * ‖Polynomial.aeval ω (derivEvalPolyRat m q c t s)‖ := by
    calc ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖
        ≤ ‖(q : ℂ) ^ (L * s)‖ * ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hq1
      _ = ‖(q : ℂ) ^ (L * s) * iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ :=
          (norm_mul _ _).symm
      _ = ‖ω‖ ^ t * ‖Polynomial.aeval ω (derivEvalPolyRat m q c t s)‖ := by
          rw [iteratedDeriv_auxOmegaFun_nat_rat hq hHex c t s, norm_mul, norm_pow]
  have hω_le : ‖ω‖ ≤ (w : ℝ) := (le_max_right _ _).trans hω_le_w
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := (le_max_left _ _).trans hω_le_w
  have hω_t : ‖ω‖ ^ t ≤ (2 : ℝ) ^ (2 * T * b) := by
    calc ‖ω‖ ^ t ≤ (w : ℝ) ^ t := pow_le_pow_left₀ (norm_nonneg _) hω_le _
      _ ≤ (w : ℝ) ^ T := pow_le_pow_right₀ hw_ge1 ht.le
      _ ≤ ((2 : ℝ) ^ (2 * b)) ^ T := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw_2pow) _
      _ = (2 : ℝ) ^ (2 * T * b) := by rw [← pow_mul]; congr 1; ring
  have hdvd_st := hdvd t ht s hs
  have htransfer := norm_aeval_le_of_dvd hQ_ne (natDegree_derivEvalPolyRat_le m q c t s) hdvd_st ω
  have hKd_sq : (((K + d + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (50 * b) := by
    have h1 : (K + d + 1) ^ 2 ≤ (2 ^ (25 * b)) ^ 2 := Nat.pow_le_pow_left hKd_2pow 2
    rw [← pow_mul, show 25 * b * 2 = 50 * b by ring] at h1
    exact_mod_cast h1
  have h2W_pow : (2 * max 1 ‖ω‖) ^ (K + d) ≤ (2 : ℝ) ^ (3 * (K + d) * b) := by
    have h2w : 2 * max 1 ‖ω‖ ≤ (2 : ℝ) ^ (3 * b) := by
      have h1 : 2 * max 1 ‖ω‖ ≤ 2 * (w : ℝ) := by gcongr
      have h2 : 2 * (w : ℝ) ≤ (2 : ℝ) ^ (2 * b + 1) := by
        calc 2 * (w : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * b) := by gcongr; exact_mod_cast hw_2pow
          _ = (2 : ℝ) ^ (2 * b + 1) := (pow_succ' 2 (2 * b)).symm
      exact h1.trans (h2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    calc (2 * max 1 ‖ω‖) ^ (K + d) ≤ ((2 : ℝ) ^ (3 * b)) ^ (K + d) :=
          pow_le_pow_left₀ (by positivity) h2w _
      _ = (2 : ℝ) ^ (3 * (K + d) * b) := by rw [← pow_mul]; congr 1; ring
  have hmq_2pow : max m.natAbs q.natAbs ≤ 2 ^ w :=
    hmq_le_w.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hS_bd_2pow : S_bd ≤ 2 ^ (25 * b) :=
    (hS_bd_le.trans (by omega : S₁ ≤ 16 * (S₁ + 1))).trans h16S₁_2pow
  have hpolyNorm_bd : (polyNorm (derivEvalPolyRat m q c t s) : ℝ) ≤ (2 : ℝ) ^ E_quot := by
    have hnat := polyNorm_derivEvalPolyRat_le hm hq c hc_bound ht hs.le hS_bd1 hK_pos hL_pos
    have hmqLS : (max m.natAbs q.natAbs) ^ (L * S_bd) ≤ 2 ^ (w * L * S_bd) :=
      (Nat.pow_le_pow_left hmq_2pow (L * S_bd)).trans_eq (by rw [← pow_mul, mul_assoc])
    have h4KLT : (4 * K * L) ^ T ≤ 2 ^ (25 * T * b) :=
      (Nat.pow_le_pow_left h4KL_2pow T).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hSbdK : S_bd ^ K ≤ 2 ^ (25 * K * b) :=
      (Nat.pow_le_pow_left hS_bd_2pow K).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hnat2 : polyNorm (derivEvalPolyRat m q c t s) ≤
        2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S_bd + E_Hc) := by
      calc polyNorm (derivEvalPolyRat m q c t s)
          ≤ K * L * d * (4 * K * L) ^ T * S_bd ^ K * (max m.natAbs q.natAbs) ^ (L * S_bd) * Hc := hnat
        _ ≤ 2 ^ (25 * b) * 2 ^ (25 * T * b) * 2 ^ (25 * K * b) * 2 ^ (w * L * S_bd) * 2 ^ E_Hc := by
            gcongr
        _ = 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S_bd + E_Hc) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have hE : 25 * b + 25 * T * b + 25 * K * b + w * L * S_bd + E_Hc ≤ E_quot := by
      have hTb : 25 * T * b + 60 * T * b ≤ 90 * T * b := by
        calc 25 * T * b + 60 * T * b = 85 * (T * b) := by ring
          _ ≤ 90 * (T * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * T * b := by ring
      have hKb : 25 * K * b + 60 * K * b ≤ 90 * K * b := by
        calc 25 * K * b + 60 * K * b = 85 * (K * b) := by ring
          _ ≤ 90 * (K * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * K * b := by ring
      dsimp only [E_quot]; rw [hE_Hc]; linarith only [hTb, hKb]
    exact_mod_cast hnat2.trans (Nat.pow_le_pow_right (by norm_num) hE)
  refine hiter_le.trans ?_
  calc ‖ω‖ ^ t * ‖Polynomial.aeval ω (derivEvalPolyRat m q c t s)‖
      ≤ ‖ω‖ ^ t * ((((K + d + 1) ^ 2 : ℕ) : ℝ) * (2 * max 1 ‖ω‖) ^ (K + d) *
          (polyNorm (derivEvalPolyRat m q c t s) : ℝ) * ‖Polynomial.aeval ω Q‖) :=
        mul_le_mul_of_nonneg_left htransfer (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * T * b) * ((2 : ℝ) ^ (50 * b) * (2 : ℝ) ^ (3 * (K + d) * b) *
          (2 : ℝ) ^ E_quot * ‖Polynomial.aeval ω Q‖) := by gcongr
    _ = (2 : ℝ) ^ (2 * T * b + 50 * b + 3 * (K + d) * b + E_quot) * ‖Polynomial.aeval ω Q‖ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]

private theorem irreducible_omega_measure_case1_rat {ω : ℂ} (hω : ω ≠ 0) {m q : ℤ}
    (hm : m ≠ 0) (hq : q ≠ 0)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg Hc E_Hc : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq_deg : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ))
    (hmq_le_w : max m.natAbs q.natAbs ≤ w)
    (hHex : Complex.exp ω = (m : ℂ) / (q : ℂ))
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hdvd_S : ∀ t < T, ∀ s < S, Q ∣ derivEvalPolyRat m q c t s)
    (hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b))
    (t₀ : ℕ) (ht₀ : t₀ < T) (s₀ : ℕ) (hs₀ : s₀ < S₁)
    (hndvd : ¬ Q ∣ derivEvalPolyRat m q c t₀ s₀) : False := by
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
  have hS₁_pos : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; positivity)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (by rw [hT]; positivity)
  have hK_pos : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; positivity)
  have hS_le_S₁ : S ≤ S₁ := by
    rw [hS₁]
    have h1000b : 1 ≤ 1000 * b := by omega
    calc S = S * 1 := by ring
      _ ≤ S * (1000 * b) := Nat.mul_le_mul_left S h1000b
      _ = 1000 * S * b := by ring
  obtain ⟨h4KL_2pow, hKLd_2pow, h5wS₁_2pow, h16S₁_2pow, _, hKd_2pow, _, _⟩ :=
    omega_two_pow_domination_helpers' hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq_deg
      hd_2pow hh_2pow hw_2pow
  obtain ⟨hEcofQ, hEMR_ST, hEeps1, _, _, _, _⟩ :=
    omega_exponent_arith_helpers_rat hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq_deg hE_Hc
  let V : Polynomial ℤ := derivEvalPolyRat m q c t₀ s₀
  have hV_ne : V ≠ 0 := fun h0 => hndvd (by dsimp only [V] at h0; rw [h0]; exact dvd_zero Q)
  have hV_deg : V.natDegree ≤ K + d := natDegree_derivEvalPolyRat_le m q c t₀ s₀
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) := by
    refine hQ_irr.coprime_iff_not_dvd.mpr fun hdvdQ => hndvd ?_
    exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q V hQ_prim).mpr hdvdQ
  have hmq_2pow : max m.natAbs q.natAbs ≤ 2 ^ w :=
    hmq_le_w.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  let E_quot_S : ℕ := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S + 6 * q_deg * h_eff
  let E_quot_S₁ : ℕ := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff
  have hS₁_2pow : S₁ ≤ 2 ^ (25 * b) := (by omega : S₁ ≤ 16 * (S₁ + 1)).trans h16S₁_2pow
  have hV_norm_2pow : (polyNorm V : ℝ) ≤ (2 : ℝ) ^ E_quot_S₁ := by
    have hnat := polyNorm_derivEvalPolyRat_le hm hq c hc_bound ht₀ hs₀.le hS₁_pos hK_pos hL_pos
    have hmqLS₁ : (max m.natAbs q.natAbs) ^ (L * S₁) ≤ 2 ^ (w * L * S₁) :=
      (Nat.pow_le_pow_left hmq_2pow (L * S₁)).trans_eq (by rw [← pow_mul, mul_assoc])
    have h4KLT : (4 * K * L) ^ T ≤ 2 ^ (25 * T * b) :=
      (Nat.pow_le_pow_left h4KL_2pow T).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hS₁K : S₁ ^ K ≤ 2 ^ (25 * K * b) :=
      (Nat.pow_le_pow_left hS₁_2pow K).trans_eq (by rw [← pow_mul]; congr 1; ring)
    have hnat2 : polyNorm V ≤ 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S₁ + E_Hc) := by
      calc polyNorm V ≤ K * L * d * (4 * K * L) ^ T * S₁ ^ K * (max m.natAbs q.natAbs) ^ (L * S₁) * Hc := hnat
        _ ≤ 2 ^ (25 * b) * 2 ^ (25 * T * b) * 2 ^ (25 * K * b) * 2 ^ (w * L * S₁) * 2 ^ E_Hc := by
            gcongr
        _ = 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S₁ + E_Hc) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have hE_V : 25 * b + 25 * T * b + 25 * K * b + w * L * S₁ + E_Hc ≤ E_quot_S₁ := by
      have hTb : 25 * T * b + 60 * T * b ≤ 90 * T * b := by
        calc 25 * T * b + 60 * T * b = 85 * (T * b) := by ring
          _ ≤ 90 * (T * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * T * b := by ring
      have hKb : 25 * K * b + 60 * K * b ≤ 90 * K * b := by
        calc 25 * K * b + 60 * K * b = 85 * (K * b) := by ring
          _ ≤ 90 * (K * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 90 * K * b := by ring
      dsimp only [E_quot_S₁]; rw [hE_Hc]; linarith only [hTb, hKb]
    exact_mod_cast hnat2.trans (Nat.pow_le_pow_right (by norm_num) hE_V)
  have hL2Q := polyL2_Q_le_two_pow' hd_eq hd1 hd_le_heff hH2_le
  have hd_le_Kd : d ≤ K + d := Nat.le_add_left d K
  have hKd_pos : 1 ≤ K + d := le_trans hd1 hd_le_Kd
  obtain ⟨hcofQ, hcofV⟩ := resultant_cofactor_bounds' hQ_deg hV_ne hd_eq hV_deg hKd_pos hd_le_Kd
    (by exact_mod_cast (by omega : 1 ≤ w)) hω_le_w hw_2pow hd_2pow hKd_2pow hL2Q hV_norm_2pow
  have hnot_lt : ¬ (
      (V.natDegree : ℝ) * (max 1 ‖ω‖) ^ (V.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (V.natDegree - 1) *
        (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval ω Q‖ +
      (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ V.natDegree *
        (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ (Q.natDegree - 1) *
        ‖Polynomial.aeval ω V‖ < 1) := by
    intro hlt
    exact two_poly_elimination_not_isCoprime (by omega) ω hlt hcop
  have htermQ :
      (V.natDegree : ℝ) * (max 1 ‖ω‖) ^ (V.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (V.natDegree - 1) *
        (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval ω Q‖ ≤ 1 / 4 := by
    calc _ ≤ (2 : ℝ) ^ (25 * b + 2 * (K + d) * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S₁)) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hEcofQ
      _ = 1 / 4 := by norm_num
  have hV_deriv : ‖Polynomial.aeval ω V‖ ≤
      (2 : ℝ) ^ (2 * T * b + w * L * S₁) * ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖ := by
    have hiter := iteratedDeriv_auxOmegaFun_nat_rat hq hHex c t₀ s₀
    have hω_pow_ne : ω ^ t₀ ≠ 0 := pow_ne_zero t₀ hω
    have hveq : Polynomial.aeval ω V =
        (ω ^ t₀)⁻¹ * ((q : ℂ) ^ (L * s₀) * iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)) := by
      dsimp only [V]
      rw [hiter, ← mul_assoc, inv_mul_cancel₀ hω_pow_ne, one_mul]
    rw [hveq, norm_mul, norm_mul, norm_inv, norm_pow, ← inv_pow, ← mul_assoc]
    have hω_inv_pow : (‖ω‖⁻¹) ^ t₀ ≤ (2 : ℝ) ^ (2 * T * b) := by
      have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := (le_max_left _ _).trans hω_le_w
      calc (‖ω‖⁻¹) ^ t₀ ≤ (w : ℝ) ^ t₀ := pow_le_pow_left₀ (by positivity) hw_inv _
        _ ≤ (w : ℝ) ^ T := pow_le_pow_right₀ hw_ge1 ht₀.le
        _ ≤ ((2 : ℝ) ^ (2 * b)) ^ T := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw_2pow) _
        _ = (2 : ℝ) ^ (2 * T * b) := by rw [← pow_mul]; congr 1; ring
    have hq_pow : ‖(q : ℂ) ^ (L * s₀)‖ ≤ (2 : ℝ) ^ (w * L * S₁) := by
      rw [norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      have hnat : q.natAbs ^ (L * s₀) ≤ 2 ^ (w * L * S₁) := by
        have hq2w : q.natAbs ≤ 2 ^ w := (le_max_right m.natAbs q.natAbs).trans hmq_2pow
        calc q.natAbs ^ (L * s₀) ≤ (2 ^ w) ^ (L * s₀) := Nat.pow_le_pow_left hq2w _
          _ ≤ (2 ^ w) ^ (L * S₁) := Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by norm_num))
              (Nat.mul_le_mul_left L hs₀.le)
          _ = 2 ^ (w * L * S₁) := by rw [← pow_mul, mul_assoc]
      exact_mod_cast hnat
    calc (‖ω‖⁻¹) ^ t₀ * ‖(q : ℂ) ^ (L * s₀)‖ * ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖
        ≤ (2 : ℝ) ^ (2 * T * b) * (2 : ℝ) ^ (w * L * S₁) *
            ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖ := by gcongr
      _ = (2 : ℝ) ^ (2 * T * b + w * L * S₁) *
            ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖ := by rw [pow_add]
  let E_MR : ℕ := 25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁
  let M_R : ℝ := (2 : ℝ) ^ E_MR
  let E_ε : ℕ := 2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S
  let ε : ℝ := (2 : ℝ) ^ E_ε * (1 / 2 : ℝ) ^ (300 * S₁ * T * b)
  have hω_norm : ‖ω‖ ≤ (w : ℝ) := (le_max_right _ _).trans hω_le_w
  have hderiv_S : ∀ s < S, ∀ t < T, ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤ ε := by
    intro s hs t ht
    have hbnd := auxOmegaFun_deriv_bound_rat hm hq hQ_ne hd1 hb25 hw4 hS₁_pos hL_pos hK_pos hS_pos
      hS_le_S₁ h4KL_2pow hKLd_2pow h16S₁_2pow hKd_2pow hw_2pow hmq_le_w hω_le_w hHex hE_Hc c
      hc_bound hHc_2pow hdvd_S s hs t ht
    exact hbnd.trans (mul_le_mul_of_nonneg_left hQ_le (by positivity))
  have hcircle : ∀ z : ℂ, ‖z‖ = 5 * (S₁ : ℝ) → ‖auxOmegaFun ω c z‖ ≤ M_R := fun z hz =>
    auxOmegaFun_circle_bound_rat hw4 hS₁_pos hw_2pow hKLd_2pow h5wS₁_2pow
      hω_norm c hc_bound hHc_2pow hz.le
  have hsphere_bd : ∀ z ∈ Metric.sphere (s₀ : ℂ) 1,
      ‖auxOmegaFun ω c z‖ ≤ M_R * (1 / 2 : ℝ) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T) := by
    intro z hz
    have hz_dist : dist z (s₀ : ℂ) = 1 := Metric.mem_sphere.mp hz
    have hz_norm : ‖z‖ ≤ (S₁ : ℝ) := by
      calc ‖z‖ = ‖(z - (s₀ : ℂ)) + (s₀ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := norm_add_le _ _
        _ = dist z (s₀ : ℂ) + (s₀ : ℝ) := by rw [← dist_eq_norm, Complex.norm_natCast]
        _ = 1 + (s₀ : ℝ) := by rw [hz_dist]
        _ ≤ (S₁ : ℝ) := by exact_mod_cast (by omega : 1 + s₀ ≤ S₁)
    exact approx_schwarz_interpolation_bound_mult (differentiable_auxOmegaFun ω c)
      hS_pos hT_pos (by exact_mod_cast hS_le_S₁) (by positivity) (by positivity) hderiv_S hcircle hz_norm
  have hiter_bound : ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖ ≤
      (2 : ℝ) ^ (25 * T * b) * (M_R * (1 / 2 : ℝ) ^ (S * T) +
        2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) := by
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₀ zero_lt_one
      (differentiable_auxOmegaFun ω c).differentiableOn.diffContOnCl hsphere_bd
    simp only [one_pow, div_one] at hcauchy
    have hKL_eq : K * L = 3 * S * T := by rw [hK, hT]; ring
    have hT_le_KL : T ≤ K * L := by rw [hKL_eq]; exact Nat.le_mul_of_pos_left T (by positivity)
    have hT_2pow : T ≤ 2 ^ (25 * b) := hT_le_KL.trans ((Nat.le_mul_of_pos_right _ hd1).trans hKLd_2pow)
    have ht0_fac : (t₀.factorial : ℝ) ≤ (2 : ℝ) ^ (25 * T * b) := by
      have h1 : t₀.factorial ≤ T.factorial := Nat.factorial_le ht₀.le
      have h2 : T.factorial ≤ T ^ T := factorial_le_pow_self T
      have h3 : T ^ T ≤ (2 ^ (25 * b)) ^ T := Nat.pow_le_pow_left hT_2pow T
      rw [← pow_mul, show 25 * b * T = 25 * T * b by ring] at h3
      exact_mod_cast (h1.trans h2).trans h3
    exact hcauchy.trans (mul_le_mul_of_nonneg_right ht0_fac (by positivity))
  let cofV : ℝ := (Q.natDegree : ℝ) * (max 1 ‖ω‖) ^ (Q.natDegree - 1) *
    (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ V.natDegree *
    (polyL2 (V.map (Int.castRingHom ℂ)) V.natDegree) ^ (Q.natDegree - 1)
  let E_cofV : ℕ := 2 * b + 2 * d * b + 3 * (K + d) * h_eff + d * (25 * b + E_quot_S₁)
  have hcofV_bound : cofV ≤ (2 : ℝ) ^ E_cofV := hcofV
  have hS_2pow : 2 * (S : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
    have h2 : 2 ≤ 1000 * b := by omega
    have hle : 2 * S ≤ 16 * (S₁ + 1) := by
      calc 2 * S ≤ (1000 * b) * S := Nat.mul_le_mul_right S h2
        _ = S₁ := by rw [hS₁]; ring
        _ ≤ 16 * (S₁ + 1) := by omega
    exact_mod_cast hle.trans h16S₁_2pow
  have h12S₁_2pow : (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T) ≤
      (2 : ℝ) ^ (50 * S * T * b) := by
    have h12 : 2 * (6 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by
      have : 12 * S₁ ≤ 16 * (S₁ + 1) := by omega
      have h12' : (12 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by exact_mod_cast this.trans h16S₁_2pow
      linarith
    have hST_bd : (S + 2) * T ≤ 2 * S * T := by
      have hS2 : 2 ≤ S := by
        have hpos : 1 ≤ w * d * b := Nat.succ_le_of_lt (by positivity)
        rw [hS]
        calc 2 ≤ 1000 * 1 := by norm_num
          _ ≤ 1000 * (w * d * b) := Nat.mul_le_mul_left _ hpos
          _ = 1000 * w * d * b := by ring
      calc (S + 2) * T ≤ (S + S) * T := Nat.mul_le_mul_right T (by omega)
        _ = 2 * S * T := by ring
    rw [← mul_pow]
    calc (2 * (6 * (S₁ : ℝ))) ^ ((S + 2) * T)
        ≤ ((2 : ℝ) ^ (25 * b)) ^ ((S + 2) * T) := pow_le_pow_left₀ (by positivity) h12 _
      _ ≤ ((2 : ℝ) ^ (25 * b)) ^ (2 * S * T) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hST_bd
      _ = (2 : ℝ) ^ (50 * S * T * b) := by rw [← pow_mul]; congr 1; ring
  have hterm1 : cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) *
      (M_R * (1 / 2 : ℝ) ^ (S * T)) ≤ 1 / 4 := by
    calc cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) * (M_R * (1 / 2 : ℝ) ^ (S * T))
        = (cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) * M_R) *
            (1 / 2 : ℝ) ^ (S * T) := by ring
      _ ≤ ((2 : ℝ) ^ E_cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) * (2 : ℝ) ^ E_MR) *
            (1 / 2 : ℝ) ^ (S * T) := by gcongr
      _ = (2 : ℝ) ^ (E_cofV + (2 * T * b + w * L * S₁) + 25 * T * b + E_MR) * (1 / 2 : ℝ) ^ (S * T) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hEMR_ST
      _ = 1 / 4 := by norm_num
  have hterm2 : cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) *
      (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) ≤ 1 / 4 := by
    calc cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) *
          (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T))
        = (cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) * (2 * (S : ℝ)) *
            ((2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) * (2 : ℝ) ^ E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by dsimp only [ε]; ring
      _ ≤ ((2 : ℝ) ^ E_cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) * (2 : ℝ) ^ (25 * b) *
            (2 : ℝ) ^ (50 * S * T * b) * (2 : ℝ) ^ E_ε) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by gcongr
      _ = (2 : ℝ) ^ (E_cofV + (2 * T * b + w * L * S₁) + 25 * T * b + 25 * b + 50 * S * T * b + E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le
          (by dsimp only [E_cofV, E_ε, E_quot_S, E_quot_S₁]; linarith only [hEeps1])
      _ = 1 / 4 := by norm_num
  have hcofV_nn : 0 ≤ cofV := by
    dsimp only [cofV]
    have hq0 := polyL2_nonneg (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hv0 := polyL2_nonneg (V.map (Int.castRingHom ℂ)) V.natDegree
    positivity
  have htermV : cofV * ‖Polynomial.aeval ω V‖ ≤ 1 / 2 := by
    calc cofV * ‖Polynomial.aeval ω V‖
        ≤ cofV * ((2 : ℝ) ^ (2 * T * b + w * L * S₁) * ‖iteratedDeriv t₀ (auxOmegaFun ω c) (s₀ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left hV_deriv hcofV_nn
      _ ≤ cofV * ((2 : ℝ) ^ (2 * T * b + w * L * S₁) * ((2 : ℝ) ^ (25 * T * b) *
            (M_R * (1 / 2 : ℝ) ^ (S * T) +
              2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)))) := by
          have h2T_nn : 0 ≤ (2 : ℝ) ^ (2 * T * b + w * L * S₁) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hiter_bound h2T_nn) hcofV_nn
      _ = cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) * (M_R * (1 / 2 : ℝ) ^ (S * T)) +
          cofV * (2 : ℝ) ^ (2 * T * b + w * L * S₁) * (2 : ℝ) ^ (25 * T * b) *
            (2 * ε * (S : ℝ) * (2 : ℝ) ^ ((S + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S + 2) * T)) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm1 hterm2
      _ = 1 / 2 := by norm_num
  linarith [not_lt.mp hnot_lt, htermQ, htermV]

private theorem irreducible_omega_measure_case2_rat {ω : ℂ} (hω : ω ≠ 0) {m q : ℤ}
    (hm : m ≠ 0) (hq : q ≠ 0)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg Hc E_Hc : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq_deg : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hE_Hc : E_Hc = 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ))
    (hmq_le_w : max m.natAbs q.natAbs ≤ w)
    (hHex : Complex.exp ω = (m : ℂ) / (q : ℂ))
    (c : Fin K × Fin L × Fin d → ℤ) (hc_ne : ∃ p, c p ≠ 0) (hc_bound : ∀ p, (c p).natAbs ≤ Hc)
    (hHc_2pow : Hc ≤ 2 ^ E_Hc)
    (hdvd_S₁ : ∀ t < T, ∀ s < S₁, Q ∣ derivEvalPolyRat m q c t s)
    (hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b)) : False := by
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
  have hS₁_pos : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; positivity)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (by rw [hT]; positivity)
  have hK_pos : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; positivity)
  obtain ⟨h4KL_2pow, hKLd_2pow, h5wS₁_2pow, h16S₁_2pow, _, _, h2Lw2_2pow, _⟩ :=
    omega_two_pow_domination_helpers' hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq_deg
      hd_2pow hh_2pow hw_2pow
  obtain ⟨_, _, _, _, _, hEc2_t1, hEc2_t2⟩ :=
    omega_exponent_arith_helpers_rat hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq_deg hE_Hc
  have hKd_2pow : K + d + 1 ≤ 2 ^ (25 * b) := by
    have := omega_two_pow_domination_helpers' hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq_deg
      hd_2pow hh_2pow hw_2pow
    exact this.2.2.2.2.2.1
  rcases hc_ne with ⟨⟨k₀', l₀, j₀⟩, hc_nz⟩
  have hP0_ne : coeffPolyZ c k₀' l₀ ≠ 0 := by
    intro h0
    have hc0 : (coeffPolyZ c k₀' l₀).coeff j₀.1 = 0 := by simp [h0]
    rw [coeff_coeffPolyZ c k₀' l₀ j₀] at hc0
    exact hc_nz hc0
  have hP0_lt : (coeffPolyZ c k₀' l₀).natDegree < Q.natDegree := by
    rw [← hd_eq]; exact natDegree_coeffPolyZ_lt hd1 c k₀' l₀
  have hP0_norm : polyNorm (coeffPolyZ c k₀' l₀) ≤ Hc := polyNorm_coeffPolyZ_le c hc_bound k₀' l₀
  have haeval_P0_lb : (1 / 2 : ℝ) ^ (S * T + 1) ≤ ‖Polynomial.aeval ω (coeffPolyZ c k₀' l₀)‖ :=
    coprime_small_eval_lower_bound_rat hQ_deg hQ_irr hP0_ne hP0_lt hd_eq hd1 hb25 hh5 hw4 hd_le_heff
      hS hL hS₁ hT hK hq_deg hE_Hc hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hP0_norm hHc_2pow hQ_le
  have haeval_P0_ne : Polynomial.aeval ω (coeffPolyZ c k₀' l₀) ≠ 0 := by
    intro h0
    have : (1 / 2 : ℝ) ^ (S * T + 1) ≤ 0 := by simpa [h0] using haeval_P0_lb
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (S * T + 1) by positivity]
  have hl₀_ne : auxOmegaCoeffPoly ω c l₀ ≠ 0 := by
    intro h0
    have hcoeff : (auxOmegaCoeffPoly ω c l₀).coeff k₀'.1 = 0 := by simp [h0]
    rw [coeff_auxOmegaCoeffPoly ω c k₀' l₀] at hcoeff
    exact haeval_P0_ne (mul_eq_zero.mp hcoeff |>.resolve_right (pow_ne_zero _ hω))
  have hω_norm : ‖ω‖ ≤ (w : ℝ) := (le_max_right _ _).trans hω_le_w
  obtain ⟨hk₀_lt, zStar, hzStar_mem, _, _, hPk₀_ne, hdiff_lb⟩ :=
    diffList_auxOmegaFun_lower_bound hω hK_pos hL_pos le_rfl hw_inv hω_norm c l₀ hl₀_ne
  let k₀ : ℕ := (auxOmegaCoeffPoly ω c l₀).natDegree
  have hPk₀_lt : (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀).natDegree < Q.natDegree := by
    rw [← hd_eq]; exact natDegree_coeffPolyZ_lt hd1 c ⟨k₀, hk₀_lt⟩ l₀
  have hPk₀_norm : polyNorm (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀) ≤ Hc :=
    polyNorm_coeffPolyZ_le c hc_bound ⟨k₀, hk₀_lt⟩ l₀
  have hPk₀_lb : (1 / 2 : ℝ) ^ (S * T + 1) ≤
      ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ :=
    coprime_small_eval_lower_bound_rat hQ_deg hQ_irr hPk₀_ne hPk₀_lt hd_eq hd1 hb25 hh5 hw4 hd_le_heff
      hS hL hS₁ hT hK hq_deg hE_Hc hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hPk₀_norm hHc_2pow hQ_le
  let E_MR : ℕ := 25 * b + 2 * d * b + 25 * K * b + E_Hc + 10 * w * L * S₁
  let M_R : ℝ := (2 : ℝ) ^ E_MR
  let E_quot_S₁ : ℕ := 90 * b + 90 * T * b + 90 * K * b + 2 * w * L * S + w * L * S₁ + 6 * q_deg * h_eff
  let E_ε : ℕ := 2 * T * b + 50 * b + 3 * (K + d) * b + E_quot_S₁
  let ε : ℝ := (2 : ℝ) ^ E_ε * (1 / 2 : ℝ) ^ (300 * S₁ * T * b)
  have hderiv_S₁ : ∀ s < S₁, ∀ t < T, ‖iteratedDeriv t (auxOmegaFun ω c) (s : ℂ)‖ ≤ ε := by
    intro s hs t ht
    have hbnd := auxOmegaFun_deriv_bound_rat hm hq hQ_ne hd1 hb25 hw4 hS₁_pos hL_pos hK_pos hS₁_pos le_rfl
      h4KL_2pow hKLd_2pow h16S₁_2pow hKd_2pow hw_2pow hmq_le_w hω_le_w hHex hE_Hc c hc_bound hHc_2pow
      hdvd_S₁ s hs t ht
    exact hbnd.trans (mul_le_mul_of_nonneg_left hQ_le (by positivity))
  have hcircle : ∀ z : ℂ, ‖z‖ = 5 * (S₁ : ℝ) → ‖auxOmegaFun ω c z‖ ≤ M_R := fun z hz =>
    auxOmegaFun_circle_bound_rat hw4 hS₁_pos hw_2pow hKLd_2pow h5wS₁_2pow
      hω_norm c hc_bound hHc_2pow hz.le
  have hzStar_norm : ‖zStar‖ ≤ (S₁ : ℝ) :=
    (mem_closedBall_zero_iff.mp hzStar_mem).trans (by exact_mod_cast hS₁_pos)
  have hsch := approx_schwarz_interpolation_bound_mult (differentiable_auxOmegaFun ω c)
    hS₁_pos hT_pos le_rfl (by positivity) (by positivity) hderiv_S₁ hcircle hzStar_norm
  have hdiff_factor_2pow :
      (2 * (L : ℝ) * (w : ℝ) ^ 2) ^ (K * L) * ((K * L).factorial : ℝ) ≤
        (2 : ℝ) ^ (50 * b * (K * L)) := by
    have hKL_2pow : K * L ≤ 2 ^ (25 * b) := (Nat.le_mul_of_pos_right (K * L) hd1).trans hKLd_2pow
    have h1 : 2 * (L : ℝ) * (w : ℝ) ^ 2 ≤ (2 : ℝ) ^ (25 * b) := by exact_mod_cast h2Lw2_2pow
    have h2 : ((K * L).factorial : ℝ) ≤ ((2 : ℝ) ^ (25 * b)) ^ (K * L) := by
      have hnat : (K * L).factorial ≤ (K * L) ^ (K * L) := factorial_le_pow_self (K * L)
      have hpow : (K * L) ^ (K * L) ≤ (2 ^ (25 * b)) ^ (K * L) := Nat.pow_le_pow_left hKL_2pow _
      exact_mod_cast hnat.trans hpow
    calc (2 * (L : ℝ) * (w : ℝ) ^ 2) ^ (K * L) * ((K * L).factorial : ℝ)
        ≤ ((2 : ℝ) ^ (25 * b)) ^ (K * L) * ((2 : ℝ) ^ (25 * b)) ^ (K * L) := by gcongr
      _ = (2 : ℝ) ^ (25 * b * (K * L)) * (2 : ℝ) ^ (25 * b * (K * L)) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (50 * b * (K * L)) := by rw [← pow_add]; congr 1; ring
  have h12S₁_2pow : (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T) ≤
      (2 : ℝ) ^ (50 * S₁ * T * b) := by
    have h12 : 2 * (6 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by
      have : 12 * S₁ ≤ 16 * (S₁ + 1) := by omega
      have h12' : (12 * (S₁ : ℝ)) ≤ (2 : ℝ) ^ (25 * b) := by exact_mod_cast this.trans h16S₁_2pow
      linarith
    have hST_bd : (S₁ + 2) * T ≤ 2 * S₁ * T := by
      have hS₁2 : 2 ≤ S₁ := by
        have hpos : 1 ≤ w * d * b * b := Nat.succ_le_of_lt (by positivity)
        rw [hS₁, hS]
        calc 2 ≤ 10 ^ 6 * 1 := by norm_num
          _ ≤ 10 ^ 6 * (w * d * b * b) := Nat.mul_le_mul_left _ hpos
          _ = 1000 * (1000 * w * d * b) * b := by ring
      calc (S₁ + 2) * T ≤ (S₁ + S₁) * T := Nat.mul_le_mul_right T (by omega)
        _ = 2 * S₁ * T := by ring
    rw [← mul_pow]
    calc (2 * (6 * (S₁ : ℝ))) ^ ((S₁ + 2) * T)
        ≤ ((2 : ℝ) ^ (25 * b)) ^ ((S₁ + 2) * T) := pow_le_pow_left₀ (by positivity) h12 _
      _ ≤ ((2 : ℝ) ^ (25 * b)) ^ (2 * S₁ * T) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hST_bd
      _ = (2 : ℝ) ^ (50 * S₁ * T * b) := by rw [← pow_mul]; congr 1; ring
  have hS₁_bd : 2 * (S₁ : ℝ) ≤ (2 : ℝ) ^ (25 * b) := by
    have : 2 * S₁ ≤ 16 * (S₁ + 1) := by omega
    exact_mod_cast this.trans h16S₁_2pow
  have h_inv_cancel : (1 / 2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (S * T + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hterm1 :
      (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) * (M_R * (1 / 2 : ℝ) ^ (S₁ * T)) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) * (M_R * (1 / 2 : ℝ) ^ (S₁ * T))
        ≤ (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
            ((2 : ℝ) ^ E_MR * (1 / 2 : ℝ) ^ (S₁ * T)) := by gcongr
      _ = (2 : ℝ) ^ (50 * b * (K * L) + E_MR + (S * T + 1)) * (1 / 2 : ℝ) ^ (S₁ * T) := by
          rw [← mul_assoc, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le hEc2_t1
      _ = 1 / 4 := by norm_num
  have hterm2 :
      (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
        (2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) ≤ 1 / 4 := by
    calc (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
          (2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T))
        = ((2 : ℝ) ^ (50 * b * (K * L)) * (2 : ℝ) ^ (S * T + 1) * (2 * (S₁ : ℝ)) *
            ((2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) * (2 : ℝ) ^ E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by dsimp only [ε]; ring
      _ ≤ ((2 : ℝ) ^ (50 * b * (K * L)) * (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (25 * b) *
            (2 : ℝ) ^ (50 * S₁ * T * b) * (2 : ℝ) ^ E_ε) * (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          gcongr
      _ = (2 : ℝ) ^ (50 * b * (K * L) + (S * T + 1) + 25 * b + 50 * S₁ * T * b + E_ε) *
            (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_le
          (by dsimp only [E_ε, E_quot_S₁]; linarith only [hEc2_t2])
      _ = 1 / 4 := by norm_num
  have h1_le : (1 : ℝ) ≤ 1 / 4 + 1 / 4 := by
    calc (1 : ℝ) = (2 : ℝ) ^ (S * T + 1) * (1 / 2 : ℝ) ^ (S * T + 1) := by linarith [h_inv_cancel]
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ‖Polynomial.aeval ω (coeffPolyZ c ⟨k₀, hk₀_lt⟩ l₀)‖ :=
          mul_le_mul_of_nonneg_left hPk₀_lb (by positivity)
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ((2 * (L : ℝ) * (w : ℝ) ^ 2) ^ (K * L) * ((K * L).factorial : ℝ) *
            ‖auxOmegaFun ω c zStar‖) := mul_le_mul_of_nonneg_left hdiff_lb (by positivity)
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ((2 : ℝ) ^ (50 * b * (K * L)) * ‖auxOmegaFun ω c zStar‖) := by
          gcongr
      _ ≤ (2 : ℝ) ^ (S * T + 1) * ((2 : ℝ) ^ (50 * b * (K * L)) *
            (M_R * (1 / 2 : ℝ) ^ (S₁ * T) +
              2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T))) := by
          gcongr
      _ = (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) * (M_R * (1 / 2 : ℝ) ^ (S₁ * T)) +
          (2 : ℝ) ^ (S * T + 1) * (2 : ℝ) ^ (50 * b * (K * L)) *
            (2 * ε * (S₁ : ℝ) * (2 : ℝ) ^ ((S₁ + 2) * T) * (6 * (S₁ : ℝ)) ^ ((S₁ + 2) * T)) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm1 hterm2
  linarith

private theorem irreducible_omega_measure_core_rat {ω : ℂ} (hω : ω ≠ 0) {m q : ℤ}
    (hm : m ≠ 0) (hq : q ≠ 0)
    (hHex : Complex.exp ω = (m : ℂ) / (q : ℂ))
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {d h_eff b w S L S₁ T K q_deg : ℕ}
    (hd_eq : d = Q.natDegree) (hd1 : 1 ≤ d) (hb25 : 25 ≤ b) (hh5 : 5 ≤ h_eff) (hw4 : 4 ≤ w)
    (hd_le_heff : d ≤ h_eff)
    (hS : S = 1000 * w * d * b) (hL : L = 1000 * w * h_eff * b)
    (hS₁ : S₁ = 1000 * S * b) (hT : T = 10 ^ 6 * w * d * b * L)
    (hK : K = 3 * 10 ^ 6 * w * d * b * S) (hq_deg : q_deg = 3 * 10 ^ 6 * w * b * S + 1)
    (hd_2pow : d ≤ 2 ^ (2 * b)) (hh_2pow : h_eff ≤ 2 ^ (3 * b)) (hw_2pow : w ≤ 2 ^ (2 * b))
    (hH2_le : polyNorm Q + 2 ≤ 2 ^ (2 * h_eff))
    (hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ)) (hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ))
    (hmq_le_w : max m.natAbs q.natAbs ≤ w) :
    (1 / 2 : ℝ) ^ (300 * S₁ * T * b) ≤ ‖Polynomial.aeval ω Q‖ := by
  by_contra hlt
  push Not at hlt
  have hQ_le : ‖Polynomial.aeval ω Q‖ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := hlt.le
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hS_pos : 1 ≤ S := Nat.succ_le_of_lt (by rw [hS]; positivity)
  have hL_pos : 1 ≤ L := Nat.succ_le_of_lt (by rw [hL]; positivity)
  have hS₁_pos : 1 ≤ S₁ := Nat.succ_le_of_lt (by rw [hS₁]; positivity)
  have hT_pos : 1 ≤ T := Nat.succ_le_of_lt (by rw [hT]; positivity)
  have hK_pos : 1 ≤ K := Nat.succ_le_of_lt (by rw [hK]; positivity)
  have hKL_eq : K * L = 3 * S * T := by rw [hK, hT]; ring
  have hNq_eq : Q.natDegree * q_deg = K + Q.natDegree := by rw [← hd_eq, hq_deg, hK]; ring
  let mq : ℕ := max m.natAbs q.natAbs
  let M_coeff : ℕ := K * L * d * (4 * K * L) ^ T * S ^ K * mq ^ (L * S)
  let M_Q : ℕ := ((d + 1) * polyNorm Q) ^ q_deg
  let C₀ : ℕ := 4 * M_coeff * M_Q + 1
  let Hc : ℕ := C₀ ^ 2
  let E_Hc : ℕ := 60 * b + 60 * T * b + 60 * K * b + 2 * w * L * S + 6 * q_deg * h_eff
  obtain ⟨h4KL_2pow, _, _, h16S₁_2pow, _, _, _, _⟩ :=
    omega_two_pow_domination_helpers' hd1 hb25 hh5 hw4 hd_le_heff hS hL hS₁ hT hK hq_deg
      hd_2pow hh_2pow hw_2pow
  have hHc_2pow : Hc ≤ 2 ^ E_Hc := by
    have hmq_2pow : mq ≤ 2 ^ w := hmq_le_w.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hS_2pow : S ≤ 2 ^ (25 * b) := by
      have h1000b : 1 ≤ 1000 * b := by omega
      have hle : S ≤ 16 * (S₁ + 1) := by
        have hS_S1 : S ≤ S₁ := by
          rw [hS₁]
          calc S = S * 1 := by ring
            _ ≤ S * (1000 * b) := Nat.mul_le_mul_left S h1000b
            _ = 1000 * S * b := by ring
        omega
      exact hle.trans h16S₁_2pow
    have hMcoeff : M_coeff ≤ 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S) := by
      have h4KLT : (4 * K * L) ^ T ≤ 2 ^ (25 * T * b) :=
        (Nat.pow_le_pow_left h4KL_2pow T).trans_eq (by rw [← pow_mul]; congr 1; ring)
      have hSK : S ^ K ≤ 2 ^ (25 * K * b) :=
        (Nat.pow_le_pow_left hS_2pow K).trans_eq (by rw [← pow_mul]; congr 1; ring)
      have hmqLS : mq ^ (L * S) ≤ 2 ^ (w * L * S) :=
        (Nat.pow_le_pow_left hmq_2pow (L * S)).trans_eq (by rw [← pow_mul, mul_assoc])
      dsimp only [M_coeff]
      calc K * L * d * (4 * K * L) ^ T * S ^ K * mq ^ (L * S)
          ≤ 2 ^ (25 * b) * 2 ^ (25 * T * b) * 2 ^ (25 * K * b) * 2 ^ (w * L * S) := by gcongr
        _ = 2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S) := by
            rw [← pow_add, ← pow_add, ← pow_add]
    have hMQ : M_Q ≤ 2 ^ (3 * q_deg * h_eff) := by
      have hd2 : d + 1 ≤ 2 ^ h_eff := by
        have h1 : d + 1 ≤ 2 ^ d := by
          refine Nat.le_induction (by norm_num) (fun k _ ih => ?_) d hd1
          calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
            _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_pow _ 2 (by norm_num)) _
            _ = 2 ^ (k + 1) := by ring
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) hd_le_heff)
      have hQ2 : polyNorm Q ≤ 2 ^ (2 * h_eff) := (Nat.le_add_right _ 2).trans hH2_le
      dsimp only [M_Q]
      calc ((d + 1) * polyNorm Q) ^ q_deg
          ≤ (2 ^ h_eff * 2 ^ (2 * h_eff)) ^ q_deg := Nat.pow_le_pow_left (Nat.mul_le_mul hd2 hQ2) _
        _ = (2 ^ (3 * h_eff)) ^ q_deg := by rw [← pow_add]; congr 2; ring
        _ = 2 ^ (3 * q_deg * h_eff) := by rw [← pow_mul]; congr 1; ring
    have hC0 : C₀ ≤ 2 ^ (3 + 25 * b + 25 * T * b + 25 * K * b + w * L * S + 3 * q_deg * h_eff) := by
      have hm1 : 1 ≤ mq := le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)) (le_max_left _ _)
      have h4KL_pos : 0 < 4 * K * L := by positivity
      have hprod1 : 1 ≤ M_coeff * M_Q := Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK_pos hL_pos) hd1)
          (Nat.pow_pos h4KL_pos)) (Nat.pow_pos hS_pos)) (Nat.pow_pos hm1))
        (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) (one_le_polyNorm_of_ne_zero hQ_ne)))
      have h8 : (8 : ℕ) ≤ 2 ^ 3 := by norm_num
      calc C₀ = 4 * M_coeff * M_Q + 1 := rfl
        _ ≤ 8 * (M_coeff * M_Q) := by linarith only [hprod1]
        _ ≤ 2 ^ 3 * (2 ^ (25 * b + 25 * T * b + 25 * K * b + w * L * S) * 2 ^ (3 * q_deg * h_eff)) :=
            Nat.mul_le_mul h8 (Nat.mul_le_mul hMcoeff hMQ)
        _ = 2 ^ (3 + 25 * b + 25 * T * b + 25 * K * b + w * L * S + 3 * q_deg * h_eff) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    have hsq : Hc ≤ 2 ^ (6 + 50 * b + 50 * T * b + 50 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) := by
      dsimp only [Hc]
      calc C₀ ^ 2 ≤ (2 ^ (3 + 25 * b + 25 * T * b + 25 * K * b + w * L * S + 3 * q_deg * h_eff)) ^ 2 :=
            Nat.pow_le_pow_left hC0 2
        _ = 2 ^ (6 + 50 * b + 50 * T * b + 50 * K * b + 2 * w * L * S + 6 * q_deg * h_eff) := by
            rw [← pow_mul]; congr 1; ring
    have hE_Hc : 6 + 50 * b + 50 * T * b + 50 * K * b + 2 * w * L * S + 6 * q_deg * h_eff ≤ E_Hc := by
      have hhb : 6 + 50 * b ≤ 60 * b := by omega
      have hTb : 50 * T * b ≤ 60 * T * b := by
        calc 50 * T * b = 50 * (T * b) := by ring
          _ ≤ 60 * (T * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 60 * T * b := by ring
      have hKb : 50 * K * b ≤ 60 * K * b := by
        calc 50 * K * b = 50 * (K * b) := by ring
          _ ≤ 60 * (K * b) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 60 * K * b := by ring
      dsimp only [E_Hc]; linarith only [hhb, hTb, hKb]
    exact hsq.trans (Nat.pow_le_pow_right (by norm_num) hE_Hc)
  obtain ⟨c0, hc0_ne, hc0_bound, hdvd_S⟩ :=
    exists_aux_coeffs_dvd_rat hQ_prim hQ_irr hQ_deg hm hq hK_pos hL_pos hS_pos hT_pos hKL_eq hNq_eq
  let c : Fin K × Fin L × Fin d → ℤ := fun p => c0 (p.1, p.2.1, ⟨p.2.2.1, hd_eq ▸ p.2.2.2⟩)
  have hc_ne : ∃ p, c p ≠ 0 := by
    rcases hc0_ne with ⟨⟨k, l, j⟩, hj⟩
    exact ⟨(k, l, ⟨j.1, hd_eq.symm ▸ j.2⟩), hj⟩
  have hc_bound : ∀ p, (c p).natAbs ≤ Hc := fun p =>
    (hc0_bound _).trans_eq (by dsimp only [Hc, C₀, M_coeff, M_Q, mq]; rw [hd_eq])
  have hc_eq : ∀ t s, derivEvalPolyRat m q c t s = derivEvalPolyRat m q c0 t s := by
    intro t s
    unfold derivEvalPolyRat coeffPolyZ
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_equiv ⟨fun j => ⟨j.1, hd_eq ▸ j.2⟩, fun j => ⟨j.1, hd_eq.symm ▸ j.2⟩,
      fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩ ?_ ?_
    · intro j; simp
    · intro j _; rfl
  have hdvd_S' : ∀ t < T, ∀ s < S, Q ∣ derivEvalPolyRat m q c t s := fun t ht s hs => by
    rw [hc_eq t s]; exact hdvd_S t ht s hs
  by_cases hcase2 : ∀ t < T, ∀ s < S₁, Q ∣ derivEvalPolyRat m q c t s
  · exact irreducible_omega_measure_case2_rat hω hm hq hQ_prim hQ_irr hQ_deg hd_eq hd1 hb25 hh5 hw4
      hd_le_heff hS hL hS₁ hT hK hq_deg rfl hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hw_inv hmq_le_w hHex
      c hc_ne hc_bound hHc_2pow hcase2 hQ_le
  · push Not at hcase2
    rcases hcase2 with ⟨t₀, ht₀, s₀, hs₀, hndvd⟩
    exact irreducible_omega_measure_case1_rat hω hm hq hQ_prim hQ_irr hQ_deg hd_eq hd1 hb25 hh5 hw4
      hd_le_heff hS hL hS₁ hT hK hq_deg rfl hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hw_inv hmq_le_w hHex
      c hc_bound hHc_2pow hdvd_S' hQ_le t₀ ht₀ s₀ hs₀ hndvd

private lemma exp_neg_one_le_half' : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  calc Real.exp (-1) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; norm_num

private lemma polyNorm_add_two_add_natDegree_le_four_polySizeInt' {Q : Polynomial ℤ}
    (hQ_deg : 1 ≤ Q.natDegree) :
    Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ) ≤ 4 * polySizeInt Q := by
  have hQ_ne : Q ≠ 0 := fun h0 => by simp [h0] at hQ_deg
  have _ : (1 : ℝ) ≤ polySizeInt Q := one_le_polySizeInt_of_pos_deg hQ_deg
  have hd_le_t : (Q.natDegree : ℝ) ≤ polySizeInt Q := natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hH_exp : (polyNorm Q : ℝ) ≤ Real.exp (polySizeInt Q) := polyNorm_le_exp_polySizeInt hQ_ne
  have h3_exp : (polyNorm Q : ℝ) + 2 ≤ Real.exp (2 + polySizeInt Q) := by
    have h1 : (1 : ℝ) ≤ (polyNorm Q : ℝ) := by exact_mod_cast one_le_polyNorm_of_ne_zero hQ_ne
    have h3 : (polyNorm Q : ℝ) + 2 ≤ 3 * (polyNorm Q : ℝ) := by linarith
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith only [h]
    calc (polyNorm Q : ℝ) + 2 ≤ 3 * (polyNorm Q : ℝ) := h3
      _ ≤ Real.exp 2 * Real.exp (polySizeInt Q) :=
          mul_le_mul he2 hH_exp (by positivity) (by positivity)
      _ = Real.exp (2 + polySizeInt Q) := (Real.exp_add 2 (polySizeInt Q)).symm
  have hlog : Real.log ((polyNorm Q : ℝ) + 2) ≤ 2 + polySizeInt Q := by
    calc Real.log ((polyNorm Q : ℝ) + 2) ≤ Real.log (Real.exp (2 + polySizeInt Q)) :=
          Real.log_le_log (by positivity) h3_exp
      _ = 2 + polySizeInt Q := Real.log_exp _
  linarith

theorem irreducible_omega_measure_polySizeInt_rat {ω : ℂ} (hω : ω ≠ 0) {m q : ℤ}
    (hm : m ≠ 0) (hq : q ≠ 0) (hHex : Complex.exp ω = (m : ℂ) / (q : ℂ)) :
    let w : ℕ := Nat.ceil ‖ω‖ + Nat.ceil (‖ω‖⁻¹) + max m.natAbs q.natAbs + 4
    let C_irr : ℝ := (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (10 + Real.log (w : ℝ)) ^ 5 * 20
    ∀ Q : Polynomial ℤ, Q.IsPrimitive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      1 ≤ Q.natDegree →
      Real.exp (-C_irr * (Q.natDegree : ℝ) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 5 * polySizeInt Q) ≤
        ‖Polynomial.aeval ω Q‖ := by
  intro w C_irr Q hQ_prim hQ_irr hQ_deg
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  let d : ℕ := Q.natDegree
  have hd1 : 1 ≤ d := hQ_deg
  let H : ℕ := polyNorm Q
  have _ : 1 ≤ H := one_le_polyNorm_of_ne_zero hQ_ne
  let h_eff : ℕ := Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 5
  have hh5 : 5 ≤ h_eff := by dsimp only [h_eff]; omega
  let B_real : ℝ := Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)
  let b : ℕ := Nat.ceil B_real + Nat.ceil (Real.log (w : ℝ)) + 25
  have hb25 : 25 ≤ b := by dsimp only [b]; omega
  have hw4 : 4 ≤ w := by dsimp only [w]; omega
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hω_le_w : max 1 ‖ω‖ ≤ (w : ℝ) := by
    refine max_le hw_ge1 ?_
    calc ‖ω‖ ≤ (Nat.ceil ‖ω‖ : ℝ) := Nat.le_ceil _
      _ ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : Nat.ceil ‖ω‖ ≤ w)
  have hw_inv : ‖ω‖⁻¹ ≤ (w : ℝ) := by
    calc ‖ω‖⁻¹ ≤ (Nat.ceil (‖ω‖⁻¹) : ℝ) := Nat.le_ceil _
      _ ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : Nat.ceil (‖ω‖⁻¹) ≤ w)
  have hmq_le_w : max m.natAbs q.natAbs ≤ w := by dsimp only [w]; omega
  have hlogH_ge1 : 1 ≤ Real.log ((H : ℝ) + 2) := by
    have he1 : Real.exp 1 ≤ (H : ℝ) + 2 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h3 : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ H + 2)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((H : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) he1
  have hd_le_heff : d ≤ h_eff := by
    have hle : (d : ℝ) ≤ (h_eff : ℝ) := by
      calc (d : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
        _ ≤ (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) := Nat.le_ceil _
        _ ≤ (h_eff : ℝ) := by dsimp only [h_eff]; push_cast; linarith
    exact_mod_cast hle
  have hH2_le : H + 2 ≤ 2 ^ (2 * h_eff) := by
    have hlog_le : Real.log ((H : ℝ) + 2) ≤ (h_eff : ℝ) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      calc Real.log ((H : ℝ) + 2) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
        _ ≤ (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) := Nat.le_ceil _
        _ ≤ (h_eff : ℝ) := by dsimp only [h_eff]; push_cast; linarith
    have hR : ((H + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * h_eff) := by
      calc ((H + 2 : ℕ) : ℝ) = (H : ℝ) + 2 := by push_cast; rfl
        _ = Real.exp (Real.log ((H : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (h_eff : ℝ) := Real.exp_le_exp.mpr hlog_le
        _ ≤ (2 : ℝ) ^ (2 * h_eff) := exp_nat_le_two_pow h_eff
    exact_mod_cast hR
  have hb_ge_B : B_real ≤ (b : ℝ) := by
    calc B_real ≤ (Nat.ceil B_real : ℝ) := Nat.le_ceil _
      _ ≤ (b : ℝ) := by dsimp only [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (Real.log (w : ℝ)))]
  have hb_ge_logw : Real.log (w : ℝ) ≤ (b : ℝ) := by
    calc Real.log (w : ℝ) ≤ (Nat.ceil (Real.log (w : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ (b : ℝ) := by dsimp only [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil B_real)]
  have hw_2pow : w ≤ 2 ^ (2 * b) := by
    have hR : (w : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
      calc (w : ℝ) = Real.exp (Real.log (w : ℝ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hb_ge_logw
        _ ≤ (2 : ℝ) ^ (2 * b) := exp_nat_le_two_pow b
    exact_mod_cast hR
  have hd_2pow : d ≤ 2 ^ (2 * b) := by
    have hleB : (d : ℝ) ≤ Real.exp B_real := by
      rw [Real.exp_log (by positivity)]
      have : (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) := le_mul_of_one_le_right (by positivity) hlogH_ge1
      linarith
    have hR : (d : ℝ) ≤ (2 : ℝ) ^ (2 * b) :=
      hleB.trans ((Real.exp_le_exp.mpr hb_ge_B).trans (exp_nat_le_two_pow b))
    exact_mod_cast hR
  have hh_2pow : h_eff ≤ 2 ^ (3 * b) := by
    have hsum_le : Real.log ((H : ℝ) + 2) + (d : ℝ) + 6 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith only [hd_ge1, hlogH_ge1]
    have hheff_R : (h_eff : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) + 6 := by
      dsimp only [h_eff]; push_cast
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))]
    have hB_pos : 0 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by positivity
    have hR : (h_eff : ℝ) ≤ (2 : ℝ) ^ (3 * b) := by
      have hexp1 : Real.exp B_real = (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := Real.exp_log hB_pos
      have hexp2 : Real.exp B_real ≤ Real.exp (b : ℝ) := Real.exp_le_exp.mpr hb_ge_B
      have hexp3 : Real.exp (b : ℝ) ≤ (2 : ℝ) ^ (2 * b) := exp_nat_le_two_pow b
      have hexp4 : (2 : ℝ) ^ (2 * b) ≤ (2 : ℝ) ^ (3 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hheff_R, hsum_le, hexp1, hexp2, hexp3, hexp4]
    exact_mod_cast hR
  let S : ℕ := 1000 * w * d * b
  let L : ℕ := 1000 * w * h_eff * b
  let S₁ : ℕ := 1000 * S * b
  let T : ℕ := 10 ^ 6 * w * d * b * L
  let K : ℕ := 3 * 10 ^ 6 * w * d * b * S
  let q_deg : ℕ := 3 * 10 ^ 6 * w * b * S + 1
  have h2pow_lb := irreducible_omega_measure_core_rat hω hm hq hHex hQ_prim hQ_irr hQ_deg rfl hd1
    hb25 hh5 hw4 hd_le_heff rfl rfl rfl rfl rfl rfl hd_2pow hh_2pow hw_2pow hH2_le hω_le_w hw_inv hmq_le_w
  let t : ℝ := polySizeInt Q
  have ht1 : (1 : ℝ) ≤ t := one_le_polySizeInt_of_pos_deg hQ_deg
  have h4t := polyNorm_add_two_add_natDegree_le_four_polySizeInt' hQ_deg
  have hheff_le_t : (h_eff : ℝ) ≤ 20 * t := by
    have : (h_eff : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) + 6 := by
      dsimp only [h_eff]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ))]
    linarith
  let L_t : ℝ := Real.log ((d : ℝ) * t + 100)
  have hLt_ge4 : 4 ≤ L_t := by
    have he4 : Real.exp 4 ≤ (d : ℝ) * t + 100 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : Real.exp 4 < 81 := by
        calc Real.exp 4 = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
          _ < 3 ^ 4 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          _ = 81 := by norm_num
      have hdt0 : (0 : ℝ) ≤ (d : ℝ) * t := by positivity
      linarith
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ L_t := Real.log_le_log (Real.exp_pos 4) he4
  have hB_le_2Lt : B_real ≤ 2 * L_t := by
    have hlog_le : Real.log ((H : ℝ) + 2) ≤ 4 * t := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hmul : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (d : ℝ) * (4 * t) :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    have hprod_le : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ 4 * ((d : ℝ) * t + 100) := by
      linarith only [hmul]
    have hdt0 : (0 : ℝ) ≤ (d : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one ht1)
    have h4_le : (4 : ℝ) ≤ (d : ℝ) * t + 100 := by linarith only [hdt0]
    have hsq : 4 * ((d : ℝ) * t + 100) ≤ ((d : ℝ) * t + 100) ^ 2 := by
      calc 4 * ((d : ℝ) * t + 100) ≤ ((d : ℝ) * t + 100) * ((d : ℝ) * t + 100) :=
            mul_le_mul_of_nonneg_right h4_le (by linarith only [hdt0])
        _ = ((d : ℝ) * t + 100) ^ 2 := (sq _).symm
    have hB_arg_pos : 0 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have hdl : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) :=
        mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one hlogH_ge1)
      linarith only [hdl]
    calc B_real ≤ Real.log (((d : ℝ) * t + 100) ^ 2) :=
          Real.log_le_log hB_arg_pos (hprod_le.trans hsq)
      _ = 2 * L_t := by dsimp only [L_t]; rw [Real.log_pow]; norm_num
  have hB_nonneg : 0 ≤ B_real := by
    have : 1 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
      have : (0 : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) := by positivity
      linarith
    exact Real.log_nonneg this
  have hlogw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
  have hb_le : (b : ℝ) ≤ (10 + Real.log (w : ℝ)) * L_t := by
    have hcB : (Nat.ceil B_real : ℝ) ≤ B_real + 1 := (Nat.ceil_lt_add_one hB_nonneg).le
    have hcw : (Nat.ceil (Real.log (w : ℝ)) : ℝ) ≤ Real.log (w : ℝ) + 1 :=
      (Nat.ceil_lt_add_one hlogw_nn).le
    have hlogw_Lt : Real.log (w : ℝ) ≤ Real.log (w : ℝ) * L_t :=
      le_mul_of_one_le_right hlogw_nn (by linarith)
    dsimp only [b]
    push_cast
    linarith
  have hprod_eq : ((300 * S₁ * T * b : ℕ) : ℝ) =
      (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (d : ℝ) ^ 2 * (b : ℝ) ^ 5 * (h_eff : ℝ) := by
    dsimp only [S₁, T, L, S]; push_cast; ring
  have hN_le : ((300 * S₁ * T * b : ℕ) : ℝ) ≤ C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t := by
    rw [hprod_eq]
    have hpow5 : (b : ℝ) ^ 5 ≤ ((10 + Real.log (w : ℝ)) * L_t) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hb_le 5
    calc (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (d : ℝ) ^ 2 * (b : ℝ) ^ 5 * (h_eff : ℝ)
        ≤ (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (d : ℝ) ^ 2 *
            (((10 + Real.log (w : ℝ)) * L_t) ^ 5) * (20 * t) := by gcongr
      _ = C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t := by dsimp only [C_irr]; ring
  have hexp_le : Real.exp (-C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t) ≤
      (1 / 2 : ℝ) ^ (300 * S₁ * T * b) := by
    calc Real.exp (-C_irr * (d : ℝ) ^ 2 * L_t ^ 5 * t)
        ≤ Real.exp (-((300 * S₁ * T * b : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1)) ^ (300 * S₁ * T * b) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ (300 * S₁ * T * b) :=
          pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half' _
  exact hexp_le.trans h2pow_lb

private lemma prim_polySize_factor_mono' {F G : Polynomial ℤ}
    (hdeg : G.natDegree ≤ F.natDegree) (hsz : polySizeInt G ≤ polySizeInt F) (hsz_nn : 0 ≤ polySizeInt G) :
    (G.natDegree : ℝ) ^ 2 * (Real.log ((G.natDegree : ℝ) * polySizeInt G + 100)) ^ 5 ≤
      (F.natDegree : ℝ) ^ 2 * (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 5 := by
  have h100_G : 1 ≤ (G.natDegree : ℝ) * polySizeInt G + 100 := by
    have : 0 ≤ (G.natDegree : ℝ) * polySizeInt G := by positivity
    linarith
  have hlogG : 0 ≤ Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) := Real.log_nonneg h100_G
  have harg : (G.natDegree : ℝ) * polySizeInt G + 100 ≤ (F.natDegree : ℝ) * polySizeInt F + 100 := by
    have hdegR : (G.natDegree : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hdeg
    nlinarith [show 0 ≤ (G.natDegree : ℝ) from Nat.cast_nonneg _]
  have hlog : Real.log ((G.natDegree : ℝ) * polySizeInt G + 100) ≤
      Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) := Real.log_le_log (by linarith) harg
  gcongr

private theorem primitive_omega_measure_polySizeInt' {ω : ℂ} (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hirr : ∀ Q : Polynomial ℤ, Q.IsPrimitive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      1 ≤ Q.natDegree →
      Real.exp (-C₀ * (Q.natDegree : ℝ) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 5 * polySizeInt Q) ≤
        ‖Polynomial.aeval ω Q‖) :
    ∀ (n : ℕ) (F : Polynomial ℤ), F.natDegree = n → F.IsPrimitive → 1 ≤ F.natDegree →
      Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
        (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 5 * polySizeInt F) ≤
        ‖Polynomial.aeval ω F‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFn hF_prim hF_deg
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hFB, _⟩ :=
      exists_primitive_irreducible_primary_split hF_prim hF_deg
    have hQ0 : Q ≠ 0 := hQ_prim.ne_zero
    have hB0 : B ≠ 0 := hB_prim.ne_zero
    have hQe0 : Q ^ e ≠ 0 := pow_ne_zero e hQ0
    have hdeg_split : F.natDegree = e * Q.natDegree + B.natDegree := by
      rw [hFB, Polynomial.natDegree_mul hQe0 hB0, Polynomial.natDegree_pow]
    have hQ_deg_le : Q.natDegree ≤ F.natDegree := by
      have : Q.natDegree ≤ e * Q.natDegree := Nat.le_mul_of_pos_left Q.natDegree he1
      omega
    have hB_deg_lt : B.natDegree < F.natDegree := by
      have : 1 ≤ e * Q.natDegree := Nat.mul_pos he1 hQ_deg
      omega
    have hQ_sz_nn : 0 ≤ polySizeInt Q := polySizeInt_nonneg_of_ne_zero hQ0
    have hB_sz_nn : 0 ≤ polySizeInt B := polySizeInt_nonneg_of_ne_zero hB0
    have hQe_sz : polySizeInt (Q ^ e) = (e : ℝ) * polySizeInt Q := polySizeInt_pow hQ0 e
    have hF_sz : polySizeInt F = (e : ℝ) * polySizeInt Q + polySizeInt B := by
      rw [hFB, polySizeInt_mul hQe0 hB0, hQe_sz]
    have hQ_sz_le : polySizeInt Q ≤ polySizeInt F := by
      have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have heQ : polySizeInt Q ≤ (e : ℝ) * polySizeInt Q := le_mul_of_one_le_left hQ_sz_nn he1R
      linarith only [hF_sz, heQ, hB_sz_nn]
    have hB_sz_le : polySizeInt B ≤ polySizeInt F := by
      have heQ0 : 0 ≤ (e : ℝ) * polySizeInt Q := mul_nonneg (Nat.cast_nonneg _) hQ_sz_nn
      linarith only [hF_sz, heQ0]
    let M : Polynomial ℤ → ℝ := fun G =>
      C₀ * (G.natDegree : ℝ) ^ 2 * (Real.log ((G.natDegree : ℝ) * polySizeInt G + 100)) ^ 5
    have hMQ_le : M Q ≤ M F := by
      dsimp only [M]; rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (prim_polySize_factor_mono' hQ_deg_le hQ_sz_le hQ_sz_nn) hC₀
    have hQ_lb : Real.exp (-M F * polySizeInt Q) ≤ ‖Polynomial.aeval ω Q‖ := by
      have hmul : M Q * polySizeInt Q ≤ M F * polySizeInt Q := mul_le_mul_of_nonneg_right hMQ_le hQ_sz_nn
      have h1 : Real.exp (-M F * polySizeInt Q) ≤ Real.exp (-M Q * polySizeInt Q) :=
        Real.exp_le_exp.mpr (by linarith only [hmul])
      have hQ_base : Real.exp (-M Q * polySizeInt Q) ≤ ‖Polynomial.aeval ω Q‖ := by
        have hQ_eq : -M Q * polySizeInt Q =
            -C₀ * (Q.natDegree : ℝ) ^ 2 *
              (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 5 * polySizeInt Q := by
          dsimp only [M]; ring
        rw [hQ_eq]
        exact hirr Q hQ_prim hQ_irr hQ_deg
      exact h1.trans hQ_base
    have hQe_lb : Real.exp (-M F * ((e : ℝ) * polySizeInt Q)) ≤ ‖Polynomial.aeval ω (Q ^ e)‖ := by
      calc Real.exp (-M F * ((e : ℝ) * polySizeInt Q))
          = Real.exp ((e : ℝ) * (-M F * polySizeInt Q)) := by ring_nf
        _ = (Real.exp (-M F * polySizeInt Q)) ^ e := by rw [Real.exp_nat_mul]
        _ ≤ ‖Polynomial.aeval ω Q‖ ^ e := pow_le_pow_left₀ (Real.exp_pos _).le hQ_lb e
        _ = ‖Polynomial.aeval ω (Q ^ e)‖ := by rw [map_pow, norm_pow]
    have hB_lb : Real.exp (-M F * polySizeInt B) ≤ ‖Polynomial.aeval ω B‖ := by
      by_cases hB0_deg : B.natDegree = 0
      · have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0_deg
        have hc0 : B.coeff 0 ≠ 0 := fun h0 => hB0 (by rw [hBC, h0, Polynomial.C_0])
        have hge1 : (1 : ℝ) ≤ ‖Polynomial.aeval ω B‖ := by
          rw [hBC, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs hc0
        have hMF_nn : 0 ≤ M F := by
          have h100 : 1 ≤ (F.natDegree : ℝ) * polySizeInt F + 100 := by
            have hfn : 0 ≤ polySizeInt F := polySizeInt_nonneg_of_ne_zero hF_prim.ne_zero
            have hfm : 0 ≤ (F.natDegree : ℝ) * polySizeInt F := mul_nonneg (Nat.cast_nonneg _) hfn
            linarith only [hfm]
          have hlog_F : 0 ≤ Real.log ((F.natDegree : ℝ) * polySizeInt F + 100) := Real.log_nonneg h100
          dsimp only [M]; positivity
        have hexp_le1 : Real.exp (-M F * polySizeInt B) ≤ 1 := by
          have hmul : 0 ≤ M F * polySizeInt B := mul_nonneg hMF_nn hB_sz_nn
          exact Real.exp_le_one_iff.mpr (by linarith only [hmul])
        exact hexp_le1.trans hge1
      · have hB_deg1 : 1 ≤ B.natDegree := Nat.pos_of_ne_zero hB0_deg
        have hMB_le : M B ≤ M F := by
          dsimp only [M]; rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (prim_polySize_factor_mono' hB_deg_lt.le hB_sz_le hB_sz_nn) hC₀
        have hmul : M B * polySizeInt B ≤ M F * polySizeInt B := mul_le_mul_of_nonneg_right hMB_le hB_sz_nn
        have h1 : Real.exp (-M F * polySizeInt B) ≤ Real.exp (-M B * polySizeInt B) :=
          Real.exp_le_exp.mpr (by linarith only [hmul])
        have hB_base : Real.exp (-M B * polySizeInt B) ≤ ‖Polynomial.aeval ω B‖ := by
          have hB_eq : -M B * polySizeInt B =
              -C₀ * (B.natDegree : ℝ) ^ 2 *
                (Real.log ((B.natDegree : ℝ) * polySizeInt B + 100)) ^ 5 * polySizeInt B := by
            dsimp only [M]; ring
          rw [hB_eq]
          exact ih B.natDegree (hFn ▸ hB_deg_lt) B rfl hB_prim hB_deg1
        exact h1.trans hB_base
    calc Real.exp (-C₀ * (F.natDegree : ℝ) ^ 2 *
            (Real.log ((F.natDegree : ℝ) * polySizeInt F + 100)) ^ 5 * polySizeInt F)
        = Real.exp (-M F * ((e : ℝ) * polySizeInt Q + polySizeInt B)) := by
          congr 1; dsimp only [M]; rw [hF_sz]; ring
      _ = Real.exp (-M F * ((e : ℝ) * polySizeInt Q) + (-M F * polySizeInt B)) := by
          congr 1; ring
      _ = Real.exp (-M F * ((e : ℝ) * polySizeInt Q)) * Real.exp (-M F * polySizeInt B) :=
          Real.exp_add _ _
      _ ≤ ‖Polynomial.aeval ω (Q ^ e)‖ * ‖Polynomial.aeval ω B‖ :=
          mul_le_mul hQe_lb hB_lb (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖Polynomial.aeval ω F‖ := by rw [hFB, map_mul, norm_mul]

/-- **Main Part 1 Engine (`effective_exp_rat_log_measure_exp`):**
For ANY `ω : ℂ` and `r : ℚ` with `ω ≠ 0`, `r ≠ 0`, `Complex.exp ω = (r : ℂ)`, and `5 ≤ B`,
`HasPolyTranscendenceMeasureExp ω 2 B`. -/
theorem effective_exp_rat_log_measure_exp
    (ω : ℂ) (r : ℚ) (hω : ω ≠ 0) (hr : r ≠ 0) (hm : Complex.exp ω = (r : ℂ))
    (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp ω 2 B := by
  let m : ℤ := r.num
  let q : ℤ := (r.den : ℤ)
  have hm_ne : m ≠ 0 := Rat.num_ne_zero.mpr hr
  have hq_ne : q ≠ 0 := by
    dsimp only [q]
    exact_mod_cast r.den_nz
  have hHex : Complex.exp ω = (m : ℂ) / (q : ℂ) := by
    rw [hm, Rat.cast_def]
    simp [m, q]
  let w : ℕ := Nat.ceil ‖ω‖ + Nat.ceil (‖ω‖⁻¹) + max m.natAbs q.natAbs + 4
  let C_irr : ℝ := (3 * 10 ^ 17 : ℝ) * (w : ℝ) ^ 3 * (10 + Real.log (w : ℝ)) ^ 5 * 20
  let C : ℝ := 500 * C_irr
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by dsimp only [w]; omega : 1 ≤ w)
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
    dsimp only [C, C_irr]; positivity
  refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have hC_irr_nn : 0 ≤ C_irr := by
    have : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
    dsimp only [C_irr]; positivity
  have hirr := irreducible_omega_measure_polySizeInt_rat hω hm_ne hq_ne hHex
  dsimp only at hirr
  have hprim := primitive_omega_measure_polySizeInt' C_irr hC_irr_nn hirr R.natDegree R.primPart
    R.natDegree_primPart R.isPrimitive_primPart (by rw [R.natDegree_primPart]; exact hR_deg)
  have hR_eq : Polynomial.C R.content * R.primPart = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR_ne
  have hcont_ge1 : (1 : ℝ) ≤ ‖Polynomial.aeval ω (Polynomial.C R.content)‖ := by
    rw [Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hcont_ne
  have hle_R : ‖Polynomial.aeval ω R.primPart‖ ≤ ‖Polynomial.aeval ω R‖ := by
    calc ‖Polynomial.aeval ω R.primPart‖
        = 1 * ‖Polynomial.aeval ω R.primPart‖ := (one_mul _).symm
      _ ≤ ‖Polynomial.aeval ω (Polynomial.C R.content)‖ * ‖Polynomial.aeval ω R.primPart‖ :=
          mul_le_mul_of_nonneg_right hcont_ge1 (norm_nonneg _)
      _ = ‖Polynomial.aeval ω R‖ := by rw [← norm_mul, ← map_mul, hR_eq]
  have hsz_le : polySizeInt R.primPart ≤ polySizeInt R := polySizeInt_primPart_le hR_ne
  have hsz_nn : 0 ≤ polySizeInt R.primPart := polySizeInt_nonneg_of_ne_zero R.isPrimitive_primPart.ne_zero
  have hsz_R_nn : 0 ≤ polySizeInt R := polySizeInt_nonneg_of_ne_zero hR_ne
  have hlog_R_nn : 0 ≤ Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ (R.natDegree : ℝ) * polySizeInt R := mul_nonneg (Nat.cast_nonneg _) hsz_R_nn
    linarith
  have hmono : -C_irr * (R.natDegree : ℝ) ^ 2 *
      (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 * polySizeInt R ≤
      -C_irr * (R.primPart.natDegree : ℝ) ^ 2 *
      (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5 *
        polySizeInt R.primPart := by
    have hf := prim_polySize_factor_mono' R.natDegree_primPart.le hsz_le hsz_nn
    have hprod_le : C_irr * (R.primPart.natDegree : ℝ) ^ 2 *
        (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5 *
          polySizeInt R.primPart ≤
        C_irr * (R.natDegree : ℝ) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 * polySizeInt R := by
      have hmul1 :
          C_irr * ((R.primPart.natDegree : ℝ) ^ 2 *
            (Real.log ((R.primPart.natDegree : ℝ) * polySizeInt R.primPart + 100)) ^ 5) *
            polySizeInt R.primPart ≤
          C_irr * ((R.natDegree : ℝ) ^ 2 *
            (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5) * polySizeInt R :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf hC_irr_nn) hsz_le hsz_nn (by positivity)
      linarith only [hmul1]
    linarith only [hprod_le]
  have hgen : Real.exp (-C_irr * (R.natDegree : ℝ) ^ 2 *
      (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 5 * polySizeInt R) ≤
      ‖Polynomial.aeval ω R‖ :=
    ((Real.exp_le_exp.mpr hmono).trans hprim).trans hle_R
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (polyNorm R : ℝ)
  let L_H : ℝ := Real.log (H + 2)
  have hd1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hLH1 : 1 ≤ L_H := by
    have he1 : Real.exp 1 ≤ H + 2 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L_H := Real.log_le_log (Real.exp_pos 1) he1
  have hsup_eq : polySupNormInt R = H := polySupNormInt_eq_polyNorm R
  have hsz_le_naive : polySizeInt R ≤ (3 / 2 : ℝ) * (L_H + d) := by
    have h32 := polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne
    have hlog_sup : Real.log (polySupNormInt R) ≤ L_H := by
      rw [hsup_eq]
      exact Real.log_le_log (by linarith) (by linarith)
    have hnaive : polyNaiveSizeInt R ≤ L_H + d := by
      unfold polyNaiveSizeInt
      dsimp only [d]
      linarith
    linarith
  have hsz_nn' : 0 ≤ polySizeInt R := polySizeInt_nonneg_of_ne_zero hR_ne
  have harg_cube : d * polySizeInt R + 100 ≤ (d * L_H + 100) ^ 3 := by
    have hsum_prod : L_H + d ≤ 2 * (d * L_H) := by nlinarith
    have hmul_prod : d * polySizeInt R ≤ 3 * (d * L_H) ^ 2 := by
      calc d * polySizeInt R ≤ d * ((3 / 2 : ℝ) * (L_H + d)) := by gcongr
        _ ≤ d * ((3 / 2 : ℝ) * (2 * (d * L_H))) := by gcongr
        _ = 3 * (d ^ 2 * L_H) := by ring
        _ ≤ 3 * (d * L_H) ^ 2 := by nlinarith [show 0 ≤ d ^ 2 * L_H by positivity]
    have h3_le : (3 : ℝ) ≤ d * L_H + 100 := by
      have : 0 ≤ d * L_H := by positivity
      linarith
    calc d * polySizeInt R + 100 ≤ 3 * (d * L_H) ^ 2 + 100 := by linarith
      _ ≤ 3 * (d * L_H + 100) ^ 2 := by nlinarith [show 0 ≤ d * L_H by positivity]
      _ ≤ (d * L_H + 100) * (d * L_H + 100) ^ 2 := mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (d * L_H + 100) ^ 3 := by ring
  have hlog_cube : Real.log (d * polySizeInt R + 100) ≤ 3 * Real.log (d * L_H + 100) := by
    have hpos : 0 < d * polySizeInt R + 100 := by positivity
    calc Real.log (d * polySizeInt R + 100)
        ≤ Real.log ((d * L_H + 100) ^ 3) := Real.log_le_log hpos harg_cube
      _ = 3 * Real.log (d * L_H + 100) := by rw [Real.log_pow]; norm_num
  have hlog_ge1 : 1 ≤ Real.log (d * L_H + 100) := by
    have he1 : Real.exp 1 ≤ d * L_H + 100 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : 0 ≤ d * L_H := by positivity
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (d * L_H + 100) := Real.log_le_log (Real.exp_pos 1) he1
  have hlog5_B : (Real.log (d * polySizeInt R + 100)) ^ 5 ≤
      243 * (Real.log (d * L_H + 100)) ^ B := by
    have harg_ge1 : 1 ≤ d * polySizeInt R + 100 := by
      have hdm : 0 ≤ d * polySizeInt R := mul_nonneg (le_trans zero_le_one hd1) hsz_nn'
      linarith only [hdm]
    have h1 : (Real.log (d * polySizeInt R + 100)) ^ 5 ≤
        (3 * Real.log (d * L_H + 100)) ^ 5 :=
      pow_le_pow_left₀ (Real.log_nonneg harg_ge1) hlog_cube 5
    have h2 : (3 * Real.log (d * L_H + 100)) ^ 5 = 243 * (Real.log (d * L_H + 100)) ^ 5 := by ring
    have h3 : (Real.log (d * L_H + 100)) ^ 5 ≤ (Real.log (d * L_H + 100)) ^ B :=
      pow_le_pow_right₀ hlog_ge1 hB
    linarith
  have hexp_cmp : -C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) ≤
      -C_irr * d ^ 2 * (Real.log (d * polySizeInt R + 100)) ^ 5 * polySizeInt R := by
    have hmul1 : C_irr * d ^ 2 * (Real.log (d * polySizeInt R + 100)) ^ 5 * polySizeInt R ≤
        C_irr * d ^ 2 * (243 * (Real.log (d * L_H + 100)) ^ B) * ((3 / 2 : ℝ) * (L_H + d)) := by
      gcongr
    have hmul2 : C_irr * d ^ 2 * (243 * (Real.log (d * L_H + 100)) ^ B) * ((3 / 2 : ℝ) * (L_H + d)) =
        (364.5 : ℝ) * C_irr * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by ring
    have hmul3 : (364.5 : ℝ) * C_irr * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) ≤
        C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by
      have : (364.5 : ℝ) * C_irr ≤ C := by dsimp only [C]; linarith
      have hrest : 0 ≤ d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by positivity
      calc (364.5 : ℝ) * C_irr * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)
          = (364.5 * C_irr) * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) := by ring
        _ ≤ C * (d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d)) := mul_le_mul_of_nonneg_right this hrest
        _ = C * d ^ 2 * (Real.log (d * L_H + 100)) ^ B * (L_H + d) := by ring
    linarith
  exact (Real.exp_le_exp.mpr hexp_cmp).trans hgen

private lemma log_rat_ne_zero' {r : ℚ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) :
    Real.log (r : ℝ) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (Rat.cast_pos.mpr hr_pos) (by exact_mod_cast hr_ne)

/-- Zero-threshold `HasPolyTranscendenceMeasureExp (Real.log (r : ℝ) : ℂ) 2 B` for EVERY
`r : ℚ` (`0 < r, r ≠ 1`) and `5 ≤ B`. -/
theorem effective_log_rat_transcendence_measure_exp_of_ge
    (r : ℚ) (hr_pos : 0 < r) (hr_ne : r ≠ 1) (B : ℕ) (hB : 5 ≤ B) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      ((Real.log (r : ℝ) : ℝ) : ℂ) 2 B := by
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hlog_ne : Real.log (r : ℝ) ≠ 0 := log_rat_ne_zero' hr_pos hr_ne
  have hω : ((Real.log (r : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
  have hexp : Complex.exp ((Real.log (r : ℝ) : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (Rat.cast_pos.mpr hr_pos), Complex.ofReal_ratCast]
  exact effective_exp_rat_log_measure_exp _ r hω hr0 hexp B hB

/-- Zero-threshold `HasPolyTranscendenceMeasureExp (Real.log (r : ℝ) : ℂ) 2 5` for EVERY
`r : ℚ` (`0 < r, r ≠ 1`). -/
theorem effective_log_rat_transcendence_measure_exp
    (r : ℚ) (hr_pos : 0 < r) (hr_ne : r ≠ 1) :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      ((Real.log (r : ℝ) : ℝ) : ℂ) 2 5 :=
  effective_log_rat_transcendence_measure_exp_of_ge r hr_pos hr_ne 5 le_rfl

/-- Real-valued effective transcendence measure for `Real.log (r : ℝ)` for EVERY `r : ℚ` (`0 < r, r ≠ 1`). -/
theorem effective_log_rat_transcendence_measure_real
    (r : ℚ) (hr_pos : 0 < r) (hr_ne : r ≠ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree →
        let d : ℝ := (P.natDegree : ℝ)
        let H : ℝ := (polyNorm P : ℝ)
        Real.exp (-C * d ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 5 * (Real.log (H + 2) + d)) ≤
          |Polynomial.aeval (Real.log (r : ℝ)) P| := by
  obtain ⟨C, hC_pos, hmeas⟩ := effective_log_rat_transcendence_measure_exp r hr_pos hr_ne
  refine ⟨C, hC_pos, fun P hP_ne hP_deg => ?_⟩
  have h := hmeas P hP_ne hP_deg
  have hcomp : Polynomial.aeval ((Real.log (r : ℝ) : ℝ) : ℂ) P =
      ((Polynomial.aeval (Real.log (r : ℝ)) P : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) (Real.log (r : ℝ)) P)
  rwa [hcomp, Complex.norm_real, Real.norm_eq_abs] at h

/-- Concrete corollary: `HasPolyTranscendenceMeasureExp ((Real.log 3 : ℝ) : ℂ) 2 5`. -/
theorem effective_log_three_transcendence_measure_exp :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      ((Real.log (3 : ℝ) : ℝ) : ℂ) 2 5 := by
  simpa using effective_log_rat_transcendence_measure_exp 3 (by norm_num) (by norm_num)

/-- Concrete corollary: real transcendence measure for `log 3`. -/
theorem effective_log_three_transcendence_measure_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree →
        let d : ℝ := (P.natDegree : ℝ)
        let H : ℝ := (polyNorm P : ℝ)
        Real.exp (-C * d ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 5 * (Real.log (H + 2) + d)) ≤
          |Polynomial.aeval (Real.log (3 : ℝ)) P| := by
  simpa using effective_log_rat_transcendence_measure_real 3 (by norm_num) (by norm_num)

/-- Concrete corollary: `HasPolyTranscendenceMeasureExp ((Real.log 5 : ℝ) : ℂ) 2 5`. -/
theorem effective_log_five_transcendence_measure_exp :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      ((Real.log (5 : ℝ) : ℝ) : ℂ) 2 5 := by
  simpa using effective_log_rat_transcendence_measure_exp 5 (by norm_num) (by norm_num)

/-- Concrete corollary: real transcendence measure for `log 5`. -/
theorem effective_log_five_transcendence_measure_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree →
        let d : ℝ := (P.natDegree : ℝ)
        let H : ℝ := (polyNorm P : ℝ)
        Real.exp (-C * d ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 5 * (Real.log (H + 2) + d)) ≤
          |Polynomial.aeval (Real.log (5 : ℝ)) P| := by
  simpa using effective_log_rat_transcendence_measure_real 5 (by norm_num) (by norm_num)

/-- Concrete corollary: `HasPolyTranscendenceMeasureExp ((Real.log (3 / 2 : ℝ) : ℝ) : ℂ) 2 5`. -/
theorem effective_log_three_halves_transcendence_measure_exp :
    PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      ((Real.log (3 / 2 : ℝ) : ℝ) : ℂ) 2 5 := by
  simpa using effective_log_rat_transcendence_measure_exp (3 / 2) (by norm_num) (by norm_num)

/-- Concrete corollary: real transcendence measure for `log (3 / 2)`. -/
theorem effective_log_three_halves_transcendence_measure_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree →
        let d : ℝ := (P.natDegree : ℝ)
        let H : ℝ := (polyNorm P : ℝ)
        Real.exp (-C * d ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 5 * (Real.log (H + 2) + d)) ≤
          |Polynomial.aeval (Real.log (3 / 2 : ℝ)) P| := by
  simpa using effective_log_rat_transcendence_measure_real (3 / 2) (by norm_num) (by norm_num)

private lemma inj_natCast_shift' {n : ℕ} (k : ℤ) :
    Function.Injective (fun i : Fin n => (i.1 : ℤ) + k) := fun a b hab => by
  dsimp only at hab
  exact Fin.ext (Int.natCast_inj.mp (by omega))

/-- **Zero-`e` `trdeg ≥ 3` Family for EVERY Rational Base `r > 0, r ≠ 1` & EVERY Transcendental `θ`:**
`(3 : Cardinal) ≤ Algebra.trdeg ℚ ℚ(log r, r^θ, r^(θ^2), ..., r^(θ^23))` (zero `e`, zero `π`!). -/
theorem three_le_trdeg_zero_e_log_rat_and_rat_powers
    (r : ℚ) (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (θ : ℝ) (hθ : Transcendental ℚ θ) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (({Real.log (r : ℝ)} : Set ℝ) ∪
        {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ y = (r : ℝ) ^ (θ ^ k)})) := by
  let S : Set ℝ := ({Real.log (r : ℝ)} : Set ℝ) ∪
    {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧ y = (r : ℝ) ^ (θ ^ k)}
  let LR : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have hlogr : Real.log (r : ℝ) ∈ LR := IntermediateField.subset_adjoin ℚ S (Set.mem_union_left _ rfl)
  have hr0R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ LR := by
    let S₇ : Set ℝ :=
      {(r : ℝ) ^ θ, (r : ℝ) ^ (θ ^ 2), (r : ℝ) ^ (θ ^ 3),
       (r : ℝ) ^ (θ ^ 4), (r : ℝ) ^ (θ ^ 5), (r : ℝ) ^ (θ ^ 6),
       (r : ℝ) ^ (θ ^ 7)}
    have hsub : IntermediateField.adjoin ℚ S₇ ≤ LR := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      apply IntermediateField.subset_adjoin ℚ S
      refine Set.mem_union_right _ ?_
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by rw [pow_one]⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
    have h7 : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S₇) := by
      exact_mod_cast PiTower.Round8PureGmTrdegTwo.pure_gm54_rat_base_powers_seven hθ hr_pos hr_ne
    exact h7.trans
      (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective hsub))
  have hθC : Transcendental ℚ (θ : ℂ) :=
    PiTower.Round8PureGmTrdegTwo.transcendental_complex_of_real hθ
  let x : Fin 13 → ℂ := fun i => (1 : ℂ) * (θ : ℂ) ^ ((i.1 : ℤ) + 0)
  let y : Fin 12 → ℂ := fun j => (Real.log (r : ℝ) : ℂ) * (θ : ℂ) ^ ((j.1 : ℤ) + 0)
  have hx : LinearIndependent ℚ x :=
    linearIndependent_mul_zpow_of_transcendental hθC one_ne_zero (inj_natCast_shift' 0)
  have hlogr_ne : (Real.log (r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (log_rat_ne_zero' hr_pos hr_ne)
  have hy : LinearIndependent ℚ y :=
    linearIndependent_mul_zpow_of_transcendental hθC hlogr_ne (inj_natCast_shift' 0)
  refine three_le_trdeg_pure_gm_13_12_of_measure LR hlogr htr2
    (effective_log_rat_transcendence_measure_exp r hr_pos hr_ne) hx hy fun i j => ?_
  let k : ℕ := i.1 + j.1
  have hk23 : k ≤ 23 := by dsimp only [k]; have := i.2; have := j.2; omega
  have hxy : x i * y j = (((θ ^ k * Real.log (r : ℝ) : ℝ) : ℂ)) := by
    dsimp only [x, y, k]
    rw [one_mul, add_zero, add_zero, zpow_natCast, zpow_natCast]
    calc (θ : ℂ) ^ i.1 * ((Real.log (r : ℝ) : ℂ) * (θ : ℂ) ^ j.1)
        = ((θ : ℂ) ^ i.1 * (θ : ℂ) ^ j.1) * (Real.log (r : ℝ) : ℂ) := by ring
      _ = (θ : ℂ) ^ (i.1 + j.1) * (Real.log (r : ℝ) : ℂ) := by rw [← pow_add]
      _ = (((θ ^ (i.1 + j.1) * Real.log (r : ℝ) : ℝ) : ℂ)) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  by_cases hk0 : k = 0
  · refine ⟨(r : ℝ), LR.algebraMap_mem r, ?_⟩
    rw [hxy, hk0, pow_zero, one_mul, ← Complex.ofReal_exp, Real.exp_log hr0R]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine ⟨(r : ℝ) ^ (θ ^ k),
      IntermediateField.subset_adjoin ℚ S (Set.mem_union_right _ ⟨k, hk1, hk23, rfl⟩), ?_⟩
    rw [hxy, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hr0R]

end RatLogPigeonholeAndMeasure

/-! ## Part 2: Zero-Threshold `(A_d = 1, A_H = 2, B = 2)` Effective Measures for ALL `a^{√D}`
(`a : ℕ, 2 ≤ a`, `D : ℕ, ¬ IsSquare D`) and Zero-`e`, Zero-`log` `trdeg ≥ 3` Towers -/

section QuadGSPellAndGrid

theorem two_le_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D) : 2 ≤ D := by
  by_contra hlt
  have h01 : D = 0 ∨ D = 1 := by omega
  rcases h01 with rfl | rfl
  · exact hD ⟨0, rfl⟩
  · exact hD ⟨1, rfl⟩

private lemma nat_sq_ne_mul_sq_of_not_isSquare {D : ℕ} (hD : ¬ IsSquare D)
    {u v : ℕ} (huv : u ≠ 0 ∨ v ≠ 0) : u ^ 2 ≠ D * v ^ 2 := by
  intro heq
  let g : ℕ := Nat.gcd u v
  have hg_pos : 0 < g := by
    rcases huv with hu | hv
    · exact Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero hu)
    · exact Nat.gcd_pos_of_pos_right u (Nat.pos_of_ne_zero hv)
  let u' : ℕ := u / g
  let v' : ℕ := v / g
  have hcop : Nat.Coprime u' v' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_eq : g * u' = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hv_eq : g * v' = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hmul : g ^ 2 * u' ^ 2 = g ^ 2 * (D * v' ^ 2) := by
    calc g ^ 2 * u' ^ 2 = (g * u') ^ 2 := (mul_pow g u' 2).symm
      _ = u ^ 2 := by rw [hu_eq]
      _ = D * v ^ 2 := heq
      _ = D * (g * v') ^ 2 := by rw [hv_eq]
      _ = g ^ 2 * (D * v' ^ 2) := by rw [mul_pow]; ring
  have hred : u' ^ 2 = D * v' ^ 2 :=
    Nat.mul_left_cancel (pow_pos hg_pos 2) hmul
  have hdvd : v' ^ 2 ∣ u' ^ 2 := ⟨D, by rw [hred, mul_comm]⟩
  have hcop_sq : Nat.Coprime (v' ^ 2) (u' ^ 2) := (hcop.symm).pow 2 2
  have hv_dvd1 : v' ^ 2 ∣ 1 := by
    rw [← hcop_sq.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd
  have hv1 : v' = 1 := by
    have hvsq1 : v' ^ 2 = 1 := Nat.dvd_one.mp hv_dvd1
    nlinarith
  rw [hv1, one_pow, mul_one] at hred
  exact hD ⟨u', by simpa [sq] using hred.symm⟩

theorem int_sq_sub_D_mul_sq_ne_zero {D : ℕ} (hD : ¬ IsSquare D) (x y : ℤ)
    (hxy : x ≠ 0 ∨ y ≠ 0) : x ^ 2 - (D : ℤ) * y ^ 2 ≠ 0 := by
  intro h0
  have heqZ : x ^ 2 = (D : ℤ) * y ^ 2 := sub_eq_zero.mp h0
  have heqN : x.natAbs ^ 2 = D * y.natAbs ^ 2 := by
    have hZ : ((x.natAbs ^ 2 : ℕ) : ℤ) = ((D * y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      simpa [sq_abs] using heqZ
    exact Int.ofNat.inj hZ
  have huv : x.natAbs ≠ 0 ∨ y.natAbs ≠ 0 := by
    rcases hxy with hx | hy
    · exact Or.inl (Int.natAbs_ne_zero.mpr hx)
    · exact Or.inr (Int.natAbs_ne_zero.mpr hy)
  exact nat_sq_ne_mul_sq_of_not_isSquare hD huv heqN

theorem one_le_abs_sq_sub_D_mul_sq {D : ℕ} (hD : ¬ IsSquare D) (x y : ℤ)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (1 : ℝ) ≤ |(x : ℝ) ^ 2 - (D : ℝ) * (y : ℝ) ^ 2| := by
  have hne := int_sq_sub_D_mul_sq_ne_zero hD x y hxy
  have h1 : (1 : ℤ) ≤ |x ^ 2 - (D : ℤ) * y ^ 2| := Int.one_le_abs hne
  exact_mod_cast h1

/-- Grid point `r + s * √D` in `ℂ`. -/
noncomputable def gridPt (D r s : ℕ) : ℂ :=
  (r : ℂ) + (s : ℂ) * (Real.sqrt (D : ℝ) : ℂ)

/-- Evaluation grid `gridSet D R = {r + s √D | r, s < R}`. -/
noncomputable def gridSet (D R : ℕ) : Finset ℂ :=
  ((Finset.range R) ×ˢ (Finset.range R)).image (fun p => gridPt D p.1 p.2)

private lemma real_sqrt_nat_le (D : ℕ) : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
  by_cases h0 : D = 0
  · subst h0; simp
  · have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg D, by nlinarith⟩

theorem norm_gridPt_sub_ge {D : ℕ} (hD : ¬ IsSquare D) {r₁ s₁ r₂ s₂ R : ℕ}
    (hR : 1 ≤ R) (hr₁ : r₁ < R) (hs₁ : s₁ < R) (hr₂ : r₂ < R) (hs₂ : s₂ < R)
    (hne : (r₁, s₁) ≠ (r₂, s₂)) :
    (((D + 1) * R : ℕ) : ℝ)⁻¹ ≤ ‖gridPt D r₁ s₁ - gridPt D r₂ s₂‖ := by
  let x : ℤ := (r₁ : ℤ) - (r₂ : ℤ)
  let y : ℤ := (s₁ : ℤ) - (s₂ : ℤ)
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hne
    ext <;> omega
  have h1_le := one_le_abs_sq_sub_D_mul_sq hD x y hxy
  let dPlus : ℝ := (x : ℝ) + (y : ℝ) * Real.sqrt (D : ℝ)
  let dMinus : ℝ := (x : ℝ) - (y : ℝ) * Real.sqrt (D : ℝ)
  have hprod : dPlus * dMinus = (x : ℝ) ^ 2 - (D : ℝ) * (y : ℝ) ^ 2 := by
    have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
    dsimp only [dPlus, dMinus]
    linear_combination -(y : ℝ) ^ 2 * hsq
  have hnorm_eq : ‖gridPt D r₁ s₁ - gridPt D r₂ s₂‖ = |dPlus| := by
    have heq : gridPt D r₁ s₁ - gridPt D r₂ s₂ = ((dPlus : ℝ) : ℂ) := by
      dsimp only [gridPt, dPlus, x, y]
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hd_minus_bd : |dMinus| ≤ (((D + 1) * R : ℕ) : ℝ) := by
    have hx_le : |(x : ℝ)| ≤ (R : ℝ) := by
      have : x.natAbs ≤ R := by dsimp only [x]; omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
    have hy_le : |(y : ℝ)| ≤ (R : ℝ) := by
      have : y.natAbs ≤ R := by dsimp only [y]; omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast this
    have hsqrt_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) := real_sqrt_nat_le D
    calc |dMinus| = |(x : ℝ) - (y : ℝ) * Real.sqrt (D : ℝ)| := rfl
      _ ≤ |(x : ℝ)| + |(y : ℝ) * Real.sqrt (D : ℝ)| := abs_sub _ _
      _ = |(x : ℝ)| + |(y : ℝ)| * Real.sqrt (D : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ (R : ℝ) + (R : ℝ) * (D : ℝ) := by gcongr
      _ = (((D + 1) * R : ℕ) : ℝ) := by push_cast; ring
  have hden_pos : (0 : ℝ) < (((D + 1) * R : ℕ) : ℝ) := by
    have : 1 ≤ (D + 1) * R := Nat.mul_pos (Nat.succ_pos D) hR
    exact_mod_cast this
  rw [hnorm_eq, inv_eq_one_div, div_le_iff₀ hden_pos]
  calc (1 : ℝ) ≤ |(x : ℝ) ^ 2 - (D : ℝ) * (y : ℝ) ^ 2| := h1_le
    _ = |dPlus * dMinus| := by rw [hprod]
    _ = |dPlus| * |dMinus| := abs_mul _ _
    _ ≤ |dPlus| * (((D + 1) * R : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hd_minus_bd (abs_nonneg _)

theorem gridPt_injective {D : ℕ} (hD : ¬ IsSquare D) :
    Function.Injective (fun p : ℕ × ℕ => gridPt D p.1 p.2) := by
  intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  dsimp only at h
  by_contra hne
  let R : ℕ := max (max r₁ s₁) (max r₂ s₂) + 1
  have hge := norm_gridPt_sub_ge hD (by omega : 1 ≤ R) (by omega) (by omega) (by omega) (by omega) hne
  rw [h, sub_self, norm_zero] at hge
  have hpos : (0 : ℝ) < (((D + 1) * R : ℕ) : ℝ)⁻¹ := by
    have : 1 ≤ (D + 1) * R := Nat.mul_pos (Nat.succ_pos D) (by omega)
    positivity
  linarith

theorem gridSet_card {D : ℕ} (hD : ¬ IsSquare D) (R : ℕ) : (gridSet D R).card = R ^ 2 := by
  unfold gridSet
  rw [Finset.card_image_of_injective _ (gridPt_injective hD), Finset.card_product,
    Finset.card_range, ← sq]

theorem gridSet_nonempty {D R : ℕ} (hR : 1 ≤ R) : (gridSet D R).Nonempty := by
  refine ⟨gridPt D 0 0, Finset.mem_image.mpr ⟨(0, 0), ?_, rfl⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hR, Finset.mem_range.mpr hR⟩

theorem norm_gridPt_le {D r s R : ℕ} (hr : r ≤ R) (hs : s ≤ R) :
    ‖gridPt D r s‖ ≤ (((D + 1) * R : ℕ) : ℝ) := by
  unfold gridPt
  have hsqrt : Real.sqrt (D : ℝ) ≤ (D : ℝ) := real_sqrt_nat_le D
  calc ‖(r : ℂ) + (s : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖
      ≤ ‖(r : ℂ)‖ + ‖(s : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = (r : ℝ) + (s : ℝ) * Real.sqrt (D : ℝ) := by
        rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (R : ℝ) + (R : ℝ) * (D : ℝ) := by
        have hr' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr
        have hs' : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs
        gcongr
    _ = (((D + 1) * R : ℕ) : ℝ) := by push_cast; ring

theorem gridSet_sep {D R : ℕ} (hD : ¬ IsSquare D) (hR : 1 ≤ R) :
    ∀ a ∈ gridSet D R, ∀ b ∈ gridSet D R, a ≠ b →
      (((D + 1) * R : ℕ) : ℝ)⁻¹ ≤ ‖a - b‖ := by
  intro a ha b hb hab
  obtain ⟨⟨r₁, s₁⟩, hmem₁, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨r₂, s₂⟩, hmem₂, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem₁ hmem₂
  exact norm_gridPt_sub_ge hD hR hmem₁.1 hmem₁.2 hmem₂.1 hmem₂.2 fun h => hab (by rw [h])

/-- Exact recurrence for `(k + l * √D) ^ t = u + v * √D`. -/
def sqrtDPow (D : ℕ) (k l : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | t + 1 =>
    let p := sqrtDPow D k l t
    (k * p.1 + (D : ℤ) * l * p.2, k * p.2 + l * p.1)

theorem sqrtDPow_spec_complex (D : ℕ) (k l : ℤ) (t : ℕ) :
    ((sqrtDPow D k l t).1 : ℂ) + ((sqrtDPow D k l t).2 : ℂ) * (Real.sqrt (D : ℝ) : ℂ) =
      ((k : ℂ) + (l : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) ^ t := by
  induction t with
  | zero => simp [sqrtDPow]
  | succ t ih =>
    simp only [sqrtDPow, pow_succ, ← ih]
    have hsq : (Real.sqrt (D : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
      have hR : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
      exact_mod_cast hR
    push_cast
    linear_combination -((l : ℂ) * ((sqrtDPow D k l t).2 : ℂ)) * hsq

theorem sqrtDPow_natAbs_le {D : ℕ} (hD1 : 1 ≤ D) {k l K L : ℕ} (hk : k ≤ K) (hl : l ≤ L) (t : ℕ) :
    (sqrtDPow D (k : ℤ) (l : ℤ) t).1.natAbs ≤ (K + D * L) ^ t ∧
    (sqrtDPow D (k : ℤ) (l : ℤ) t).2.natAbs ≤ (K + D * L) ^ t := by
  induction t with
  | zero => simp [sqrtDPow]
  | succ t ih =>
    simp only [sqrtDPow]
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · calc (k * (sqrtDPow D k l t).1 + (D : ℤ) * l * (sqrtDPow D k l t).2).natAbs
          ≤ (k * (sqrtDPow D k l t).1).natAbs + ((D : ℤ) * l * (sqrtDPow D k l t).2).natAbs :=
            Int.natAbs_add_le _ _
        _ = k * (sqrtDPow D k l t).1.natAbs + D * l * (sqrtDPow D k l t).2.natAbs := by
            simp only [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ K * (K + D * L) ^ t + D * L * (K + D * L) ^ t := by gcongr
        _ = (K + D * L) ^ (t + 1) := by rw [pow_succ']; ring
    · calc (k * (sqrtDPow D k l t).2 + l * (sqrtDPow D k l t).1).natAbs
          ≤ (k * (sqrtDPow D k l t).2).natAbs + (l * (sqrtDPow D k l t).1).natAbs :=
            Int.natAbs_add_le _ _
        _ = k * (sqrtDPow D k l t).2.natAbs + l * (sqrtDPow D k l t).1.natAbs := by
            simp only [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ K * (K + D * L) ^ t + (D * L) * (K + D * L) ^ t := by
            have hlDL : l ≤ D * L := hl.trans (Nat.le_mul_of_pos_left L hD1)
            gcongr
        _ = (K + D * L) ^ (t + 1) := by rw [pow_succ']; ring

/-- Exponential auxiliary function `F(z) = ∑_{k, l} P_{k, l}(α) * a^{(k + l √D) z}`. -/
noncomputable def auxFnQuad (a D : ℕ) {K L d : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (α : ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin K, ∑ l : Fin L,
    Polynomial.aeval α (coeffPolyZ c k l) *
      Complex.exp (((k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
        (Real.log (a : ℝ) : ℂ) * z)

theorem differentiable_auxFnQuad (a D : ℕ) {K L d : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (α : ℂ) :
    Differentiable ℂ (auxFnQuad a D c α) := by
  unfold auxFnQuad
  refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ => ?_
  exact ((differentiable_id.const_mul _).cexp).const_mul _

/-- `ℤ`-part polynomial `U_{r,s,t}(X) ∈ ℤ[X]` in `F^{(t)}(r + s √D) = (log a)^t (U(α) + √D V(α))`. -/
def derivPolyU (a D : ℕ) {K L d : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (r s t : ℕ) : Polynomial ℤ :=
  ∑ k : Fin K, ∑ l : Fin L,
    C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 * (a : ℤ) ^ (k.1 * r + D * l.1 * s)) *
      coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r)

/-- `√D`-part polynomial `V_{r,s,t}(X) ∈ ℤ[X]` in `F^{(t)}(r + s √D) = (log a)^t (U(α) + √D V(α))`. -/
def derivPolyV (a D : ℕ) {K L d : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (r s t : ℕ) : Polynomial ℤ :=
  ∑ k : Fin K, ∑ l : Fin L,
    C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 * (a : ℤ) ^ (k.1 * r + D * l.1 * s)) *
      coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r)

theorem derivPolyU_sub (a D : ℕ) {K L d : ℕ}
    (c₁ c₂ : Fin K × Fin L × Fin d → ℤ) (r s t : ℕ) :
    derivPolyU a D (fun p => c₁ p - c₂ p) r s t =
      derivPolyU a D c₁ r s t - derivPolyU a D c₂ r s t := by
  unfold derivPolyU
  simp_rw [coeffPolyZ_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem derivPolyV_sub (a D : ℕ) {K L d : ℕ}
    (c₁ c₂ : Fin K × Fin L × Fin d → ℤ) (r s t : ℕ) :
    derivPolyV a D (fun p => c₁ p - c₂ p) r s t =
      derivPolyV a D c₁ r s t - derivPolyV a D c₂ r s t := by
  unfold derivPolyV
  simp_rw [coeffPolyZ_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem natDegree_derivPolyU_le (a D : ℕ) {K L d R : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) {r s : ℕ} (hr : r ≤ R) (hs : s ≤ R) (t : ℕ) :
    (derivPolyU a D c r s t).natDegree ≤ K * R + L * R + d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have hleft : (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 *
        (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * coeffPolyZ c k l).natDegree ≤ d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact natDegree_coeffPolyZ_le c k l
  have hright : (X ^ (k.1 * s + l.1 * r) : ℤ[X]).natDegree ≤ K * R + L * R := by
    refine (Polynomial.natDegree_X_pow_le _).trans ?_
    have hk : k.1 ≤ K := k.2.le
    have hl : l.1 ≤ L := l.2.le
    gcongr
  omega

theorem natDegree_derivPolyV_le (a D : ℕ) {K L d R : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) {r s : ℕ} (hr : r ≤ R) (hs : s ≤ R) (t : ℕ) :
    (derivPolyV a D c r s t).natDegree ≤ K * R + L * R + d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have hleft : (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 *
        (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * coeffPolyZ c k l).natDegree ≤ d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact natDegree_coeffPolyZ_le c k l
  have hright : (X ^ (k.1 * s + l.1 * r) : ℤ[X]).natDegree ≤ K * R + L * R := by
    refine (Polynomial.natDegree_X_pow_le _).trans ?_
    have hk : k.1 ≤ K := k.2.le
    have hl : l.1 ≤ L := l.2.le
    gcongr
  omega

theorem polyLen_derivPolyU_le {a D : ℕ} (ha : 1 ≤ a) (hD1 : 1 ≤ D)
    {K L d R T Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {r s t : ℕ} (hr : r ≤ R) (hs : s ≤ R) (ht : t ≤ T) :
    polyLen (derivPolyU a D c r s t) ≤
      K * L * d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by
  unfold derivPolyU
  refine (polyLen_sum_le _ _).trans ?_
  have hterm : ∀ (k : Fin K) (l : Fin L),
      polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 *
          (a : ℤ) ^ (k.1 * r + D * l.1 * s)) *
        coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r)) ≤
      d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by
    intro k l
    refine (polyLen_mul_le _ _).trans ?_
    have hX1 : polyLen (X ^ (k.1 * s + l.1 * r) : ℤ[X]) ≤ 1 := by
      have h : polyLen (C (1 : ℤ) * X ^ (k.1 * s + l.1 * r)) = (1 : ℤ).natAbs :=
        polyLen_C_mul_X_pow 1 _
      simpa using h.le
    have hmul : polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 *
          (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * coeffPolyZ c k l) ≤
        ((K + D * L) ^ T * a ^ (K * R + D * L * R)) * (d * Hc) := by
      refine (polyLen_mul_le _ _).trans ?_
      have hC_le : polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 *
            (a : ℤ) ^ (k.1 * r + D * l.1 * s))) ≤
          (K + D * L) ^ T * a ^ (K * R + D * L * R) := by
        have hpow_C : polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 *
            (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * X ^ 0) = _ :=
          polyLen_C_mul_X_pow _ 0
        simp only [pow_zero, mul_one] at hpow_C
        rw [hpow_C, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hsqrt := (sqrtDPow_natAbs_le hD1 k.2.le l.2.le t).1
        have hKL1 : 1 ≤ K + D * L := by
          have hk1 : 1 ≤ K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
          omega
        have hsqrt_T : (sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1.natAbs ≤ (K + D * L) ^ T :=
          hsqrt.trans (Nat.pow_le_pow_right hKL1 ht)
        have ha_pow : a ^ (k.1 * r + D * l.1 * s) ≤ a ^ (K * R + D * L * R) := by
          refine Nat.pow_le_pow_right ha ?_
          have hk_le : k.1 ≤ K := k.2.le
          have hl_le : l.1 ≤ L := l.2.le
          gcongr
        exact Nat.mul_le_mul hsqrt_T ha_pow
      exact Nat.mul_le_mul hC_le (polyLen_coeffPolyZ_le c hc k l)
    calc polyLen (C _ * coeffPolyZ c k l) * polyLen (X ^ (k.1 * s + l.1 * r) : ℤ[X])
        ≤ polyLen (C _ * coeffPolyZ c k l) * 1 := Nat.mul_le_mul_left _ hX1
      _ = polyLen (C _ * coeffPolyZ c k l) := mul_one _
      _ ≤ ((K + D * L) ^ T * a ^ (K * R + D * L * R)) * (d * Hc) := hmul
      _ = d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by ring
  calc ∑ k : Fin K, polyLen (∑ l : Fin L, _)
      ≤ ∑ k : Fin K, ∑ l : Fin L, polyLen (C _ * coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r)) :=
        Finset.sum_le_sum fun k _ => polyLen_sum_le _ _
    _ ≤ ∑ _k : Fin K, ∑ _l : Fin L, (d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
    _ = K * L * d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by
        simp [Finset.sum_const]; ring

theorem polyLen_derivPolyV_le {a D : ℕ} (ha : 1 ≤ a) (hD1 : 1 ≤ D)
    {K L d R T Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {r s t : ℕ} (hr : r ≤ R) (hs : s ≤ R) (ht : t ≤ T) :
    polyLen (derivPolyV a D c r s t) ≤
      K * L * d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by
  unfold derivPolyV
  refine (polyLen_sum_le _ _).trans ?_
  have hterm : ∀ (k : Fin K) (l : Fin L),
      polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 *
          (a : ℤ) ^ (k.1 * r + D * l.1 * s)) *
        coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r)) ≤
      d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by
    intro k l
    refine (polyLen_mul_le _ _).trans ?_
    have hX1 : polyLen (X ^ (k.1 * s + l.1 * r) : ℤ[X]) ≤ 1 := by
      have h : polyLen (C (1 : ℤ) * X ^ (k.1 * s + l.1 * r)) = (1 : ℤ).natAbs :=
        polyLen_C_mul_X_pow 1 _
      simpa using h.le
    have hmul : polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 *
          (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * coeffPolyZ c k l) ≤
        ((K + D * L) ^ T * a ^ (K * R + D * L * R)) * (d * Hc) := by
      refine (polyLen_mul_le _ _).trans ?_
      have hC_le : polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 *
            (a : ℤ) ^ (k.1 * r + D * l.1 * s))) ≤
          (K + D * L) ^ T * a ^ (K * R + D * L * R) := by
        have hpow_C : polyLen (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 *
            (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * X ^ 0) = _ :=
          polyLen_C_mul_X_pow _ 0
        simp only [pow_zero, mul_one] at hpow_C
        rw [hpow_C, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hsqrt := (sqrtDPow_natAbs_le hD1 k.2.le l.2.le t).2
        have hKL1 : 1 ≤ K + D * L := by
          have hk1 : 1 ≤ K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
          omega
        have hsqrt_T : (sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2.natAbs ≤ (K + D * L) ^ T :=
          hsqrt.trans (Nat.pow_le_pow_right hKL1 ht)
        have ha_pow : a ^ (k.1 * r + D * l.1 * s) ≤ a ^ (K * R + D * L * R) := by
          refine Nat.pow_le_pow_right ha ?_
          have hk_le : k.1 ≤ K := k.2.le
          have hl_le : l.1 ≤ L := l.2.le
          gcongr
        exact Nat.mul_le_mul hsqrt_T ha_pow
      exact Nat.mul_le_mul hC_le (polyLen_coeffPolyZ_le c hc k l)
    calc polyLen (C _ * coeffPolyZ c k l) * polyLen (X ^ (k.1 * s + l.1 * r) : ℤ[X])
        ≤ polyLen (C _ * coeffPolyZ c k l) * 1 := Nat.mul_le_mul_left _ hX1
      _ = polyLen (C _ * coeffPolyZ c k l) := mul_one _
      _ ≤ ((K + D * L) ^ T * a ^ (K * R + D * L * R)) * (d * Hc) := hmul
      _ = d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by ring
  calc ∑ k : Fin K, polyLen (∑ l : Fin L, _)
      ≤ ∑ k : Fin K, ∑ l : Fin L, polyLen (C _ * coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r)) :=
        Finset.sum_le_sum fun k _ => polyLen_sum_le _ _
    _ ≤ ∑ _k : Fin K, ∑ _l : Fin L, (d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
    _ = K * L * d * (K + D * L) ^ T * a ^ (K * R + D * L * R) * Hc := by
        simp [Finset.sum_const]; ring

/-- Exact derivative evaluation of `auxFnQuad` at `gridPt D r s = r + s √D`. -/
theorem iteratedDeriv_auxFnQuad_gridPt {a D : ℕ} (ha : 2 ≤ a) {K L d : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (r s t : ℕ) :
    let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
    iteratedDeriv t (auxFnQuad a D c α₀) (gridPt D r s) =
      (Real.log (a : ℝ) : ℂ) ^ t *
        (Polynomial.aeval α₀ (derivPolyU a D c r s t) +
          (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ (derivPolyV a D c r s t)) := by
  intro α₀
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  let ω : Fin K → Fin L → ℂ := fun k l =>
    ((k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) * (Real.log (a : ℝ) : ℂ)
  have hsmooth : ∀ (k : Fin K) (l : Fin L),
      ContDiffAt ℂ t (fun z => Polynomial.aeval α₀ (coeffPolyZ c k l) * Complex.exp (ω k l * z))
        (gridPt D r s) := by
    intro k l
    exact contDiffAt_const.mul
      ((((analyticAt_const (v := ω k l)).mul analyticAt_id).cexp).contDiffAt.of_le le_top)
  have houter : ∀ k : Fin K,
      ContDiffAt ℂ t (fun z => ∑ l : Fin L, Polynomial.aeval α₀ (coeffPolyZ c k l) *
        Complex.exp (ω k l * z)) (gridPt D r s) := fun k =>
    ContDiffAt.sum fun l _ => hsmooth k l
  change iteratedDeriv t (fun z => ∑ k : Fin K, ∑ l : Fin L,
    Polynomial.aeval α₀ (coeffPolyZ c k l) * Complex.exp (ω k l * z)) (gridPt D r s) = _
  rw [iteratedDeriv_fun_sum (fun k _ => houter k)]
  have hsum_k :
      (∑ k : Fin K, iteratedDeriv t (fun z => ∑ l : Fin L,
        Polynomial.aeval α₀ (coeffPolyZ c k l) * Complex.exp (ω k l * z)) (gridPt D r s)) =
      ∑ k : Fin K, ∑ l : Fin L,
        Polynomial.aeval α₀ (coeffPolyZ c k l) *
          ((ω k l) ^ t * Complex.exp (ω k l * gridPt D r s)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_fun_sum (fun l _ => hsmooth k l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsm : ContDiffAt ℂ t (fun z => Complex.exp (ω k l * z)) (gridPt D r s) :=
      (((analyticAt_const (v := ω k l)).mul analyticAt_id).cexp).contDiffAt.of_le le_top
    rw [iteratedDeriv_const_mul _ hsm]
    congr 1
    rw [iteratedDeriv_cexp_const_mul t (ω k l)]
  rw [hsum_k]
  have hterm : ∀ (k : Fin K) (l : Fin L),
      Polynomial.aeval α₀ (coeffPolyZ c k l) *
          ((ω k l) ^ t * Complex.exp (ω k l * gridPt D r s)) =
        (Real.log (a : ℝ) : ℂ) ^ t *
          ((Polynomial.aeval α₀ (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 *
              (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r))) +
            (Real.sqrt (D : ℝ) : ℂ) *
              Polynomial.aeval α₀ (C ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 *
                (a : ℤ) ^ (k.1 * r + D * l.1 * s)) * coeffPolyZ c k l * X ^ (k.1 * s + l.1 * r))) := by
    intro k l
    have hsqrt_sq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg D)
    have hω_pow : (ω k l) ^ t =
        (Real.log (a : ℝ) : ℂ) ^ t *
          (((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).1 : ℂ) +
            ((sqrtDPow D (k.1 : ℤ) (l.1 : ℤ) t).2 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) := by
      have hsp := sqrtDPow_spec_complex D (k.1 : ℤ) (l.1 : ℤ) t
      simp only [Int.cast_natCast] at hsp
      dsimp only [ω]
      rw [mul_pow, ← hsp, mul_comm]
    have hexp_val : Complex.exp (ω k l * gridPt D r s) =
        ((a : ℂ) ^ (k.1 * r + D * l.1 * s)) * α₀ ^ (k.1 * s + l.1 * r) := by
      have harg : ω k l * gridPt D r s =
          ((((k.1 * r + D * l.1 * s : ℕ) : ℝ) * Real.log (a : ℝ) +
            ((k.1 * s + l.1 * r : ℕ) : ℝ) * (Real.sqrt (D : ℝ) * Real.log (a : ℝ)) : ℝ) : ℂ) := by
        have hsqrt_sqC : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
          exact_mod_cast hsqrt_sq
        dsimp only [ω, gridPt]
        simp only [Nat.cast_add, Nat.cast_mul, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_natCast]
        linear_combination (l.1 : ℂ) * (s : ℂ) * (Real.log (a : ℝ) : ℂ) * hsqrt_sqC
      rw [harg, ← Complex.ofReal_exp, Real.exp_add, Complex.ofReal_mul]
      have h1 : Real.exp (((k.1 * r + D * l.1 * s : ℕ) : ℝ) * Real.log (a : ℝ)) =
          (a : ℝ) ^ (k.1 * r + D * l.1 * s) := by
        rw [Real.exp_nat_mul, Real.exp_log ha0]
      have h2 : Real.exp (((k.1 * s + l.1 * r : ℕ) : ℝ) * (Real.sqrt (D : ℝ) * Real.log (a : ℝ))) =
          ((a : ℝ) ^ Real.sqrt (D : ℝ)) ^ (k.1 * s + l.1 * r) := by
        rw [Real.exp_nat_mul, mul_comm (Real.sqrt (D : ℝ)), ← Real.rpow_def_of_pos ha0]
      rw [h1, h2]
      push_cast [α₀]
      rfl
    rw [hω_pow, hexp_val]
    simp only [map_mul, map_pow, eq_intCast, map_intCast, map_natCast,
      Polynomial.aeval_X]
    ring
  simp_rw [hterm]
  have hfactor : ∀ (f : Fin K → Fin L → ℂ),
      (∑ k : Fin K, ∑ l : Fin L, (Real.log (a : ℝ) : ℂ) ^ t * f k l) =
        (Real.log (a : ℝ) : ℂ) ^ t * ∑ k : Fin K, ∑ l : Fin L, f k l := by
    intro f
    simp only [Finset.mul_sum]
  rw [hfactor]
  congr 1
  unfold derivPolyU derivPolyV
  simp only [map_sum, Finset.sum_add_distrib, Finset.mul_sum]

end QuadGSPellAndGrid

section QuadGSPigeonholeAndMeasure

theorem exists_aux_coeffs_dvd_UV {a D : ℕ} (ha : 1 ≤ a) (hD1 : 1 ≤ D)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree)
    {K L R₀ T q_deg : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hR₀ : 1 ≤ R₀) (hT : 1 ≤ T)
    (hKL : K * L = 6 * R₀ ^ 2 * T)
    (hNq : K * R₀ + L * R₀ + Q.natDegree ≤ Q.natDegree * q_deg) :
    let d : ℕ := Q.natDegree
    let M_coeff : ℕ := K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)
    let M_Q : ℕ := ((d + 1) * polyNorm Q) ^ q_deg
    let C₀ : ℕ := 4 * M_coeff * M_Q + 1
    let Hc : ℕ := C₀ ^ 2
    ∃ c : Fin K × Fin L × Fin d → ℤ,
      (∃ p, c p ≠ 0) ∧ (∀ p, (c p).natAbs ≤ Hc) ∧
      ∀ r < R₀, ∀ s < R₀, ∀ t < T,
        Q ∣ derivPolyU a D c r s t ∧ Q ∣ derivPolyV a D c r s t := by
  classical
  intro d M_coeff M_Q C₀ Hc
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hH1 : 1 ≤ polyNorm Q := one_le_polyNorm_of_ne_zero hQ_ne
  have hMcoeff1 : 1 ≤ M_coeff := by
    dsimp only [M_coeff]
    have hKL1 : 1 ≤ K + D * L := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK hL) hQ_deg)
      (Nat.pow_pos hKL1)) (Nat.pow_pos ha)
  have hMQ1 : 1 ≤ M_Q := by
    dsimp only [M_Q]
    exact Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) hH1)
  have hC₀_pos : 1 ≤ C₀ := by dsimp only [C₀]; omega
  have hHc1 : 1 ≤ Hc := by dsimp only [Hc]; exact Nat.pow_pos hC₀_pos
  let N₀ : ℕ := C₀ * Hc
  have hN₀1 : 1 ≤ N₀ := Nat.mul_pos hC₀_pos hHc1
  let D₀ : ℕ := d * q_deg
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQC_deg : QC.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
  have hQC_splits : QC.Splits := IsAlgClosed.splits QC
  have hroots_card : QC.roots.card = d := by
    rw [← hQC_deg, hQC_splits.natDegree_eq_card_roots]
  let r_vec : Fin d → ℂ := fun i =>
    QC.roots.toList.get ⟨i.1, by simp [Multiset.length_toList, hroots_card, i.2]⟩
  have hr_vec_mem : ∀ z ∈ QC.roots, ∃ i : Fin d, r_vec i = z := by
    intro z hz
    have hz_list : z ∈ QC.roots.toList := Multiset.mem_toList.mpr hz
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hz_list
    have hi : idx.1 < d := by simpa [Multiset.length_toList, hroots_card] using idx.2
    exact ⟨⟨idx.1, hi⟩, hidx_eq⟩
  let w : Fin d → ℝ := fun i => (max 1 ‖r_vec i‖) ^ D₀
  have hw1 : ∀ i : Fin d, 1 ≤ w i := fun i => one_le_pow₀ (le_max_left 1 _)
  have hw_pos : ∀ i : Fin d, 0 < w i := fun i => lt_of_lt_of_le one_pos (hw1 i)
  let M : ℝ := (M_coeff * Hc : ℕ)
  have hM_pos : 0 < M := by
    have : 1 ≤ M_coeff * Hc := Nat.mul_pos hMcoeff1 hHc1
    dsimp only [M]
    exact_mod_cast this
  let u_val : (Fin K × Fin L × Fin d → Fin (Hc + 1)) → Fin R₀ × Fin R₀ × Fin T × Fin d → ℂ :=
    fun f ⟨r, s, t, i⟩ =>
      Polynomial.aeval (r_vec i) (derivPolyU a D (fun p => ((f p : ℕ) : ℤ)) r.1 s.1 t.1) /
        (w i : ℂ)
  let v_val : (Fin K × Fin L × Fin d → Fin (Hc + 1)) → Fin R₀ × Fin R₀ × Fin T × Fin d → ℂ :=
    fun f ⟨r, s, t, i⟩ =>
      Polynomial.aeval (r_vec i) (derivPolyV a D (fun p => ((f p : ℕ) : ℤ)) r.1 s.1 t.1) /
        (w i : ℂ)
  have hu_bound : ∀ f r s t i, ‖u_val f (r, s, t, i)‖ ≤ M := by
    intro f r s t i
    dsimp only [u_val]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i),
      div_le_iff₀ (hw_pos i)]
    have hc_f : ∀ p, (((f p : ℕ) : ℤ)).natAbs ≤ Hc := fun p => by
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_iff.mp (f p).2
    have hlen := polyLen_derivPolyU_le ha hD1 (fun p => ((f p : ℕ) : ℤ)) hc_f r.2.le s.2.le t.2.le
    have hdeg := (natDegree_derivPolyU_le a D (fun p => ((f p : ℕ) : ℤ)) r.2.le s.2.le t.1).trans hNq
    have heval := norm_aeval_le_polyLen (r_vec i)
      (derivPolyU a D (fun p => ((f p : ℕ) : ℤ)) r.1 s.1 t.1)
      (le_max_left 1 ‖r_vec i‖) (le_max_right 1 ‖r_vec i‖) hdeg
    refine heval.trans ?_
    have hcast : ((polyLen (derivPolyU a D (fun p => ((f p : ℕ) : ℤ)) r.1 s.1 t.1) : ℕ) : ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right hcast (hw_pos i).le
  have hv_bound : ∀ f r s t i, ‖v_val f (r, s, t, i)‖ ≤ M := by
    intro f r s t i
    dsimp only [v_val]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i),
      div_le_iff₀ (hw_pos i)]
    have hc_f : ∀ p, (((f p : ℕ) : ℤ)).natAbs ≤ Hc := fun p => by
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_iff.mp (f p).2
    have hlen := polyLen_derivPolyV_le ha hD1 (fun p => ((f p : ℕ) : ℤ)) hc_f r.2.le s.2.le t.2.le
    have hdeg := (natDegree_derivPolyV_le a D (fun p => ((f p : ℕ) : ℤ)) r.2.le s.2.le t.1).trans hNq
    have heval := norm_aeval_le_polyLen (r_vec i)
      (derivPolyV a D (fun p => ((f p : ℕ) : ℤ)) r.1 s.1 t.1)
      (le_max_left 1 ‖r_vec i‖) (le_max_right 1 ‖r_vec i‖) hdeg
    refine heval.trans ?_
    have hcast : ((polyLen (derivPolyV a D (fun p => ((f p : ℕ) : ℤ)) r.1 s.1 t.1) : ℕ) : ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right hcast (hw_pos i).le
  let box : (Fin K × Fin L × Fin d → Fin (Hc + 1)) →
      Fin R₀ × Fin R₀ × Fin T × Fin d → Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀ :=
    fun f qp =>
      (⟨min (N₀ - 1) ⌊((u_val f qp).re + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩,
       ⟨min (N₀ - 1) ⌊((u_val f qp).im + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩,
       ⟨min (N₀ - 1) ⌊((v_val f qp).re + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩,
       ⟨min (N₀ - 1) ⌊((v_val f qp).im + M) * (N₀ : ℝ) / (2 * M)⌋₊, by omega⟩)
  have hcard_lt :
      Fintype.card (Fin R₀ × Fin R₀ × Fin T × Fin d → Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) <
      Fintype.card (Fin K × Fin L × Fin d → Fin (Hc + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hlhs : (N₀ * (N₀ * (N₀ * N₀))) ^ (R₀ * (R₀ * (T * d))) = (C₀ ^ 2) ^ (6 * R₀ ^ 2 * T * d) := by
      have hN₀_eq : N₀ * (N₀ * (N₀ * N₀)) = (C₀ ^ 2) ^ 6 := by dsimp only [N₀, Hc]; ring
      rw [hN₀_eq, ← pow_mul]
      congr 1
      ring
    have hrhs : (Hc + 1) ^ (K * (L * d)) = (C₀ ^ 2 + 1) ^ (6 * R₀ ^ 2 * T * d) := by
      congr 1
      rw [← mul_assoc, hKL]
    rw [hlhs, hrhs]
    have hexp_pos : 0 < 6 * R₀ ^ 2 * T * d :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR₀ 2)) hT) hQ_deg
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) hexp_pos.ne'
  obtain ⟨f₁, f₂, hne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  let c : Fin K × Fin L × Fin d → ℤ := fun p => ((f₁ p : ℕ) : ℤ) - ((f₂ p : ℕ) : ℤ)
  refine ⟨c, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    refine ⟨p, ?_⟩
    have : (f₁ p : ℕ) ≠ (f₂ p : ℕ) := Fin.val_ne_of_ne hp
    dsimp only [c]
    omega
  · intro p
    have h1 := (f₁ p).isLt
    have h2 := (f₂ p).isLt
    dsimp only [c]
    omega
  · intro r hr s hs t ht
    have hmQ_le : (polyMahlerInt Q) ^ q_deg ≤ (M_Q : ℝ) := by
      have h1 : polyMahlerInt Q ≤ Real.sqrt ((d : ℝ) + 1) * polySupNormInt Q := by
        have h := (Q.map (Int.castRingHom ℂ)).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
        rwa [hQC_deg] at h
      have hsq : Real.sqrt ((d : ℝ) + 1) ≤ (d : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
          (by norm_num)⟩
      have hsup : polySupNormInt Q = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
      have hm_le : polyMahlerInt Q ≤ (((d + 1) * polyNorm Q : ℕ) : ℝ) := by
        calc polyMahlerInt Q ≤ Real.sqrt ((d : ℝ) + 1) * polySupNormInt Q := h1
          _ ≤ ((d : ℝ) + 1) * (polyNorm Q : ℝ) := by
              rw [hsup]
              exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
          _ = (((d + 1) * polyNorm Q : ℕ) : ℝ) := by push_cast; ring
      exact (pow_le_pow_left₀ (polyMahlerInt_pos_of_ne_zero hQ_ne).le hm_le q_deg).trans_eq
        (by dsimp only [M_Q]; push_cast; rfl)
    have h4M_lt : 4 * M / (N₀ : ℝ) < ((polyMahlerInt Q) ^ q_deg)⁻¹ := by
      have hmQ_pow_pos : 0 < (polyMahlerInt Q) ^ q_deg := pow_pos (polyMahlerInt_pos_of_ne_zero hQ_ne) q_deg
      rw [← one_div, lt_div_iff₀ hmQ_pow_pos]
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
      rw [div_mul_eq_mul_div, div_lt_one hN₀_pos]
      have hnat_lt : 4 * (M_coeff * Hc) * M_Q < C₀ * Hc := by
        dsimp only [C₀]
        calc 4 * (M_coeff * Hc) * M_Q = (4 * M_coeff * M_Q) * Hc := by ring
          _ < (4 * M_coeff * M_Q + 1) * Hc := by nlinarith [hHc1]
      calc 4 * M * (polyMahlerInt Q) ^ q_deg
          ≤ 4 * M * (M_Q : ℝ) := mul_le_mul_of_nonneg_left hmQ_le (by positivity)
        _ = ((4 * (M_coeff * Hc) * M_Q : ℕ) : ℝ) := by dsimp only [M]; push_cast; ring
        _ < (N₀ : ℝ) := by exact_mod_cast hnat_lt
    constructor
    · refine dvd_of_eval_roots_small hQ_prim hQ_irr hQ_deg
        ((natDegree_derivPolyU_le a D c hr.le hs.le t).trans hNq) rfl fun z hz => ?_
      obtain ⟨i, rfl⟩ := hr_vec_mem z hz
      have hq_eq := congrFun hbox_eq (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)
      have hre_cell :
          min (N₀ - 1) ⌊((u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
          min (N₀ - 1) ⌊((u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ :=
        congrArg (fun p => p.1.1) hq_eq
      have him_cell :
          min (N₀ - 1) ⌊((u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
          min (N₀ - 1) ⌊((u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ :=
        congrArg (fun p => p.2.1.1) hq_eq
      have hre_diff := cellIndex_eq_imp_abs_sub_le' hM_pos hN₀1
        ((Complex.abs_re_le_norm _).trans (hu_bound f₁ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i))
        ((Complex.abs_re_le_norm _).trans (hu_bound f₂ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i)) hre_cell
      have him_diff := cellIndex_eq_imp_abs_sub_le' hM_pos hN₀1
        ((Complex.abs_im_le_norm _).trans (hu_bound f₁ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i))
        ((Complex.abs_im_le_norm _).trans (hu_bound f₂ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i)) him_cell
      have hsub_z :
          Polynomial.aeval (r_vec i) (derivPolyU a D c r s t) / (w i : ℂ) =
          u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) := by
        dsimp only [u_val, c]
        rw [derivPolyU_sub, map_sub, sub_div]
      have hnorm_z : ‖Polynomial.aeval (r_vec i) (derivPolyU a D c r s t)‖ / w i ≤ 4 * M / (N₀ : ℝ) := by
        have h1 : ‖Polynomial.aeval (r_vec i) (derivPolyU a D c r s t)‖ / w i =
            ‖u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)‖ := by
          rw [← hsub_z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i)]
        rw [h1]
        calc ‖u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)‖
            ≤ |(u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
              |(u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |(u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re - (u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
              |(u_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im - (u_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im| := by
              simp
          _ ≤ 2 * M / (N₀ : ℝ) + 2 * M / (N₀ : ℝ) := add_le_add hre_diff him_diff
          _ = 4 * M / (N₀ : ℝ) := by ring
      exact (div_lt_iff₀ (hw_pos i)).mp (lt_of_le_of_lt hnorm_z h4M_lt)
    · refine dvd_of_eval_roots_small hQ_prim hQ_irr hQ_deg
        ((natDegree_derivPolyV_le a D c hr.le hs.le t).trans hNq) rfl fun z hz => ?_
      obtain ⟨i, rfl⟩ := hr_vec_mem z hz
      have hq_eq := congrFun hbox_eq (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)
      have hre_cell :
          min (N₀ - 1) ⌊((v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
          min (N₀ - 1) ⌊((v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re + M) * (N₀ : ℝ) / (2 * M)⌋₊ :=
        congrArg (fun p => p.2.2.1.1) hq_eq
      have him_cell :
          min (N₀ - 1) ⌊((v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ =
          min (N₀ - 1) ⌊((v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im + M) * (N₀ : ℝ) / (2 * M)⌋₊ :=
        congrArg (fun p => p.2.2.2.1) hq_eq
      have hre_diff := cellIndex_eq_imp_abs_sub_le' hM_pos hN₀1
        ((Complex.abs_re_le_norm _).trans (hv_bound f₁ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i))
        ((Complex.abs_re_le_norm _).trans (hv_bound f₂ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i)) hre_cell
      have him_diff := cellIndex_eq_imp_abs_sub_le' hM_pos hN₀1
        ((Complex.abs_im_le_norm _).trans (hv_bound f₁ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i))
        ((Complex.abs_im_le_norm _).trans (hv_bound f₂ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ i)) him_cell
      have hsub_z :
          Polynomial.aeval (r_vec i) (derivPolyV a D c r s t) / (w i : ℂ) =
          v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) := by
        dsimp only [v_val, c]
        rw [derivPolyV_sub, map_sub, sub_div]
      have hnorm_z : ‖Polynomial.aeval (r_vec i) (derivPolyV a D c r s t)‖ / w i ≤ 4 * M / (N₀ : ℝ) := by
        have h1 : ‖Polynomial.aeval (r_vec i) (derivPolyV a D c r s t)‖ / w i =
            ‖v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)‖ := by
          rw [← hsub_z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw_pos i)]
        rw [h1]
        calc ‖v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)‖
            ≤ |(v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
              |(v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i) - v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |(v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re - (v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).re| +
              |(v_val f₁ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im - (v_val f₂ (⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩, i)).im| := by
              simp
          _ ≤ 2 * M / (N₀ : ℝ) + 2 * M / (N₀ : ℝ) := add_le_add hre_diff him_diff
          _ = 4 * M / (N₀ : ℝ) := by ring
      exact (div_lt_iff₀ (hw_pos i)).mp (lt_of_le_of_lt hnorm_z h4M_lt)

private lemma diffList_const_mul_exp' (ls : List ℂ) (C₀ ω : ℂ) :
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

private lemma norm_auxFnQuad_le {a D K L d Hc : ℕ}
    (c : Fin K × Fin L × Fin d → ℤ) (hc : ∀ p, (c p).natAbs ≤ Hc)
    {α z : ℂ} {R : ℝ} (_hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖auxFnQuad a D c α z‖ ≤
      ((K * L * d : ℕ) : ℝ) * (Hc : ℝ) * (max 1 ‖α‖) ^ d *
        Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * R) := by
  unfold auxFnQuad
  refine (norm_sum_le _ _).trans ?_
  have h1a : 1 ≤ max (1 : ℝ) (a : ℝ) := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.log (max (1 : ℝ) (a : ℝ)) := Real.log_nonneg h1a
  have hloga_le : |Real.log (a : ℝ)| ≤ Real.log (max (1 : ℝ) (a : ℝ)) := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
      rw [abs_of_nonneg (Real.log_nonneg ha1), max_eq_right ha1]
  have hterm : ∀ (k : Fin K) (l : Fin L),
      ‖Polynomial.aeval α (coeffPolyZ c k l) *
          Complex.exp (((k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
            (Real.log (a : ℝ) : ℂ) * z)‖ ≤
        (d : ℝ) * (Hc : ℝ) * (max 1 ‖α‖) ^ d *
          Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * R) := by
    intro k l
    rw [norm_mul, Complex.norm_exp]
    have hP : ‖Polynomial.aeval α (coeffPolyZ c k l)‖ ≤ (d : ℝ) * (Hc : ℝ) * (max 1 ‖α‖) ^ d := by
      have hev := norm_aeval_le_polyLen α (coeffPolyZ c k l)
        (le_max_left 1 ‖α‖) (le_max_right 1 ‖α‖) (natDegree_coeffPolyZ_le c k l)
      have hlen : (polyLen (coeffPolyZ c k l) : ℝ) ≤ (d : ℝ) * (Hc : ℝ) := by
        exact_mod_cast polyLen_coeffPolyZ_le c hc k l
      exact hev.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
    have hexp : Real.exp ((((k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
        (Real.log (a : ℝ) : ℂ) * z).re) ≤
        Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * R) := by
      refine Real.exp_le_exp.mpr ?_
      have hk_le : (k.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.2.le
      have hl_le : (l.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast l.2.le
      have hsqrt : Real.sqrt (D : ℝ) ≤ (D : ℝ) := real_sqrt_nat_le D
      calc (((k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
            (Real.log (a : ℝ) : ℂ) * z).re
          ≤ ‖((k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
              (Real.log (a : ℝ) : ℂ) * z‖ := Complex.re_le_norm _
        _ = ‖(k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖ *
              ‖(Real.log (a : ℝ) : ℂ)‖ * ‖z‖ := by rw [norm_mul, norm_mul]
        _ ≤ ((k.1 : ℝ) + (l.1 : ℝ) * Real.sqrt (D : ℝ)) * |Real.log (a : ℝ)| * ‖z‖ := by
            have h1 : ‖(k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖ ≤
                (k.1 : ℝ) + (l.1 : ℝ) * Real.sqrt (D : ℝ) := by
              calc ‖(k.1 : ℂ) + (l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖
                  ≤ ‖(k.1 : ℂ)‖ + ‖(l.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖ := norm_add_le _ _
                _ = (k.1 : ℝ) + (l.1 : ℝ) * Real.sqrt (D : ℝ) := by
                    rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
                      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
            have h2 : ‖(Real.log (a : ℝ) : ℂ)‖ = |Real.log (a : ℝ)| := by
              rw [Complex.norm_real, Real.norm_eq_abs]
            rw [h2]
            gcongr
        _ ≤ ((K : ℝ) + (L : ℝ) * (D : ℝ)) * Real.log (max 1 (a : ℝ)) * R := by
            gcongr
        _ = ((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * R := by ring
    exact mul_le_mul hP hexp (Real.exp_pos _).le (by positivity)
  calc ∑ k : Fin K, ‖∑ l : Fin L, _‖
      ≤ ∑ k : Fin K, ∑ l : Fin L, ‖_‖ := Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ ≤ ∑ _k : Fin K, ∑ _l : Fin L,
          ((d : ℝ) * (Hc : ℝ) * (max 1 ‖α‖) ^ d *
            Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * R)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
    _ = ((K * L * d : ℕ) : ℝ) * (Hc : ℝ) * (max 1 ‖α‖) ^ d *
          Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * R) := by
        simp [Finset.sum_const, Nat.cast_mul]; ring

theorem exists_norm_auxFnQuad_closedBall_one_ge {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D)
    {K L d B_pigeon : ℕ} (hK1 : 1 ≤ K) (hL1 : 1 ≤ L) (hd1 : 1 ≤ d)
    (c : Fin K × Fin L × Fin d → ℤ) (hc_bd : ∀ p, (c p).natAbs ≤ B_pigeon)
    (k₀ : Fin K) (l₀ : Fin L) (j₀ : Fin d) (hc_ne : c (k₀, l₀, j₀) ≠ 0)
    {Q : ℤ[X]} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (_hQ_deg : 1 ≤ Q.natDegree) (hd_eq : d = Q.natDegree)
    {w : ℕ} (hα_w : max 1 ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ ≤ (w : ℝ))
    (hlog_le_KL : Real.log (a : ℝ) ≤ (((D + 1) * (K + L) : ℕ) : ℝ))
    (hQ_small :
      (2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
        (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d *
        ((d : ℝ) * (B_pigeon : ℝ)) ^ d) *
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ ≤ 1) :
    let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
    let B_Q : ℝ := 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
      (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d
    ∃ zStar : ℂ, ‖zStar‖ ≤ 1 ∧
      B_Q⁻¹ * (Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ)) ^ (K * L) ≤
        (2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ))) ^ (K * L) *
          ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by
  intro α₀ B_Q
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha1
  let P₀ : ℤ[X] := coeffPolyZ c k₀ l₀
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hcf : P₀.coeff j₀.1 = 0 := by rw [h0]; simp
    rw [coeff_coeffPolyZ c k₀ l₀ j₀] at hcf
    exact hc_ne hcf
  have hP₀_lt : P₀.natDegree < Q.natDegree := by
    rw [← hd_eq]; exact natDegree_coeffPolyZ_lt hd1 c k₀ l₀
  have hP₀_le : P₀.natDegree ≤ d := by omega
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (P₀.map (Int.castRingHom ℚ)) := by
    refine hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hPmap_ne : P₀.map (Int.castRingHom ℚ) ≠ 0 :=
      (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hP₀_ne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hPmap_ne
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hle
    omega
  have hBQ_pos : 0 < B_Q := by
    have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by
      have h1 : 1 ≤ (c (k₀, l₀, j₀)).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hc_ne)
      exact_mod_cast h1.trans (hc_bd (k₀, l₀, j₀))
    have hH1 : (1 : ℝ) ≤ (polyNorm Q : ℝ) := by
      exact_mod_cast one_le_polyNorm_of_ne_zero hQ_prim.ne_zero
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := (le_max_left 1 _).trans hα_w
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    dsimp only [B_Q]; positivity
  have hP₀_eval_ge : B_Q⁻¹ ≤ ‖Polynomial.aeval α₀ P₀‖ := by
    have hl2Q : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ ((d : ℝ) + 1) * (polyNorm Q : ℝ) := by
      have h1 := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
      have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
      have hsq : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (d : ℝ) + 1 := by
        rw [← hd_eq]
        have hg1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 d
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hg1]⟩
      rw [hsup] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
    have hl2P : polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree ≤ (d : ℝ) * (B_pigeon : ℝ) := by
      have h1 := polyL2_le_sqrt_mul_supNorm (P₀.map (Int.castRingHom ℂ)) P₀.natDegree
      have hsup : (P₀.map (Int.castRingHom ℂ)).supNorm = (polyNorm P₀ : ℝ) := polySupNormInt_eq_polyNorm P₀
      have hsq : Real.sqrt ((P₀.natDegree : ℝ) + 1) ≤ (d : ℝ) := by
        have hle : (P₀.natDegree : ℝ) + 1 ≤ (d : ℝ) := by
          rw [← hd_eq] at hP₀_lt; exact_mod_cast Nat.succ_le_of_lt hP₀_lt
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hle.trans (by nlinarith only [hd1R])⟩
      have hnorm : (polyNorm P₀ : ℝ) ≤ (B_pigeon : ℝ) := by
        exact_mod_cast polyNorm_coeffPolyZ_le c hc_bd k₀ l₀
      rw [hsup] at h1
      exact h1.trans (mul_le_mul hsq hnorm (Nat.cast_nonneg _) (by positivity))
    have hnot_lt : ¬ (
        (P₀.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P₀.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P₀.natDegree - 1) *
          (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ Q.natDegree *
          ‖Polynomial.aeval α₀ Q‖ +
        (Q.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (Q.natDegree - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P₀.natDegree *
          (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ (Q.natDegree - 1) *
          ‖Polynomial.aeval α₀ P₀‖ < 1) := fun hlt =>
      two_poly_elimination_not_isCoprime (by omega) α₀ hlt hcop
    have hcof_gen : ∀ deg1 q1 p1 : ℕ, deg1 ≤ d → q1 ≤ d → p1 ≤ d →
        (deg1 : ℝ) * (max 1 ‖α₀‖) ^ (deg1 - 1) *
          (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ q1 *
          (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ p1 ≤ B_Q / 2 := by
      intro deg1 q1 p1 h1 hq1 hp1
      have hd_1 : (deg1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast h1.trans (Nat.le_succ d)
      have hw1 : (1 : ℝ) ≤ max 1 ‖α₀‖ := le_max_left 1 _
      have hw_p : (max 1 ‖α₀‖) ^ (deg1 - 1) ≤ (w : ℝ) ^ d :=
        (pow_le_pow_left₀ (by positivity) hα_w _).trans
          (pow_le_pow_right₀ (hw1.trans hα_w) ((Nat.sub_le _ 1).trans h1))
      have hQ1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (polyNorm Q : ℝ) := by
        have hH1 : (1 : ℝ) ≤ (polyNorm Q : ℝ) := by
          exact_mod_cast one_le_polyNorm_of_ne_zero hQ_prim.ne_zero
        have hd1R : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 d
        exact one_le_mul_of_one_le_of_one_le hd1R hH1
      have hQ_p : (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ q1 ≤
          (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d :=
        (pow_le_pow_left₀ (polyL2_nonneg _ _) hl2Q _).trans (pow_le_pow_right₀ hQ1 hq1)
      have hP1 : (1 : ℝ) ≤ (d : ℝ) * (B_pigeon : ℝ) := by
        have hBp1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by
          have h1' : 1 ≤ (c (k₀, l₀, j₀)).natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hc_ne)
          exact_mod_cast h1'.trans (hc_bd (k₀, l₀, j₀))
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        exact one_le_mul_of_one_le_of_one_le hd1R hBp1
      have hP_p : (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ p1 ≤
          ((d : ℝ) * (B_pigeon : ℝ)) ^ d :=
        (pow_le_pow_left₀ (polyL2_nonneg _ _) hl2P _).trans (pow_le_pow_right₀ hP1 hp1)
      have hpowQ_nn : 0 ≤ (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ q1 :=
        pow_nonneg (polyL2_nonneg _ _) q1
      have hpowP_nn : 0 ≤ (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ p1 :=
        pow_nonneg (polyL2_nonneg _ _) p1
      have hrhs : B_Q / 2 = ((d : ℝ) + 1) * (w : ℝ) ^ d *
          (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d := by
        dsimp only [B_Q]; ring
      rw [hrhs]
      gcongr
    have hc1 : (P₀.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P₀.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P₀.natDegree - 1) *
        (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ Q.natDegree ≤ B_Q / 2 :=
      hcof_gen P₀.natDegree (P₀.natDegree - 1) Q.natDegree
        hP₀_le ((Nat.sub_le _ 1).trans hP₀_le) hd_eq.symm.le
    have hc2 : (Q.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (Q.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P₀.natDegree *
        (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ (Q.natDegree - 1) ≤ B_Q / 2 :=
      hcof_gen Q.natDegree P₀.natDegree (Q.natDegree - 1)
        hd_eq.symm.le hP₀_le ((Nat.sub_le _ 1).trans hd_eq.symm.le)
    have ht1 : (P₀.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P₀.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P₀.natDegree - 1) *
        (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval α₀ Q‖ ≤ 1 / 2 := by
      calc (P₀.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P₀.natDegree - 1) *
            (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P₀.natDegree - 1) *
            (polyL2 (P₀.map (Int.castRingHom ℂ)) P₀.natDegree) ^ Q.natDegree *
            ‖Polynomial.aeval α₀ Q‖
          ≤ (B_Q / 2) * ‖Polynomial.aeval α₀ Q‖ :=
            mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
        _ = (B_Q * ‖Polynomial.aeval α₀ Q‖) / 2 := by ring
        _ ≤ 1 / 2 := by linarith only [hQ_small]
    have hge_half : (1 / 2 : ℝ) ≤ (B_Q / 2) * ‖Polynomial.aeval α₀ P₀‖ := by
      have hge1 := not_lt.mp hnot_lt
      have ht2 := mul_le_mul_of_nonneg_right hc2 (norm_nonneg (Polynomial.aeval α₀ P₀))
      linarith only [hge1, ht1, ht2]
    exact (inv_le_iff_one_le_mul₀' hBQ_pos).mpr (by linarith only [hge_half])
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one)
      (differentiable_auxFnQuad a D c α₀).continuous.norm.continuousOn
  have hzStar_norm : ‖zStar‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hzStar_mem
  refine ⟨zStar, hzStar_norm, ?_⟩
  let coeffC : Fin K × Fin L → ℂ := fun p => Polynomial.aeval α₀ (coeffPolyZ c p.1 p.2)
  let freq : Fin K × Fin L → ℂ :=
    fun p => ((p.1.1 : ℂ) + (p.2.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) * (Real.log (a : ℝ) : ℂ)
  let rest : List (Fin K × Fin L) := ((Finset.univ : Finset (Fin K × Fin L)).erase (k₀, l₀)).toList
  let ls : List ℂ := rest.map freq
  have hls_len : ls.length ≤ K * L := by
    dsimp only [ls, rest]
    rw [List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    exact Nat.sub_le _ 1
  have haux_eq : auxFnQuad a D c α₀ =
      fun z => ∑ p : Fin K × Fin L, coeffC p * Complex.exp (freq p * z) := by
    funext z
    dsimp only [auxFnQuad, coeffC, freq]
    rw [Fintype.sum_prod_type]
  have hdiff_terms := differentiable_auxFnQuad a D c α₀
  have hdiff_p : ∀ p : Fin K × Fin L,
      Differentiable ℂ (fun z => coeffC p * Complex.exp (freq p * z)) := fun p =>
    ((differentiable_id.const_mul (freq p)).cexp).const_mul (coeffC p)
  have hdiff_at_0 : diffList ls (auxFnQuad a D c α₀) 0 =
      (ls.map (fun b => freq (k₀, l₀) - b)).prod * Polynomial.aeval α₀ P₀ := by
    rw [haux_eq, diffList_finset_sum Finset.univ ls _ (fun p _ => hdiff_p p)]
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k₀, l₀))]
    have hother0 : ∑ p ∈ Finset.univ.erase (k₀, l₀),
        diffList ls (fun z => coeffC p * Complex.exp (freq p * z)) 0 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [diffList_const_mul_exp' ls (coeffC p) (freq p)]
      have h0mem : (0 : ℂ) ∈ ls.map (fun b => freq p - b) := by
        refine List.mem_map.mpr ⟨freq p, List.mem_map.mpr ⟨p, ?_, rfl⟩, sub_self _⟩
        exact Finset.mem_toList.mpr hp
      rw [List.prod_eq_zero h0mem]
      simp
    rw [hother0, add_zero, diffList_const_mul_exp']
    dsimp only [coeffC, P₀]
    rw [mul_zero, Complex.exp_zero, mul_one]
  let δ_sep : ℝ := Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ)
  have hKL_pos : (0 : ℝ) < (((D + 1) * (K + L) : ℕ) : ℝ) := by
    have : 1 ≤ (D + 1) * (K + L) := Nat.mul_pos (Nat.succ_pos D) (by omega)
    exact_mod_cast this
  have hsep_delta_pos : 0 < δ_sep := div_pos hloga_pos hKL_pos
  have hsep_delta_le1 : δ_sep ≤ 1 := (div_le_one hKL_pos).mpr hlog_le_KL
  have hprod_lb : δ_sep ^ (K * L) ≤ ‖(ls.map (fun b => freq (k₀, l₀) - b)).prod‖ := by
    have hmem_lb : ∀ b ∈ ls, δ_sep ≤ ‖freq (k₀, l₀) - b‖ := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨p, hp_rest, rfl⟩
      have hp_ne : p ≠ (k₀, l₀) := (Finset.mem_erase.mp (Finset.mem_toList.mp hp_rest)).1
      have hp_pairs : (k₀.1, l₀.1) ≠ (p.1.1, p.2.1) := fun heq => hp_ne (by
        ext <;> simp only [Prod.mk.injEq] at heq <;> [exact heq.1.symm; exact heq.2.symm])
      have hgrid := norm_gridPt_sub_ge hD (by omega : 1 ≤ K + L)
        (Nat.lt_of_lt_of_le k₀.2 (Nat.le_add_right K L))
        (Nat.lt_of_lt_of_le l₀.2 (Nat.le_add_left L K))
        (Nat.lt_of_lt_of_le p.1.2 (Nat.le_add_right K L))
        (Nat.lt_of_lt_of_le p.2.2 (Nat.le_add_left L K))
        hp_pairs
      have hfreq_eq : freq (k₀, l₀) - freq p =
          (gridPt D k₀.1 l₀.1 - gridPt D p.1.1 p.2.1) * (Real.log (a : ℝ) : ℂ) := by
        dsimp only [freq, gridPt]
        push_cast
        ring
      rw [hfreq_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hloga_pos]
      dsimp only [δ_sep]
      rw [div_eq_mul_inv, mul_comm (Real.log (a : ℝ))]
      exact mul_le_mul_of_nonneg_right hgrid hloga_pos.le
    have hpow_list : ∀ xs : List ℂ, (∀ z ∈ xs, δ_sep ≤ ‖z‖) → δ_sep ^ xs.length ≤ ‖xs.prod‖ := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          rw [List.prod_cons, norm_mul, List.length_cons, pow_succ']
          exact mul_le_mul (hxs x (List.mem_cons.mpr (.inl rfl)))
            (ih fun z hz => hxs z (List.mem_cons.mpr (.inr hz)))
            (by positivity) (by positivity)
    have hpow_mapped : δ_sep ^ (ls.map (fun b => freq (k₀, l₀) - b)).length ≤
        ‖(ls.map (fun b => freq (k₀, l₀) - b)).prod‖ :=
      hpow_list _ fun z hz => by
        rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
        exact hmem_lb b hb
    rw [List.length_map] at hpow_mapped
    exact (pow_le_pow_of_le_one hsep_delta_pos.le hsep_delta_le1 hls_len).trans hpow_mapped
  have hdiff_lb : B_Q⁻¹ * δ_sep ^ (K * L) ≤ ‖diffList ls (auxFnQuad a D c α₀) 0‖ := by
    rw [hdiff_at_0, norm_mul, mul_comm B_Q⁻¹]
    exact mul_le_mul hprod_lb hP₀_eval_ge (by positivity) (norm_nonneg _)
  let M : ℕ := ls.length
  let lam : ℕ → ℂ := fun i => ls.getD i 0
  let Ω : ℝ := ((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ)
  have hD2 : 2 ≤ D := two_le_of_not_isSquare hD
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hloga_ge2 : Real.log 2 ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have hΩ_ge1 : 1 ≤ Ω := by
    have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hD_r : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
    have hKDL : (3 : ℝ) ≤ (K : ℝ) + (D : ℝ) * (L : ℝ) := by nlinarith
    have hlog_half : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) := by linarith only [hlog2_half, hloga_ge2]
    dsimp only [Ω]
    nlinarith only [hKDL, hlog_half]
  have hlam_norm : ∀ i < M, ‖lam i‖ ≤ Ω := by
    intro i hi
    have hmem : lam i ∈ ls := by
      dsimp only [lam]
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    rcases List.mem_map.mp hmem with ⟨p, _, hfp⟩
    rw [← hfp]
    dsimp only [freq]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hloga_pos]
    have hp1 : ‖(p.1.1 : ℂ) + (p.2.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖ ≤
        (K : ℝ) + (D : ℝ) * (L : ℝ) := by
      have hk_le : (p.1.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast p.1.2.le
      have hl_le : (p.2.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast p.2.2.le
      have hsqrt_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) := real_sqrt_nat_le D
      calc ‖(p.1.1 : ℂ) + (p.2.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖
          ≤ ‖(p.1.1 : ℂ)‖ + ‖(p.2.1 : ℂ) * (Real.sqrt (D : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = (p.1.1 : ℝ) + (p.2.1 : ℝ) * Real.sqrt (D : ℝ) := by
            rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (K : ℝ) + (L : ℝ) * (D : ℝ) := by gcongr
        _ = (K : ℝ) + (D : ℝ) * (L : ℝ) := by ring
    exact mul_le_mul_of_nonneg_right hp1 hloga_pos.le
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖auxFnQuad a D c α₀ z‖ ≤ ‖auxFnQuad a D c α₀ zStar‖ :=
    fun z hz => hzStar_max (Metric.sphere_subset_closedBall hz)
  have hcauchy : ∀ s : ℕ, ‖iteratedDeriv s (auxFnQuad a D c α₀) 0‖ ≤
      (s.factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by
    intro s
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s zero_lt_one
      hdiff_terms.differentiableOn.diffContOnCl hsphere
    simpa only [one_pow, div_one] using hc
  have hdiff_ub : ‖diffList ls (auxFnQuad a D c α₀) 0‖ ≤
      (2 * Ω) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by
    rw [diffList_eq_diffOp, diffOp_eq_sum_iteratedDeriv lam hdiff_terms]
    refine (norm_sum_le _ _).trans ?_
    have hsum_bd : ∑ s ∈ Finset.range (M + 1),
          ‖diffOpCoeff lam M s * iteratedDeriv s (auxFnQuad a D c α₀) 0‖ ≤
        ∑ s ∈ Finset.range (M + 1),
          (M.choose s : ℝ) * Ω ^ M * (((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h1 : ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * Ω ^ M := by
        calc ‖diffOpCoeff lam M s‖ ≤ (M.choose s : ℝ) * Ω ^ (M - s) :=
              norm_diffOpCoeff_le lam (zero_le_one.trans hΩ_ge1) M hlam_norm s
          _ ≤ (M.choose s : ℝ) * Ω ^ M :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΩ_ge1 (Nat.sub_le M s)) (Nat.cast_nonneg _)
      have h2 : ‖iteratedDeriv s (auxFnQuad a D c α₀) 0‖ ≤
          ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ :=
        (hcauchy s).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le (hsM.trans hls_len)) (norm_nonneg _))
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hchoose_sum : ∑ s ∈ Finset.range (M + 1), (M.choose s : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    have hfac_nn : 0 ≤ ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by positivity
    calc ∑ s ∈ Finset.range (M + 1),
            ‖diffOpCoeff lam M s * iteratedDeriv s (auxFnQuad a D c α₀) 0‖
        ≤ ∑ s ∈ Finset.range (M + 1),
            (M.choose s : ℝ) * (Ω ^ M * (((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖)) := by
          refine hsum_bd.trans_eq ?_
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s ∈ Finset.range (M + 1), (M.choose s : ℝ)) *
            (Ω ^ M * (((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖)) := by
          rw [← Finset.sum_mul]
      _ = (2 * Ω) ^ M * ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by
          rw [hchoose_sum]; ring
      _ ≤ (2 * Ω) ^ (K * L) * ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by
          have h2Omega : (1 : ℝ) ≤ 2 * Ω := by linarith only [hΩ_ge1]
          have hpow : (2 * Ω) ^ M ≤ (2 * Ω) ^ (K * L) := pow_le_pow_right₀ h2Omega hls_len
          gcongr
  exact hdiff_lb.trans hdiff_ub

end QuadGSPigeonholeAndMeasure

section QuadGSMeasureCore

private lemma real_log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hsq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
  calc Real.log t = Real.log ((Real.sqrt t) ^ 2) := by conv_lhs => rw [hsq]
    _ = 2 * Real.log (Real.sqrt t) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt t - 1) := by linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)]
    _ ≤ 2 * Real.sqrt t := by linarith

private noncomputable def quadW (a D : ℕ) : ℕ :=
  a + D + Nat.ceil ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ + Nat.ceil (Real.log (a : ℝ)) + 10

private noncomputable def quadH (d H : ℕ) : ℕ :=
  Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) + 5

private noncomputable def quadB (w d H : ℕ) : ℕ :=
  Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) + Nat.ceil (Real.log (w : ℝ)) + 85

private noncomputable def quadR0 (d b : ℕ) : ℕ :=
  100 * (Nat.sqrt d + 1) * (Nat.sqrt b + 1)

private def quadU (w h_eff : ℕ) : ℕ :=
  10 ^ 25 * w ^ 10 * h_eff

private lemma one_le_quadU {w h_eff : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h_eff) : 1 ≤ quadU w h_eff := by
  unfold quadU
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < 10)) (Nat.pow_pos hw)) hh

private lemma quadU_cast_eq (w h_eff : ℕ) :
    (quadU w h_eff : ℝ) = (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ) := by
  unfold quadU
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

@[irreducible] private noncomputable def quadC_irred_core (a D : ℕ) : ℝ :=
  let w := quadW a D
  (2 * 10 ^ 63 : ℝ) * (w : ℝ) ^ 20 * (Real.log (w : ℝ) + 88) ^ 2

private noncomputable def quadC_irred_mahler (a D : ℕ) : ℝ :=
  36 * quadC_irred_core a D

private noncomputable def quadC_mahler (a D : ℕ) : ℝ :=
  quadC_irred_mahler a D +
    PiTower.SylvesterResultantAndGelfond.gelfondConst
      (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)

private noncomputable def quadC_final (a D : ℕ) : ℝ :=
  (81 / 4 : ℝ) * quadC_mahler a D

private lemma quadW_ten_le (a D : ℕ) : 10 ≤ quadW a D := by
  dsimp only [quadW]; omega

private lemma quadW_a_le (a D : ℕ) : a ≤ quadW a D := by
  dsimp only [quadW]; omega

private lemma quadW_D_le (a D : ℕ) : D ≤ quadW a D := by
  dsimp only [quadW]; omega

private lemma quadW_alpha_le (a D : ℕ) :
    max 1 ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ ≤ (quadW a D : ℝ) := by
  refine max_le ?_ ?_
  · exact_mod_cast (by have := quadW_ten_le a D; omega : 1 ≤ quadW a D)
  · have h1 : ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ ≤
        (Nat.ceil ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ : ℝ) ≤ (quadW a D : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [quadW]; omega)
    exact h1.trans h2

private lemma quadW_log_a_le (a D : ℕ) : Real.log (a : ℝ) ≤ (quadW a D : ℝ) := by
  have h1 : Real.log (a : ℝ) ≤ (Nat.ceil (Real.log (a : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (Real.log (a : ℝ)) : ℝ) ≤ (quadW a D : ℝ) :=
    Nat.cast_le.mpr (by dsimp only [quadW]; omega)
  exact h1.trans h2

private lemma quadW_a_le_exp (a D : ℕ) : (a : ℝ) ≤ Real.exp (quadW a D : ℝ) := by
  have h1 : (a : ℝ) ≤ (quadW a D : ℝ) := Nat.cast_le.mpr (quadW_a_le a D)
  have h2 : (quadW a D : ℝ) ≤ Real.exp (quadW a D : ℝ) := by
    linarith only [Real.add_one_le_exp (quadW a D : ℝ)]
  exact h1.trans h2

private lemma quadH_five_le (d H : ℕ) : 5 ≤ quadH d H := by
  dsimp only [quadH]; omega

private lemma quadH_d_add_four_le (d H : ℕ) (_hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    d + 4 ≤ quadH d H := by
  have hH3 : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ H + 2)
  have hlog_nn : 0 ≤ Real.log ((H : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hd_le : (d : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
  have h1 : (d : ℝ) ≤ (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) :=
    hd_le.trans (Nat.le_ceil _)
  have hceil : d ≤ Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) := Nat.cast_le.mp h1
  dsimp only [quadH]; omega

private lemma quadH_log_H2_ge_one (H : ℕ) (hH1 : 1 ≤ H) : (1 : ℝ) ≤ Real.log ((H : ℝ) + 2) := by
  have he1 : Real.exp 1 ≤ (H : ℝ) + 2 := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hH : (3 : ℝ) ≤ (H : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ H + 2)
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((H : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) he1

private lemma quadH_sum_le (d H : ℕ) :
    Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (quadH d H : ℝ) := by
  have h1 : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤
      (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) ≤ (quadH d H : ℝ) :=
    Nat.cast_le.mpr (by dsimp only [quadH]; omega)
  exact h1.trans h2

private lemma quadH_le_seven_mul (d H : ℕ) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (quadH d H : ℝ) ≤ 7 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by
  have hLH1 := quadH_log_H2_ge_one H hH1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hsum_pos : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
  have hsum_ge2 : (2 : ℝ) ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
  have hceil : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) <
      Real.log ((H : ℝ) + 2) + (d : ℝ) + 1 := Nat.ceil_lt_add_one hsum_pos
  dsimp only [quadH]
  push_cast
  linarith

private lemma quadH_exp_bound (d H : ℕ) :
    ((d : ℝ) + 1) * (H : ℝ) ≤ Real.exp (quadH d H : ℝ) := by
  have h1 : (d : ℝ) + 1 ≤ Real.exp (d : ℝ) := by linarith only [Real.add_one_le_exp (d : ℝ)]
  have h2 : (H : ℝ) ≤ Real.exp (Real.log ((H : ℝ) + 2)) := by
    rw [Real.exp_log (by positivity)]
    linarith
  calc ((d : ℝ) + 1) * (H : ℝ)
      ≤ Real.exp (d : ℝ) * Real.exp (Real.log ((H : ℝ) + 2)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg H) (Real.exp_pos _).le
    _ = Real.exp (Real.log ((H : ℝ) + 2) + (d : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (quadH d H : ℝ) := Real.exp_le_exp.mpr (quadH_sum_le d H)

private lemma quadB_eighty_five_le (w d H : ℕ) : 85 ≤ quadB w d H := by
  dsimp only [quadB]; omega

private lemma quadB_log_main_ge_one (d H : ℕ) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (1 : ℝ) ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by
  have hLH1 := quadH_log_H2_ge_one H hH1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hin : Real.exp 1 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
    have : 0 ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) := by positivity
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) :=
        Real.log_le_log (Real.exp_pos 1) hin

private lemma quadB_log_w_le (w d H : ℕ) : Real.log (w : ℝ) ≤ (quadB w d H : ℝ) := by
  have h1 : Real.log (w : ℝ) ≤ (Nat.ceil (Real.log (w : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (Real.log (w : ℝ)) : ℝ) ≤ (quadB w d H : ℝ) :=
    Nat.cast_le.mpr (by dsimp only [quadB]; omega)
  exact h1.trans h2

private lemma quadB_w_le_exp (w d H : ℕ) (hw1 : 1 ≤ w) : (w : ℝ) ≤ Real.exp (quadB w d H : ℝ) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  calc (w : ℝ) = Real.exp (Real.log (w : ℝ)) := (Real.exp_log hw_pos).symm
    _ ≤ Real.exp (quadB w d H : ℝ) := Real.exp_le_exp.mpr (quadB_log_w_le w d H)

private lemma quadB_h_le_exp (w d H : ℕ) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (quadH d H : ℝ) ≤ Real.exp (quadB w d H : ℝ) := by
  have hLH1 := quadH_log_H2_ge_one H hH1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hsum_pos : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by linarith
  have hceil : (Nat.ceil (Real.log ((H : ℝ) + 2) + (d : ℝ)) : ℝ) <
      Real.log ((H : ℝ) + 2) + (d : ℝ) + 1 := Nat.ceil_lt_add_one hsum_pos
  have hdl : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 1 := by
    nlinarith only [hd1R, hLH1]
  have h_le : (quadH d H : ℝ) ≤ (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by
    dsimp only [quadH]; push_cast; linarith
  have hh_pos : (0 : ℝ) < (quadH d H : ℝ) := by
    exact_mod_cast (by have := quadH_five_le d H; omega : 0 < quadH d H)
  have hlog : Real.log (quadH d H : ℝ) ≤ (quadB w d H : ℝ) := by
    have h1 : Real.log (quadH d H : ℝ) ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) :=
      Real.log_le_log hh_pos h_le
    have h2 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤
        (Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) : ℝ) ≤
        (quadB w d H : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [quadB]; omega)
    exact h1.trans (h2.trans h3)
  calc (quadH d H : ℝ) = Real.exp (Real.log (quadH d H : ℝ)) := (Real.exp_log hh_pos).symm
    _ ≤ Real.exp (quadB w d H : ℝ) := Real.exp_le_exp.mpr hlog

private lemma quadB_le_log_hw (w d H : ℕ) (hw : 10 ≤ w) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (quadB w d H : ℝ) ≤ 89 + 2 * Real.log (quadH d H : ℝ) + Real.log (w : ℝ) := by
  have hh5 : 5 ≤ quadH d H := quadH_five_le d H
  have hhR : (5 : ℝ) ≤ (quadH d H : ℝ) := by exact_mod_cast hh5
  have hsum_le : Real.log ((H : ℝ) + 2) + (d : ℝ) ≤ (quadH d H : ℝ) := quadH_sum_le d H
  have hLH_nn : 0 ≤ Real.log ((H : ℝ) + 2) := (quadH_log_H2_ge_one H hH1).trans' zero_le_one
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdL_le : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (quadH d H : ℝ) ^ 2 := by
    have h1 : (d : ℝ) * Real.log ((H : ℝ) + 2) ≤ (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 := by
      nlinarith only [hLH_nn, hd_nn]
    exact h1.trans (pow_le_pow_left₀ (by linarith) hsum_le 2)
  have h5sq : (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 ≤ 5 * (quadH d H : ℝ) ^ 2 := by
    nlinarith only [hdL_le, hhR]
  have hlog1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤
      2 + 2 * Real.log (quadH d H : ℝ) := by
    have hpos : 0 < (d : ℝ) * Real.log ((H : ℝ) + 2) + 100 := by positivity
    have h1 : Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) ≤
        Real.log (5 * (quadH d H : ℝ) ^ 2) := Real.log_le_log hpos h5sq
    have hlog5 : Real.log 5 ≤ 2 := by
      have h5e : (5 : ℝ) ≤ Real.exp 2 := by
        have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h5e
        _ = 2 := Real.log_exp 2
    have hh_pos : (0 : ℝ) < (quadH d H : ℝ) := by linarith
    calc Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)
        ≤ Real.log (5 * (quadH d H : ℝ) ^ 2) := h1
      _ = Real.log 5 + Real.log ((quadH d H : ℝ) ^ 2) :=
          Real.log_mul (by norm_num) (pow_ne_zero 2 hh_pos.ne')
      _ = Real.log 5 + 2 * Real.log (quadH d H : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 + 2 * Real.log (quadH d H : ℝ) := by linarith only [hlog5]
  have hw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))
  have hm_nn : 0 ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) :=
    (quadB_log_main_ge_one d H hd1 hH1).trans' zero_le_one
  have hc1 := Nat.ceil_lt_add_one hm_nn
  have hc2 := Nat.ceil_lt_add_one hw_nn
  dsimp only [quadB]
  push_cast
  linarith

private lemma quadB_le_mul_log (w d H : ℕ) (_hw : 10 ≤ w) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (quadB w d H : ℝ) ≤ (Real.log (w : ℝ) + 88) * Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by
  have hge1 := quadB_log_main_ge_one d H hd1 hH1
  have hm_nn : 0 ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) := by linarith
  have hw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))
  have hc1 := Nat.ceil_lt_add_one hm_nn
  have hc2 := Nat.ceil_lt_add_one hw_nn
  have hsum : (quadB w d H : ℝ) ≤ Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100) + Real.log (w : ℝ) + 87 := by
    dsimp only [quadB]; push_cast; linarith
  nlinarith only [hsum, hge1, hw_nn]

private lemma quadB_le_100_w_h (w d H : ℕ) (hw : 10 ≤ w) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (quadB w d H : ℝ) ≤ 100 * (w : ℝ) * (quadH d H : ℝ) := by
  have hb := quadB_le_log_hw w d H hw hd1 hH1
  have hh_pos : (0 : ℝ) < (quadH d H : ℝ) := by
    exact_mod_cast (by have := quadH_five_le d H; omega : 0 < quadH d H)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hlogh : Real.log (quadH d H : ℝ) ≤ (quadH d H : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hh_pos]
  have hlogw : Real.log (w : ℝ) ≤ (w : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hw_pos]
  have hh5 : (5 : ℝ) ≤ (quadH d H : ℝ) := by exact_mod_cast quadH_five_le d H
  have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  nlinarith

private lemma quadU_exp_le (w d H : ℕ) (hw : 10 ≤ w) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    (quadU w (quadH d H) : ℝ) ≤ Real.exp (12 * (quadB w d H : ℝ)) := by
  have hw_le := quadB_w_le_exp w d H (by omega)
  have hh_le := quadB_h_le_exp w d H hd1 hH1
  have hb85 : (85 : ℝ) ≤ (quadB w d H : ℝ) := by exact_mod_cast quadB_eighty_five_le w d H
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h10e : (10 : ℝ) ^ 25 ≤ Real.exp (quadB w d H : ℝ) := by
    have hnum : (10 : ℝ) ^ 25 ≤ (2 : ℝ) ^ 84 := by norm_num
    have hpow : (2 : ℝ) ^ 84 ≤ (Real.exp 1) ^ 84 := pow_le_pow_left₀ (by norm_num) h2e 84
    rw [← Real.exp_nat_mul] at hpow
    push_cast at hpow
    rw [mul_one] at hpow
    exact hnum.trans (hpow.trans (Real.exp_le_exp.mpr (by linarith)))
  rw [quadU_cast_eq]
  calc (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (quadH d H : ℝ)
      ≤ Real.exp (quadB w d H : ℝ) * (Real.exp (quadB w d H : ℝ)) ^ 10 *
          Real.exp (quadB w d H : ℝ) := by gcongr
    _ = Real.exp (12 * (quadB w d H : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring

private lemma quadR0_sq_bounds (w d H : ℕ) (hw : 10 ≤ w) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    100 ≤ quadR0 d (quadB w d H) ∧
      10000 * d * quadB w d H ≤ (quadR0 d (quadB w d H)) ^ 2 ∧
      (quadR0 d (quadB w d H) : ℝ) ^ 2 ≤ 160000 * (d : ℝ) * (quadB w d H : ℝ) ∧
      quadR0 d (quadB w d H) ≤ quadU w (quadH d H) := by
  let b := quadB w d H
  let R₀ := quadR0 d b
  have hb85 : 85 ≤ b := quadB_eighty_five_le w d H
  have hR100 : 100 ≤ R₀ := by
    dsimp only [R₀, quadR0]
    have h1 : 1 ≤ Nat.sqrt d + 1 := Nat.succ_pos _
    have h2 : 1 ≤ Nat.sqrt b + 1 := Nat.succ_pos _
    nlinarith
  have hlt1 : d < (Nat.sqrt d + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt d
  have hlt2 : b < (Nat.sqrt b + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt b
  have hmul_lb : 10000 * d * b ≤ R₀ ^ 2 := by
    have h_eq : R₀ ^ 2 = 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by
      dsimp only [R₀, quadR0]; ring
    rw [h_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 10000 hlt1.le) hlt2.le
  have hsq_d : (Nat.sqrt d + 1) ^ 2 ≤ 4 * d := by
    have hpos : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr hd1
    have h2 : Nat.sqrt d + 1 ≤ 2 * Nat.sqrt d := by omega
    calc (Nat.sqrt d + 1) ^ 2 ≤ (2 * Nat.sqrt d) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (Nat.sqrt d) ^ 2 := by ring
      _ ≤ 4 * d := Nat.mul_le_mul_left 4 (Nat.sqrt_le' d)
  have hsq_b : (Nat.sqrt b + 1) ^ 2 ≤ 4 * b := by
    have hpos : 1 ≤ Nat.sqrt b := Nat.sqrt_pos.mpr (by omega)
    have h2 : Nat.sqrt b + 1 ≤ 2 * Nat.sqrt b := by omega
    calc (Nat.sqrt b + 1) ^ 2 ≤ (2 * Nat.sqrt b) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (Nat.sqrt b) ^ 2 := by ring
      _ ≤ 4 * b := Nat.mul_le_mul_left 4 (Nat.sqrt_le' b)
  have hR_ub : (R₀ : ℝ) ^ 2 ≤ 160000 * (d : ℝ) * (b : ℝ) := by
    have hnat : R₀ ^ 2 ≤ 160000 * d * b := by
      have h_eq : R₀ ^ 2 = 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2 := by
        dsimp only [R₀, quadR0]; ring
      rw [h_eq]
      calc 10000 * (Nat.sqrt d + 1) ^ 2 * (Nat.sqrt b + 1) ^ 2
          ≤ 10000 * (4 * d) * (4 * b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 10000 hsq_d) hsq_b
        _ = 160000 * d * b := by ring
    exact_mod_cast hnat
  have hR_le_u : R₀ ≤ quadU w (quadH d H) := by
    have hsq_le : (R₀ : ℝ) ^ 2 ≤ (quadU w (quadH d H) : ℝ) ^ 2 := by
      have hd_h : (d : ℝ) ≤ (quadH d H : ℝ) := by
        exact_mod_cast (by have := quadH_d_add_four_le d H hd1 hH1; omega : d ≤ quadH d H)
      have hb_100 := quadB_le_100_w_h w d H hw hd1 hH1
      have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      have hhh : (0 : ℝ) ≤ (quadH d H : ℝ) := Nat.cast_nonneg _
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
      calc (R₀ : ℝ) ^ 2 ≤ 160000 * (d : ℝ) * (b : ℝ) := hR_ub
        _ ≤ 160000 * (quadH d H : ℝ) * (100 * (w : ℝ) * (quadH d H : ℝ)) := by gcongr
        _ = 16000000 * (w : ℝ) * (quadH d H : ℝ) ^ 2 := by ring
        _ ≤ (10 : ℝ) ^ 50 * (w : ℝ) ^ 20 * (quadH d H : ℝ) ^ 2 := by
            have hcoeff : (16000000 : ℝ) ≤ (10 : ℝ) ^ 50 := by norm_num
            have hwpow : (w : ℝ) ≤ (w : ℝ) ^ 20 :=
              le_self_pow₀ (by linarith) (by norm_num : 20 ≠ 0)
            gcongr
        _ = (quadU w (quadH d H) : ℝ) ^ 2 := by rw [quadU_cast_eq]; ring
    have hreal : (R₀ : ℝ) ≤ (quadU w (quadH d H) : ℝ) :=
      le_of_sq_le_sq hsq_le (Nat.cast_nonneg _)
    exact_mod_cast hreal
  exact ⟨hR100, hmul_lb, hR_ub, hR_le_u⟩

private lemma quadMrad_bounds (w d H : ℕ) (hw : 10 ≤ w) (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    let u := quadU w (quadH d H)
    let b := quadB w d H
    let M_rad : ℝ := (u : ℝ) / (256 * (w : ℝ) ^ 3)
    5 ≤ M_rad ∧
      2 / (M_rad - 1) ≤ Real.exp (-62) ∧
      2 / (M_rad - 1) ≤ Real.exp (-(1 / 2 : ℝ) * (b : ℝ)) := by
  intro u b M_rad
  have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hh5 : (5 : ℝ) ≤ (quadH d H : ℝ) := by exact_mod_cast quadH_five_le d H
  have hMrad_eq : M_rad = ((10 : ℝ) ^ 25 / 256) * (w : ℝ) ^ 7 * (quadH d H : ℝ) := by
    dsimp only [M_rad, u]
    rw [quadU_cast_eq]
    field_simp [show (w : ℝ) ≠ 0 by linarith]
  have hMrad_ge : 3 * (10 : ℝ) ^ 22 * (w : ℝ) ^ 7 * (quadH d H : ℝ) ≤ M_rad := by
    rw [hMrad_eq]
    have hcoeff : 3 * (10 : ℝ) ^ 22 ≤ (10 : ℝ) ^ 25 / 256 := by norm_num
    gcongr
  have hMrad_num : 15 * (10 : ℝ) ^ 29 ≤ M_rad := by
    have hw7 : (10 : ℝ) ^ 7 ≤ (w : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hw10 7
    calc (15 : ℝ) * (10 : ℝ) ^ 29 = 3 * (10 : ℝ) ^ 22 * (10 : ℝ) ^ 7 * 5 := by norm_num
      _ ≤ 3 * (10 : ℝ) ^ 22 * (w : ℝ) ^ 7 * (quadH d H : ℝ) := by gcongr
      _ ≤ M_rad := hMrad_ge
  have h5 : 5 ≤ M_rad := by linarith only [hMrad_num]
  have hM_sub_pos : 0 < M_rad - 1 := by linarith only [h5]
  have hden_ge : M_rad / 4 ≤ (M_rad - 1) / 2 := by linarith only [h5]
  have hdiv_eq : 2 / (M_rad - 1) = ((M_rad - 1) / 2)⁻¹ := by
    field_simp [hM_sub_pos.ne']
  have h1 : 2 / (M_rad - 1) ≤ Real.exp (-62) := by
    have hlow : Real.exp 62 ≤ (M_rad - 1) / 2 := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hexp : Real.exp 62 ≤ (3 : ℝ) ^ 62 := by
        have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he3 62
        rw [← Real.exp_nat_mul] at hpow
        push_cast at hpow
        rwa [mul_one] at hpow
      have hnum : (3 : ℝ) ^ 62 ≤ (15 * (10 : ℝ) ^ 29 - 1) / 2 := by norm_num
      exact hexp.trans (hnum.trans (by linarith only [hMrad_num]))
    rw [Real.exp_neg, hdiv_eq]
    exact inv_anti₀ (Real.exp_pos 62) hlow
  have h2 : 2 / (M_rad - 1) ≤ Real.exp (-(1 / 2 : ℝ) * (b : ℝ)) := by
    have hlow2 : Real.exp ((1 / 2 : ℝ) * (b : ℝ)) ≤ (M_rad - 1) / 2 := by
      have hb_le := quadB_le_log_hw w d H hw hd1 hH1
      have hlogw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by linarith only [hw10])
      have h_half_b : (1 / 2 : ℝ) * (b : ℝ) ≤ 45 + 7 * Real.log (w : ℝ) + Real.log (quadH d H : ℝ) := by
        linarith only [hb_le, hlogw_nn]
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hexp45 : Real.exp 45 ≤ (7 * (10 : ℝ) ^ 21) := by
        have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he3 45
        rw [← Real.exp_nat_mul] at hpow
        push_cast at hpow
        rw [mul_one] at hpow
        exact hpow.trans (by norm_num)
      have hM_4 : (7 * (10 : ℝ) ^ 21) * (w : ℝ) ^ 7 * (quadH d H : ℝ) ≤ (M_rad - 1) / 2 := by
        have h1' : (7 * (10 : ℝ) ^ 21) * (w : ℝ) ^ 7 * (quadH d H : ℝ) ≤ M_rad / 4 := by
          have : (7 * (10 : ℝ) ^ 21 : ℝ) ≤ (3 * (10 : ℝ) ^ 22) / 4 := by norm_num
          nlinarith only [hMrad_ge, this, show (0 : ℝ) ≤ (w : ℝ) ^ 7 * (quadH d H : ℝ) by positivity]
        exact h1'.trans hden_ge
      calc Real.exp ((1 / 2 : ℝ) * (b : ℝ))
          ≤ Real.exp (45 + 7 * Real.log (w : ℝ) + Real.log (quadH d H : ℝ)) :=
            Real.exp_le_exp.mpr h_half_b
        _ = Real.exp 45 * Real.exp (7 * Real.log (w : ℝ)) * Real.exp (Real.log (quadH d H : ℝ)) := by
            rw [Real.exp_add, Real.exp_add]
        _ = Real.exp 45 * (w : ℝ) ^ 7 * (quadH d H : ℝ) := by
            rw [show (7 : ℝ) * Real.log (w : ℝ) = ((7 : ℕ) : ℝ) * Real.log (w : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log (by linarith only [hw10]),
              Real.exp_log (by linarith only [hh5])]
        _ ≤ (7 * (10 : ℝ) ^ 21) * (w : ℝ) ^ 7 * (quadH d H : ℝ) := by gcongr
        _ ≤ (M_rad - 1) / 2 := hM_4
    rw [show -(1 / 2 : ℝ) * (b : ℝ) = -((1 / 2 : ℝ) * (b : ℝ)) by ring, Real.exp_neg, hdiv_eq]
    exact inv_anti₀ (Real.exp_pos _) hlow2
  exact ⟨h5, h1, h2⟩

private lemma quadgs_exp_budget (a D d H : ℕ) (_ha : 2 ≤ a) (_hD : ¬ IsSquare D)
    (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    let w := quadW a D
    let h_eff := quadH d H
    let b := quadB w d H
    let R₀ := quadR0 d b
    let u := quadU w h_eff
    let T : ℕ := 6 * u ^ 2
    (300000 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) ≤
      quadC_irred_core a D * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
        (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
  intro w h_eff b R₀ u T
  have hw := quadW_ten_le a D
  have hR := (quadR0_sq_bounds w d H hw hd1 hH1).2.2.1
  have hh := quadH_le_seven_mul d H hd1 hH1
  have hb := quadB_le_mul_log w d H hw hd1 hH1
  have hL1 := quadH_log_H2_ge_one H hH1
  have hm1 := quadB_log_main_ge_one d H hd1 hH1
  have hh_sq : (h_eff : ℝ) ^ 2 ≤ 49 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg h_eff) hh 2
    linarith only [h1]
  have hb_sq : (b : ℝ) ^ 2 ≤
      (Real.log (w : ℝ) + 88) ^ 2 * (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb 2
    linarith only [h1]
  have hT_eq : (T : ℝ) = 6 * (10 : ℝ) ^ 50 * (w : ℝ) ^ 20 * (h_eff : ℝ) ^ 2 := by
    dsimp only [T]; push_cast; rw [quadU_cast_eq]; ring
  have hR_step : (300000 : ℝ) * (R₀ : ℝ) ^ 2 ≤ (48 * (10 : ℝ) ^ 9) * (d : ℝ) * (b : ℝ) := by
    calc (300000 : ℝ) * (R₀ : ℝ) ^ 2 ≤ (300000 : ℝ) * (160000 * (d : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hR (by norm_num)
      _ = (48 * (10 : ℝ) ^ 9) * (d : ℝ) * (b : ℝ) := by ring
  have hstep1 : (300000 : ℝ) * (R₀ : ℝ) ^ 2 * ((T : ℝ) * (b : ℝ)) ≤
      (48 * (10 : ℝ) ^ 9) * (d : ℝ) * (b : ℝ) * ((T : ℝ) * (b : ℝ)) :=
    mul_le_mul_of_nonneg_right hR_step (by positivity)
  have hL_nn : 0 ≤ Real.log ((H : ℝ) + 2) + (d : ℝ) := by positivity
  have hwlog_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))
  calc (300000 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)
      = (300000 : ℝ) * (R₀ : ℝ) ^ 2 * ((T : ℝ) * (b : ℝ)) := by ring
    _ ≤ (48 * (10 : ℝ) ^ 9) * (d : ℝ) * (b : ℝ) * ((T : ℝ) * (b : ℝ)) := hstep1
    _ = (48 * (10 : ℝ) ^ 9 * (6 * (10 : ℝ) ^ 50)) * (w : ℝ) ^ 20 * (d : ℝ) * (h_eff : ℝ) ^ 2 * (b : ℝ) ^ 2 := by
        rw [hT_eq]; ring
    _ ≤ (2 * (10 : ℝ) ^ 63 / 49) * (w : ℝ) ^ 20 * (d : ℝ) *
          (49 * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2) *
          ((Real.log (w : ℝ) + 88) ^ 2 *
            (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2) := by
        have hconst : (48 * (10 : ℝ) ^ 9 * (6 * (10 : ℝ) ^ 50) : ℝ) ≤ 2 * (10 : ℝ) ^ 63 / 49 := by
          norm_num
        gcongr
    _ = quadC_irred_core a D * (d : ℝ) * (Real.log ((H : ℝ) + 2) + (d : ℝ)) ^ 2 *
          (Real.log ((d : ℝ) * Real.log ((H : ℝ) + 2) + 100)) ^ 2 := by
        unfold quadC_irred_core; ring

private lemma exp_four_ge_36 : (36 : ℝ) ≤ Real.exp 4 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1 4
  rw [← Real.exp_nat_mul] at hpow
  push_cast at hpow
  rw [mul_one] at hpow
  linarith only [hpow, (by norm_num : (36 : ℝ) ≤ (2.7 : ℝ) ^ 4)]

private lemma exp_three_ge_12 : (12 : ℝ) ≤ Real.exp 3 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1 3
  rw [← Real.exp_nat_mul] at hpow
  push_cast at hpow
  rw [mul_one] at hpow
  linarith only [hpow, (by norm_num : (12 : ℝ) ≤ (2.7 : ℝ) ^ 3)]

private structure QuadGSAssume (a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ) : Prop where
  ha : 2 ≤ a
  hD : ¬ IsSquare D
  hd1 : 1 ≤ d
  hH1 : 1 ≤ H
  hw : 10 ≤ w
  hwD : D ≤ w
  hα_w : max 1 ‖(((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)‖ ≤ (w : ℝ)
  hloga_w : Real.log (a : ℝ) ≤ (w : ℝ)
  ha_exp : (a : ℝ) ≤ Real.exp (w : ℝ)
  hh5 : 5 ≤ h_eff
  hd_h : d ≤ h_eff
  hdH_exp : ((d : ℝ) + 1) * (H : ℝ) ≤ Real.exp (h_eff : ℝ)
  hb85 : 85 ≤ b
  hw_exp : (w : ℝ) ≤ Real.exp (b : ℝ)
  hh_exp : (h_eff : ℝ) ≤ Real.exp (b : ℝ)
  hb_100 : (b : ℝ) ≤ 100 * (w : ℝ) * (h_eff : ℝ)
  hR100 : 100 ≤ R₀
  hdb_R0 : 10000 * d * b ≤ R₀ ^ 2
  hR_u : R₀ ≤ u
  hu1 : 1 ≤ u
  hhu : h_eff ≤ u
  hu_exp : (u : ℝ) ≤ Real.exp (12 * (b : ℝ))
  hu_cast : (u : ℝ) = (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ)
  hR₁ : R₁ = 64 * R₀
  hT : T = 6 * u ^ 2
  hK : K = 6 * R₀ * u
  hL : L = 6 * R₀ * u
  hq_lb : K * R₀ + L * R₀ + d ≤ d * q_deg
  hq_ub : d * q_deg ≤ K * R₀ + L * R₀ + 2 * d
  hMrad_ge5 : 5 ≤ (u : ℝ) / (256 * (w : ℝ) ^ 3)
  hMrad_62 : 2 / ((u : ℝ) / (256 * (w : ℝ) ^ 3) - 1) ≤ Real.exp (-62)
  hMrad_b : 2 / ((u : ℝ) / (256 * (w : ℝ) ^ 3) - 1) ≤ Real.exp (-(1 / 2 : ℝ) * (b : ℝ))

private lemma quadGSAssume_mk (a D d H : ℕ) (ha : 2 ≤ a) (hD : ¬ IsSquare D)
    (hd1 : 1 ≤ d) (hH1 : 1 ≤ H) :
    let w := quadW a D
    let h_eff := quadH d H
    let b := quadB w d H
    let R₀ := quadR0 d b
    let R₁ := 64 * R₀
    let u := quadU w h_eff
    let T : ℕ := 6 * u ^ 2
    let K := 6 * R₀ * u
    let L := 6 * R₀ * u
    let q_deg := (K * R₀ + L * R₀) / d + 2
    QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg := by
  intro w h_eff b R₀ R₁ u T K L q_deg
  have hw := quadW_ten_le a D
  have hR := quadR0_sq_bounds w d H hw hd1 hH1
  have hM := quadMrad_bounds w d H hw hd1 hH1
  have hhu : h_eff ≤ u := by
    have hpos : 1 ≤ 10 ^ 25 * w ^ 10 :=
      Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < 10)) (Nat.pow_pos (by omega))
    dsimp only [u, quadU]
    exact Nat.le_mul_of_pos_left h_eff hpos
  have hq_lb : K * R₀ + L * R₀ + d ≤ d * q_deg := by
    dsimp only [q_deg]
    have hlt := Nat.lt_mul_div_succ (K * R₀ + L * R₀) hd1
    calc K * R₀ + L * R₀ + d
        ≤ d * ((K * R₀ + L * R₀) / d + 1) + d := Nat.add_le_add_right (Nat.le_of_lt hlt) d
      _ = d * ((K * R₀ + L * R₀) / d + 2) := by ring
  have hq_ub : d * q_deg ≤ K * R₀ + L * R₀ + 2 * d := by
    dsimp only [q_deg]
    have hle := Nat.mul_div_le (K * R₀ + L * R₀) d
    calc d * ((K * R₀ + L * R₀) / d + 2)
        = d * ((K * R₀ + L * R₀) / d) + 2 * d := by ring
      _ ≤ K * R₀ + L * R₀ + 2 * d := Nat.add_le_add_right hle (2 * d)
  exact
    { ha := ha
      hD := hD
      hd1 := hd1
      hH1 := hH1
      hw := hw
      hwD := quadW_D_le a D
      hα_w := quadW_alpha_le a D
      hloga_w := quadW_log_a_le a D
      ha_exp := quadW_a_le_exp a D
      hh5 := quadH_five_le d H
      hd_h := by have := quadH_d_add_four_le d H hd1 hH1; omega
      hdH_exp := quadH_exp_bound d H
      hb85 := quadB_eighty_five_le w d H
      hw_exp := quadB_w_le_exp w d H (by have := quadW_ten_le a D; omega)
      hh_exp := quadB_h_le_exp w d H hd1 hH1
      hb_100 := quadB_le_100_w_h w d H hw hd1 hH1
      hR100 := hR.1
      hdb_R0 := hR.2.1
      hR_u := hR.2.2.2
      hu1 := one_le_quadU (by have := quadW_ten_le a D; omega) (by have := quadH_five_le d H; omega)
      hhu := hhu
      hu_exp := quadU_exp_le w d H hw hd1 hH1
      hu_cast := quadU_cast_eq w h_eff
      hR₁ := rfl
      hT := rfl
      hK := rfl
      hL := rfl
      hq_lb := hq_lb
      hq_ub := hq_ub
      hMrad_ge5 := hM.1
      hMrad_62 := hM.2.1
      hMrad_b := hM.2.2 }

private lemma quadgs_pigeon_exps {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg) :
    let M_Q := ((d + 1) * H) ^ q_deg
    ((K * L * d : ℕ) : ℝ) ^ (2 * d) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    ((K + D * L : ℕ) : ℝ) ^ (2 * d * T) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    (a : ℝ) ^ (2 * d * (K * R₁ + D * L * R₁)) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    (M_Q : ℝ) ^ (2 * d) ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
  intro M_Q
  have hdb_real : (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by
    have h1 : (10000 : ℝ) * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hp.hdb_R0
    linarith
  have hT_pos : 1 ≤ T := by rw [hp.hT]; exact Nat.mul_pos (by omega) (pow_pos hp.hu1 2)
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hT_eq : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hp.hT]; push_cast; rfl
  have hb_real : (85 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.hb85
  have hKLd_exp : ((K * L * d : ℕ) : ℝ) ^ (2 * d) ≤
      Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hKLd_le : ((K * L * d : ℕ) : ℝ) ≤ Real.exp (53 * (b : ℝ)) := by
      have h1 : ((K * L * d : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 * (d : ℝ) := by
        rw [hp.hK, hp.hL]; push_cast; ring
      have h36 : (36 : ℝ) ≤ Real.exp (4 * (b : ℝ)) :=
        exp_four_ge_36.trans (Real.exp_le_exp.mpr (by linarith only [hb_real]))
      have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hR_u
      have hdu : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hp.hd_h
      have hR4 : (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 4 := by
        have hsq : (R₀ : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRu 2
        calc (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2
            ≤ (u : ℝ) ^ 2 * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = (u : ℝ) ^ 4 := by ring
      have hdu' : (d : ℝ) ≤ Real.exp (b : ℝ) := hdu.trans hp.hh_exp
      have hu4 : (u : ℝ) ^ 4 ≤ (Real.exp (12 * (b : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg u) hp.hu_exp 4
      have hmul1 : 36 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) ≤ Real.exp (4 * (b : ℝ)) * (u : ℝ) ^ 4 :=
        mul_le_mul h36 hR4 (by positivity) (by positivity)
      have hmul2 : Real.exp (4 * (b : ℝ)) * (u : ℝ) ^ 4 ≤
          Real.exp (4 * (b : ℝ)) * (Real.exp (12 * (b : ℝ))) ^ 4 :=
        mul_le_mul_of_nonneg_left hu4 (Real.exp_pos _).le
      calc ((K * L * d : ℕ) : ℝ) = 36 * ((R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2) * (d : ℝ) := by rw [h1]; ring
        _ ≤ (Real.exp (4 * (b : ℝ)) * (Real.exp (12 * (b : ℝ))) ^ 4) * Real.exp (b : ℝ) :=
            mul_le_mul (hmul1.trans hmul2) hdu' (Nat.cast_nonneg d) (by positivity)
        _ = Real.exp (53 * (b : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
    have hexp_le : ((2 * d : ℕ) : ℝ) * (53 * (b : ℝ)) ≤ (1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      have h1 : ((2 * d : ℕ) : ℝ) * (53 * (b : ℝ)) = 106 * ((d : ℝ) * (b : ℝ)) := by push_cast; ring
      nlinarith only [h1, hdb_real, hT_real, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 by positivity]
    calc ((K * L * d : ℕ) : ℝ) ^ (2 * d)
        ≤ (Real.exp (53 * (b : ℝ))) ^ (2 * d) := pow_le_pow_left₀ (Nat.cast_nonneg _) hKLd_le _
      _ = Real.exp (((2 * d : ℕ) : ℝ) * (53 * (b : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr hexp_le
  have hKDL_exp : ((K + D * L : ℕ) : ℝ) ^ (2 * d * T) ≤
      Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hKDL_le : ((K + D * L : ℕ) : ℝ) ≤ Real.exp (28 * (b : ℝ)) := by
      have h1 : ((K + D * L : ℕ) : ℝ) = 6 * ((D : ℝ) + 1) * (R₀ : ℝ) * (u : ℝ) := by
        rw [hp.hK, hp.hL]; push_cast; ring
      have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
        exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
      have h12 : (12 : ℝ) ≤ Real.exp (3 * (b : ℝ)) :=
        exp_three_ge_12.trans (Real.exp_le_exp.mpr (by linarith only [hb_real]))
      have hRu : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hR_u
      have hu2 : (u : ℝ) ^ 2 ≤ (Real.exp (12 * (b : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg u) hp.hu_exp 2
      calc ((K + D * L : ℕ) : ℝ) = 6 * ((D : ℝ) + 1) * (R₀ : ℝ) * (u : ℝ) := h1
        _ ≤ 6 * (2 * (w : ℝ)) * (u : ℝ) * (u : ℝ) := by gcongr
        _ = 12 * (w : ℝ) * (u : ℝ) ^ 2 := by ring
        _ ≤ Real.exp (3 * (b : ℝ)) * Real.exp (b : ℝ) * (Real.exp (12 * (b : ℝ))) ^ 2 :=
            mul_le_mul (mul_le_mul h12 hp.hw_exp (Nat.cast_nonneg w) (Real.exp_pos _).le)
              hu2 (by positivity) (by positivity)
        _ = Real.exp (28 * (b : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
    have hexp_le : ((2 * d * T : ℕ) : ℝ) * (28 * (b : ℝ)) ≤ (1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      have h1 : ((2 * d * T : ℕ) : ℝ) * (28 * (b : ℝ)) = 56 * ((d : ℝ) * (b : ℝ)) * (T : ℝ) := by
        push_cast; ring
      nlinarith only [h1, hdb_real, hT_real]
    calc ((K + D * L : ℕ) : ℝ) ^ (2 * d * T)
        ≤ (Real.exp (28 * (b : ℝ))) ^ (2 * d * T) := pow_le_pow_left₀ (Nat.cast_nonneg _) hKDL_le _
      _ = Real.exp (((2 * d * T : ℕ) : ℝ) * (28 * (b : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr hexp_le
  have ha_R1_exp : (a : ℝ) ^ (2 * d * (K * R₁ + D * L * R₁)) ≤
      Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hKDL_le : ((2 * d * (K * R₁ + D * L * R₁) : ℕ) : ℝ) * (w : ℝ) ≤
        (1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      have hsum : ((K * R₁ + D * L * R₁ : ℕ) : ℝ) = 384 * ((D : ℝ) + 1) * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
        rw [hp.hK, hp.hL, hp.hR₁]; push_cast; ring
      have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
        exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
      have hdh : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hp.hd_h
      have hT_big : (15360 : ℝ) * (w : ℝ) ^ 2 * (h_eff : ℝ) * (u : ℝ) ≤ (T : ℝ) := by
        have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
        have h1 : (15360 : ℝ) * (w : ℝ) ^ 2 * (h_eff : ℝ) ≤
            6 * (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ) := by
          have hw2 : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h15 : (15360 : ℝ) ≤ 6 * (10 : ℝ) ^ 25 := by norm_num
          gcongr
        have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
        calc (15360 : ℝ) * (w : ℝ) ^ 2 * (h_eff : ℝ) * (u : ℝ)
            ≤ (6 * (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ)) * (u : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hu_nn
          _ = 6 * ((10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ)) * (u : ℝ) := by ring
          _ = 6 * (u : ℝ) ^ 2 := by rw [← hp.hu_cast]; ring
          _ = (T : ℝ) := hT_eq.symm
      calc ((2 * d * (K * R₁ + D * L * R₁) : ℕ) : ℝ) * (w : ℝ)
          = 2 * (d : ℝ) * (384 * ((D : ℝ) + 1) * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (w : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, hsum]; push_cast; ring
        _ ≤ 2 * (h_eff : ℝ) * (384 * (2 * (w : ℝ)) * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (w : ℝ) := by gcongr
        _ = (R₀ : ℝ) ^ 2 * (1536 * (w : ℝ) ^ 2 * (h_eff : ℝ) * (u : ℝ)) := by ring
        _ ≤ (R₀ : ℝ) ^ 2 * ((1 / 10 : ℝ) * (T : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (by linarith only [hT_big]) (by positivity)
        _ = (1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by ring
    calc (a : ℝ) ^ (2 * d * (K * R₁ + D * L * R₁))
        ≤ (Real.exp (w : ℝ)) ^ (2 * d * (K * R₁ + D * L * R₁)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg a) hp.ha_exp _
      _ = Real.exp (((2 * d * (K * R₁ + D * L * R₁) : ℕ) : ℝ) * (w : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr hKDL_le
  have hMQ_exp : (M_Q : ℝ) ^ (2 * d) ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hexp_le : ((2 * d * q_deg : ℕ) : ℝ) * (h_eff : ℝ) ≤ 5 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      have h1 : ((2 * d * q_deg : ℕ) : ℝ) ≤ 2 * (12 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * (d : ℝ)) := by
        have hKL_eq : ((K * R₀ + L * R₀ + 2 * d : ℕ) : ℝ) = 12 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * (d : ℝ) := by
          rw [hp.hK, hp.hL]; push_cast; ring
        have hcast : (d : ℝ) * (q_deg : ℝ) ≤ 12 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * (d : ℝ) := by
          have h0 : ((d * q_deg : ℕ) : ℝ) ≤ ((K * R₀ + L * R₀ + 2 * d : ℕ) : ℝ) := by
            exact_mod_cast hp.hq_ub
          rw [Nat.cast_mul] at h0
          linarith only [h0, hKL_eq]
        calc ((2 * d * q_deg : ℕ) : ℝ) = 2 * ((d : ℝ) * (q_deg : ℝ)) := by push_cast; ring
          _ ≤ 2 * (12 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * (d : ℝ)) := by linarith only [hcast]
      have hd_R : (d : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
        have h10k : d ≤ 10000 * d * b := by
          have hb1 : 1 ≤ 10000 * b := by have := hp.hb85; omega
          calc d = d * 1 := (Nat.mul_one d).symm
            _ ≤ d * (10000 * b) := Nat.mul_le_mul_left d hb1
            _ = 10000 * d * b := by ring
        exact_mod_cast h10k.trans hp.hdb_R0
      have hh_u : (h_eff : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hhu
      have h2 : ((2 * d * q_deg : ℕ) : ℝ) * (h_eff : ℝ) ≤ 28 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
        have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hu1
        have hdu' : (d : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) :=
          hd_R.trans (le_mul_of_one_le_right (by positivity) hu1R)
        calc ((2 * d * q_deg : ℕ) : ℝ) * (h_eff : ℝ)
            ≤ 2 * (12 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * (d : ℝ)) * (h_eff : ℝ) := by gcongr
          _ ≤ 2 * (12 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * ((R₀ : ℝ) ^ 2 * (u : ℝ))) * (u : ℝ) := by gcongr
          _ = 28 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by ring
      nlinarith only [h2, hT_eq, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 by positivity]
    calc (M_Q : ℝ) ^ (2 * d) = (((d : ℝ) + 1) * (H : ℝ)) ^ (2 * d * q_deg) := by
          dsimp only [M_Q]; push_cast; rw [← pow_mul]; congr 1; ring
      _ ≤ (Real.exp (h_eff : ℝ)) ^ (2 * d * q_deg) := pow_le_pow_left₀ (by positivity) hp.hdH_exp _
      _ = Real.exp (((2 * d * q_deg : ℕ) : ℝ) * (h_eff : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (5 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr hexp_le
  exact ⟨hKLd_exp, hKDL_exp, ha_R1_exp, hMQ_exp⟩

private lemma quadgs_BQ_and_circle {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg) :
    let M_coeff : ℕ := K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)
    let M_Q : ℕ := ((d + 1) * H) ^ q_deg
    let B_pigeon : ℕ := (4 * M_coeff * M_Q + 1) ^ 2
    let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
    let B_Q : ℝ := 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
      (((d : ℝ) + 1) * (H : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d
    (B_pigeon : ℝ) ^ d ≤ Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    B_Q ≤ Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    ∀ c : Fin K × Fin L × Fin d → ℤ, (∀ p, (c p).natAbs ≤ B_pigeon) →
      ∀ z : ℂ, ‖z‖ ≤ (u : ℝ) / (256 * (w : ℝ) ^ 3) * (((D + 1) * R₁ + 1 : ℕ) : ℝ) →
        ‖auxFnQuad a D c α₀ z‖ ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
  intro M_coeff M_Q B_pigeon α₀ B_Q
  have hdb_real : (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by
    have h1 : (10000 : ℝ) * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hp.hdb_R0
    linarith
  have hT_pos : 1 ≤ T := by rw [hp.hT]; exact Nat.mul_pos (by omega) (pow_pos hp.hu1 2)
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hT_eq : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hp.hT]; push_cast; rfl
  have hR0_real : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hp.hR100
  obtain ⟨hKLd_exp, hKDL_exp, ha_R1_exp, hMQ_exp⟩ := quadgs_pigeon_exps hp
  have ha_R0_exp : (a : ℝ) ^ (2 * d * (K * R₀ + D * L * R₀)) ≤
      Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : 2 * d * (K * R₀ + D * L * R₀) ≤ 2 * d * (K * R₁ + D * L * R₁) := by
      have : R₀ ≤ R₁ := by rw [hp.hR₁]; omega
      gcongr
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by have := hp.ha; omega : 1 ≤ a)
    exact (pow_le_pow_right₀ ha1 h1).trans ha_R1_exp
  have hBp_d_exp : (B_pigeon : ℝ) ^ d ≤ Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hMcoeff_ge1 : 1 ≤ M_coeff := by
      dsimp only [M_coeff]
      have hK1 : 1 ≤ K := by
        rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
      have hL1 : 1 ≤ L := by
        rw [hp.hL]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK1 hL1) hp.hd1)
        (Nat.pow_pos (by omega : 1 ≤ K + D * L))) (Nat.pow_pos (by have := hp.ha; omega : 0 < a))
    have hMQ_ge1 : 1 ≤ M_Q := by
      dsimp only [M_Q]; exact Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) hp.hH1)
    have hBp_le : B_pigeon ≤ 25 * M_coeff ^ 2 * M_Q ^ 2 := by
      have hprod1 : 1 ≤ M_coeff * M_Q := Nat.mul_pos hMcoeff_ge1 hMQ_ge1
      have hC₀ : 4 * M_coeff * M_Q + 1 ≤ 5 * M_coeff * M_Q := by nlinarith
      calc B_pigeon = (4 * M_coeff * M_Q + 1) ^ 2 := rfl
        _ ≤ (5 * M_coeff * M_Q) ^ 2 := Nat.pow_le_pow_left hC₀ 2
        _ = 25 * M_coeff ^ 2 * M_Q ^ 2 := by ring
    have h25_exp : (25 : ℝ) ^ d ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h25e : (25 : ℝ) ≤ Real.exp 4 := by linarith only [exp_four_ge_36]
      have hexp4d : 4 * (d : ℝ) ≤ (1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
        have hd_R : (d : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by
          have : 10000 * d ≤ R₀ ^ 2 := by
            have hb1 : 1 ≤ b := by have := hp.hb85; omega
            exact (Nat.le_mul_of_pos_right (10000 * d) hb1).trans hp.hdb_R0
          have h1 : (10000 : ℝ) * (d : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast this
          linarith
        nlinarith only [hd_R, hT_real]
      calc (25 : ℝ) ^ d ≤ (Real.exp 4) ^ d := pow_le_pow_left₀ (by norm_num) h25e d
        _ = Real.exp ((d : ℝ) * 4) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hexp4d])
    have hMc_2d : (M_coeff : ℝ) ^ (2 * d) ≤ Real.exp ((3 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h_eq : (M_coeff : ℝ) ^ (2 * d) =
          ((K * L * d : ℕ) : ℝ) ^ (2 * d) * ((K + D * L : ℕ) : ℝ) ^ (2 * d * T) *
            (a : ℝ) ^ (2 * d * (K * R₀ + D * L * R₀)) := by
        dsimp only [M_coeff]; push_cast; ring
      rw [h_eq]
      have hm1 := mul_le_mul hKLd_exp hKDL_exp (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 ha_R0_exp (by positivity) (by positivity)
      refine hm2.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hBp_real : (B_pigeon : ℝ) ^ d ≤
        (25 : ℝ) ^ d * (M_coeff : ℝ) ^ (2 * d) * (M_Q : ℝ) ^ (2 * d) := by
      have h1 : (B_pigeon : ℝ) ^ d ≤ ((25 * M_coeff ^ 2 * M_Q ^ 2 : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hBp_le) d
      calc (B_pigeon : ℝ) ^ d ≤ ((25 * M_coeff ^ 2 * M_Q ^ 2 : ℕ) : ℝ) ^ d := h1
        _ = (25 : ℝ) ^ d * (M_coeff : ℝ) ^ (2 * d) * (M_Q : ℝ) ^ (2 * d) := by push_cast; ring
    have hm1 := mul_le_mul h25_exp hMc_2d (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hMQ_exp (by positivity) (by positivity)
    have h54 : (25 : ℝ) ^ d * (M_coeff : ℝ) ^ (2 * d) * (M_Q : ℝ) ^ (2 * d) ≤
        Real.exp ((54 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      refine hm2.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (B_pigeon : ℝ) ^ d ≤ Real.exp ((54 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          hBp_real.trans h54
      _ ≤ Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
  have hBQ_exp : B_Q ≤ Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hsmall : 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
        (((d : ℝ) + 1) * (H : ℝ)) ^ d * (d : ℝ) ^ d ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h2d : 2 * ((d : ℝ) + 1) ≤ Real.exp (4 * (d : ℝ)) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hnat : 2 * (d + 1) ≤ 2 ^ (2 * d + 2) := by
          have := Nat.lt_pow_self (by norm_num : 1 < 2) (n := 2 * d + 1)
          have hpow : 2 ^ (2 * d + 2) = 2 * 2 ^ (2 * d + 1) := by ring
          omega
        have hlin : 2 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * d + 2) := by exact_mod_cast hnat
        have hpow := hlin.trans (pow_le_pow_left₀ (by norm_num) h2e (2 * d + 2))
        rw [← Real.exp_nat_mul] at hpow
        have hexp : ((2 * d + 2 : ℕ) : ℝ) * 1 ≤ 4 * (d : ℝ) := by
          have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hp.hd1
          push_cast; linarith
        exact hpow.trans (Real.exp_le_exp.mpr hexp)
      have hwd : (w : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (b : ℝ)) := by
        calc (w : ℝ) ^ d ≤ (Real.exp (b : ℝ)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg w) hp.hw_exp d
          _ = Real.exp ((d : ℝ) * (b : ℝ)) := by rw [← Real.exp_nat_mul]
      have hdHd : (((d : ℝ) + 1) * (H : ℝ)) ^ d ≤ Real.exp ((d : ℝ) * (h_eff : ℝ)) := by
        calc (((d : ℝ) + 1) * (H : ℝ)) ^ d ≤ (Real.exp (h_eff : ℝ)) ^ d :=
              pow_le_pow_left₀ (by positivity) hp.hdH_exp d
          _ = Real.exp ((d : ℝ) * (h_eff : ℝ)) := by rw [← Real.exp_nat_mul]
      have hdd : (d : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (h_eff : ℝ)) := by
        have h1 : (d : ℝ) ≤ Real.exp (h_eff : ℝ) := by
          have : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hp.hd_h
          exact this.trans (by linarith only [Real.add_one_le_exp (h_eff : ℝ)])
        calc (d : ℝ) ^ d ≤ (Real.exp (h_eff : ℝ)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg d) h1 d
          _ = Real.exp ((d : ℝ) * (h_eff : ℝ)) := by rw [← Real.exp_nat_mul]
      have hsum_le : 4 * (d : ℝ) + (d : ℝ) * (b : ℝ) + (d : ℝ) * (h_eff : ℝ) + (d : ℝ) * (h_eff : ℝ) ≤
          (R₀ : ℝ) ^ 2 * (T : ℝ) := by
        have hdh : (d : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hp.hd_h
        have hhu : (h_eff : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hhu
        have hdh_T : (d : ℝ) * (h_eff : ℝ) ≤ (u : ℝ) ^ 2 := by
          calc (d : ℝ) * (h_eff : ℝ) ≤ (h_eff : ℝ) * (h_eff : ℝ) :=
                mul_le_mul_of_nonneg_right hdh (Nat.cast_nonneg _)
            _ ≤ (u : ℝ) * (u : ℝ) := mul_le_mul hhu hhu (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            _ = (u : ℝ) ^ 2 := by ring
        have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := hp.hb85; omega : 1 ≤ b)
        have h4d : 4 * (d : ℝ) ≤ 4 * ((d : ℝ) * (b : ℝ)) := by
          have h1 : (4 : ℝ) * (d : ℝ) * 1 ≤ 4 * (d : ℝ) * (b : ℝ) :=
            mul_le_mul_of_nonneg_left hb1R (by positivity)
          linarith only [h1]
        have hR100sq : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR0_real]
        have hT_ge_u : (u : ℝ) ^ 2 ≤ (T : ℝ) / 6 := by linarith only [hT_eq]
        have hdb_T : (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) / 10000 := by
          calc (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := hdb_real
            _ = ((R₀ : ℝ) ^ 2 / 10000) * 1 := by ring
            _ ≤ ((R₀ : ℝ) ^ 2 / 10000) * (T : ℝ) :=
                mul_le_mul_of_nonneg_left hT_real (by positivity)
            _ = (R₀ : ℝ) ^ 2 * (T : ℝ) / 10000 := by ring
        have hdh_R : (d : ℝ) * (h_eff : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) / 60000 := by
          have hR_one : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by linarith only [hR100sq]
          calc (d : ℝ) * (h_eff : ℝ) ≤ (T : ℝ) / 6 := by linarith only [hdh_T, hT_ge_u]
            _ = 1 * ((T : ℝ) / 6) := by ring
            _ ≤ ((R₀ : ℝ) ^ 2 / 10000) * ((T : ℝ) / 6) :=
                mul_le_mul_of_nonneg_right hR_one (by positivity)
            _ = (R₀ : ℝ) ^ 2 * (T : ℝ) / 60000 := by ring
        linarith only [h4d, hdb_T, hdh_R, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
      have hm1 := mul_le_mul h2d hwd (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hdHd (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hdd (by positivity) (by positivity)
      refine hm3.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, one_mul]
      exact Real.exp_le_exp.mpr hsum_le
    calc B_Q = (2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
          (((d : ℝ) + 1) * (H : ℝ)) ^ d * (d : ℝ) ^ d) * (B_pigeon : ℝ) ^ d := by
          dsimp only [B_Q]; ring
      _ ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ)) * Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul hsmall hBp_d_exp (by positivity) (by positivity)
      _ = Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hBp_d_exp, hBQ_exp, fun c hc_bd z hz => ?_⟩
  let r_rad : ℝ := (u : ℝ) / (256 * (w : ℝ) ^ 3) * (((D + 1) * R₁ + 1 : ℕ) : ℝ)
  have hr_rad_nn : 0 ≤ r_rad := by positivity
  have haux : ‖auxFnQuad a D c α₀ z‖ ≤
      ((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (max 1 ‖α₀‖) ^ d *
        Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * r_rad) :=
    norm_auxFnQuad_le (α := α₀) c hc_bd hr_rad_nn hz
  have hKLd1 : ((K * L * d : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hK1 : 1 ≤ K := by
      rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
    have hL1 : 1 ≤ L := by
      rw [hp.hL]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
    have hKLd_ge1 : (1 : ℝ) ≤ ((K * L * d : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1 hL1) hp.hd1
    have h1 : ((K * L * d : ℕ) : ℝ) ≤ ((K * L * d : ℕ) : ℝ) ^ (2 * d) :=
      le_self_pow₀ hKLd_ge1 (by have := hp.hd1; omega)
    exact h1.trans hKLd_exp
  have hBp1 : (B_pigeon : ℝ) ≤ Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (B_pigeon : ℝ) ≤ (B_pigeon : ℝ) ^ d :=
      le_self_pow₀ (by exact_mod_cast Nat.one_le_pow 2 _ (Nat.succ_pos _)) (by have := hp.hd1; omega)
    exact h1.trans hBp_d_exp
  have hmax_w : (max 1 ‖α₀‖) ^ d ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (max 1 ‖α₀‖) ^ d ≤ (w : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hp.hα_w d
    have h2 : (w : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (b : ℝ)) := by
      calc (w : ℝ) ^ d ≤ (Real.exp (b : ℝ)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg w) hp.hw_exp d
        _ = Real.exp ((d : ℝ) * (b : ℝ)) := by rw [← Real.exp_nat_mul]
    have h3 : (d : ℝ) * (b : ℝ) ≤ (1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      nlinarith only [hdb_real, hT_real, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 by positivity]
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr h3))
  have hcircle : ((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * r_rad ≤
      2 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by have := hp.ha; omega : 1 ≤ a)
    have hlog_eq : Real.log (max 1 (a : ℝ)) ≤ (w : ℝ) := by
      rw [max_eq_right ha1]; exact hp.hloga_w
    have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
      exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
    have hr1 : (((D + 1) * R₁ + 1 : ℕ) : ℝ) ≤ 129 * (w : ℝ) * (R₀ : ℝ) := by
      have hnat : (D + 1) * R₁ + 1 ≤ 2 * w * (64 * R₀) + w * R₀ := by
        have h1 : 1 ≤ w * R₀ := Nat.mul_pos (by have := hp.hw; omega) (by have := hp.hR100; omega)
        have h2 : (D + 1) * R₁ ≤ 2 * w * (64 * R₀) := by
          rw [hp.hR₁]; have := hp.hwD; have := hp.hw; nlinarith
        omega
      have hr' : (((D + 1) * R₁ + 1 : ℕ) : ℝ) ≤ ((2 * w * (64 * R₀) + w * R₀ : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      exact hr'.trans_eq (by push_cast; ring)
    have hsumKL : (K : ℝ) + (D : ℝ) * (L : ℝ) ≤ 12 * (w : ℝ) * (R₀ : ℝ) * (u : ℝ) := by
      have h_eq : (K : ℝ) + (D : ℝ) * (L : ℝ) = 6 * ((D : ℝ) + 1) * (R₀ : ℝ) * (u : ℝ) := by
        rw [hp.hK, hp.hL]; push_cast; ring
      calc (K : ℝ) + (D : ℝ) * (L : ℝ)
          = 6 * ((D : ℝ) + 1) * (R₀ : ℝ) * (u : ℝ) := h_eq
        _ ≤ 6 * (2 * (w : ℝ)) * (R₀ : ℝ) * (u : ℝ) := by gcongr
        _ = 12 * (w : ℝ) * (R₀ : ℝ) * (u : ℝ) := by ring
    have hlog_nn : 0 ≤ Real.log (max 1 (a : ℝ)) := Real.log_nonneg (le_max_left 1 _)
    have hw_ne : (w : ℝ) ≠ 0 := by exact_mod_cast (by have := hp.hw; omega : w ≠ 0)
    calc ((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * r_rad
        ≤ (12 * (w : ℝ) * (R₀ : ℝ) * (u : ℝ)) * (w : ℝ) *
            ((u : ℝ) / (256 * (w : ℝ) ^ 3) * (129 * (w : ℝ) * (R₀ : ℝ))) := by
          dsimp only [r_rad]; gcongr
      _ = ((w : ℝ) ^ 3 * (1548 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2)) / ((w : ℝ) ^ 3 * 256) := by
          have hinv : (256 * (w : ℝ) ^ 3)⁻¹ = ((w : ℝ) ^ 3 * 256)⁻¹ := by congr 1; ring
          simp only [div_eq_mul_inv, hinv]
          ring
      _ = (1548 / 256 : ℝ) * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
          rw [mul_div_mul_left _ _ (pow_ne_zero 3 hw_ne)]
          ring
      _ ≤ 12 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by gcongr; norm_num
      _ = 2 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by rw [hT_eq]; ring
  have hm1 := mul_le_mul hKLd1 hBp1 (by positivity) (by positivity)
  have hm2 := mul_le_mul hm1 hmax_w (by positivity) (by positivity)
  have hm3 := mul_le_mul hm2 (Real.exp_le_exp.mpr hcircle) (by positivity) (by positivity)
  calc ‖auxFnQuad a D c α₀ z‖
      ≤ ((K * L * d : ℕ) : ℝ) * (B_pigeon : ℝ) * (max 1 ‖α₀‖) ^ d *
          Real.exp (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (max 1 (a : ℝ)) * r_rad) := haux
    _ ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
          Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
          Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
          Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := hm3
    _ = Real.exp ((92 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]

private lemma quadgs_N_bounds {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg) :
    let N : ℕ := 2 * (K * R₁ + L * R₁ + d)
    ((N : ℝ) * ((b : ℝ) + 1) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    ((N : ℝ) * (h_eff : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    ((N : ℝ) + 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    ((N : ℝ) + 1 ≤ Real.exp (44 * (b : ℝ))) := by
  intro N
  have hT_eq : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hp.hT]; push_cast; rfl
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hp.hR100
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hu1
  have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
  have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hp.hh5
  have hb85 : (85 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.hb85
  have hdu : (d : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hd_h.trans hp.hhu
  have hR_u : (R₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hR_u
  have hN_eq : (N : ℝ) = 1536 * (R₀ : ℝ) ^ 2 * (u : ℝ) + 2 * (d : ℝ) := by
    dsimp only [N]; rw [hp.hK, hp.hL, hp.hR₁]; push_cast; ring
  have hd_R2u : (d : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by
    calc (d : ℝ) ≤ 1 * (u : ℝ) := by linarith only [hdu]
      _ ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith only [hR100]) (by positivity)
  have hone_R2u : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) := by nlinarith only [hR100, hu1]
  have hN_le : (N : ℝ) ≤ 1538 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by linarith only [hN_eq, hd_R2u]
  have hN1_le : (N : ℝ) + 1 ≤ 1539 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by linarith only [hN_le, hone_R2u]
  have hw_pow10 : (10 : ℝ) ^ 10 ≤ (w : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hw10 10
  have h1539_u : (1539 : ℝ) ≤ 6 * (u : ℝ) := by
    have hbig : (1539 : ℝ) ≤ 6 * ((10 : ℝ) ^ 25 * (10 : ℝ) ^ 10 * 5) := by norm_num
    have hwh : (10 : ℝ) ^ 25 * (10 : ℝ) ^ 10 * 5 ≤ (u : ℝ) := by
      rw [hp.hu_cast]; gcongr
    linarith only [hbig, hwh]
  have hb_mul : (307600 : ℝ) * (w : ℝ) * (h_eff : ℝ) ≤ 6 * (u : ℝ) := by
    have h1 : (307600 : ℝ) ≤ 6 * (10 : ℝ) ^ 25 * (w : ℝ) ^ 9 := by
      have hw9 : (10 : ℝ) ^ 9 ≤ (w : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hw10 9
      nlinarith only [hw9, show (307600 : ℝ) ≤ 6 * (10 : ℝ) ^ 25 * (10 : ℝ) ^ 9 by norm_num]
    calc (307600 : ℝ) * (w : ℝ) * (h_eff : ℝ)
        ≤ (6 * (10 : ℝ) ^ 25 * (w : ℝ) ^ 9) * (w : ℝ) * (h_eff : ℝ) := by gcongr
      _ = 6 * ((10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ)) := by ring
      _ = 6 * (u : ℝ) := by rw [← hp.hu_cast]
  have hb_plus : (N : ℝ) * ((b : ℝ) + 1) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have hb2 : (b : ℝ) + 1 ≤ 200 * (w : ℝ) * (h_eff : ℝ) := by linarith only [hp.hb_100, hb85]
    calc (N : ℝ) * ((b : ℝ) + 1)
        ≤ (1538 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (200 * (w : ℝ) * (h_eff : ℝ)) := by gcongr
      _ = (R₀ : ℝ) ^ 2 * (u : ℝ) * (307600 * (w : ℝ) * (h_eff : ℝ)) := by ring
      _ ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) * (6 * (u : ℝ)) := by gcongr
      _ = (R₀ : ℝ) ^ 2 * (T : ℝ) := by rw [hT_eq]; ring
  have hh_mul : (N : ℝ) * (h_eff : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    have h1 : 1538 * (h_eff : ℝ) ≤ 6 * (u : ℝ) := by
      have hwh : 1538 ≤ 6 * (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 := by
        nlinarith only [hw_pow10, show (1538 : ℝ) ≤ 6 * (10 : ℝ) ^ 25 * (10 : ℝ) ^ 10 by norm_num]
      calc 1538 * (h_eff : ℝ) ≤ (6 * (10 : ℝ) ^ 25 * (w : ℝ) ^ 10) * (h_eff : ℝ) := by gcongr
        _ = 6 * ((10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ)) := by ring
        _ = 6 * (u : ℝ) := by rw [← hp.hu_cast]
    calc (N : ℝ) * (h_eff : ℝ)
        ≤ (1538 * (R₀ : ℝ) ^ 2 * (u : ℝ)) * (h_eff : ℝ) := by gcongr
      _ = (R₀ : ℝ) ^ 2 * (u : ℝ) * (1538 * (h_eff : ℝ)) := by ring
      _ ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) * (6 * (u : ℝ)) := by gcongr
      _ = (R₀ : ℝ) ^ 2 * (T : ℝ) := by rw [hT_eq]; ring
  have hN1_RT : (N : ℝ) + 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
    calc (N : ℝ) + 1 ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) * 1539 := by linarith only [hN1_le]
      _ ≤ (R₀ : ℝ) ^ 2 * (u : ℝ) * (6 * (u : ℝ)) := by gcongr
      _ = (R₀ : ℝ) ^ 2 * (T : ℝ) := by rw [hT_eq]; ring
  have hN1_exp : (N : ℝ) + 1 ≤ Real.exp (44 * (b : ℝ)) := by
    have h1539_exp : (1539 : ℝ) ≤ Real.exp (8 * (b : ℝ)) := by
      have h1 : (2.7 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 8
      rw [← Real.exp_nat_mul] at h1
      have h2 : (1539 : ℝ) ≤ Real.exp 8 := by
        have h3 : (1539 : ℝ) ≤ (2.7 : ℝ) ^ 8 := by norm_num
        push_cast at h1; rw [mul_one] at h1; linarith only [h1, h3]
      exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
    have hR0_exp : (R₀ : ℝ) ≤ Real.exp (12 * (b : ℝ)) := hR_u.trans hp.hu_exp
    have hR02_exp : (R₀ : ℝ) ^ 2 ≤ (Real.exp (12 * (b : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_exp 2
    have hm1 := mul_le_mul h1539_exp hR02_exp (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hp.hu_exp (Nat.cast_nonneg _) (by positivity)
    refine hN1_le.trans (hm2.trans_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    push_cast; congr 1; ring
  exact ⟨hb_plus, hh_mul, hN1_RT, hN1_exp⟩

private lemma quadgs_UV_W_deg_norm {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg)
    (c : Fin K × Fin L × Fin d → ℤ)
    (hc_bd : ∀ p, (c p).natAbs ≤
      (4 * (K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)) *
        (((d + 1) * H) ^ q_deg) + 1) ^ 2)
    {r s t : ℕ} (hr : r ≤ R₁) (hs : s ≤ R₁) (ht : t < T) :
    let U := derivPolyU a D c r s t
    let V := derivPolyV a D c r s t
    let W := U ^ 2 - Polynomial.C (D : ℤ) * V ^ 2
    let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
    U.natDegree ≤ 2 * (K * R₁ + L * R₁ + d) ∧
    V.natDegree ≤ 2 * (K * R₁ + L * R₁ + d) ∧
    W.natDegree ≤ 2 * (K * R₁ + L * R₁ + d) ∧
    (polyNorm U : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    (polyNorm V : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    (polyNorm W : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧
    ‖Polynomial.aeval α₀ U - (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V‖ ≤
      Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
  intro U V W α₀
  have hD2 : 2 ≤ D := two_le_of_not_isSquare hp.hD
  have hD1 : 1 ≤ D := by omega
  have ha1 : 1 ≤ a := by have := hp.ha; omega
  have hUdeg : U.natDegree ≤ K * R₁ + L * R₁ + d := natDegree_derivPolyU_le a D c hr hs t
  have hVdeg : V.natDegree ≤ K * R₁ + L * R₁ + d := natDegree_derivPolyV_le a D c hr hs t
  have hUdeg2 : U.natDegree ≤ 2 * (K * R₁ + L * R₁ + d) := by omega
  have hVdeg2 : V.natDegree ≤ 2 * (K * R₁ + L * R₁ + d) := by omega
  have hWdeg2 : W.natDegree ≤ 2 * (K * R₁ + L * R₁ + d) := by
    dsimp only [W]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_pow_le.trans (by omega)
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_pow_le.trans (by omega)
  obtain ⟨hKLd_exp, hKDL_exp, ha_R1_exp, _⟩ := quadgs_pigeon_exps hp
  obtain ⟨hBp_d_exp, _, _⟩ := quadgs_BQ_and_circle hp
  have hT_pos : 1 ≤ T := by rw [hp.hT]; exact Nat.mul_pos (by omega) (pow_pos hp.hu1 2)
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hp.hR100
  have hdb_real : (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by
    have h1 : (10000 : ℝ) * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hp.hdb_R0
    linarith
  have hlen_bound : ∀ P_len : ℕ,
      P_len ≤ K * L * d * (K + D * L) ^ T * a ^ (K * R₁ + D * L * R₁) *
        (4 * (K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)) *
          (((d + 1) * H) ^ q_deg) + 1) ^ 2 →
      (P_len : ℝ) ^ (2 * d) ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro P_len hP_len
    let B_pigeon : ℕ :=
      (4 * (K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)) *
        (((d + 1) * H) ^ q_deg) + 1) ^ 2
    have hP_cast : (P_len : ℝ) ≤
        ((K * L * d : ℕ) : ℝ) * ((K + D * L : ℕ) : ℝ) ^ T *
          (a : ℝ) ^ (K * R₁ + D * L * R₁) * (B_pigeon : ℝ) := by
      dsimp only [B_pigeon]
      exact_mod_cast hP_len
    have hpow : (P_len : ℝ) ^ (2 * d) ≤
        ((K * L * d : ℕ) : ℝ) ^ (2 * d) * ((K + D * L : ℕ) : ℝ) ^ (2 * d * T) *
          (a : ℝ) ^ (2 * d * (K * R₁ + D * L * R₁)) * (B_pigeon : ℝ) ^ (2 * d) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_cast (2 * d)
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm T (2 * d), mul_comm (K * R₁ + D * L * R₁) (2 * d)]
    have hBp2d : (B_pigeon : ℝ) ^ (2 * d) ≤ Real.exp (14 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      calc (B_pigeon : ℝ) ^ (2 * d) = ((B_pigeon : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ (Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hBp_d_exp 2
        _ = Real.exp (14 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have hm1 := mul_le_mul hKLd_exp hKDL_exp (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 ha_R1_exp (by positivity) (by positivity)
    have hm3 := mul_le_mul hm2 hBp2d (by positivity) (by positivity)
    refine hpow.trans (hm3.trans ?_)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
  have hUlen2d : (polyLen U : ℝ) ^ (2 * d) ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
    hlen_bound (polyLen U) (polyLen_derivPolyU_le ha1 hD1 c hc_bd hr hs ht.le)
  have hVlen2d : (polyLen V : ℝ) ^ (2 * d) ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
    hlen_bound (polyLen V) (polyLen_derivPolyV_le ha1 hD1 c hc_bd hr hs ht.le)
  have hUVlen_1 : ∀ P_len : ℝ, 0 ≤ P_len → P_len ^ (2 * d) ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) →
      P_len ^ d ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) ∧ P_len ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro P_len hP0 hP2d
    by_cases h1 : P_len ≤ 1
    · have hexp1 : (1 : ℝ) ≤ Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
        Real.one_le_exp (by positivity)
      exact ⟨(pow_le_one₀ hP0 h1).trans hexp1, h1.trans hexp1⟩
    · push Not at h1
      have hd_le_2d : P_len ^ d ≤ P_len ^ (2 * d) :=
        pow_le_pow_right₀ h1.le (by omega)
      have h1_le_2d : P_len ≤ P_len ^ (2 * d) :=
        le_self_pow₀ h1.le (by have := hp.hd1; omega : 2 * d ≠ 0)
      exact ⟨hd_le_2d.trans hP2d, h1_le_2d.trans hP2d⟩
  obtain ⟨hUlen_d, hUlen_1⟩ := hUVlen_1 (polyLen U : ℝ) (Nat.cast_nonneg _) hUlen2d
  obtain ⟨hVlen_d, hVlen_1⟩ := hUVlen_1 (polyLen V : ℝ) (Nat.cast_nonneg _) hVlen2d
  have hUnorm_d : (polyNorm U : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (polyNorm U : ℝ) ^ d ≤ (polyLen U : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast polyNorm_le_polyLen U) d
    refine h1.trans (hUlen_d.trans (Real.exp_le_exp.mpr ?_))
    nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
  have hVnorm_d : (polyNorm V : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (polyNorm V : ℝ) ^ d ≤ (polyLen V : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast polyNorm_le_polyLen V) d
    refine h1.trans (hVlen_d.trans (Real.exp_le_exp.mpr ?_))
    nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
  have hWnorm_d : (polyNorm W : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hWlen : polyLen W ≤ polyLen U ^ 2 + D * polyLen V ^ 2 := by
      dsimp only [W]
      have hneg : polyLen (-(Polynomial.C (D : ℤ) * V ^ 2)) = polyLen (Polynomial.C (D : ℤ) * V ^ 2) := by
        unfold polyLen; simp
      have h1 : polyLen (U ^ 2) ≤ polyLen U ^ 2 := polyLen_pow_le U 2
      have h2 : polyLen (Polynomial.C (D : ℤ) * V ^ 2) ≤ D * polyLen V ^ 2 := by
        refine (polyLen_mul_le _ _).trans ?_
        rw [polyLen_C, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left D (polyLen_pow_le V 2)
      rw [sub_eq_add_neg]
      exact (polyLen_add_le _ _).trans (by rw [hneg]; exact Nat.add_le_add h1 h2)
    have hW_real : (polyNorm W : ℝ) ≤ ((D : ℝ) + 1) * max (polyLen U : ℝ) (polyLen V : ℝ) ^ 2 := by
      have hnorm : (polyNorm W : ℝ) ≤ (polyLen U : ℝ) ^ 2 + (D : ℝ) * (polyLen V : ℝ) ^ 2 := by
        exact_mod_cast (polyNorm_le_polyLen W).trans hWlen
      have hmaxU : (polyLen U : ℝ) ^ 2 ≤ max (polyLen U : ℝ) (polyLen V : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) 2
      have hmaxV : (polyLen V : ℝ) ^ 2 ≤ max (polyLen U : ℝ) (polyLen V : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) 2
      nlinarith only [hnorm, hmaxU, hmaxV, show (0 : ℝ) ≤ (D : ℝ) by positivity]
    have hW_powd : (polyNorm W : ℝ) ^ d ≤
        ((D : ℝ) + 1) ^ d * (max (polyLen U : ℝ) (polyLen V : ℝ)) ^ (2 * d) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_real d
      refine h1.trans_eq ?_
      rw [mul_pow, ← pow_mul]
    have hD1_exp : ((D : ℝ) + 1) ^ d ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
        exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h1 : (D : ℝ) + 1 ≤ Real.exp ((b : ℝ) + 1) := by
        rw [Real.exp_add]
        exact hDw.trans (mul_le_mul h2e hp.hw_exp (Nat.cast_nonneg _) (by positivity) |>.trans_eq (by ring))
      have hpowd : ((D : ℝ) + 1) ^ d ≤ Real.exp ((d : ℝ) * ((b : ℝ) + 1)) := by
        calc ((D : ℝ) + 1) ^ d ≤ (Real.exp ((b : ℝ) + 1)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
          _ = Real.exp ((d : ℝ) * ((b : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
      have hexp : (d : ℝ) * ((b : ℝ) + 1) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := hp.hb85; omega : 1 ≤ b)
        have hd_b : (d : ℝ) * ((b : ℝ) + 1) ≤ 2 * ((d : ℝ) * (b : ℝ)) := by
          nlinarith only [hb1, show (0 : ℝ) ≤ (d : ℝ) by positivity]
        nlinarith only [hd_b, hdb_real, hT_real, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 by positivity]
      exact hpowd.trans (Real.exp_le_exp.mpr (by linarith only [hexp]))
    have hmax2d : (max (polyLen U : ℝ) (polyLen V : ℝ)) ^ (2 * d) ≤
        Real.exp (15 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      rcases le_total (polyLen U : ℝ) (polyLen V : ℝ) with h | h
      · rw [max_eq_right h]; exact hVlen2d
      · rw [max_eq_left h]; exact hUlen2d
    have hm := mul_le_mul hD1_exp hmax2d (by positivity) (by positivity)
    refine hW_powd.trans (hm.trans_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hdiff_eval : ‖Polynomial.aeval α₀ U - (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V‖ ≤
      Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hN_b := (quadgs_N_bounds hp).1
    have hα_bd : (max 1 ‖α₀‖) ^ (K * R₁ + L * R₁ + d) ≤ Real.exp ((1 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h1 : (max 1 ‖α₀‖) ^ (K * R₁ + L * R₁ + d) ≤ (Real.exp (b : ℝ)) ^ (K * R₁ + L * R₁ + d) :=
        pow_le_pow_left₀ (by positivity) (hp.hα_w.trans hp.hw_exp) _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have h2 : (((K * R₁ + L * R₁ + d : ℕ) : ℝ)) * (b : ℝ) ≤
          (1 / 2 : ℝ) * (((2 * (K * R₁ + L * R₁ + d) : ℕ) : ℝ) * ((b : ℝ) + 1)) := by
        push_cast; nlinarith only [show (0 : ℝ) ≤ (K : ℝ) * (R₁ : ℝ) + (L : ℝ) * (R₁ : ℝ) + (d : ℝ) by positivity]
      linarith only [h2, hN_b]
    have hUlen_exp : (polyLen U : ℝ) ≤ Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      let B_pigeon : ℕ :=
        (4 * (K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)) *
          (((d + 1) * H) ^ q_deg) + 1) ^ 2
      have h1 : (polyLen U : ℝ) ≤ ((K * L * d : ℕ) : ℝ) * ((K + D * L : ℕ) : ℝ) ^ T *
          (a : ℝ) ^ (K * R₁ + D * L * R₁) * (B_pigeon : ℝ) := by
        dsimp only [B_pigeon]
        exact_mod_cast polyLen_derivPolyU_le ha1 hD1 c hc_bd hr hs ht.le
      have hKLd1 : ((K * L * d : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have hK1 : 1 ≤ K := by rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
        have hL1 : 1 ≤ L := by rw [hp.hL]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
        have hge1 : (1 : ℝ) ≤ ((K * L * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1 hL1) hp.hd1
        exact (le_self_pow₀ hge1 (by have := hp.hd1; omega)).trans hKLd_exp
      have hKDL1 : ((K + D * L : ℕ) : ℝ) ^ T ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have hK1 : 1 ≤ K := by rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
        have hge1 : (1 : ℝ) ≤ ((K + D * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + D * L)
        have hle : T ≤ 2 * d * T := by
          have := hp.hd1
          calc T = 1 * T := (Nat.one_mul T).symm
            _ ≤ (2 * d) * T := Nat.mul_le_mul_right T (by omega)
            _ = 2 * d * T := by ring
        exact (pow_le_pow_right₀ hge1 hle).trans hKDL_exp
      have ha1_exp : (a : ℝ) ^ (K * R₁ + D * L * R₁) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hle : K * R₁ + D * L * R₁ ≤ 2 * d * (K * R₁ + D * L * R₁) := by
          have := hp.hd1; exact Nat.le_mul_of_pos_left _ (by omega)
        exact (pow_le_pow_right₀ ha1R hle).trans ha_R1_exp
      have hBp1 : (B_pigeon : ℝ) ≤ Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have hBp_ge1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by
          dsimp only [B_pigeon]; exact_mod_cast Nat.one_le_pow 2 _ (Nat.succ_pos _)
        have hpow_d : (B_pigeon : ℝ) ≤ (B_pigeon : ℝ) ^ d :=
          le_self_pow₀ hBp_ge1 (by have := hp.hd1; omega : d ≠ 0)
        exact hpow_d.trans hBp_d_exp
      have hm1 := mul_le_mul hKLd1 hKDL1 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 ha1_exp (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hBp1 (by positivity) (by positivity)
      refine h1.trans (hm3.trans ?_)
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    have hVlen_exp : (polyLen V : ℝ) ≤ Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      let B_pigeon : ℕ :=
        (4 * (K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)) *
          (((d + 1) * H) ^ q_deg) + 1) ^ 2
      have h1 : (polyLen V : ℝ) ≤ ((K * L * d : ℕ) : ℝ) * ((K + D * L : ℕ) : ℝ) ^ T *
          (a : ℝ) ^ (K * R₁ + D * L * R₁) * (B_pigeon : ℝ) := by
        dsimp only [B_pigeon]
        exact_mod_cast polyLen_derivPolyV_le ha1 hD1 c hc_bd hr hs ht.le
      have hKLd1 : ((K * L * d : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have hK1 : 1 ≤ K := by rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
        have hL1 : 1 ≤ L := by rw [hp.hL]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
        have hge1 : (1 : ℝ) ≤ ((K * L * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hK1 hL1) hp.hd1
        exact (le_self_pow₀ hge1 (by have := hp.hd1; omega)).trans hKLd_exp
      have hKDL1 : ((K + D * L : ℕ) : ℝ) ^ T ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have hge1 : (1 : ℝ) ≤ ((K + D * L : ℕ) : ℝ) := by
          have hK1 : 1 ≤ K := by rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by have := hp.hR100; omega)) hp.hu1
          exact_mod_cast (by omega : 1 ≤ K + D * L)
        have hle : T ≤ 2 * d * T := by
          have := hp.hd1
          calc T = 1 * T := (Nat.one_mul T).symm
            _ ≤ (2 * d) * T := Nat.mul_le_mul_right T (by omega)
            _ = 2 * d * T := by ring
        exact (pow_le_pow_right₀ hge1 hle).trans hKDL_exp
      have ha1_exp : (a : ℝ) ^ (K * R₁ + D * L * R₁) ≤ Real.exp ((1 / 10 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hle : K * R₁ + D * L * R₁ ≤ 2 * d * (K * R₁ + D * L * R₁) := by
          have := hp.hd1; exact Nat.le_mul_of_pos_left _ (by omega)
        exact (pow_le_pow_right₀ ha1R hle).trans ha_R1_exp
      have hBp1 : (B_pigeon : ℝ) ≤ Real.exp (7 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have hBp_ge1 : (1 : ℝ) ≤ (B_pigeon : ℝ) := by
          dsimp only [B_pigeon]; exact_mod_cast Nat.one_le_pow 2 _ (Nat.succ_pos _)
        have hpow_d : (B_pigeon : ℝ) ≤ (B_pigeon : ℝ) ^ d :=
          le_self_pow₀ hBp_ge1 (by have := hp.hd1; omega : d ≠ 0)
        exact hpow_d.trans hBp_d_exp
      have hm1 := mul_le_mul hKLd1 hKDL1 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 ha1_exp (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hBp1 (by positivity) (by positivity)
      refine h1.trans (hm3.trans ?_)
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    have hUeval : ‖Polynomial.aeval α₀ U‖ ≤ Real.exp ((17 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h1 := PiTower.PiTowerTrdegTwo.norm_aeval_le_polyLen α₀ U (le_max_left 1 _) (le_max_right 1 _) hUdeg
      have hm := mul_le_mul hUlen_exp hα_bd (by positivity) (by positivity)
      refine h1.trans (hm.trans_eq ?_)
      rw [← Real.exp_add]; congr 1; ring
    have hVeval : ‖Polynomial.aeval α₀ V‖ ≤ Real.exp ((17 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h1 := PiTower.PiTowerTrdegTwo.norm_aeval_le_polyLen α₀ V (le_max_left 1 _) (le_max_right 1 _) hVdeg
      have hm := mul_le_mul hVlen_exp hα_bd (by positivity) (by positivity)
      refine h1.trans (hm.trans_eq ?_)
      rw [← Real.exp_add]; congr 1; ring
    have hD1_exp : (1 : ℝ) + (D : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
        exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h1 : 1 + (D : ℝ) ≤ Real.exp ((b : ℝ) + 1) := by
        rw [Real.exp_add]
        have := mul_le_mul h2e hp.hw_exp (Nat.cast_nonneg _) (by positivity)
        linarith only [hDw, this]
      have hb_RT : (b : ℝ) + 1 ≤ (3 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := hp.hb85; omega : 1 ≤ b)
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hp.hd1
        have hbb : (b : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by nlinarith only [hdb_real, hd1R]
        have hR100sq : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR100]
        nlinarith only [hb1, hbb, hT_real, hR100sq]
      exact h1.trans (Real.exp_le_exp.mpr hb_RT)
    have hsqrt_le : Real.sqrt (D : ℝ) ≤ (D : ℝ) := real_sqrt_nat_le D
    calc ‖Polynomial.aeval α₀ U - (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V‖
        ≤ ‖Polynomial.aeval α₀ U‖ + ‖(Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V‖ := norm_sub_le _ _
      _ = ‖Polynomial.aeval α₀ U‖ + Real.sqrt (D : ℝ) * ‖Polynomial.aeval α₀ V‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ (1 + (D : ℝ)) * Real.exp ((17 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
          nlinarith only [hUeval, hVeval, hsqrt_le, show 0 ≤ ‖Polynomial.aeval α₀ V‖ by positivity]
      _ ≤ Real.exp ((3 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) * Real.exp ((17 / 2 : ℝ) * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hD1_exp (by positivity)
      _ = Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨hUdeg2, hVdeg2, hWdeg2, hUnorm_d, hVnorm_d, hWnorm_d, hdiff_eval⟩

private lemma quadgs_eval_le_of_dvd {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg)
    {Q P : Polynomial ℤ} (hQ_prim : Q.IsPrimitive)
    (hQ_eval : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ ≤
      Real.exp (-300000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)))
    (hP_deg : P.natDegree ≤ 2 * (K * R₁ + L * R₁ + d))
    (hP_norm_d : (polyNorm P : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hdvd : Q ∣ P) :
    ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) P‖ ≤
      Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
  let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
  let N : ℕ := 2 * (K * R₁ + L * R₁ + d)
  have htr := PiTower.Round8EffectivePiAndLogTwoMeasures.norm_aeval_le_of_dvd hQ_prim.ne_zero hP_deg hdvd α₀
  obtain ⟨hb_plus, _, hN1_RT, _⟩ := quadgs_N_bounds hp
  have hN1_sq : (((N + 1) ^ 2 : ℕ) : ℝ) ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (N : ℝ) + 1 ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
      hN1_RT.trans (by linarith only [Real.add_one_le_exp ((R₀ : ℝ) ^ 2 * (T : ℝ))])
    calc (((N + 1) ^ 2 : ℕ) : ℝ) = ((N : ℝ) + 1) ^ 2 := by push_cast; ring
      _ ≤ (Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have h2w_pow : (2 * max 1 ‖α₀‖) ^ N ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h2w : 2 * max 1 ‖α₀‖ ≤ Real.exp ((b : ℝ) + 1) := by
      rw [Real.exp_add]
      exact mul_le_mul h2e (hp.hα_w.trans hp.hw_exp) (by positivity) (by positivity) |>.trans_eq (by ring)
    have hpow : (2 * max 1 ‖α₀‖) ^ N ≤ Real.exp ((N : ℝ) * ((b : ℝ) + 1)) := by
      calc (2 * max 1 ‖α₀‖) ^ N ≤ (Real.exp ((b : ℝ) + 1)) ^ N := pow_le_pow_left₀ (by positivity) h2w N
        _ = Real.exp ((N : ℝ) * ((b : ℝ) + 1)) := by rw [← Real.exp_nat_mul]
    exact hpow.trans (Real.exp_le_exp.mpr hb_plus)
  have hP_norm_1 : (polyNorm P : ℝ) ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    by_cases hP0 : P = 0
    · subst hP0; simp [polyNorm_zero, (Real.exp_pos _).le]
    · have h1 : (1 : ℝ) ≤ (polyNorm P : ℝ) := by exact_mod_cast one_le_polyNorm_of_ne_zero hP0
      exact (le_self_pow₀ h1 (by have := hp.hd1; omega : d ≠ 0)).trans hP_norm_d
  have hm1 := mul_le_mul hN1_sq h2w_pow (by positivity) (by positivity)
  have hm2 := mul_le_mul hm1 hP_norm_1 (by positivity) (by positivity)
  have hm3 := mul_le_mul hm2 hQ_eval (norm_nonneg _) (by positivity)
  refine htr.trans (hm3.trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := hp.hb85; omega : 1 ≤ b)
  have h19 : 19 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) ≤ 100 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := by
    nlinarith only [hb1, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
  linarith only [h19]

private lemma quadgs_dvd_of_small_eval {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg)
    {Q P : Polynomial ℤ} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hd_eq : Q.natDegree = d) (hH_le : polyNorm Q ≤ H)
    (hQ_eval : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ ≤
      Real.exp (-300000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)))
    (hP_deg : P.natDegree ≤ 2 * (K * R₁ + L * R₁ + d))
    (hP_norm_d : (polyNorm P : ℝ) ^ d ≤ Real.exp (16 * (R₀ : ℝ) ^ 2 * (T : ℝ)))
    (hP_eval : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) P‖ ≤
      Real.exp (-35 * (R₀ : ℝ) ^ 2 * (T : ℝ))) :
    Q ∣ P := by
  by_contra hndvd
  let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
  let N : ℕ := 2 * (K * R₁ + L * R₁ + d)
  have hP_ne : P ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero Q)
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (P.map (Int.castRingHom ℚ)) :=
    hQ_irr.coprime_iff_not_dvd.mpr fun hdvdQ =>
      hndvd ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q P hQ_prim).mpr hdvdQ)
  obtain ⟨hb_plus, hh_mul, hN1_RT, hN1_exp⟩ := quadgs_N_bounds hp
  have hT_pos : 1 ≤ T := by rw [hp.hT]; exact Nat.mul_pos (by omega) (pow_pos hp.hu1 2)
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hp.hR100
  have hb85 : (85 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.hb85
  have hdb_real : (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 / 10000 := by
    have h1 : (10000 : ℝ) * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hp.hdb_R0
    linarith
  have hRT_ge1 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR100, hT_real]
  have hL2Q_exp : polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree ≤ Real.exp (h_eff : ℝ) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (Q.map (Int.castRingHom ℂ)) Q.natDegree
    have hsup : (Q.map (Int.castRingHom ℂ)).supNorm = (polyNorm Q : ℝ) := polySupNormInt_eq_polyNorm Q
    have hsq : Real.sqrt ((Q.natDegree : ℝ) + 1) ≤ (Q.natDegree : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree]) (by norm_num)⟩
    have hH_real : (polyNorm Q : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_le
    rw [hsup, hd_eq] at h1
    rw [hd_eq] at hsq
    rw [hd_eq]
    calc polyL2 (Q.map (Int.castRingHom ℂ)) d
        ≤ Real.sqrt ((d : ℝ) + 1) * (polyNorm Q : ℝ) := h1
      _ ≤ ((d : ℝ) + 1) * (H : ℝ) := mul_le_mul hsq hH_real (Nat.cast_nonneg _) (by positivity)
      _ ≤ Real.exp (h_eff : ℝ) := hp.hdH_exp
  have hL2P_bd : polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree ≤ ((N : ℝ) + 1) * (polyNorm P : ℝ) := by
    have h1 := polyL2_le_sqrt_mul_supNorm (P.map (Int.castRingHom ℂ)) P.natDegree
    have hsup : (P.map (Int.castRingHom ℂ)).supNorm = (polyNorm P : ℝ) := polySupNormInt_eq_polyNorm P
    have hsq : Real.sqrt ((P.natDegree : ℝ) + 1) ≤ (N : ℝ) + 1 := by
      have hsq1 : Real.sqrt ((P.natDegree : ℝ) + 1) ≤ (P.natDegree : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]) (by norm_num)⟩
      exact hsq1.trans (by exact_mod_cast Nat.add_le_add_right hP_deg 1)
    rw [hsup] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hL2P_powd : (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ d ≤
      Real.exp (17 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hN_d : ((N : ℝ) + 1) ^ d ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h1 : ((N : ℝ) + 1) ^ d ≤ Real.exp (44 * (d : ℝ) * (b : ℝ)) := by
        calc ((N : ℝ) + 1) ^ d ≤ (Real.exp (44 * (b : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hN1_exp d
          _ = Real.exp (44 * (d : ℝ) * (b : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : 44 * (d : ℝ) * (b : ℝ) ≤ 1 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
        nlinarith only [hdb_real, hT_real, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 by positivity]
      exact h1.trans (Real.exp_le_exp.mpr h2)
    have hpow := pow_le_pow_left₀ (polyL2_nonneg _ _) hL2P_bd d
    rw [mul_pow] at hpow
    have hm := mul_le_mul hN_d hP_norm_d (by positivity) (by positivity)
    refine hpow.trans (hm.trans_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have hL2P_powd1 : (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) ≤
      Real.exp (17 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hP1 : (1 : ℝ) ≤ ((N : ℝ) + 1) * (polyNorm P : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have h2 : (1 : ℝ) ≤ (polyNorm P : ℝ) := by exact_mod_cast one_le_polyNorm_of_ne_zero hP_ne
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hpow1 := pow_le_pow_left₀ (polyL2_nonneg _ _) hL2P_bd (Q.natDegree - 1)
    have hpow2 : (((N : ℝ) + 1) * (polyNorm P : ℝ)) ^ (Q.natDegree - 1) ≤
        (((N : ℝ) + 1) * (polyNorm P : ℝ)) ^ d :=
      pow_le_pow_right₀ hP1 (hd_eq ▸ Nat.sub_le _ _)
    have hpow3 : (((N : ℝ) + 1) * (polyNorm P : ℝ)) ^ d ≤ Real.exp (17 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      rw [mul_pow]
      have hN_d : ((N : ℝ) + 1) ^ d ≤ Real.exp (1 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have h1 : ((N : ℝ) + 1) ^ d ≤ Real.exp (44 * (d : ℝ) * (b : ℝ)) := by
          calc ((N : ℝ) + 1) ^ d ≤ (Real.exp (44 * (b : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hN1_exp d
            _ = Real.exp (44 * (d : ℝ) * (b : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h2 : 44 * (d : ℝ) * (b : ℝ) ≤ 1 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
          nlinarith only [hdb_real, hT_real, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 by positivity]
        exact h1.trans (Real.exp_le_exp.mpr h2)
      refine (mul_le_mul hN_d hP_norm_d (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    exact hpow1.trans (hpow2.trans hpow3)
  have hQ_pow_bd : ∀ m : ℕ, m ≤ N →
      (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ m ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro m hm
    calc (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ m
        ≤ (Real.exp (h_eff : ℝ)) ^ m := pow_le_pow_left₀ (polyL2_nonneg _ _) hL2Q_exp m
      _ ≤ (Real.exp (h_eff : ℝ)) ^ N := pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) hm
      _ = Real.exp ((N : ℝ) * (h_eff : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr hh_mul
  have hW_pow_N : ∀ m : ℕ, m ≤ N → (max 1 ‖α₀‖) ^ m ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro m hm
    have hbN : (N : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      have : (N : ℝ) * (b : ℝ) ≤ (N : ℝ) * ((b : ℝ) + 1) := by
        nlinarith only [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      exact this.trans hb_plus
    calc (max 1 ‖α₀‖) ^ m
        ≤ (Real.exp (b : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) (hp.hα_w.trans hp.hw_exp) m
      _ ≤ (Real.exp (b : ℝ)) ^ N := pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) hm
      _ = Real.exp ((N : ℝ) * (b : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr hbN
  have hW_pow_d : (max 1 ‖α₀‖) ^ (Q.natDegree - 1) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) :=
    hW_pow_N (Q.natDegree - 1) ((Nat.sub_le _ _).trans (hd_eq ▸ by omega))
  have hPdeg_exp : (P.natDegree : ℝ) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (P.natDegree : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hP_deg.trans (Nat.le_succ _)
    exact h1.trans (hN1_RT.trans (by linarith only [Real.add_one_le_exp ((R₀ : ℝ) ^ 2 * (T : ℝ))]))
  have hQdeg_exp : (Q.natDegree : ℝ) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h1 : (Q.natDegree : ℝ) ≤ (N : ℝ) + 1 := by
      rw [hd_eq]; exact_mod_cast (show d ≤ N + 1 by dsimp only [N]; omega)
    exact h1.trans (hN1_RT.trans (by linarith only [Real.add_one_le_exp ((R₀ : ℝ) ^ 2 * (T : ℝ))]))
  have hhalf_sq : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    have h1 : Real.exp (-2 : ℝ) = (Real.exp (-1 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; norm_num
    rw [h1]
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half' 2
    linarith only [h2]
  have hterm1 :
      (P.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P.natDegree - 1) *
        (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval α₀ Q‖ ≤ 1 / 4 := by
    have hW := hW_pow_N (P.natDegree - 1) ((Nat.sub_le _ _).trans hP_deg)
    have hL2Q := hQ_pow_bd (P.natDegree - 1) ((Nat.sub_le _ _).trans hP_deg)
    have hm1 := mul_le_mul hPdeg_exp hW (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hL2Q (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
    have hm3 := mul_le_mul hm2 (hd_eq ▸ hL2P_powd) (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
    have hm4 := mul_le_mul hm3 hQ_eval (norm_nonneg _) (by positivity)
    refine hm4.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hhalf_sq
    nlinarith only [hRT_ge1, hb85]
  have hterm2 :
      (Q.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (Q.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
        (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) *
        ‖Polynomial.aeval α₀ P‖ ≤ 1 / 4 := by
    have hL2Q := hQ_pow_bd P.natDegree hP_deg
    have hm1 := mul_le_mul hQdeg_exp hW_pow_d (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hL2Q (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
    have hm3 := mul_le_mul hm2 hL2P_powd1 (pow_nonneg (polyL2_nonneg _ _) _) (by positivity)
    have hm4 := mul_le_mul hm3 hP_eval (norm_nonneg _) (by positivity)
    refine hm4.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hhalf_sq
    nlinarith only [hRT_ge1]
  have hlt :
      (P.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (P.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ (P.natDegree - 1) *
        (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ Q.natDegree *
        ‖Polynomial.aeval α₀ Q‖ +
      (Q.natDegree : ℝ) * (max 1 ‖α₀‖) ^ (Q.natDegree - 1) *
        (polyL2 (Q.map (Int.castRingHom ℂ)) Q.natDegree) ^ P.natDegree *
        (polyL2 (P.map (Int.castRingHom ℂ)) P.natDegree) ^ (Q.natDegree - 1) *
        ‖Polynomial.aeval α₀ P‖ < 1 := by linarith only [hterm1, hterm2]
  exact two_poly_elimination_not_isCoprime (by rw [hd_eq]; have := hp.hd1; omega) α₀ hlt hcop

private lemma quadgs_r0_to_r1_deriv_bound {a D d H w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    (hp : QuadGSAssume a D d H w h_eff b R₀ R₁ u T K L q_deg)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hd_eq : Q.natDegree = d) (hH_le : polyNorm Q ≤ H)
    (hQ_eval : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ ≤
      Real.exp (-300000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)))
    (c : Fin K × Fin L × Fin d → ℤ)
    (hc_bd : ∀ p, (c p).natAbs ≤
      (4 * (K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)) *
        (((d + 1) * H) ^ q_deg) + 1) ^ 2)
    (hdvd_R0 : ∀ r < R₀, ∀ s < R₀, ∀ t < T,
      Q ∣ derivPolyU a D c r s t ∧ Q ∣ derivPolyV a D c r s t) :
    ∀ r₁ < R₁, ∀ s₁ < R₁, ∀ t₁ < T,
      ‖iteratedDeriv t₁ (auxFnQuad a D c (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ))
          (gridPt D r₁ s₁)‖ ≤
        Real.exp (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
  let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
  have hD2 : 2 ≤ D := two_le_of_not_isSquare hp.hD
  have hT_pos : 1 ≤ T := by rw [hp.hT]; exact Nat.mul_pos (by omega) (pow_pos hp.hu1 2)
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hp.hR100
  have hb85 : (85 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.hb85
  have hR0_le_R1 : R₀ ≤ R₁ := by rw [hp.hR₁]; omega
  have hw_pow_T : (w : ℝ) ^ T * (1 + (w : ℝ)) ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    have h1w : 1 + (w : ℝ) ≤ (w : ℝ) ^ 2 := by
      have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
      nlinarith only [hw10]
    have hpow : (w : ℝ) ^ T * (1 + (w : ℝ)) ≤ (Real.exp (b : ℝ)) ^ (T + 2) := by
      calc (w : ℝ) ^ T * (1 + (w : ℝ)) ≤ (w : ℝ) ^ T * (w : ℝ) ^ 2 := by gcongr
        _ = (w : ℝ) ^ (T + 2) := by rw [← pow_add]
        _ ≤ (Real.exp (b : ℝ)) ^ (T + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hw_exp _
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR100]
    have hT2 : ((T + 2 : ℕ) : ℝ) ≤ 2 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
      push_cast; nlinarith only [hR2, hT_real]
    nlinarith only [hT2, hb85]
  have hR0_deriv : ∀ z ∈ gridSet D R₀, ∀ t < T,
      ‖iteratedDeriv t (auxFnQuad a D c α₀) z‖ ≤
        Real.exp (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    intro z hz t ht
    obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    obtain ⟨hr, hs⟩ := hmem
    obtain ⟨hdegU, hdegV, _, hnormU, hnormV, _, _⟩ :=
      quadgs_UV_W_deg_norm hp c hc_bd (hr.le.trans hR0_le_R1) (hs.le.trans hR0_le_R1) ht
    obtain ⟨hdvdU, hdvdV⟩ := hdvd_R0 r hr s hs t ht
    have hUeval := quadgs_eval_le_of_dvd hp hQ_prim hQ_eval hdegU hnormU hdvdU
    have hVeval := quadgs_eval_le_of_dvd hp hQ_prim hQ_eval hdegV hnormV hdvdV
    have hspec := @iteratedDeriv_auxFnQuad_gridPt a D hp.ha K L d c r s t
    change iteratedDeriv t (auxFnQuad a D c α₀) (gridPt D r s) = _ at hspec
    rw [hspec, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by have := hp.ha; omega : 1 < a)
    have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha1.le
    rw [abs_of_nonneg hloga_nn]
    have hloga_pow : (Real.log (a : ℝ)) ^ t ≤ (w : ℝ) ^ T := by
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by have := hp.hw; omega : 1 ≤ w)
      exact (pow_le_pow_left₀ hloga_nn hp.hloga_w t).trans (pow_le_pow_right₀ hw1 ht.le)
    have hsqrt_le : Real.sqrt (D : ℝ) ≤ (w : ℝ) := (real_sqrt_nat_le D).trans (by exact_mod_cast hp.hwD)
    have hsum : ‖Polynomial.aeval α₀ (derivPolyU a D c r s t) +
          (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ (derivPolyV a D c r s t)‖ ≤
        (1 + (w : ℝ)) * Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have htri := norm_add_le (Polynomial.aeval α₀ (derivPolyU a D c r s t))
        ((Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ (derivPolyV a D c r s t))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
      nlinarith only [htri, hUeval, hVeval, hsqrt_le,
        show 0 ≤ ‖Polynomial.aeval α₀ (derivPolyV a D c r s t)‖ by positivity]
    have hmul := mul_le_mul hloga_pow hsum (norm_nonneg _) (by positivity)
    have hmul2 : (w : ℝ) ^ T * ((1 + (w : ℝ)) * Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) ≤
        Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
          Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      calc (w : ℝ) ^ T * ((1 + (w : ℝ)) * Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)))
          = ((w : ℝ) ^ T * (1 + (w : ℝ))) * Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by ring
        _ ≤ Real.exp (2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
            mul_le_mul_of_nonneg_right hw_pow_T (Real.exp_pos _).le
    refine hmul.trans (hmul2.trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]
  let r_c1 : ℝ := (((D + 1) * R₁ + 1 : ℕ) : ℝ)
  let M_rad : ℝ := (u : ℝ) / (256 * (w : ℝ) ^ 3)
  let δ₀ : ℝ := (((D + 1) * R₀ : ℕ) : ℝ)⁻¹
  have hcircle_bd : ∀ z : ℂ, ‖z‖ ≤ r_c1 →
      ‖auxFnQuad a D c α₀ z‖ ≤ Real.exp (-51 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro z hz
    have hR0_pos : 1 ≤ R₀ := by have := hp.hR100; omega
    have hDR0_pos : 1 ≤ (D + 1) * R₀ := Nat.mul_pos (Nat.succ_pos D) hR0_pos
    have hr_c1_ge1 : (1 : ℝ) ≤ r_c1 := by dsimp only [r_c1]; exact_mod_cast (by omega : 1 ≤ (D + 1) * R₁ + 1)
    have hr_c1_pos : 0 < r_c1 := lt_of_lt_of_le zero_lt_one hr_c1_ge1
    have hδ0_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ0_le1 : δ₀ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hDR0_pos)
    have hδ0_6r : δ₀ ≤ 6 * r_c1 := by linarith only [hδ0_le1, hr_c1_ge1]
    have hZ0_bd : ∀ x ∈ gridSet D R₀, ‖x‖ ≤ r_c1 := by
      intro x hx
      obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
      refine (norm_gridPt_le hmem.1.le hmem.2.le).trans ?_
      dsimp only [r_c1]
      exact_mod_cast (show (D + 1) * R₀ ≤ (D + 1) * R₁ + 1 by
        have := Nat.mul_le_mul_left (D + 1) hR0_le_R1; omega)
    have houter : ∀ w' : ℂ, ‖w'‖ = M_rad * r_c1 →
        ‖auxFnQuad a D c α₀ w'‖ ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) :=
      fun w' hw' => (quadgs_BQ_and_circle hp).2.2 c hc_bd w' (le_of_eq hw')
    have hsch := PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.approx_schwarz_interpolation_bound_mult_sep_rad
      (differentiable_auxFnQuad a D c α₀) (gridSet D R₀) (gridSet_nonempty hR0_pos)
      hT_pos hr_c1_pos hδ0_pos hδ0_le1 hδ0_6r hp.hMrad_ge5 hZ0_bd
      (gridSet_sep hp.hD hR0_pos) (Real.exp_pos _).le (Real.exp_pos _).le hR0_deriv houter hz
    have hcard : (gridSet D R₀).card = R₀ ^ 2 := gridSet_card hp.hD R₀
    have hmain_term : Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
        (2 / (M_rad - 1)) ^ ((gridSet D R₀).card * T) ≤
        Real.exp (-52 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      rw [hcard]
      have hM_nn : 0 ≤ 2 / (M_rad - 1) := by
        have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5
        have hsub : 0 ≤ M_rad - 1 := by linarith only [hM5]
        positivity
      have hpow : (2 / (M_rad - 1)) ^ (R₀ ^ 2 * T) ≤
          Real.exp (-62 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
        have h1 : (2 / (M_rad - 1)) ^ (R₀ ^ 2 * T) ≤ (Real.exp (-62)) ^ (R₀ ^ 2 * T) :=
          pow_le_pow_left₀ hM_nn hp.hMrad_62 (R₀ ^ 2 * T)
        rw [← Real.exp_nat_mul] at h1
        refine h1.trans_eq ?_
        push_cast; congr 1; ring
      have hm := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (10 * (R₀ : ℝ) ^ 2 * (T : ℝ))).le
      refine hm.trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    have herr_term : 2 * Real.exp (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
        ((gridSet D R₀).card : ℝ) * (2 : ℝ) ^ (((gridSet D R₀).card + 2) * T) *
        ((M_rad + 1) * r_c1 / δ₀) ^ (((gridSet D R₀).card + 2) * T) ≤
        Real.exp (-52 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hfactor_bd : 2 * ((M_rad + 1) * r_c1 / δ₀) ≤ Real.exp (50 * (b : ℝ)) := by
        have hM1 : M_rad + 1 ≤ 2 * (u : ℝ) := by
          have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
          have hw3_ge : (10 : ℝ) ^ 3 ≤ (w : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hw10 3
          have hw3 : (1 : ℝ) ≤ 256 * (w : ℝ) ^ 3 := by linarith only [hw3_ge]
          have hMu : M_rad ≤ (u : ℝ) := div_le_self (Nat.cast_nonneg _) hw3
          have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hu1
          linarith only [hMu, hu1]
        have hM1_exp : M_rad + 1 ≤ Real.exp (13 * (b : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h2b : (2 : ℝ) ≤ Real.exp (b : ℝ) :=
            h2e.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
          calc M_rad + 1 ≤ 2 * (u : ℝ) := hM1
            _ ≤ Real.exp (b : ℝ) * Real.exp (12 * (b : ℝ)) := mul_le_mul h2b hp.hu_exp (Nat.cast_nonneg _) (by positivity)
            _ = Real.exp (13 * (b : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
          exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
        have hrc_exp : r_c1 ≤ Real.exp (17 * (b : ℝ)) := by
          have h1 : r_c1 ≤ 129 * (w : ℝ) * (R₀ : ℝ) := by
            have hnat : (D + 1) * R₁ + 1 ≤ 2 * w * (64 * R₀) + w * R₀ := by
              have h1 : 1 ≤ w * R₀ := Nat.mul_pos (by have := hp.hw; omega) hR0_pos
              have h2 : (D + 1) * R₁ ≤ 2 * w * (64 * R₀) := by
                have hDw' : D + 1 ≤ 2 * w := by have := hp.hwD; have := hp.hw; omega
                calc (D + 1) * R₁ = (D + 1) * (64 * R₀) := by rw [hp.hR₁]
                  _ ≤ (2 * w) * (64 * R₀) := Nat.mul_le_mul_right _ hDw'
                  _ = 2 * w * (64 * R₀) := by ring
              omega
            have hcast : r_c1 ≤ ((2 * w * (64 * R₀) + w * R₀ : ℕ) : ℝ) := by
              dsimp only [r_c1]; exact_mod_cast hnat
            exact hcast.trans_eq (by push_cast; ring)
          have h129_exp : (129 : ℝ) ≤ Real.exp (4 * (b : ℝ)) := by
            have h36 : (129 : ℝ) ≤ (36 : ℝ) * 4 := by norm_num
            have hexp4 : (129 : ℝ) ≤ Real.exp 4 * Real.exp 2 := by
              have := exp_four_ge_36
              have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
                have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
                  _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith only [this, hexp2]
            have hexp6 : (129 : ℝ) ≤ Real.exp 6 := by
              rw [show (6 : ℝ) = 4 + 2 by norm_num, Real.exp_add]; exact hexp4
            exact hexp6.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
          have hR0_exp : (R₀ : ℝ) ≤ Real.exp (12 * (b : ℝ)) :=
            ((Nat.cast_le (α := ℝ)).mpr hp.hR_u).trans hp.hu_exp
          calc r_c1 ≤ 129 * (w : ℝ) * (R₀ : ℝ) := h1
            _ ≤ Real.exp (4 * (b : ℝ)) * Real.exp (b : ℝ) * Real.exp (12 * (b : ℝ)) :=
                mul_le_mul (mul_le_mul h129_exp hp.hw_exp (Nat.cast_nonneg _) (by positivity)) hR0_exp (Nat.cast_nonneg _) (by positivity)
            _ = Real.exp (17 * (b : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hδ_inv_exp : δ₀⁻¹ ≤ Real.exp (14 * (b : ℝ)) := by
          have h1 : δ₀⁻¹ = ((D : ℝ) + 1) * (R₀ : ℝ) := by dsimp only [δ₀]; rw [inv_inv]; push_cast; ring
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h2b : (2 : ℝ) ≤ Real.exp (b : ℝ) := h2e.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
          have hR0_exp : (R₀ : ℝ) ≤ Real.exp (12 * (b : ℝ)) :=
            ((Nat.cast_le (α := ℝ)).mpr hp.hR_u).trans hp.hu_exp
          calc δ₀⁻¹ = ((D : ℝ) + 1) * (R₀ : ℝ) := h1
            _ ≤ (2 * (w : ℝ)) * (R₀ : ℝ) := mul_le_mul_of_nonneg_right hDw (Nat.cast_nonneg _)
            _ ≤ (Real.exp (b : ℝ) * Real.exp (b : ℝ)) * Real.exp (12 * (b : ℝ)) :=
                mul_le_mul (mul_le_mul h2b hp.hw_exp (Nat.cast_nonneg _) (by positivity)) hR0_exp (Nat.cast_nonneg _) (by positivity)
            _ = Real.exp (14 * (b : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h2b : (2 : ℝ) ≤ Real.exp (b : ℝ) :=
          (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
            (Real.exp_le_exp.mpr (by linarith only [hb85]))
        have hprod_nn : 0 ≤ (M_rad + 1) * r_c1 * δ₀⁻¹ := by
          have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5; positivity
        have hm1 := mul_le_mul hM1_exp hrc_exp (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hδ_inv_exp (by positivity) (by positivity)
        calc 2 * ((M_rad + 1) * r_c1 / δ₀)
            = 2 * ((M_rad + 1) * r_c1 * δ₀⁻¹) := by rw [div_eq_mul_inv]
          _ ≤ Real.exp (b : ℝ) * (Real.exp (13 * (b : ℝ)) * Real.exp (17 * (b : ℝ)) * Real.exp (14 * (b : ℝ))) :=
              mul_le_mul h2b hm2 hprod_nn (by positivity)
          _ = Real.exp (45 * (b : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (50 * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hb85])
      have hcard2_exp : 2 * ((gridSet D R₀).card : ℝ) ≤ Real.exp (25 * (b : ℝ)) := by
        have h2b : (2 : ℝ) ≤ Real.exp (b : ℝ) :=
          (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
            (Real.exp_le_exp.mpr (by linarith only [hb85]))
        have hR0_exp : (R₀ : ℝ) ≤ Real.exp (12 * (b : ℝ)) :=
          ((Nat.cast_le (α := ℝ)).mpr hp.hR_u).trans hp.hu_exp
        have hR02 : ((gridSet D R₀).card : ℝ) = (R₀ : ℝ) ^ 2 := by rw [hcard]; push_cast; rfl
        rw [hR02]
        calc 2 * (R₀ : ℝ) ^ 2 ≤ Real.exp (b : ℝ) * (Real.exp (12 * (b : ℝ))) ^ 2 :=
              mul_le_mul h2b (pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_exp 2) (by positivity) (by positivity)
          _ = Real.exp (25 * (b : ℝ)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring
      have hpow_bd : (2 : ℝ) ^ (((gridSet D R₀).card + 2) * T) *
            ((M_rad + 1) * r_c1 / δ₀) ^ (((gridSet D R₀).card + 2) * T) ≤
          Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        rw [hcard, ← mul_pow]
        have hM_prod_nn : 0 ≤ 2 * ((M_rad + 1) * r_c1 / δ₀) := by
          have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5; positivity
        have h1 : (2 * ((M_rad + 1) * r_c1 / δ₀)) ^ ((R₀ ^ 2 + 2) * T) ≤
            (Real.exp (50 * (b : ℝ))) ^ ((R₀ ^ 2 + 2) * T) :=
          pow_le_pow_left₀ hM_prod_nn hfactor_bd _
        rw [← Real.exp_nat_mul] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hR2 : ((R₀ ^ 2 + 2) * T : ℕ) ≤ 2 * R₀ ^ 2 * T := by
          have hR100' : 100 ≤ R₀ := hp.hR100
          have : 2 ≤ R₀ ^ 2 := by nlinarith only [hR100']
          calc (R₀ ^ 2 + 2) * T ≤ (R₀ ^ 2 + R₀ ^ 2) * T := Nat.mul_le_mul_right T (by omega)
            _ = 2 * R₀ ^ 2 * T := by ring
        have hR2' : (((R₀ ^ 2 + 2) * T : ℕ) : ℝ) ≤ 2 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
          exact_mod_cast hR2
        calc (((R₀ ^ 2 + 2) * T : ℕ) : ℝ) * (50 * (b : ℝ))
            ≤ (2 * (R₀ : ℝ) ^ 2 * (T : ℝ)) * (50 * (b : ℝ)) := by gcongr
          _ ≤ 150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
              nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]
      have hpow_rhs_nn : 0 ≤ (2 : ℝ) ^ (((gridSet D R₀).card + 2) * T) *
          ((M_rad + 1) * r_c1 / δ₀) ^ (((gridSet D R₀).card + 2) * T) := by
        have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5; positivity
      calc 2 * Real.exp (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            ((gridSet D R₀).card : ℝ) * (2 : ℝ) ^ (((gridSet D R₀).card + 2) * T) *
            ((M_rad + 1) * r_c1 / δ₀) ^ (((gridSet D R₀).card + 2) * T)
          = Real.exp (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
              (2 * ((gridSet D R₀).card : ℝ)) *
              ((2 : ℝ) ^ (((gridSet D R₀).card + 2) * T) *
                ((M_rad + 1) * r_c1 / δ₀) ^ (((gridSet D R₀).card + 2) * T)) := by ring
        _ ≤ Real.exp (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            Real.exp (25 * (b : ℝ)) * Real.exp (150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hcard2_exp
              (Real.exp_pos (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))).le)
            hpow_bd hpow_rhs_nn (by positivity)
        _ = Real.exp (-299800 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) + 25 * (b : ℝ) +
              150 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (-52 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hb_RT : (b : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
              have h1 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR100, hT_real]
              calc (b : ℝ) = 1 * (b : ℝ) := (one_mul _).symm
                _ ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by ring
            have h52 : 52 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) ≤ 52 * ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
              nlinarith only [hb85, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
            nlinarith only [hb_RT, h52]
    have hsum := hsch.trans (add_le_add hmain_term herr_term)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h1RT : 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR100, hT_real]
    calc ‖auxFnQuad a D c α₀ z‖
        ≤ 2 * Real.exp (-52 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by linarith only [hsum]
      _ ≤ Real.exp 1 * Real.exp (-52 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (1 + -52 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := (Real.exp_add 1 _).symm
      _ ≤ Real.exp (-51 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := Real.exp_le_exp.mpr (by linarith only [h1RT])
  intro r₁ hr₁ s₁ hs₁ t₁ ht₁
  let z₁ : ℂ := gridPt D r₁ s₁
  have hsphere : ∀ z ∈ Metric.sphere z₁ 1, ‖auxFnQuad a D c α₀ z‖ ≤ Real.exp (-51 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro z hz
    refine hcircle_bd z ?_
    have hz1 : ‖z - z₁‖ = 1 := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
    have hz₁_le : ‖z₁‖ ≤ (((D + 1) * R₁ : ℕ) : ℝ) := norm_gridPt_le hr₁.le hs₁.le
    calc ‖z‖ = ‖(z - z₁) + z₁‖ := by congr 1; ring
      _ ≤ ‖z - z₁‖ + ‖z₁‖ := norm_add_le _ _
      _ ≤ 1 + (((D + 1) * R₁ : ℕ) : ℝ) := by linarith only [hz1, hz₁_le]
      _ = r_c1 := by dsimp only [r_c1]; push_cast; ring
  have hcauchy : ‖iteratedDeriv t₁ (auxFnQuad a D c α₀) z₁‖ ≤
      (t₁.factorial : ℝ) * Real.exp (-51 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t₁ zero_lt_one
      (differentiable_auxFnQuad a D c α₀).differentiableOn.diffContOnCl hsphere
    simpa only [one_pow, div_one] using h
  have hfac_exp : (t₁.factorial : ℝ) ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hfac_pow : ∀ m : ℕ, m.factorial ≤ m ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))
    have hfac_T : (t₁.factorial : ℝ) ≤ (T : ℝ) ^ T :=
      by exact_mod_cast (Nat.factorial_le ht₁.le).trans (hfac_pow T)
    have hT_exp : (T : ℝ) ≤ Real.exp (26 * (b : ℝ)) := by
      have h6_exp : (6 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 2
        rw [← Real.exp_nat_mul] at h1
        push_cast at h1; rw [mul_one] at h1; linarith only [h1, (by norm_num : (6 : ℝ) ≤ (2.7 : ℝ) ^ 2)]
      have h6b : (6 : ℝ) ≤ Real.exp (2 * (b : ℝ)) :=
        h6_exp.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
      have hu2_exp : (u : ℝ) ^ 2 ≤ (Real.exp (12 * (b : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hu_exp 2
      have hT_eq : (T : ℝ) = 6 * (u : ℝ) ^ 2 := by rw [hp.hT]; push_cast; rfl
      rw [hT_eq]
      calc 6 * (u : ℝ) ^ 2 ≤ Real.exp (2 * (b : ℝ)) * (Real.exp (12 * (b : ℝ))) ^ 2 :=
            mul_le_mul h6b hu2_exp (by positivity) (by positivity)
        _ = Real.exp (26 * (b : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring
    have hTT : (T : ℝ) ^ T ≤ Real.exp ((T : ℝ) * (26 * (b : ℝ))) := by
      calc (T : ℝ) ^ T ≤ (Real.exp (26 * (b : ℝ))) ^ T := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_exp T
        _ = Real.exp ((T : ℝ) * (26 * (b : ℝ))) := by rw [← Real.exp_nat_mul]
    have hdb_R0 : (10000 : ℝ) * (d : ℝ) * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by exact_mod_cast hp.hdb_R0
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hp.hd1
    have h26b : 26 * (b : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hdb_R0, hd1R, hb85]
    exact hfac_T.trans (hTT.trans (Real.exp_le_exp.mpr (by nlinarith only [h26b, hT_real])))
  have hderiv_50 : ‖iteratedDeriv t₁ (auxFnQuad a D c α₀) z₁‖ ≤
      Real.exp (-50 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    refine hcauchy.trans ((mul_le_mul_of_nonneg_right hfac_exp (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  let U := derivPolyU a D c r₁ s₁ t₁
  let V := derivPolyV a D c r₁ s₁ t₁
  let W := U ^ 2 - Polynomial.C (D : ℤ) * V ^ 2
  let P_plus : ℂ := Polynomial.aeval α₀ U + (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V
  let P_minus : ℂ := Polynomial.aeval α₀ U - (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by have := hp.ha; omega : 1 < a)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha1
  have hhalf_log : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
      by_contra hlt; push Not at hlt; nlinarith only [hlt, hsq]
    have h2a : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.ha
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
      _ ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) h2a
  have hspec := @iteratedDeriv_auxFnQuad_gridPt a D hp.ha K L d c r₁ s₁ t₁
  change iteratedDeriv t₁ (auxFnQuad a D c α₀) z₁ = (Real.log (a : ℝ) : ℂ) ^ t₁ * P_plus at hspec
  have hP_plus_49 : ‖P_plus‖ ≤ Real.exp (-49 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hlog_inv : (Real.log (a : ℝ))⁻¹ ^ t₁ ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h1 : (Real.log (a : ℝ))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hloga_pos (by norm_num)]; linarith only [hhalf_log]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hpow : (Real.log (a : ℝ))⁻¹ ^ t₁ ≤ (Real.exp 1) ^ T :=
        (pow_le_pow_left₀ (by positivity) (h1.trans h2e) t₁).trans
          (pow_le_pow_right₀ (Real.one_le_exp zero_le_one) ht₁.le)
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans (Real.exp_le_exp.mpr ?_)
      have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR100]
      nlinarith only [hR2, hT_real]
    have hP_eq : ‖P_plus‖ = (Real.log (a : ℝ))⁻¹ ^ t₁ * ‖iteratedDeriv t₁ (auxFnQuad a D c α₀) z₁‖ := by
      rw [hspec, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hloga_pos]
      have hne : (Real.log (a : ℝ)) ^ t₁ ≠ 0 := pow_ne_zero _ hloga_pos.ne'
      rw [inv_pow, inv_mul_cancel_left₀ hne]
    rw [hP_eq]
    have hm := mul_le_mul hlog_inv hderiv_50 (norm_nonneg _) (by positivity)
    refine hm.trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hdegU, hdegV, hdegW, hnormU_d, hnormV_d, hnormW_d, hP_minus_10⟩ :=
    quadgs_UV_W_deg_norm hp c hc_bd hr₁.le hs₁.le ht₁
  change ‖P_minus‖ ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) at hP_minus_10
  have hW_eq : Polynomial.aeval α₀ W = P_plus * P_minus := by
    have hsqrt_sq : (Real.sqrt (D : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
      have hR : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
      exact_mod_cast hR
    dsimp only [W, P_plus, P_minus]
    rw [map_sub, map_pow, map_mul, map_pow, Polynomial.aeval_C, eq_intCast, Int.cast_natCast]
    linear_combination (Polynomial.aeval α₀ V) ^ 2 * hsqrt_sq
  have hW_small : ‖Polynomial.aeval α₀ W‖ ≤ Real.exp (-35 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    rw [hW_eq, norm_mul]
    have hm := mul_le_mul hP_plus_49 hP_minus_10 (norm_nonneg _) (by positivity)
    refine hm.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
  have hdvdW : Q ∣ W :=
    quadgs_dvd_of_small_eval hp hQ_prim hQ_irr hd_eq hH_le hQ_eval hdegW hnormW_d hW_small
  have hW_eval_dvd : ‖P_plus‖ * ‖P_minus‖ ≤ Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    rw [← norm_mul, ← hW_eq]
    exact quadgs_eval_le_of_dvd hp hQ_prim hQ_eval hdegW hnormW_d hdvdW
  have hP_plus_dichotomy : ‖P_plus‖ ≤ Real.exp (-275000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    by_contra hbig
    push Not at hbig
    have hP_minus_small : ‖P_minus‖ ≤ Real.exp (-24900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hprod : ‖P_minus‖ * Real.exp (-275000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤
          Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
        have hle := mul_le_mul_of_nonneg_left hbig.le (norm_nonneg P_minus)
        linarith only [hle, hW_eval_dvd]
      have hpos : (0 : ℝ) < Real.exp (-275000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := Real.exp_pos _
      calc ‖P_minus‖ ≤ Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) /
            Real.exp (-275000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := (le_div_iff₀ hpos).mpr hprod
        _ = Real.exp (-24900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            rw [← Real.exp_sub]; congr 1; ring
    have hP_minus_49 : ‖P_minus‖ ≤ Real.exp (-49 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      refine hP_minus_small.trans (Real.exp_le_exp.mpr ?_)
      nlinarith only [hb85, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    have hU_small : ‖Polynomial.aeval α₀ U‖ ≤ Real.exp (-35 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have h2U : (2 : ℂ) * Polynomial.aeval α₀ U = P_plus + P_minus := by
        dsimp only [P_plus, P_minus]; ring
      have h1 : 2 * ‖Polynomial.aeval α₀ U‖ ≤ ‖P_plus‖ + ‖P_minus‖ := by
        calc 2 * ‖Polynomial.aeval α₀ U‖ = ‖(2 : ℂ) * Polynomial.aeval α₀ U‖ := by rw [norm_mul]; norm_num
          _ = ‖P_plus + P_minus‖ := by rw [h2U]
          _ ≤ ‖P_plus‖ + ‖P_minus‖ := norm_add_le _ _
      calc ‖Polynomial.aeval α₀ U‖ ≤ Real.exp (-49 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            linarith only [h1, hP_plus_49, hP_minus_49]
        _ ≤ Real.exp (-35 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    have hV_small : ‖Polynomial.aeval α₀ V‖ ≤ Real.exp (-35 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        exact Real.one_le_sqrt.mpr this
      have h2sV : (2 : ℂ) * (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V = P_plus - P_minus := by
        dsimp only [P_plus, P_minus]; ring
      have h1 : 2 * Real.sqrt (D : ℝ) * ‖Polynomial.aeval α₀ V‖ ≤ ‖P_plus‖ + ‖P_minus‖ := by
        calc 2 * Real.sqrt (D : ℝ) * ‖Polynomial.aeval α₀ V‖
            = ‖(2 : ℂ) * (Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
              norm_num
          _ = ‖P_plus - P_minus‖ := by rw [h2sV]
          _ ≤ ‖P_plus‖ + ‖P_minus‖ := norm_sub_le _ _
      have h2 : 2 * ‖Polynomial.aeval α₀ V‖ ≤ 2 * Real.sqrt (D : ℝ) * ‖Polynomial.aeval α₀ V‖ := by
        nlinarith only [hsqrt1, norm_nonneg (Polynomial.aeval α₀ V)]
      calc ‖Polynomial.aeval α₀ V‖ ≤ Real.exp (-49 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            linarith only [h1, h2, hP_plus_49, hP_minus_49]
        _ ≤ Real.exp (-35 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    have hdvdU : Q ∣ U := quadgs_dvd_of_small_eval hp hQ_prim hQ_irr hd_eq hH_le hQ_eval hdegU hnormU_d hU_small
    have hdvdV : Q ∣ V := quadgs_dvd_of_small_eval hp hQ_prim hQ_irr hd_eq hH_le hQ_eval hdegV hnormV_d hV_small
    have hUeval_dvd := quadgs_eval_le_of_dvd hp hQ_prim hQ_eval hdegU hnormU_d hdvdU
    have hVeval_dvd := quadgs_eval_le_of_dvd hp hQ_prim hQ_eval hdegV hnormV_d hdvdV
    have hsqrt_le : Real.sqrt (D : ℝ) ≤ (w : ℝ) := (real_sqrt_nat_le D).trans (by exact_mod_cast hp.hwD)
    have hP_plus_tiny : ‖P_plus‖ ≤ (1 + (w : ℝ)) * Real.exp (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have htri := norm_add_le (Polynomial.aeval α₀ U) ((Real.sqrt (D : ℝ) : ℂ) * Polynomial.aeval α₀ V)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
      nlinarith only [htri, hUeval_dvd, hVeval_dvd, hsqrt_le, norm_nonneg (Polynomial.aeval α₀ V)]
    have hw_exp : 1 + (w : ℝ) ≤ Real.exp (2 * (b : ℝ)) := by
      have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
      have hw2 : 1 + (w : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith only [hw10]
      calc 1 + (w : ℝ) ≤ (w : ℝ) ^ 2 := hw2
        _ ≤ (Real.exp (b : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hw_exp 2
        _ = Real.exp (2 * (b : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    have hb_RT : 2 * (b : ℝ) ≤ 2 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
      have h1 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR100, hT_real]
      nlinarith only [h1, hb85]
    have hcontra : ‖P_plus‖ ≤ Real.exp (-275000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hw_exp (Real.exp_pos (-299900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))).le
      refine (hP_plus_tiny.trans h1).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [hb_RT, hb85, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]
    linarith only [hbig, hcontra]
  rw [hspec, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hloga_pos.le]
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by have := hp.hw; omega : 1 ≤ w)
  have hloga_pow : (Real.log (a : ℝ)) ^ t₁ ≤ (w : ℝ) ^ T :=
    (pow_le_pow_left₀ hloga_pos.le hp.hloga_w t₁).trans (pow_le_pow_right₀ hw1 ht₁.le)
  have hwT_exp : (w : ℝ) ^ T ≤ Real.exp ((R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    have h1 : (w : ℝ) ^ T ≤ (Real.exp (b : ℝ)) ^ T := pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hw_exp T
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have h1R : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR100]
    have hTb_nn : 0 ≤ (T : ℝ) * (b : ℝ) := by positivity
    exact (le_mul_of_one_le_left hTb_nn h1R).trans_eq (by ring)
  have hm := mul_le_mul (hloga_pow.trans hwT_exp) hP_plus_dichotomy (norm_nonneg _) (by positivity)
  refine hm.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]

private lemma quadgs_contradiction_core {a D w h_eff b R₀ R₁ u T K L q_deg : ℕ}
    {Q : Polynomial ℤ}
    (hp : QuadGSAssume a D Q.natDegree (polyNorm Q) w h_eff b R₀ R₁ u T K L q_deg)
    (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_eval : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ ≤
      Real.exp (-300000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))) : False := by
  let d : ℕ := Q.natDegree
  let H : ℕ := polyNorm Q
  let α₀ : ℂ := (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
  have hD2 : 2 ≤ D := two_le_of_not_isSquare hp.hD
  have hD1 : 1 ≤ D := by omega
  have ha1 : 1 ≤ a := by have := hp.ha; omega
  have hR0_pos : 1 ≤ R₀ := by have := hp.hR100; omega
  have hR1_pos : 1 ≤ R₁ := by rw [hp.hR₁]; omega
  have hT_pos : 1 ≤ T := by rw [hp.hT]; exact Nat.mul_pos (by omega) (pow_pos hp.hu1 2)
  have hK_pos : 1 ≤ K := by rw [hp.hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hR0_pos) hp.hu1
  have hL_pos : 1 ≤ L := by rw [hp.hL]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hR0_pos) hp.hu1
  have hKL_eq : K * L = 6 * R₀ ^ 2 * T := by rw [hp.hK, hp.hL, hp.hT]; ring
  obtain ⟨c, ⟨p₀, hp₀⟩, hc_bd, hdvd_R0⟩ :=
    exists_aux_coeffs_dvd_UV ha1 hD1 hQ_prim hQ_irr hp.hd1 hK_pos hL_pos hR0_pos hT_pos hKL_eq hp.hq_lb
  have hR1_deriv := quadgs_r0_to_r1_deriv_bound hp hQ_prim hQ_irr rfl le_rfl hQ_eval c hc_bd hdvd_R0
  obtain ⟨_, hBQ_exp, houter_circle⟩ := quadgs_BQ_and_circle hp
  let M_coeff : ℕ := K * L * d * (K + D * L) ^ T * a ^ (K * R₀ + D * L * R₀)
  let M_Q : ℕ := ((d + 1) * H) ^ q_deg
  let B_pigeon : ℕ := (4 * M_coeff * M_Q + 1) ^ 2
  let B_Q : ℝ := 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
    (((d : ℝ) + 1) * (H : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hR100 : (100 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hp.hR100
  have hb85 : (85 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.hb85
  have hRT_ge1 : (1 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) := by nlinarith only [hR100, hT_real]
  have hQ_small_Q : 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
      (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d *
      ‖Polynomial.aeval α₀ Q‖ ≤ 1 := by
    have hBQ_mono : 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
        (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d ≤ B_Q := le_rfl
    have hm := mul_le_mul (hBQ_mono.trans hBQ_exp) hQ_eval (norm_nonneg _) (by positivity)
    refine hm.trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hR2 : (10000 : ℝ) ≤ (R₀ : ℝ) ^ 2 := by nlinarith only [hR100]
    have hTb : 85 * (T : ℝ) ≤ (T : ℝ) * (b : ℝ) := by nlinarith only [hb85, hT_real]
    nlinarith only [hR2, hT_real, hTb]
  have hlog_le_KL : Real.log (a : ℝ) ≤ (((D + 1) * (K + L) : ℕ) : ℝ) := by
    have hwuR : (w : ℝ) ≤ (u : ℝ) := by
      have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
      have hh5 : (5 : ℝ) ≤ (h_eff : ℝ) := by exact_mod_cast hp.hh5
      have hw9 : (1 : ℝ) ≤ (10 : ℝ) ^ 25 * (w : ℝ) ^ 9 * (h_eff : ℝ) := by
        have : (1 : ℝ) ≤ (w : ℝ) ^ 9 := one_le_pow₀ (by linarith only [hw10])
        nlinarith only [this, hh5]
      calc (w : ℝ) = (w : ℝ) * 1 := (mul_one _).symm
        _ ≤ (w : ℝ) * ((10 : ℝ) ^ 25 * (w : ℝ) ^ 9 * (h_eff : ℝ)) :=
            mul_le_mul_of_nonneg_left hw9 (Nat.cast_nonneg _)
        _ = (10 : ℝ) ^ 25 * (w : ℝ) ^ 10 * (h_eff : ℝ) := by ring
        _ = (u : ℝ) := hp.hu_cast.symm
    have hw_u : w ≤ u := by exact_mod_cast hwuR
    have hw_KL : w ≤ (D + 1) * (K + L) := by
      have h1 : w ≤ K := by
        rw [hp.hK]
        exact hw_u.trans (Nat.le_mul_of_pos_left u (Nat.mul_pos (by norm_num) hR0_pos))
      have h2 : K ≤ (D + 1) * (K + L) :=
        (Nat.le_add_right K L).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
      exact h1.trans h2
    exact hp.hloga_w.trans (by exact_mod_cast hw_KL)
  obtain ⟨zStar, hzStar_norm, hlow⟩ :=
    exists_norm_auxFnQuad_closedBall_one_ge hp.ha hp.hD hK_pos hL_pos hp.hd1 c hc_bd p₀.1 p₀.2.1 p₀.2.2 hp₀
      hQ_prim hQ_irr hp.hd1 rfl hp.hα_w hlog_le_KL hQ_small_Q
  let B_Q_poly : ℝ := 2 * ((d : ℝ) + 1) * (w : ℝ) ^ d *
    (((d : ℝ) + 1) * (polyNorm Q : ℝ)) ^ d * ((d : ℝ) * (B_pigeon : ℝ)) ^ d
  have hBQ_poly_le : B_Q_poly ≤ Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    have hm : B_Q_poly ≤ B_Q := le_rfl
    exact hm.trans hBQ_exp
  have ha1R : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by have := hp.ha; omega : 1 < a)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha1R
  have hlow_exp : Real.exp (-700 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤ ‖auxFnQuad a D c α₀ zStar‖ := by
    have hKL_cast : ((K * L : ℕ) : ℝ) = 6 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by rw [hKL_eq]; push_cast; ring
    have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
      exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
    have hR0_exp : (R₀ : ℝ) ≤ Real.exp (12 * (b : ℝ)) :=
      ((Nat.cast_le (α := ℝ)).mpr hp.hR_u).trans hp.hu_exp
    have h48_exp : (48 : ℝ) ≤ Real.exp (4 * (b : ℝ)) := by
      have h1 := exp_four_ge_36
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h4 : (48 : ℝ) ≤ Real.exp 5 := by
        rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]; nlinarith only [h1, h2e]
      exact h4.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
    have hKL_real : (((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ) ≤ Real.exp (29 * (b : ℝ)) := by
      have hhalf_log : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) := by
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
          by_contra hlt2; push Not at hlt2; nlinarith only [hlt2, hsq]
        have h2a : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.ha
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
          _ ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) h2a
      calc (((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)
          ≤ (((D + 1) * (K + L) : ℕ) : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hhalf_log
        _ = 48 * (((D : ℝ) + 1) / 2) * (R₀ : ℝ) * (u : ℝ) := by
            rw [hp.hK, hp.hL]; push_cast; ring
        _ ≤ 48 * (w : ℝ) * (R₀ : ℝ) * (u : ℝ) := by
            have hstep : ((D : ℝ) + 1) / 2 ≤ (w : ℝ) := by linarith only [hDw]
            gcongr
        _ ≤ Real.exp (4 * (b : ℝ)) * Real.exp (b : ℝ) * Real.exp (12 * (b : ℝ)) * Real.exp (12 * (b : ℝ)) := by
            have hm1 := mul_le_mul h48_exp hp.hw_exp (Nat.cast_nonneg _) (by positivity)
            have hm2 := mul_le_mul hm1 hR0_exp (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul hm2 hp.hu_exp (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (29 * (b : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hKDL_real : 2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ)) ≤ Real.exp (30 * (b : ℝ)) := by
      have hKDL : 2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ)) ≤
          24 * (w : ℝ) ^ 2 * (R₀ : ℝ) * (u : ℝ) := by
        have h1 : (K : ℝ) + (D : ℝ) * (L : ℝ) = 6 * ((D : ℝ) + 1) * (R₀ : ℝ) * (u : ℝ) := by
          rw [hp.hK, hp.hL]; push_cast; ring
        rw [h1]
        have h2 : 2 * ((6 * ((D : ℝ) + 1) * (R₀ : ℝ) * (u : ℝ)) * Real.log (a : ℝ)) ≤
            2 * ((6 * (2 * (w : ℝ)) * (R₀ : ℝ) * (u : ℝ)) * (w : ℝ)) := by
          have := hp.hloga_w; gcongr
        linarith only [h2]
      have hw2_exp : (w : ℝ) ^ 2 ≤ (Real.exp (b : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hw_exp 2
      have h24_exp : (24 : ℝ) ≤ Real.exp (4 * (b : ℝ)) := (by linarith only [h48_exp] : (24 : ℝ) ≤ 48).trans h48_exp
      calc 2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ))
          ≤ 24 * (w : ℝ) ^ 2 * (R₀ : ℝ) * (u : ℝ) := hKDL
        _ ≤ Real.exp (4 * (b : ℝ)) * (Real.exp (b : ℝ)) ^ 2 * Real.exp (12 * (b : ℝ)) * Real.exp (12 * (b : ℝ)) := by
            have hm1 := mul_le_mul h24_exp hw2_exp (by positivity) (by positivity)
            have hm2 := mul_le_mul hm1 hR0_exp (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul hm2 hp.hu_exp (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (30 * (b : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            push_cast; congr 1; ring
    have hKL_pow1 : ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) ^ (K * L) ≤
        Real.exp (174 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hKL_real (K * L)
      rw [← Real.exp_nat_mul, hKL_cast] at h1
      exact h1.trans_eq (by congr 1; ring)
    have hKL_pow2 : (2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ))) ^ (K * L) ≤
        Real.exp (180 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hKDL_real (K * L)
      rw [← Real.exp_nat_mul, hKL_cast] at h1
      exact h1.trans_eq (by congr 1; ring)
    have hfac_exp : ((K * L).factorial : ℝ) ≤ Real.exp (312 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hfac_pow : ∀ m : ℕ, m.factorial ≤ m ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))
      have h1 : ((K * L).factorial : ℝ) ≤ ((K * L : ℕ) : ℝ) ^ (K * L) := by
        exact_mod_cast hfac_pow (K * L)
      have hKL_exp : ((K * L : ℕ) : ℝ) ≤ Real.exp (52 * (b : ℝ)) := by
        have h36_exp : (36 : ℝ) ≤ Real.exp (4 * (b : ℝ)) :=
          exp_four_ge_36.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
        have hKL_36 : ((K * L : ℕ) : ℝ) = 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2 := by
          rw [hp.hK, hp.hL]; push_cast; ring
        rw [hKL_36]
        have hR02 : (R₀ : ℝ) ^ 2 ≤ (Real.exp (12 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_exp 2
        have hu2 : (u : ℝ) ^ 2 ≤ (Real.exp (12 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hu_exp 2
        calc 36 * (R₀ : ℝ) ^ 2 * (u : ℝ) ^ 2
            ≤ Real.exp (4 * (b : ℝ)) * (Real.exp (12 * (b : ℝ))) ^ 2 * (Real.exp (12 * (b : ℝ))) ^ 2 :=
              mul_le_mul (mul_le_mul h36_exp hR02 (by positivity) (by positivity)) hu2 (by positivity) (by positivity)
          _ = Real.exp (52 * (b : ℝ)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; push_cast; congr 1; ring
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKL_exp (K * L)
      calc ((K * L).factorial : ℝ) ≤ ((K * L : ℕ) : ℝ) ^ (K * L) := h1
        _ ≤ (Real.exp (52 * (b : ℝ))) ^ (K * L) := h2
        _ = Real.exp (((K * L : ℕ) : ℝ) * (52 * (b : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (312 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
            rw [hKL_cast]; congr 1; ring
    have hBQ_8b : B_Q_poly ≤ Real.exp (8 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      refine hBQ_poly_le.trans (Real.exp_le_exp.mpr ?_)
      nlinarith only [hb85, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    have hcoeff_bd : B_Q_poly * ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) ^ (K * L) *
          (2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ))) ^ (K * L) *
          ((K * L).factorial : ℝ) ≤
        Real.exp (700 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have hm1 := mul_le_mul hBQ_8b hKL_pow1 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hKL_pow2 (by positivity) (by positivity)
      have hm3 := mul_le_mul hm2 hfac_exp (by positivity) (by positivity)
      refine hm3.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]
    have hBQ_pos : 0 < B_Q_poly := by
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hp.hd1
      have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by have := hp.hw; omega : 0 < w)
      have hQ0 : (0 : ℝ) < (polyNorm Q : ℝ) := by exact_mod_cast one_le_polyNorm_of_ne_zero hQ_prim.ne_zero
      have hBp0 : (0 : ℝ) < (B_pigeon : ℝ) := by exact_mod_cast Nat.pow_pos (Nat.succ_pos _)
      dsimp only [B_Q_poly]; positivity
    have hDKL_pos : (0 : ℝ) < (((D + 1) * (K + L) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos D) (by omega)
    have h1_le : 1 ≤ B_Q_poly * ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) ^ (K * L) *
        (2 * (((K : ℝ) + (D : ℝ) * (L : ℝ)) * Real.log (a : ℝ))) ^ (K * L) *
        ((K * L).factorial : ℝ) * ‖auxFnQuad a D c α₀ zStar‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlow
        (show 0 ≤ B_Q_poly * ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) ^ (K * L) by positivity)
      have hLHS : B_Q_poly * ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) ^ (K * L) *
          (B_Q_poly⁻¹ * (Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ)) ^ (K * L)) = 1 := by
        have hcancel : ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) *
            (Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ)) = 1 := by
          calc ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) *
                (Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ))
              = ((((D + 1) * (K + L) : ℕ) : ℝ) * ((((D + 1) * (K + L) : ℕ) : ℝ))⁻¹) *
                  ((Real.log (a : ℝ))⁻¹ * Real.log (a : ℝ)) := by simp only [div_eq_mul_inv]; ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hDKL_pos.ne', inv_mul_cancel₀ hloga_pos.ne']
            _ = 1 := mul_one 1
        calc B_Q_poly * ((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) ^ (K * L) *
              (B_Q_poly⁻¹ * (Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ)) ^ (K * L))
            = (B_Q_poly * B_Q_poly⁻¹) *
                (((((D + 1) * (K + L) : ℕ) : ℝ) / Real.log (a : ℝ)) *
                  (Real.log (a : ℝ) / (((D + 1) * (K + L) : ℕ) : ℝ))) ^ (K * L) := by
                rw [mul_pow]; ring
          _ = 1 * 1 ^ (K * L) := by rw [mul_inv_cancel₀ hBQ_pos.ne', hcancel]
          _ = 1 := by simp
      rw [hLHS] at hmul
      refine hmul.trans_eq (by ring)
    have hstep : 1 ≤ Real.exp (700 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) * ‖auxFnQuad a D c α₀ zStar‖ :=
      h1_le.trans (mul_le_mul_of_nonneg_right hcoeff_bd (norm_nonneg _))
    have hfin := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-700 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add] at hfin
    simpa using hfin
  let Z₁ := gridSet D R₁
  let r_c2 : ℝ := (((D + 1) * R₁ : ℕ) : ℝ)
  let M_rad : ℝ := (u : ℝ) / (256 * (w : ℝ) ^ 3)
  let δ₁ : ℝ := (((D + 1) * R₁ : ℕ) : ℝ)⁻¹
  have hDR1_pos : 1 ≤ (D + 1) * R₁ := Nat.mul_pos (Nat.succ_pos D) hR1_pos
  have hr_c2_ge1 : (1 : ℝ) ≤ r_c2 := by dsimp only [r_c2]; exact_mod_cast hDR1_pos
  have hr_c2_pos : 0 < r_c2 := lt_of_lt_of_le zero_lt_one hr_c2_ge1
  have hδ1_pos : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ1_le1 : δ₁ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hDR1_pos)
  have hδ1_6r : δ₁ ≤ 6 * r_c2 := by linarith only [hδ1_le1, hr_c2_ge1]
  have hZ1_bd : ∀ x ∈ Z₁, ‖x‖ ≤ r_c2 := by
    intro x hx
    obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    exact norm_gridPt_le hmem.1.le hmem.2.le
  have hR1_deriv_set : ∀ z ∈ Z₁, ∀ t < T,
      ‖iteratedDeriv t (auxFnQuad a D c α₀) z‖ ≤
        Real.exp (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    intro z hz t ht
    obtain ⟨⟨r, s⟩, hmem, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
    exact hR1_deriv r hmem.1 s hmem.2 t ht
  have houter2 : ∀ w' : ℂ, ‖w'‖ = M_rad * r_c2 →
      ‖auxFnQuad a D c α₀ w'‖ ≤ Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) := by
    intro w' hw'
    have hM_nn : 0 ≤ M_rad := by dsimp only [M_rad]; positivity
    have hle : r_c2 ≤ (((D + 1) * R₁ + 1 : ℕ) : ℝ) := by
      dsimp only [r_c2]; exact_mod_cast Nat.le_succ _
    exact houter_circle c hc_bd w' (hw'.le.trans (mul_le_mul_of_nonneg_left hle hM_nn))
  have hsch2 := PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.approx_schwarz_interpolation_bound_mult_sep_rad
    (differentiable_auxFnQuad a D c α₀) Z₁ (gridSet_nonempty hR1_pos)
    hT_pos hr_c2_pos hδ1_pos hδ1_le1 hδ1_6r hp.hMrad_ge5 hZ1_bd
    (gridSet_sep hp.hD hR1_pos) (Real.exp_pos _).le (Real.exp_pos _).le hR1_deriv_set houter2
    (hzStar_norm.trans hr_c2_ge1)
  have hZ1_card : Z₁.card = 4096 * R₀ ^ 2 := by
    dsimp only [Z₁]; rw [gridSet_card hp.hD, hp.hR₁]; ring
  have hmain2 : Real.exp (10 * (R₀ : ℝ) ^ 2 * (T : ℝ)) *
      (2 / (M_rad - 1)) ^ (Z₁.card * T) ≤
      Real.exp (-2047 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    rw [hZ1_card]
    have hM_nn : 0 ≤ 2 / (M_rad - 1) := by
      have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5
      have hsub : 0 ≤ M_rad - 1 := by linarith only [hM5]
      positivity
    have hpow : (2 / (M_rad - 1)) ^ (4096 * R₀ ^ 2 * T) ≤
        Real.exp (-2048 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      have h1 : (2 / (M_rad - 1)) ^ (4096 * R₀ ^ 2 * T) ≤
          (Real.exp (-(1 / 2 : ℝ) * (b : ℝ))) ^ (4096 * R₀ ^ 2 * T) :=
        pow_le_pow_left₀ hM_nn hp.hMrad_b _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans_eq ?_
      push_cast; congr 1; ring
    have hm := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (10 * (R₀ : ℝ) ^ 2 * (T : ℝ))).le
    refine hm.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h10b : 10 * ((R₀ : ℝ) ^ 2 * (T : ℝ)) ≤ ((R₀ : ℝ) ^ 2 * (T : ℝ)) * (b : ℝ) := by
      nlinarith only [hb85, show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) by positivity]
    linarith only [h10b]
  have herr2 : 2 * Real.exp (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
      (Z₁.card : ℝ) * (2 : ℝ) ^ ((Z₁.card + 2) * T) *
      ((M_rad + 1) * r_c2 / δ₁) ^ ((Z₁.card + 2) * T) ≤
      Real.exp (-2047 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    have hDw : (D : ℝ) + 1 ≤ 2 * (w : ℝ) := by
      exact_mod_cast (show D + 1 ≤ 2 * w by have := hp.hwD; have := hp.hw; omega)
    have hR0_exp : (R₀ : ℝ) ≤ Real.exp (12 * (b : ℝ)) :=
      ((Nat.cast_le (α := ℝ)).mpr hp.hR_u).trans hp.hu_exp
    have h8192_exp : (8192 : ℝ) ≤ Real.exp (10 * (b : ℝ)) := by
      have h1 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 10
      rw [← Real.exp_nat_mul] at h1
      have h2 : (8192 : ℝ) ≤ Real.exp 10 := by
        have h3 : (8192 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
        push_cast at h1; rw [mul_one] at h1; linarith only [h1, h3]
      exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
    have hcard_exp : 2 * (Z₁.card : ℝ) ≤ Real.exp (34 * (b : ℝ)) := by
      have hZ1' : 2 * (Z₁.card : ℝ) = 8192 * (R₀ : ℝ) ^ 2 := by rw [hZ1_card]; push_cast; ring
      rw [hZ1']
      calc 8192 * (R₀ : ℝ) ^ 2
          ≤ Real.exp (10 * (b : ℝ)) * (Real.exp (12 * (b : ℝ))) ^ 2 :=
            mul_le_mul h8192_exp (pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_exp 2) (by positivity) (by positivity)
        _ = Real.exp (34 * (b : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring
    have hbase_exp : 2 * ((M_rad + 1) * r_c2 / δ₁) ≤ Real.exp (50 * (b : ℝ)) := by
      have hM1 : M_rad + 1 ≤ 2 * (u : ℝ) := by
        have hw10 : (10 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp.hw
        have hw3_ge : (10 : ℝ) ^ 3 ≤ (w : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hw10 3
        have hw3 : (1 : ℝ) ≤ 256 * (w : ℝ) ^ 3 := by linarith only [hw3_ge]
        have hMu : M_rad ≤ (u : ℝ) := div_le_self (Nat.cast_nonneg _) hw3
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hp.hu1
        linarith only [hMu, hu1]
      have hrc_bd : r_c2 ≤ 128 * (w : ℝ) * (R₀ : ℝ) := by
        have h1 : (D + 1) * R₁ ≤ 2 * w * (64 * R₀) := by
          have hDw' : D + 1 ≤ 2 * w := by have := hp.hwD; have := hp.hw; omega
          calc (D + 1) * R₁ = (D + 1) * (64 * R₀) := by rw [hp.hR₁]
            _ ≤ (2 * w) * (64 * R₀) := Nat.mul_le_mul_right _ hDw'
            _ = 2 * w * (64 * R₀) := by ring
        have hcast : r_c2 ≤ ((2 * w * (64 * R₀) : ℕ) : ℝ) := by dsimp only [r_c2]; exact_mod_cast h1
        exact hcast.trans_eq (by push_cast; ring)
      have hδ_inv : δ₁⁻¹ ≤ 128 * (w : ℝ) * (R₀ : ℝ) := by
        dsimp only [δ₁]; rw [inv_inv]; exact hrc_bd
      have hbig : 2 * ((M_rad + 1) * r_c2 / δ₁) ≤ 65536 * (w : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) := by
        have h1 : 2 * ((M_rad + 1) * r_c2 * δ₁⁻¹) ≤
            2 * ((2 * (u : ℝ)) * (128 * (w : ℝ) * (R₀ : ℝ)) * (128 * (w : ℝ) * (R₀ : ℝ))) := by gcongr
        rw [div_eq_mul_inv]
        linarith only [h1]
      have h65_exp : (65536 : ℝ) ≤ Real.exp (12 * (b : ℝ)) := by
        have h1 : (2.7 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 12
        rw [← Real.exp_nat_mul] at h1
        have h2 : (65536 : ℝ) ≤ Real.exp 12 := by
          have h3 : (65536 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
          push_cast at h1; rw [mul_one] at h1; linarith only [h1, h3]
        exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hb85]))
      have hw2_exp : (w : ℝ) ^ 2 ≤ (Real.exp (b : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp.hw_exp 2
      have hR02_exp : (R₀ : ℝ) ^ 2 ≤ (Real.exp (12 * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_exp 2
      calc 2 * ((M_rad + 1) * r_c2 / δ₁)
          ≤ 65536 * (w : ℝ) ^ 2 * (R₀ : ℝ) ^ 2 * (u : ℝ) := hbig
        _ ≤ Real.exp (12 * (b : ℝ)) * (Real.exp (b : ℝ)) ^ 2 * (Real.exp (12 * (b : ℝ))) ^ 2 *
              Real.exp (12 * (b : ℝ)) := by
            have hm1 := mul_le_mul h65_exp hw2_exp (by positivity) (by positivity)
            have hm2 := mul_le_mul hm1 hR02_exp (by positivity) (by positivity)
            exact mul_le_mul hm2 hp.hu_exp (by positivity) (by positivity)
        _ = Real.exp (50 * (b : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            push_cast; congr 1; ring
    have hpow_bd2 : (2 : ℝ) ^ ((Z₁.card + 2) * T) * ((M_rad + 1) * r_c2 / δ₁) ^ ((Z₁.card + 2) * T) ≤
        Real.exp (205000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      rw [hZ1_card, ← mul_pow]
      have hM_prod_nn : 0 ≤ 2 * ((M_rad + 1) * r_c2 / δ₁) := by
        have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5; positivity
      have h1 : (2 * ((M_rad + 1) * r_c2 / δ₁)) ^ ((4096 * R₀ ^ 2 + 2) * T) ≤
          (Real.exp (50 * (b : ℝ))) ^ ((4096 * R₀ ^ 2 + 2) * T) :=
        pow_le_pow_left₀ hM_prod_nn hbase_exp _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hZ_le : (4096 * R₀ ^ 2 + 2) * T ≤ 4097 * R₀ ^ 2 * T := by
        have hR100' : 100 ≤ R₀ := hp.hR100
        have : 2 ≤ R₀ ^ 2 := by nlinarith only [hR100']
        calc (4096 * R₀ ^ 2 + 2) * T ≤ (4096 * R₀ ^ 2 + R₀ ^ 2) * T := Nat.mul_le_mul_right T (by omega)
          _ = 4097 * R₀ ^ 2 * T := by ring
      have hZ_le' : (((4096 * R₀ ^ 2 + 2) * T : ℕ) : ℝ) ≤ 4097 * (R₀ : ℝ) ^ 2 * (T : ℝ) := by
        exact_mod_cast hZ_le
      calc (((4096 * R₀ ^ 2 + 2) * T : ℕ) : ℝ) * (50 * (b : ℝ))
          ≤ (4097 * (R₀ : ℝ) ^ 2 * (T : ℝ)) * (50 * (b : ℝ)) := by gcongr
        _ ≤ 205000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by
            nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]
    have hcard_exp2 : 2 * (Z₁.card : ℝ) ≤ Real.exp (100 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
      refine hcard_exp.trans (Real.exp_le_exp.mpr ?_)
      nlinarith only [hRT_ge1, show (0 : ℝ) ≤ (b : ℝ) by positivity]
    have hpow_rhs_nn : 0 ≤ (2 : ℝ) ^ ((Z₁.card + 2) * T) *
        ((M_rad + 1) * r_c2 / δ₁) ^ ((Z₁.card + 2) * T) := by
      have hM5 := hp.hMrad_ge5; change 5 ≤ M_rad at hM5; positivity
    calc 2 * Real.exp (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
          (Z₁.card : ℝ) * (2 : ℝ) ^ ((Z₁.card + 2) * T) *
          ((M_rad + 1) * r_c2 / δ₁) ^ ((Z₁.card + 2) * T)
        = Real.exp (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
            (2 * (Z₁.card : ℝ)) *
            ((2 : ℝ) ^ ((Z₁.card + 2) * T) *
              ((M_rad + 1) * r_c2 / δ₁) ^ ((Z₁.card + 2) * T)) := by ring
      _ ≤ Real.exp (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
          Real.exp (100 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) *
          Real.exp (205000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hcard_exp2
            (Real.exp_pos (-274000 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ))).le)
          hpow_bd2 hpow_rhs_nn (by positivity)
      _ = Real.exp (-68900 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2047 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith only [show (0 : ℝ) ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) by positivity]
  have hsum2 := hsch2.trans (add_le_add hmain2 herr2)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hRTb : 1 ≤ (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ) := by nlinarith only [hRT_ge1, hb85]
  have hup_exp : ‖auxFnQuad a D c α₀ zStar‖ ≤ Real.exp (-2046 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by
    calc ‖auxFnQuad a D c α₀ zStar‖
        ≤ 2 * Real.exp (-2047 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := by linarith only [hsum2]
      _ ≤ Real.exp 1 * Real.exp (-2047 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (1 + -2047 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := (Real.exp_add 1 _).symm
      _ ≤ Real.exp (-2046 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hRTb])
  have hlt_exp : Real.exp (-700 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) ≤
      Real.exp (-2046 * (R₀ : ℝ) ^ 2 * (T : ℝ) * (b : ℝ)) := hlow_exp.trans hup_exp
  have hlt_lin := Real.exp_le_exp.mp hlt_exp
  linarith only [hlt_lin, hRTb]

private theorem irreducible_nat_pow_sqrt_measure_core {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D)
    {Q : Polynomial ℤ} (hQ_prim : Q.IsPrimitive) (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hQ_deg : 1 ≤ Q.natDegree) :
    let d : ℝ := (Q.natDegree : ℝ)
    let H : ℝ := (polyNorm Q : ℝ)
    Real.exp (-quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ := by
  let d : ℕ := Q.natDegree
  let H : ℕ := polyNorm Q
  have hH1 : 1 ≤ H := one_le_polyNorm_of_ne_zero hQ_prim.ne_zero
  have hbudget :
      (300000 : ℝ) * (quadR0 d (quadB (quadW a D) d H) : ℝ) ^ 2 *
          ((6 * quadU (quadW a D) (quadH d H) ^ 2 : ℕ) : ℝ) * (quadB (quadW a D) d H : ℝ) ≤
        quadC_irred_core a D * (Q.natDegree : ℝ) *
          (Real.log ((polyNorm Q : ℝ) + 2) + (Q.natDegree : ℝ)) ^ 2 *
          (Real.log ((Q.natDegree : ℝ) * Real.log ((polyNorm Q : ℝ) + 2) + 100)) ^ 2 :=
    quadgs_exp_budget a D d H ha hD hQ_deg hH1
  suffices hQ_lb : Real.exp (-300000 * (quadR0 d (quadB (quadW a D) d H) : ℝ) ^ 2 *
      ((6 * quadU (quadW a D) (quadH d H) ^ 2 : ℕ) : ℝ) * (quadB (quadW a D) d H : ℝ)) ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ from
    (Real.exp_le_exp.mpr (by linarith only [hbudget])).trans hQ_lb
  by_contra hlt
  push Not at hlt
  exact quadgs_contradiction_core (quadGSAssume_mk a D d H ha hD hQ_deg hH1)
    hQ_prim hQ_irr hlt.le

end QuadGSMeasureCore

/-! ### Part 2D: Mahler-Size Reduction & `HasPolyTranscendenceMeasureGenExp` (`A_d = 1, A_H = 2, B = 2`) for ALL `a^{√D}` -/

section QuadGSMahlerReduction

private lemma quadC_irred_core_pos {a D : ℕ} (_ha : 2 ≤ a) (_hD : ¬ IsSquare D) :
    0 < quadC_irred_core a D := by
  have hw10 : 10 ≤ quadW a D := quadW_ten_le a D
  have hw1 : (1 : ℝ) ≤ (quadW a D : ℝ) := by exact_mod_cast (by omega : 1 ≤ quadW a D)
  have hlog_nn : 0 ≤ Real.log (quadW a D : ℝ) := Real.log_nonneg hw1
  unfold quadC_irred_core
  positivity

private lemma quadC_irred_mahler_pos {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    0 < quadC_irred_mahler a D := by
  have hpos := quadC_irred_core_pos ha hD
  dsimp only [quadC_irred_mahler]
  positivity

private lemma quadC_mahler_pos {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    0 < quadC_mahler a D := by
  have hpos := quadC_irred_mahler_pos ha hD
  have hg := PiTower.SylvesterResultantAndGelfond.gelfondConst_pos
    (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ)
  dsimp only [quadC_mahler]
  positivity

private theorem one_le_log_hundred_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) ≤ Real.log (x + 100) := by
  have h1 : Real.exp 1 ≤ x + 100 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith only [he3, hx]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (x + 100) := Real.log_le_log (Real.exp_pos 1) h1

/-- Effective polynomial transcendence measure for ANY `ℚ`-irreducible integer polynomial
`Q : ℤ[X]` (not necessarily primitive) evaluated at `a^{√D}` (`2 ≤ a`, `¬ IsSquare D`). -/
theorem irreducible_nat_pow_sqrt_measure {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D)
    {Q : Polynomial ℤ} (hQ_deg : 1 ≤ Q.natDegree)
    (hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ))) :
    let d : ℝ := (Q.natDegree : ℝ)
    let H : ℝ := (polyNorm Q : ℝ)
    Real.exp (-quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ := by
  dsimp only
  let d : ℝ := (Q.natDegree : ℝ)
  let H : ℝ := (polyNorm Q : ℝ)
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  let Q₀ : Polynomial ℤ := Q.primPart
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
  have hpolyNorm_le : polyNorm Q₀ ≤ polyNorm Q := by
    unfold polyNorm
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
  have hcore := irreducible_nat_pow_sqrt_measure_core ha hD hQ₀_prim hQ₀_irred_rat hQ₀_deg
  dsimp only at hcore
  have heval_le : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q₀‖ ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ := by
    have hev : Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q =
        ((Q.content : ℤ) : ℂ) *
          Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q₀ := by
      conv_lhs => rw [← hQ_eq]
      rw [map_mul, Polynomial.aeval_C]
      rfl
    have hc1 : (1 : ℝ) ≤ ‖((Q.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hcont_ne
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc1
  have hH₀_le : (polyNorm Q₀ : ℝ) ≤ H := by
    dsimp only [H]; exact_mod_cast hpolyNorm_le
  have hH₀_nn : (0 : ℝ) ≤ (polyNorm Q₀ : ℝ) := Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hlog_le : Real.log ((polyNorm Q₀ : ℝ) + 2) ≤ Real.log (H + 2) :=
    Real.log_le_log (by linarith only [hH₀_nn]) (by linarith only [hH₀_le])
  have hlog0_nn : 0 ≤ Real.log ((polyNorm Q₀ : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [hH₀_nn])
  have hlogH_nn : 0 ≤ Real.log (H + 2) := hlog0_nn.trans hlog_le
  have harg0_nn : 0 ≤ d * Real.log ((polyNorm Q₀ : ℝ) + 2) :=
    mul_nonneg hd_nn hlog0_nn
  have hlogB_le :
      Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100) ≤
      Real.log (d * Real.log (H + 2) + 100) := by
    refine Real.log_le_log (by linarith only [harg0_nn]) ?_
    gcongr
  have hlogB0_nn : 0 ≤ Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100) :=
    Real.log_nonneg (by linarith only [harg0_nn])
  have hexp_mono :
      -quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
          (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        -quadC_irred_core a D * (Q₀.natDegree : ℝ) *
          (Real.log ((polyNorm Q₀ : ℝ) + 2) + (Q₀.natDegree : ℝ)) ^ 2 *
          (Real.log ((Q₀.natDegree : ℝ) * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2 := by
    rw [hQ₀_deg_eq]
    change -quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
      -quadC_irred_core a D * d *
        (Real.log ((polyNorm Q₀ : ℝ) + 2) + d) ^ 2 *
        (Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2
    have h1 : (Real.log ((polyNorm Q₀ : ℝ) + 2) + d) ^ 2 *
          (Real.log (d * Real.log ((polyNorm Q₀ : ℝ) + 2) + 100)) ^ 2 ≤
        (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg hlog0_nn hd_nn) (add_le_add hlog_le (le_refl d)) 2)
        (pow_le_pow_left₀ hlogB0_nn hlogB_le 2) (pow_nonneg hlogB0_nn 2)
        (pow_nonneg (add_nonneg hlogH_nn hd_nn) 2)
    have hpref : 0 ≤ quadC_irred_core a D * d :=
      mul_nonneg (quadC_irred_core_pos ha hD).le hd_nn
    have h2 := mul_le_mul_of_nonneg_left h1 hpref
    linarith only [h2]
  exact ((Real.exp_le_exp.mpr hexp_mono).trans hcore).trans heval_le

/-- Mahler-size effective transcendence measure for irreducible `Q : ℤ[X]` at `a^{√D}`. -/
theorem irreducible_nat_pow_sqrt_measure_polySizeInt {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D)
    {Q : Polynomial ℤ} (hQ_deg : 1 ≤ Q.natDegree)
    (hQ_irred : Irreducible (Q.map (Int.castRingHom ℚ))) :
    Real.exp (-quadC_irred_mahler a D * (Q.natDegree : ℝ) * (polySizeInt Q) ^ 2 *
        (Real.log ((Q.natDegree : ℝ) * polySizeInt Q + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) Q‖ := by
  have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < Q.natDegree)
  let d : ℝ := (Q.natDegree : ℝ)
  let H : ℝ := (polyNorm Q : ℝ)
  let tQ : ℝ := polySizeInt Q
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hQ_deg
  have ht1 : 1 ≤ tQ := one_le_polySizeInt_of_pos_deg hQ_deg
  have hdt_nn : 0 ≤ d * tQ := by positivity
  have hd_le_tQ : d ≤ tQ := natDegree_le_polySizeInt_of_ne_zero hQ_ne
  have hnorm_le : H ≤ Real.exp tQ := polyNorm_le_exp_polySizeInt hQ_ne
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
      calc Real.log (H + 2) ≤ Real.log (Real.exp (tQ + 1)) := Real.log_le_log (by positivity) hH2_le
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
  have hlogB_sq : (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
      4 * (Real.log (d * tQ + 100)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlogB_nn hlogB_le 2
    linarith only [hsq]
  have hcore_nn : 0 ≤ quadC_irred_core a D := (quadC_irred_core_pos ha hD).le
  have hexp_le : -quadC_irred_mahler a D * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 ≤
      -quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
        (Real.log (d * Real.log (H + 2) + 100)) ^ 2 := by
    have hprod : (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by
      calc (Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2
          ≤ (9 * tQ ^ 2) * (4 * (Real.log (d * tQ + 100)) ^ 2) :=
            mul_le_mul hsum_sq hlogB_sq (pow_nonneg hlogB_nn 2) (by positivity)
        _ = 36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by ring
    have h36 : 36 * quadC_irred_core a D ≤ quadC_irred_mahler a D := by
      unfold quadC_irred_mahler; exact le_rfl
    have hmain : quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
          (Real.log (d * Real.log (H + 2) + 100)) ^ 2 ≤
        quadC_irred_mahler a D * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by
      calc quadC_irred_core a D * d * (Real.log (H + 2) + d) ^ 2 *
            (Real.log (d * Real.log (H + 2) + 100)) ^ 2
          = (quadC_irred_core a D * d) *
              ((Real.log (H + 2) + d) ^ 2 * (Real.log (d * Real.log (H + 2) + 100)) ^ 2) := by ring
        _ ≤ (quadC_irred_core a D * d) * (36 * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg hcore_nn (by linarith only [hd1]))
        _ = (36 * quadC_irred_core a D) * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by ring
        _ ≤ quadC_irred_mahler a D * d * tQ ^ 2 * (Real.log (d * tQ + 100)) ^ 2 := by gcongr
    linarith only [hmain]
  have hirred := irreducible_nat_pow_sqrt_measure ha hD hQ_deg hQ_irred
  dsimp only at hirred
  exact (Real.exp_le_exp.mpr hexp_le).trans hirred

private theorem norm_aeval_primPart_const_eq_one {B : Polynomial ℤ}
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

private theorem primitive_nat_pow_sqrt_measure_polySizeInt {a D : ℕ}
    (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    ∀ n : ℕ, ∀ P : Polynomial ℤ, P.IsPrimitive → 1 ≤ P.natDegree → P.natDegree ≤ n →
      Real.exp (-quadC_mahler a D * (P.natDegree : ℝ) * (polySizeInt P) ^ 2 *
          (Real.log ((P.natDegree : ℝ) * polySizeInt P + 100)) ^ 2) ≤
        ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) P‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hP_prim hP_deg hP_le
    let ω : ℂ := ((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ)
    have hP_ne : P ≠ 0 := hP_prim.ne_zero
    obtain ⟨Q, B, e, hQ_prim, hQ_irr, hQ_deg, he1, hB_prim, hPB, hcop⟩ :=
      exists_primitive_irreducible_primary_split hP_prim hP_deg
    have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
    have hB_ne : B ≠ 0 := hB_prim.ne_zero
    let A : Polynomial ℤ := Q ^ e
    have hA_ne : A ≠ 0 := pow_ne_zero e hQ_ne
    have hA_deg_eq : A.natDegree = e * Q.natDegree := by
      dsimp only [A]; rw [Polynomial.natDegree_pow]
    have hA_deg1 : 1 ≤ A.natDegree := by
      rw [hA_deg_eq]; exact Nat.mul_pos he1 hQ_deg
    have hP_deg_eq : P.natDegree = A.natDegree + B.natDegree := by
      rw [hPB]; exact Polynomial.natDegree_mul hA_ne hB_ne
    let tP : ℝ := polySizeInt P
    let tQ : ℝ := polySizeInt Q
    let tA : ℝ := polySizeInt A
    let tB : ℝ := polySizeInt B
    have htA_eq : tA = (e : ℝ) * tQ := by dsimp only [tA, A]; exact polySizeInt_pow hQ_ne e
    have htP_eq : tP = tA + tB := by
      dsimp only [tP, tA, tB]
      rw [hPB]
      exact polySizeInt_mul hA_ne hB_ne
    have htQ_nn : 0 ≤ tQ := polySizeInt_nonneg_of_ne_zero hQ_ne
    have htA_nn : 0 ≤ tA := polySizeInt_nonneg_of_ne_zero hA_ne
    have htB_nn : 0 ≤ tB := polySizeInt_nonneg_of_ne_zero hB_ne
    have htP1 : 1 ≤ tP := one_le_polySizeInt_of_pos_deg hP_deg
    have hLP_ge1 : 1 ≤ Real.log ((P.natDegree : ℝ) * tP + 100) :=
      one_le_log_hundred_add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans htP1))
    have hci_nn : 0 ≤ quadC_irred_mahler a D := (quadC_irred_mahler_pos ha hD).le
    have hcm_pos : 0 < quadC_mahler a D := quadC_mahler_pos ha hD
    have hci_le_cm : quadC_irred_mahler a D ≤ quadC_mahler a D := by
      dsimp only [quadC_mahler]
      linarith only [gelfondConst_pos ω]
    have hg_le_cm : gelfondConst ω ≤ quadC_mahler a D := by
      dsimp only [quadC_mahler]
      linarith only [hci_nn]
    have hA_lb : Real.exp (-quadC_irred_mahler a D * (Q.natDegree : ℝ) * tA * tQ *
        (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2) ≤ ‖Polynomial.aeval ω A‖ := by
      have hQ_lb := irreducible_nat_pow_sqrt_measure_polySizeInt ha hD hQ_deg hQ_irr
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
    have hA_lb_P : Real.exp (-quadC_irred_mahler a D * (A.natDegree : ℝ) * tA ^ 2 *
        (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) ≤ ‖Polynomial.aeval ω A‖ := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hA_lb
      have hQ_le_A : (Q.natDegree : ℝ) ≤ (A.natDegree : ℝ) := by
        rw [hA_deg_eq]
        exact_mod_cast Nat.le_mul_of_pos_left Q.natDegree (by omega)
      have h1 : quadC_irred_mahler a D * (Q.natDegree : ℝ) * tA * tQ *
            (Real.log ((Q.natDegree : ℝ) * tQ + 100)) ^ 2 ≤
          quadC_irred_mahler a D * (A.natDegree : ℝ) * tA * tA *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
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
      have h1 : quadC_irred_mahler a D * (A.natDegree : ℝ) * tA ^ 2 *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
          quadC_mahler a D * (P.natDegree : ℝ) * tP ^ 2 *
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
      have hB_lb_P : Real.exp (-quadC_mahler a D * (B.natDegree : ℝ) * tB ^ 2 *
          (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) ≤ ‖Polynomial.aeval ω B‖ := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hB_lb
        have h1 : quadC_mahler a D * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((B.natDegree : ℝ) * tB + 100)) ^ 2 ≤
            quadC_mahler a D * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          gcongr
        linarith only [h1]
      have hmax := coprime_max_eval_ge_exp_neg_polySize hA_deg1 hB_deg1 hcop ω
      have hP1_r : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_deg
      have hLP_sq1 : 1 ≤ (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := one_le_pow₀ hLP_ge1
      have hg_cross : gelfondConst ω * tA * tB ≤
          quadC_mahler a D * (P.natDegree : ℝ) * (2 * tA * tB) *
            (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
        have h1 : gelfondConst ω * (tA * tB) ≤ quadC_mahler a D * (2 * (tA * tB)) := by
          have : (tA * tB) ≤ 2 * (tA * tB) := by linarith only [mul_nonneg htA_nn htB_nn]
          exact mul_le_mul hg_le_cm this (mul_nonneg htA_nn htB_nn) hcm_pos.le
        have h2 : quadC_mahler a D * (2 * (tA * tB)) ≤
            quadC_mahler a D * (2 * (tA * tB)) * ((P.natDegree : ℝ) *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact one_le_mul_of_one_le_of_one_le hP1_r hLP_sq1
        calc gelfondConst ω * tA * tB = gelfondConst ω * (tA * tB) := by ring
          _ ≤ quadC_mahler a D * (2 * (tA * tB)) * ((P.natDegree : ℝ) *
                (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2) := h1.trans h2
          _ = quadC_mahler a D * (P.natDegree : ℝ) * (2 * tA * tB) *
                (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
      rcases le_total ‖Polynomial.aeval ω A‖ ‖Polynomial.aeval ω B‖ with hAB | hBA
      · have hB_ge : Real.exp (-(gelfondConst ω * tA * tB)) ≤ ‖Polynomial.aeval ω B‖ := by
          rwa [max_eq_right hAB] at hmax
        have hprod_lb := mul_le_mul hA_lb_P hB_ge (Real.exp_pos _).le (norm_nonneg _)
        rw [← Real.exp_add, ← hP_eval] at hprod_lb
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lb
        have hA_le_P : (A.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_right A.natDegree B.natDegree
        have hterm1 : quadC_irred_mahler a D * (A.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            quadC_mahler a D * (P.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          gcongr
        have hsum_sq_eq : tA ^ 2 + 2 * tA * tB ≤ tP ^ 2 := by
          rw [htP_eq]; nlinarith only [sq_nonneg tB]
        have hcomb : quadC_irred_mahler a D * (A.natDegree : ℝ) * tA ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
            gelfondConst ω * tA * tB ≤
            quadC_mahler a D * (P.natDegree : ℝ) * tP ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          calc quadC_irred_mahler a D * (A.natDegree : ℝ) * tA ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                gelfondConst ω * tA * tB
              ≤ quadC_mahler a D * (P.natDegree : ℝ) * tA ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                quadC_mahler a D * (P.natDegree : ℝ) * (2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := add_le_add hterm1 hg_cross
            _ = quadC_mahler a D * (P.natDegree : ℝ) * (tA ^ 2 + 2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
            _ ≤ quadC_mahler a D * (P.natDegree : ℝ) * tP ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        linarith only [hcomb]
      · have hA_ge : Real.exp (-(gelfondConst ω * tA * tB)) ≤ ‖Polynomial.aeval ω A‖ := by
          rwa [max_eq_left hBA] at hmax
        have hprod_lb := mul_le_mul hA_ge hB_lb_P (Real.exp_pos _).le (norm_nonneg _)
        rw [← Real.exp_add, ← hP_eval] at hprod_lb
        refine le_trans (Real.exp_le_exp.mpr ?_) hprod_lb
        have hB_le_P : (B.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hP_deg_eq]; exact_mod_cast Nat.le_add_left B.natDegree A.natDegree
        have hterm1 : quadC_mahler a D * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            quadC_mahler a D * (P.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          gcongr
        have hsum_sq_eq : tB ^ 2 + 2 * tA * tB ≤ tP ^ 2 := by
          rw [htP_eq]; nlinarith only [sq_nonneg tA]
        have hcomb : gelfondConst ω * tA * tB +
            quadC_mahler a D * (B.natDegree : ℝ) * tB ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 ≤
            quadC_mahler a D * (P.natDegree : ℝ) * tP ^ 2 *
              (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by
          calc gelfondConst ω * tA * tB +
                quadC_mahler a D * (B.natDegree : ℝ) * tB ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2
              ≤ quadC_mahler a D * (P.natDegree : ℝ) * (2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 +
                quadC_mahler a D * (P.natDegree : ℝ) * tB ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := add_le_add hg_cross hterm1
            _ = quadC_mahler a D * (P.natDegree : ℝ) * (tB ^ 2 + 2 * tA * tB) *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by ring
            _ ≤ quadC_mahler a D * (P.natDegree : ℝ) * tP ^ 2 *
                  (Real.log ((P.natDegree : ℝ) * tP + 100)) ^ 2 := by gcongr
        linarith only [hcomb]

/-- General Mahler-size effective transcendence measure for ANY nonzero `R : ℤ[X]` of positive
degree evaluated at `a^{√D}` (`2 ≤ a`, `¬ IsSquare D`). -/
theorem general_nat_pow_sqrt_measure_polySizeInt {a D : ℕ} (ha : 2 ≤ a) (hD : ¬ IsSquare D)
    {R : Polynomial ℤ} (hR_deg : 1 ≤ R.natDegree) :
    Real.exp (-quadC_mahler a D * (R.natDegree : ℝ) * (polySizeInt R) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 2) ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) R‖ := by
  have hR_ne : R ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)
  let P := R.primPart
  have hP_prim : P.IsPrimitive := R.isPrimitive_primPart
  have hP_deg_eq : P.natDegree = R.natDegree := R.natDegree_primPart
  have hP_deg : 1 ≤ P.natDegree := by omega
  have hR_eq : Polynomial.C R.content * P = R := R.eq_C_content_mul_primPart.symm
  have hcont_ne : R.content ≠ 0 := (Polynomial.content_eq_zero_iff.not).mpr hR_ne
  have hev_le : ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) P‖ ≤
      ‖Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) R‖ := by
    have hev : Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) R =
        ((R.content : ℤ) : ℂ) *
          Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) P := by
      conv_lhs => rw [← hR_eq]
      rw [map_mul, Polynomial.aeval_C]; rfl
    have hc1 : (1 : ℝ) ≤ ‖((R.content : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hcont_ne
    rw [hev, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc1
  have htP_le : polySizeInt P ≤ polySizeInt R := polySizeInt_primPart_le hR_ne
  have htP_nn : 0 ≤ polySizeInt P := polySizeInt_nonneg_of_ne_zero hP_prim.ne_zero
  have hLP_le : Real.log ((P.natDegree : ℝ) * polySizeInt P + 100) ≤
      Real.log ((R.natDegree : ℝ) * polySizeInt R + 100) := by
    refine Real.log_le_log (by positivity) ?_
    rw [hP_deg_eq]
    gcongr
  have hLP_nn : 0 ≤ Real.log ((P.natDegree : ℝ) * polySizeInt P + 100) :=
    (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
  have hprim := primitive_nat_pow_sqrt_measure_polySizeInt ha hD P.natDegree P hP_prim hP_deg le_rfl
  refine le_trans (Real.exp_le_exp.mpr ?_) (hprim.trans hev_le)
  have hcm_nn : 0 ≤ quadC_mahler a D := (quadC_mahler_pos ha hD).le
  have h1 : quadC_mahler a D * (P.natDegree : ℝ) * (polySizeInt P) ^ 2 *
        (Real.log ((P.natDegree : ℝ) * polySizeInt P + 100)) ^ 2 ≤
      quadC_mahler a D * (R.natDegree : ℝ) * (polySizeInt R) ^ 2 *
        (Real.log ((R.natDegree : ℝ) * polySizeInt R + 100)) ^ 2 := by
    have hlog_mid_nn : 0 ≤ Real.log ((R.natDegree : ℝ) * polySizeInt P + 100) :=
      (one_le_log_hundred_add_nonneg (by positivity)).trans' zero_le_one
    rw [hP_deg_eq]
    gcongr
  linarith only [h1]

/-- **Main Part 2 Engine (`effective_nat_pow_sqrt_measure_exp`):**
Zero-threshold effective polynomial transcendence measure with `(A_d, A_H, B) = (1, 2, 2)`
for EVERY `a^{√D}` (`2 ≤ a`, `¬ IsSquare D`). -/
theorem effective_nat_pow_sqrt_measure_exp
    (a D : ℕ) (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
      (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) 1 2 2 := by
  have hcm_pos : 0 < quadC_mahler a D := quadC_mahler_pos ha hD
  refine ⟨quadC_final a D, by unfold quadC_final; positivity, fun R hR_ne hR_deg => ?_⟩
  dsimp only
  let d : ℝ := (R.natDegree : ℝ)
  let H : ℝ := (polyNorm R : ℝ)
  let tR : ℝ := polySizeInt R
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hR_deg
  have hH1 : 1 ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_ge1 : 1 ≤ Real.log (H + 2) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith only [he3, hH1])
  have hsup_le : polySupNormInt R ≤ H + 2 := by
    rw [polySupNormInt_eq_polyNorm]
    dsimp only [H]
    linarith only
  have hnaive_le : polyNaiveSizeInt R ≤ Real.log (H + 2) + d := by
    unfold polyNaiveSizeInt
    have hsup_pos : 0 < polySupNormInt R :=
      lt_of_lt_of_le one_pos (one_le_polySupNormInt_of_ne_zero hR_ne)
    have hlog := Real.log_le_log hsup_pos hsup_le
    change (d + Real.log (polySupNormInt R)) ≤ Real.log (H + 2) + d
    linarith only [hlog]
  have ht_le : tR ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) := by
    calc tR ≤ (3 / 2 : ℝ) * polyNaiveSizeInt R := polySizeInt_le_three_halves_polyNaiveSizeInt hR_ne
      _ ≤ (3 / 2 : ℝ) * (Real.log (H + 2) + d) := by gcongr
  have ht_nn : 0 ≤ tR := polySizeInt_nonneg_of_ne_zero hR_ne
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
  have hgen := general_nat_pow_sqrt_measure_polySizeInt ha hD hR_deg
  refine le_trans (Real.exp_le_exp.mpr ?_) hgen
  have hmain : quadC_mahler a D * d * tR ^ 2 * (Real.log (d * tR + 100)) ^ 2 ≤
      quadC_final a D * d ^ 1 * (Real.log (H + 2) + d) ^ 2 * (Real.log x) ^ 2 := by
    calc quadC_mahler a D * d * tR ^ 2 * (Real.log (d * tR + 100)) ^ 2
        = (quadC_mahler a D * d) * (tR ^ 2 * (Real.log (d * tR + 100)) ^ 2) := by ring
      _ ≤ (quadC_mahler a D * d) * (((9 / 4 : ℝ) * (Real.log (H + 2) + d) ^ 2) * (9 * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ht_sq hlogB_sq (pow_nonneg hlogB_nn 2) (by positivity))
            (by positivity)
      _ = quadC_final a D * d ^ 1 * (Real.log (H + 2) + d) ^ 2 * (Real.log x) ^ 2 := by
          unfold quadC_final; ring
  linarith only [hmain]

/-- Real-valued effective transcendence measure for EVERY `a^{√D}` (`2 ≤ a`, `¬ IsSquare D`). -/
theorem effective_nat_pow_sqrt_measure_real
    (a D : ℕ) (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Polynomial ℤ), P ≠ 0 → 1 ≤ P.natDegree →
        let d : ℝ := (P.natDegree : ℝ)
        let H : ℝ := (polyNorm P : ℝ)
        Real.exp (-C * d ^ 1 * (Real.log (H + 2) + d) ^ 2 *
            (Real.log (d * Real.log (H + 2) + 100)) ^ 2) ≤
          |Polynomial.aeval ((a : ℝ) ^ Real.sqrt (D : ℝ)) P| := by
  obtain ⟨C, hC_pos, hmeas⟩ := effective_nat_pow_sqrt_measure_exp a D ha hD
  refine ⟨C, hC_pos, fun P hP_ne hP_deg => ?_⟩
  have h := hmeas P hP_ne hP_deg
  have hcomp : Polynomial.aeval (((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ) : ℂ) P =
      ((Polynomial.aeval ((a : ℝ) ^ Real.sqrt (D : ℝ)) P : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ)
      ((a : ℝ) ^ Real.sqrt (D : ℝ)) P)
  rwa [hcomp, Complex.norm_real, Real.norm_eq_abs] at h

private lemma not_isSquare_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨k, hk⟩
  have hlt : k ≤ 2 := by nlinarith only [hk]
  interval_cases k <;> omega

private lemma not_isSquare_five : ¬ IsSquare (5 : ℕ) := by
  rintro ⟨k, hk⟩
  have hlt : k ≤ 2 := by nlinarith only [hk]
  interval_cases k <;> omega

/-- Concrete corollary: `HasPolyTranscendenceMeasureGenExp (3^√3) 1 2 2`. -/
theorem effective_three_pow_sqrt3_measure_exp :
    PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
      ((((3 : ℕ) : ℝ) ^ Real.sqrt ((3 : ℕ) : ℝ) : ℝ) : ℂ) 1 2 2 :=
  effective_nat_pow_sqrt_measure_exp 3 3 (by norm_num) not_isSquare_three

/-- Concrete corollary: `HasPolyTranscendenceMeasureGenExp (2^√3) 1 2 2`. -/
theorem effective_two_pow_sqrt3_measure_exp :
    PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
      ((((2 : ℕ) : ℝ) ^ Real.sqrt ((3 : ℕ) : ℝ) : ℝ) : ℂ) 1 2 2 :=
  effective_nat_pow_sqrt_measure_exp 2 3 (by norm_num) not_isSquare_three

/-- Concrete corollary: `HasPolyTranscendenceMeasureGenExp (5^√5) 1 2 2`. -/
theorem effective_five_pow_sqrt5_measure_exp :
    PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
      ((((5 : ℕ) : ℝ) ^ Real.sqrt ((5 : ℕ) : ℝ) : ℝ) : ℂ) 1 2 2 :=
  effective_nat_pow_sqrt_measure_exp 5 5 (by norm_num) not_isSquare_five

end QuadGSMahlerReduction

/-! ### Part 2E: Zero-`e`, Zero-`log` `trdeg ≥ 3` Towers for EVERY `(a, D)` (`a ≥ 2, ¬ IsSquare D`) -/

section QuadGSTowerTrdegThree

/-- The 24-generator real `a^{√D}` tower set:
`{a^{√D}} ∪ {a^{a^{k √D}} | k ∈ [-11, 12] \ {0}}`. -/
noncomputable def natPowSqrtTowerSetReal (a D : ℕ) : Set ℝ :=
  { (a : ℝ) ^ Real.sqrt (D : ℝ) } ∪
    { y : ℝ | ∃ k ∈ (Finset.Icc (-11 : ℤ) 12).erase 0,
      y = (a : ℝ) ^ ((a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ))) }

/-- Complex image of `natPowSqrtTowerSetReal a D`. -/
noncomputable def natPowSqrtTowerSet (a D : ℕ) : Set ℂ :=
  ((↑) : ℝ → ℂ) '' natPowSqrtTowerSetReal a D

private noncomputable def ratOfRealAlgHom : ℝ →ₐ[ℚ] ℂ where
  toRingHom := Complex.ofRealHom
  commutes' q := by simp

private theorem transcendental_real_of_complex {x : ℝ}
    (hx : Transcendental ℚ (x : ℂ)) : Transcendental ℚ x := by
  rintro ⟨P, hP0, hPev⟩
  apply hx
  refine ⟨P, hP0, ?_⟩
  have h : Polynomial.aeval (x : ℂ) P = ((Polynomial.aeval x P : ℝ) : ℂ) := by
    change Polynomial.aeval (ratOfRealAlgHom x) P = ratOfRealAlgHom (Polynomial.aeval x P)
    exact Polynomial.aeval_algHom_apply ratOfRealAlgHom x P
  rw [h, hPev, Complex.ofReal_zero]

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

/-- **General Zero-`e`, Zero-`log` `trdeg ≥ 3` Tower (Complex Form):**
For EVERY `a ≥ 2` and non-square `D`, `trdeg_ℚ(natPowSqrtTowerSet a D) ≥ 3`. -/
theorem three_le_trdeg_zero_e_zero_log_nat_pow_sqrt_tower_complex
    (a D : ℕ) (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (natPowSqrtTowerSet a D)) := by
  let K := IntermediateField.adjoin ℚ (natPowSqrtTowerSet a D)
  let α : ℂ := ((a : ℝ) ^ Real.sqrt (D : ℝ) : ℝ)
  have hαK : α ∈ K :=
    IntermediateField.subset_adjoin _ _ ⟨(a : ℝ) ^ Real.sqrt (D : ℝ), Or.inl rfl, rfl⟩
  have hmeas := effective_nat_pow_sqrt_measure_exp a D ha hD
  have htrans : Transcendental ℚ α :=
    PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.transcendental_of_hasPolyTranscendenceMeasureGenExp
      hmeas
  have htrans_real : Transcendental ℚ ((a : ℝ) ^ Real.sqrt (D : ℝ)) :=
    transcendental_real_of_complex htrans
  have hzpow : ∀ k : ℤ, ((a : ℝ) ^ Real.sqrt (D : ℝ)) ^ k =
      (a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ)) := by
    intro k
    rw [← Real.rpow_intCast ((a : ℝ) ^ Real.sqrt (D : ℝ)) k,
      ← Real.rpow_mul (Nat.cast_nonneg a), mul_comm]
  have htr2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ K := by
    have hq0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have hq1 : (a : ℚ) ≠ 1 := by exact_mod_cast (by omega : a ≠ 1)
    have h7 := PiTower.Round8PureGmTrdegTwo.pure_gm54_centered_rat_powers_seven
      htrans_real hq0 hq1 one_ne_zero
    let θR : ℝ := (a : ℝ) ^ Real.sqrt (D : ℝ)
    let S7 : Set ℝ :=
      {((a : ℚ) : ℝ) ^ θR ^ (-3 * (1 : ℤ)), ((a : ℚ) : ℝ) ^ θR ^ (-2 * (1 : ℤ)),
       ((a : ℚ) : ℝ) ^ θR ^ (-(1 : ℤ)), ((a : ℚ) : ℝ) ^ θR ^ (1 : ℤ),
       ((a : ℚ) : ℝ) ^ θR ^ (2 * (1 : ℤ)), ((a : ℚ) : ℝ) ^ θR ^ (3 * (1 : ℤ)),
       ((a : ℚ) : ℝ) ^ θR ^ (4 * (1 : ℤ))}
    have hmem_z : ∀ k : ℤ, k ∈ (Finset.Icc (-11 : ℤ) 12).erase 0 →
        ((a : ℚ) : ℝ) ^ θR ^ k ∈ natPowSqrtTowerSetReal a D := fun k hk =>
      Or.inr ⟨k, hk, by dsimp only [θR]; rw [Rat.cast_natCast, hzpow k]⟩
    have hS7_sub : S7 ⊆ natPowSqrtTowerSetReal a D := by
      intro y hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [mul_one]; exact hmem_z (-3) (by decide)
      · rw [mul_one]; exact hmem_z (-2) (by decide)
      · exact hmem_z (-1) (by decide)
      · exact hmem_z 1 (by decide)
      · rw [mul_one]; exact hmem_z 2 (by decide)
      · rw [mul_one]; exact hmem_z 3 (by decide)
      · rw [mul_one]; exact hmem_z 4 (by decide)
    have hinc : IntermediateField.adjoin ℚ S7 ≤ IntermediateField.adjoin ℚ (natPowSqrtTowerSetReal a D) :=
      IntermediateField.adjoin.mono ℚ S7 (natPowSqrtTowerSetReal a D) hS7_sub
    have htr_real : (2 : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (natPowSqrtTowerSetReal a D)) := by
      have h7c : (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ S7) := by
        exact_mod_cast h7
      exact h7c.trans (trdeg_le_of_injective (IntermediateField.inclusion hinc)
        (IntermediateField.inclusion_injective hinc))
    calc (2 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (natPowSqrtTowerSetReal a D)) := htr_real
      _ = Algebra.trdeg ℚ K := trdeg_adjoin_real_eq_complex (natPowSqrtTowerSetReal a D)
  refine PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.three_le_trdeg_of_poly_measure_gen_exp_and_bivar_engine
    K hαK htr2 hmeas (by norm_num : 1 ≤ 25) (by norm_num : 1 ≤ 1 + 2)
    (by norm_num : 2 * (1 + 2) * 25 < 156) fun β _hβ hind halg => ?_
  let x : Fin 13 → ℂ := fun i => α ^ (i : ℕ)
  let u₀ : ℂ := (Real.log (a : ℝ) : ℂ) * α ^ (-11 : ℤ)
  let y : Fin 12 → ℂ := fun j => u₀ * α ^ (j : ℕ)
  have hx : LinearIndependent ℚ x := linearIndependent_pow_of_transcendental htrans 13
  have hy_base : LinearIndependent ℚ (fun j : Fin 12 => α ^ (j : ℕ)) :=
    linearIndependent_pow_of_transcendental htrans 12
  have ha0R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1R : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hα_ne : α ≠ 0 := by
    have hr : 0 < (a : ℝ) ^ Real.sqrt (D : ℝ) := Real.rpow_pos_of_pos ha0R _
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hloga_ne : (Real.log (a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos ha1R).ne'
  have hu₀_ne : u₀ ≠ 0 := mul_ne_zero hloga_ne (zpow_ne_zero (-11) hα_ne)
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
        (((a : ℝ) ^ ((a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ))) : ℝ) : ℂ) := by
      have hxy : x i * y j =
          ((Real.log (a : ℝ) * (a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ)) : ℝ) : ℂ) := by
        have hpow_z : α ^ k = (((a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ)) : ℝ) : ℂ) := by
          rw [← hzpow k]
          push_cast [α]
          rfl
        have hk_eq : α ^ (i : ℕ) * (α ^ (-11 : ℤ) * α ^ (j : ℕ)) = α ^ k := by
          rw [← zpow_natCast α (i : ℕ), ← zpow_natCast α (j : ℕ),
            ← zpow_add₀ hα_ne, ← zpow_add₀ hα_ne]
          have hex : (i : ℤ) + (-11 + (j : ℤ)) = k := by dsimp only [k]; ring
          rw [hex]
        calc x i * y j = (Real.log (a : ℝ) : ℂ) * (α ^ (i : ℕ) * (α ^ (-11 : ℤ) * α ^ (j : ℕ))) := by
              dsimp only [x, y, u₀]; ring
          _ = (Real.log (a : ℝ) : ℂ) * α ^ k := by rw [hk_eq]
          _ = ((Real.log (a : ℝ) * (a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ)) : ℝ) : ℂ) := by
              rw [hpow_z]; push_cast; rfl
      rw [hxy, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos ha0R]
    rw [hexp_eq]
    by_cases hk0 : k = 0
    · rw [hk0]
      have hval : (((a : ℝ) ^ ((a : ℝ) ^ (((0 : ℤ) : ℝ) * Real.sqrt (D : ℝ))) : ℝ) : ℂ) =
          algebraMap ℚ ℂ (a : ℚ) := by simp
      rw [hval]
      exact isAlgebraic_algebraMap ((a : ℚ) : ↥(IntermediateField.adjoin ℚ ({α, β} : Set ℂ)))
    · have hk_mem : k ∈ (Finset.Icc (-11 : ℤ) 12).erase 0 :=
        Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩
      exact halg _ (IntermediateField.subset_adjoin _ _ ⟨_, Or.inr ⟨k, hk_mem, rfl⟩, rfl⟩)
  exact PiTower.Round8BivarSiegelGmGeneral.bivar_gm_13_12_exists_small_poly_seq hind hx hy hexp_alg

/-- **General Zero-`e`, Zero-`log` `trdeg ≥ 3` Tower (Real Form):**
For EVERY `a ≥ 2` and non-square `D`, the real field generated by `{a^{√D}} ∪ {a^{a^{k√D}} | k ∈ [-11, 12] \ {0}}`
has transcendence degree at least `3` over `ℚ` (zero `e`, zero `log`). -/
theorem three_le_trdeg_zero_e_zero_log_nat_pow_sqrt_tower
    (a D : ℕ) (ha : 2 ≤ a) (hD : ¬ IsSquare D) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (({(a : ℝ) ^ Real.sqrt (D : ℝ)} : Set ℝ) ∪
        { y : ℝ | ∃ k ∈ (Finset.Icc (-11 : ℤ) 12).erase 0,
          y = (a : ℝ) ^ ((a : ℝ) ^ ((k : ℝ) * Real.sqrt (D : ℝ))) })) := by
  change (3 : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (natPowSqrtTowerSetReal a D))
  rw [trdeg_adjoin_real_eq_complex]
  exact three_le_trdeg_zero_e_zero_log_nat_pow_sqrt_tower_complex a D ha hD

end QuadGSTowerTrdegThree

/-! ## Part 3: O3 Falsification & Sharpness Controls -/

section O3Controls

/-- **O3 Control 1 (Part 1 boundary `r = 1`):** `log 1 = 0` is algebraic, so it fails
`HasPolyTranscendenceMeasureExp ((Real.log (1 : ℝ) : ℝ) : ℂ) 2 5`. -/
theorem o3_log_one_fails_measure :
    ¬ PiTower.Round8ScaleSteppingTrdegThree.HasPolyTranscendenceMeasureExp
      ((Real.log (1 : ℝ) : ℝ) : ℂ) 2 5 := by
  intro hmeas
  have hzero : ((Real.log (1 : ℝ) : ℝ) : ℂ) = algebraMap ℚ ℂ 0 := by simp
  have halg : IsAlgebraic ℚ ((Real.log (1 : ℝ) : ℝ) : ℂ) := by
    rw [hzero]
    exact isAlgebraic_algebraMap (0 : ℚ)
  exact PiTower.Round8ScaleSteppingTrdegThree.transcendental_of_hasPolyTranscendenceMeasureExp
    hmeas halg

/-- **O3 Control 2 (Part 2 non-square boundary `D = 4`):** `IsSquare 4` holds and
`2^√4 = 4` fails `HasPolyTranscendenceMeasureGenExp`. -/
theorem o3_square_D_fails_measure :
    IsSquare (4 : ℕ) ∧
      ¬ PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
        ((((2 : ℕ) : ℝ) ^ Real.sqrt ((4 : ℕ) : ℝ) : ℝ) : ℂ) 1 2 2 := by
  refine ⟨⟨2, rfl⟩, fun hmeas => ?_⟩
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    have : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hval : ((((2 : ℕ) : ℝ) ^ Real.sqrt ((4 : ℕ) : ℝ) : ℝ) : ℂ) = algebraMap ℚ ℂ 4 := by
    rw [hsqrt4]
    norm_num
  have halg : IsAlgebraic ℚ ((((2 : ℕ) : ℝ) ^ Real.sqrt ((4 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [hval]
    exact isAlgebraic_algebraMap (4 : ℚ)
  exact PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.transcendental_of_hasPolyTranscendenceMeasureGenExp
    hmeas halg

/-- **O3 Control 3 (Part 2 base boundary `a = 1`):** `1^√2 = 1` fails
`HasPolyTranscendenceMeasureGenExp`. -/
theorem o3_base_one_fails_measure :
    ¬ PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.HasPolyTranscendenceMeasureGenExp
      ((((1 : ℕ) : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ) : ℝ) : ℂ) 1 2 2 := by
  intro hmeas
  have hval : ((((1 : ℕ) : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ) : ℝ) : ℂ) = algebraMap ℚ ℂ 1 := by simp
  have halg : IsAlgebraic ℚ ((((1 : ℕ) : ℝ) ^ Real.sqrt ((2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [hval]
    exact isAlgebraic_algebraMap (1 : ℚ)
  exact PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.transcendental_of_hasPolyTranscendenceMeasureGenExp
    hmeas halg

end O3Controls

end

end PiTower.Staging.W12A3GeneralLogRatAndQuadGS
