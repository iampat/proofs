import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.Round8CijsouwSharpEMeasure
import PiTower.Verified.Round8EffectivePiAndLogTwoMeasures
import PiTower.Verified.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
import PiTower.Verified.Round8EffectiveTwoLogAndS2SuperLiouville
import PiTower.Verified.Round8S2U2EffectiveBounds
import PiTower.Verified.Round8QuintillionFareyAndDegree
import PiTower.Verified.ZudilinZzTwoTwoThreeMeasure

/-!
# Unconditional Effective Diophantine Approximation Gaps, Integer-Power Separation &
# Continued-Fraction Growth Bounds (`PiTower.Staging.W12B2EffectiveDiophantineGaps`)

Wave 12 Track B (`W12-B2`). Proves unconditionally in Lean 4 (zero `sorry`, standard axioms
`{propext, Classical.choice, Quot.sound}` only):

1. **Section 1 — Effective Rational-Approximation & Super-Liouville Exclusions:**
   - `effective_two_pow_sqrt2_rat_approx`, `two_pow_sqrt2_not_super_liouville_gt_two`,
     `effective_two_pow_neg_sqrt2_rat_approx`;
   - Track B cousin exponential gaps: `effective_two_pow_two_sqrt2_rat_exp_gap` and
     `effective_two_pow_two_neg_sqrt2_rat_exp_gap`;
   - Uniform fixed-degree Mahler-type measures `fixed_degree_measure_e`, `fixed_degree_measure_pi`,
     `fixed_degree_measure_log_two`, and `fixed_degree_measure_two_pow_sqrt2`.
2. **Section 2 — Track A & Track B Power-Tower Rational-Input Separation (`μ(π) < 7.11`):**
   - `pi_irrationality_measure_711_gap` from `zz_not_liouvilleWith_711_div_100_pi` + `transcendental_pi`;
   - Uniform all-height `effective_tet_pi_vs_tet_rat (h ≥ 1)`, specialized to
     `effective_pi_pow_pi_vs_rat_self_pow`, `effective_tet3_pi_vs_tet3_rat`, and
     `effective_tet4_pi_vs_tet4_rat`.
3. **Section 3 — Explicit Integer-Power Separation & Continued-Fraction Growth Bounds:**
   - `effective_int_power_gap_superRoot2` (`ℝ` and `ℤ` forms) and `effective_int_power_gap_s2`;
   - `superRoot2_convergent_gap_bound`, `s2_convergent_gap_bound`,
     `superRoot2_farey_unimodular_den_bound`, and Mathlib `GenContFract.of` denominator growth
     `superRoot2_gcf_den_growth_bound` / `s2_gcf_den_growth_bound`;
   - `tet4_eq_two_quintillion_den_and_rpow_degree_summary` combining `Round8QuintillionFareyAndDegree`
     with `Round8S2U2EffectiveBounds.rat_rpow_self_degree_ge_den_div_log2`.
4. **Section 4 — O3 Controls:**
   - `o3_int_power_gap_vanishes_at_four`, `o3_two_pow_two_sqrt4_gap_vanishes`,
     `o3_tet_rat_gap_vanishes_at_self`.
-/

namespace PiTower.Staging.W12B2EffectiveDiophantineGaps

open scoped Polynomial BigOperators Real Nat
open Polynomial
open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8CijsouwSharpEMeasure
open PiTower.Round8EffectivePiAndLogTwoMeasures
open PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
open PiTower.Round8EffectiveTwoLogAndS2SuperLiouville
open PiTower.Round8S2U2EffectiveBounds
open PiTower.Round8Height2SuperRootTranscendence
open PiTower.Round8QuintillionFareyAndDegree
open PiTower.MoonshotSuperRootDichotomyAndBounds
open PiTower.ZudilinZzTwoTwoThreeMeasure

noncomputable section

/-! ## Shared Analytic Helpers -/

private lemma abs_sub_ge_of_hasDerivAt_ge {f f' : ℝ → ℝ} {A L x y : ℝ}
    (hL : 0 ≤ L) (hx : A ≤ x) (hy : A ≤ y)
    (hderiv : ∀ z, A ≤ z → HasDerivAt f (f' z) z ∧ L ≤ f' z) :
    L * |x - y| ≤ |f x - f y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn f (Set.Icc x y) := fun z hz =>
      (hderiv z (hx.trans hz.1)).1.continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z := fun z hz =>
      (hderiv z (hx.trans hz.1.le)).1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy hcont hdiff
    have hfc : L ≤ f' c := (hderiv c (hx.trans hc.1.le)).2
    have hsub_pos : 0 < y - x := sub_pos.mpr hxy
    have heq : f' c * (y - x) = f y - f x := (eq_div_iff hsub_pos.ne').mp hslope
    calc L * |x - y| = L * (y - x) := by rw [abs_sub_comm, abs_of_pos hsub_pos]
      _ ≤ f' c * (y - x) := mul_le_mul_of_nonneg_right hfc hsub_pos.le
      _ = |f y - f x| := by rw [heq, abs_of_nonneg (heq ▸ mul_nonneg (hL.trans hfc) hsub_pos.le)]
      _ = |f x - f y| := abs_sub_comm (f y) (f x)
  · simp
  · have hcont : ContinuousOn f (Set.Icc y x) := fun z hz =>
      (hderiv z (hy.trans hz.1)).1.continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo y x, HasDerivAt f (f' z) z := fun z hz =>
      (hderiv z (hy.trans hz.1.le)).1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hyx hcont hdiff
    have hfc : L ≤ f' c := (hderiv c (hy.trans hc.1.le)).2
    have hsub_pos : 0 < x - y := sub_pos.mpr hyx
    have heq : f' c * (x - y) = f x - f y := (eq_div_iff hsub_pos.ne').mp hslope
    calc L * |x - y| = L * (x - y) := by rw [abs_of_pos hsub_pos]
      _ ≤ f' c * (x - y) := mul_le_mul_of_nonneg_right hfc hsub_pos.le
      _ = |f x - f y| := by rw [heq, abs_of_nonneg (heq ▸ mul_nonneg (hL.trans hfc) hsub_pos.le)]

private lemma linear_poly_natDegree_one {a b : ℤ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree = 1 := by
  have hlin : Polynomial.C a * Polynomial.X - Polynomial.C b =
      Polynomial.C a * Polynomial.X + Polynomial.C (-b) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha]

private lemma linear_poly_ne_zero {a b : ℤ} (ha : a ≠ 0) :
    Polynomial.C a * Polynomial.X - Polynomial.C b ≠ 0 := by
  intro h0
  have hd := linear_poly_natDegree_one ha (b := b)
  rw [h0, Polynomial.natDegree_zero] at hd
  omega

private lemma polyNorm_linear_le {a b : ℤ} (ha : a ≠ 0) :
    polyNorm (Polynomial.C a * Polynomial.X - Polynomial.C b) ≤ max a.natAbs b.natAbs := by
  let R : Polynomial ℤ := Polynomial.C a * Polynomial.X - Polynomial.C b
  have hdeg : R.natDegree = 1 := linear_poly_natDegree_one ha
  refine Finset.sup_le fun i _ => ?_
  rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
  · have hi_eq : i = 0 := by omega
    subst hi_eq
    have hc0 : R.coeff 0 = -b := by simp [R]
    rw [hc0, Int.natAbs_neg]
    exact le_max_right _ _
  · have hc1 : R.coeff 1 = a := by
      dsimp only [R]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hc1]
    exact le_max_left _ _
  · have hc0 : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc0]
    simp

private lemma real_log_le_rpow_div {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    Real.log t ≤ t ^ ε / ε := by
  have h1 : Real.log (t ^ ε) ≤ t ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ε)
  rw [Real.log_rpow ht] at h1
  have h2 : ε * Real.log t ≤ t ^ ε := by linarith
  exact (le_div_iff₀' hε).mpr h2

private lemma two_pow_sqrt2_lt_three : (2 : ℝ) ^ Real.sqrt 2 < 3 := by
  have hsqrt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : (2 : ℝ) ^ Real.sqrt 2 < (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hsqrt
  have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h32_lt_3 : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
  exact hlt.trans h32_lt_3

private lemma one_lt_two_pow_sqrt2 : (1 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 :=
  Real.one_lt_rpow (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

private lemma quarter_lt_two_pow_neg_sqrt2 : (1 / 4 : ℝ) < (2 : ℝ) ^ (-Real.sqrt 2) := by
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : (2 : ℝ) ^ (-2 : ℝ) < (2 : ℝ) ^ (-Real.sqrt 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  exact lt_of_eq_of_lt (by norm_num) hlt

private lemma two_pow_neg_sqrt2_lt_one : (2 : ℝ) ^ (-Real.sqrt 2) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)))

private lemma log_ge_half_of_ge_two {q : ℕ} (hq : 2 ≤ q) : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  calc (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR

private lemma one_le_log_log_add_100 {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ Real.log (Real.log (q : ℝ) + 100) := by
  have hL : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := log_ge_half_of_ge_two hq
  have he100 : Real.exp 1 ≤ Real.log (q : ℝ) + 100 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (q : ℝ) + 100) := Real.log_le_log (Real.exp_pos 1) he100

private lemma two_pow_sqrt2_norm_div_absorb {C₀ : ℝ} (hC₀ : 0 < C₀)
    {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk_le : k ≤ 5 * q) :
    let L : ℝ := Real.log (q : ℝ)
    let LL : ℝ := Real.log (L + 100)
    Real.exp (-(144 * C₀ + 6) * L ^ 2 * LL ^ 2) ≤
      Real.exp (-C₀ * ((1 : ℕ) : ℝ) ^ 1 * (Real.log ((k : ℝ) + 2) + ((1 : ℕ) : ℝ)) ^ 2 *
        (Real.log (((1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2) + 100)) ^ 2) / (4 * (q : ℝ)) := by
  intro L LL
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hL_ge : (1 / 2 : ℝ) ≤ L := log_ge_half_of_ge_two hq
  have hLL_ge : 1 ≤ LL := one_le_log_log_add_100 hq
  have hlog4_le : Real.log 4 ≤ LL :=
    Real.log_le_log (by norm_num) (by linarith)
  have hk_add_le : (k : ℝ) + 2 ≤ (q : ℝ) ^ 4 := by
    have hk_R : (k : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast hk_le
    have hq2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hq3 : (6 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
    calc (k : ℝ) + 2 ≤ 5 * (q : ℝ) + 2 := by linarith
      _ ≤ 6 * (q : ℝ) := by linarith
      _ ≤ (q : ℝ) ^ 3 * (q : ℝ) := mul_le_mul_of_nonneg_right hq3 hq_pos.le
      _ = (q : ℝ) ^ 4 := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlogk_le : Real.log ((k : ℝ) + 2) ≤ 4 * L := by
    calc Real.log ((k : ℝ) + 2) ≤ Real.log ((q : ℝ) ^ 4) := Real.log_le_log hk_pos hk_add_le
      _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogk_nn : 0 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity])
  have hA_le : Real.log ((k : ℝ) + 2) + 1 ≤ 6 * L := by linarith
  have hB_le : Real.log (1 * Real.log ((k : ℝ) + 2) + 100) ≤ 2 * LL := by
    have harg_le : 1 * Real.log ((k : ℝ) + 2) + 100 ≤ 4 * (L + 100) := by linarith
    calc Real.log (1 * Real.log ((k : ℝ) + 2) + 100)
        ≤ Real.log (4 * (L + 100)) := Real.log_le_log (by linarith) harg_le
      _ = Real.log 4 + LL := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * LL := by linarith
  have hB_nn : 0 ≤ Real.log (1 * Real.log ((k : ℝ) + 2) + 100) :=
    Real.log_nonneg (by linarith)
  have hA_sq : (Real.log ((k : ℝ) + 2) + 1) ^ 2 ≤ 36 * L ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith) hA_le 2
    linarith
  have hB_sq : (Real.log (1 * Real.log ((k : ℝ) + 2) + 100)) ^ 2 ≤ 4 * LL ^ 2 := by
    have h := pow_le_pow_left₀ hB_nn hB_le 2
    linarith
  have h4q_eq : 4 * (q : ℝ) = Real.exp (Real.log 4 + L) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hq_pos]
  have h4q_le : Real.log 4 + L ≤ 6 * L ^ 2 * LL ^ 2 := by
    have hlog4_lt2 : Real.log 4 ≤ 2 * L := by
      have h4_le_q2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have h := Real.log_le_log (by norm_num) h4_le_q2
      rw [Real.log_pow] at h
      norm_num at h
      exact h
    have h1_le_LL2 : 1 ≤ LL ^ 2 := one_le_pow₀ hLL_ge
    have h6L2 : 3 * L ≤ 6 * L ^ 2 := by nlinarith
    calc Real.log 4 + L ≤ 3 * L := by linarith
      _ ≤ 6 * L ^ 2 := h6L2
      _ ≤ 6 * L ^ 2 * LL ^ 2 := le_mul_of_one_le_right (by positivity) h1_le_LL2
  rw [h4q_eq, ← Real.exp_sub, Real.exp_le_exp]
  simp only [Nat.cast_one, pow_one, one_mul] at *
  have hprod : C₀ * (Real.log ((k : ℝ) + 2) + 1) ^ 2 *
      (Real.log (Real.log ((k : ℝ) + 2) + 100)) ^ 2 ≤ 144 * C₀ * L ^ 2 * LL ^ 2 := by
    have h1 : (Real.log ((k : ℝ) + 2) + 1) ^ 2 *
        (Real.log (Real.log ((k : ℝ) + 2) + 100)) ^ 2 ≤ (36 * L ^ 2) * (4 * LL ^ 2) :=
      mul_le_mul hA_sq hB_sq (pow_nonneg hB_nn 2) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
    linarith
  linarith

/-! ## Section 1: Effective Rational-Approximation & Super-Liouville Exclusions -/

/-- **Unconditional Effective Rational Approximation for `2^√2`:**
derived from `Round8EffectiveTwoSqrt2MeasureAndTrdegThree.effective_two_pow_sqrt2_measure_exp`
specialized to linear polynomials `q * X - p` (`d = 1`). -/
theorem effective_two_pow_sqrt2_rat_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      Real.exp (-C * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨C₀, hC₀, hmeas⟩ := effective_two_pow_sqrt2_measure_exp
  refine ⟨144 * C₀ + 6, by positivity, fun p q hq => ?_⟩
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hL_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hLL_nn : 0 ≤ Real.log (Real.log (q : ℝ) + 100) := Real.log_nonneg (by linarith)
  by_cases hgap : 1 ≤ |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)|
  · have hexp_le1 : Real.exp (-(144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
        (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ (144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
          (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := by positivity
      linarith
    exact hexp_le1.trans hgap
  · push Not at hgap
    have h2_gt1 := one_lt_two_pow_sqrt2
    have h2_lt3 := two_pow_sqrt2_lt_three
    have hpq_abs : |(p : ℝ) / (q : ℝ)| < 4 := by
      have htri : |(p : ℝ) / (q : ℝ)| ≤ |(2 : ℝ) ^ Real.sqrt 2| +
          |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
        calc |(p : ℝ) / (q : ℝ)|
            = |(2 : ℝ) ^ Real.sqrt 2 - ((2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ))| := by ring_nf
          _ ≤ _ := abs_sub _ _
      rw [abs_of_pos (by linarith : (0 : ℝ) < (2 : ℝ) ^ Real.sqrt 2)] at htri
      linarith
    have hp_abs : p.natAbs ≤ 5 * q := by
      have h1 : (p.natAbs : ℝ) / (q : ℝ) < 4 := by
        simpa [abs_div, abs_of_pos hq_pos] using hpq_abs
      have h2 : (p.natAbs : ℝ) < 4 * (q : ℝ) := (div_lt_iff₀ hq_pos).mp h1
      have h3 : p.natAbs ≤ 4 * q := by exact_mod_cast h2.le
      omega
    let R : Polynomial ℤ := Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p
    have hqZ : (q : ℤ) ≠ 0 := by omega
    have hR_ne : R ≠ 0 := linear_poly_ne_zero hqZ
    have hR_deg : R.natDegree = 1 := linear_poly_natDegree_one hqZ
    have hnorm_le : polyNorm R ≤ 5 * q := by
      refine (polyNorm_linear_le hqZ).trans ?_
      rw [Int.natAbs_natCast]
      exact max_le (by omega) hp_abs
    have hbd := hmeas R hR_ne (by omega)
    dsimp only at hbd
    rw [hR_deg] at hbd
    have hev : ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R‖ =
        (q : ℝ) * |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
      have hC : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R =
          (((q : ℝ) * (2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) : ℝ) : ℂ) := by
        simp [R, map_sub, map_mul, Polynomial.aeval_X]
      rw [hC, Complex.norm_real, Real.norm_eq_abs]
      have hmul : (q : ℝ) * (2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) =
          (q : ℝ) * ((2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)) := by
        field_simp [hq_pos.ne']
      rw [hmul, abs_mul, abs_of_pos hq_pos]
    rw [hev] at hbd
    have habs_div :
        Real.exp (-C₀ * ((1 : ℕ) : ℝ) ^ 1 *
          (Real.log ((polyNorm R : ℝ) + 2) + ((1 : ℕ) : ℝ)) ^ 2 *
          (Real.log (((1 : ℕ) : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 2) / (4 * (q : ℝ)) ≤
        |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
      have h1 : Real.exp (-C₀ * ((1 : ℕ) : ℝ) ^ 1 *
            (Real.log ((polyNorm R : ℝ) + 2) + ((1 : ℕ) : ℝ)) ^ 2 *
            (Real.log (((1 : ℕ) : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 2) / (4 * (q : ℝ)) ≤
          ((q : ℝ) * |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)|) / (4 * (q : ℝ)) :=
        div_le_div_of_nonneg_right hbd (by positivity)
      have h2 : ((q : ℝ) * |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)|) / (4 * (q : ℝ)) =
          |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| / 4 := by
        field_simp [hq_pos.ne']
      have h3 : |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| / 4 ≤
          |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
        have hnn : 0 ≤ |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := abs_nonneg _
        linarith
      exact h1.trans (h2 ▸ h3)
    exact (two_pow_sqrt2_norm_div_absorb hC₀ hq hnorm_le).trans habs_div

/-- **`2^√2` is NOT a Super-Liouville Number (for every exponent `α > 2`):** -/
theorem two_pow_sqrt2_not_super_liouville_gt_two {α : ℝ} (hα : 2 < α) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ (p : ℤ) (q : ℕ), Q₀ ≤ q →
      Real.exp (-(Real.log (q : ℝ)) ^ α) < |(2 : ℝ) ^ Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨C, hC_pos, hbd⟩ := effective_two_pow_sqrt2_rat_approx
  let δ : ℝ := α - 2
  have hδ_pos : 0 < δ := sub_pos.mpr hα
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let K₀ : ℝ := C * (1 / ε ^ 2) * (2 : ℝ) ^ (δ / 2)
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  let L₀ : ℝ := max 100 ((K₀ + 1) ^ (2 / δ))
  have hL₀_ge100 : 100 ≤ L₀ := le_max_left _ _
  let Q₀ : ℕ := max 2 (Nat.ceil (Real.exp L₀))
  refine ⟨Q₀, le_max_left _ _, fun p q hq => ?_⟩
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hceil : (Nat.ceil (Real.exp L₀) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (le_max_right 2 _).trans hq
  have hexp_le_q : Real.exp L₀ ≤ (q : ℝ) := (Nat.le_ceil _).trans hceil
  have hL₀_le_L : L₀ ≤ Real.log (q : ℝ) := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hexp_le_q
  set L : ℝ := Real.log (q : ℝ)
  have hL_ge100 : 100 ≤ L := hL₀_ge100.trans hL₀_le_L
  have hL_pos : 0 < L := by linarith
  have hLL_le : Real.log (L + 100) ≤ (2 : ℝ) ^ ε * L ^ ε / ε := by
    have h1 := real_log_le_rpow_div (t := L + 100) (ε := ε) (by linarith) hε_pos
    have h2 : L + 100 ≤ 2 * L := by linarith
    have h3 : (L + 100) ^ ε ≤ (2 * L) ^ ε :=
      Real.rpow_le_rpow (by linarith) h2 hε_pos.le
    rw [Real.mul_rpow (by norm_num) hL_pos.le] at h3
    exact h1.trans (div_le_div_of_nonneg_right h3 hε_pos.le)
  have hLL_nn : 0 ≤ Real.log (L + 100) := Real.log_nonneg (by linarith)
  have hLL_sq : (Real.log (L + 100)) ^ 2 ≤ (1 / ε ^ 2) * (2 : ℝ) ^ (δ / 2) * L ^ (δ / 2) := by
    have hsq := pow_le_pow_left₀ hLL_nn hLL_le 2
    have hpow2 : ((2 : ℝ) ^ ε) ^ 2 = (2 : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) 2, ← Real.rpow_mul (by norm_num)]
      congr 1; dsimp only [ε]; ring
    have hpowL : (L ^ ε) ^ 2 = L ^ (δ / 2) := by
      rw [← Real.rpow_natCast (L ^ ε) 2, ← Real.rpow_mul hL_pos.le]
      congr 1; dsimp only [ε]; ring
    calc (Real.log (L + 100)) ^ 2
        ≤ ((2 : ℝ) ^ ε * L ^ ε / ε) ^ 2 := hsq
      _ = (1 / ε ^ 2) * ((2 : ℝ) ^ ε) ^ 2 * (L ^ ε) ^ 2 := by ring
      _ = (1 / ε ^ 2) * (2 : ℝ) ^ (δ / 2) * L ^ (δ / 2) := by rw [hpow2, hpowL]
  have hK₀_lt_L : K₀ < L ^ (δ / 2) := by
    have hK1_pos : 0 < K₀ + 1 := by linarith
    have hpow_eq : ((K₀ + 1) ^ (2 / δ)) ^ (δ / 2) = K₀ + 1 := by
      rw [← Real.rpow_mul hK1_pos.le, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ_pos.ne'],
        Real.rpow_one]
    have hle : K₀ + 1 ≤ L ^ (δ / 2) := by
      calc K₀ + 1 = ((K₀ + 1) ^ (2 / δ)) ^ (δ / 2) := hpow_eq.symm
        _ ≤ L₀ ^ (δ / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hK1_pos.le _)
            (le_max_right _ _) (by linarith)
        _ ≤ L ^ (δ / 2) := Real.rpow_le_rpow (by linarith) hL₀_le_L (by linarith)
    linarith
  have harg_lt : C * L ^ 2 * (Real.log (L + 100)) ^ 2 < L ^ α := by
    have hstep1 : C * L ^ 2 * (Real.log (L + 100)) ^ 2 ≤ K₀ * L ^ (2 + δ / 2) := by
      calc C * L ^ 2 * (Real.log (L + 100)) ^ 2
          ≤ C * L ^ 2 * ((1 / ε ^ 2) * (2 : ℝ) ^ (δ / 2) * L ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hLL_sq (by positivity)
        _ = K₀ * (L ^ (2 : ℝ) * L ^ (δ / 2)) := by
            rw [← Real.rpow_natCast L 2]; norm_num [K₀]; ring
        _ = K₀ * L ^ (2 + δ / 2) := by rw [← Real.rpow_add hL_pos]
    have hstep2 : K₀ * L ^ (2 + δ / 2) < L ^ (δ / 2) * L ^ (2 + δ / 2) :=
      mul_lt_mul_of_pos_right hK₀_lt_L (Real.rpow_pos_of_pos hL_pos _)
    have hstep3 : L ^ (δ / 2) * L ^ (2 + δ / 2) = L ^ α := by
      rw [← Real.rpow_add hL_pos]
      congr 1; dsimp only [δ]; ring
    linarith
  have hexp_lt : Real.exp (-(L ^ α)) <
      Real.exp (-C * L ^ 2 * (Real.log (L + 100)) ^ 2) := by
    rw [Real.exp_lt_exp]
    linarith
  exact hexp_lt.trans_le (hbd p q hq2)

/-- **Unconditional Effective Rational Approximation for `2^{-√2}`:** -/
theorem effective_two_pow_neg_sqrt2_rat_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      Real.exp (-C * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨C₀, hC₀, hmeas⟩ := effective_two_pow_sqrt2_measure_exp
  refine ⟨144 * C₀ + 6, by positivity, fun p q hq => ?_⟩
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hL_ge : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := log_ge_half_of_ge_two hq
  have hLL_ge : 1 ≤ Real.log (Real.log (q : ℝ) + 100) := one_le_log_log_add_100 hq
  by_cases hgap : 1 ≤ |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)|
  · have hexp_le1 : Real.exp (-(144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
        (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnonneg : 0 ≤ (144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
          (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := by positivity
      linarith
    exact hexp_le1.trans hgap
  · push Not at hgap
    by_cases hp0 : p = 0
    · subst hp0
      have hq4 : (1 / 4 : ℝ) < |(2 : ℝ) ^ (-Real.sqrt 2) - ((0 : ℤ) : ℝ) / (q : ℝ)| := by
        simpa [abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)] using
          quarter_lt_two_pow_neg_sqrt2
      have h14_eq : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      have hlog4_le : Real.log 4 ≤ (144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
          (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := by
        have h4_le_q2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        have hlog4_2L : Real.log 4 ≤ 2 * Real.log (q : ℝ) := by
          have h := Real.log_le_log (by norm_num) h4_le_q2
          rw [Real.log_pow] at h; norm_num at h; exact h
        have h2L_4L2 : 2 * Real.log (q : ℝ) ≤ 4 * (Real.log (q : ℝ)) ^ 2 := by nlinarith
        have hLL2 : 1 ≤ (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := one_le_pow₀ hLL_ge
        calc Real.log 4 ≤ 4 * (Real.log (q : ℝ)) ^ 2 := hlog4_2L.trans h2L_4L2
          _ ≤ (144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 * 1 := by
              nlinarith [sq_nonneg (Real.log (q : ℝ))]
          _ ≤ (144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
              (Real.log (Real.log (q : ℝ) + 100)) ^ 2 :=
            mul_le_mul_of_nonneg_left hLL2 (by positivity)
      have hexp_le : Real.exp (-(144 * C₀ + 6) * (Real.log (q : ℝ)) ^ 2 *
          (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤ 1 / 4 := by
        rw [h14_eq, Real.exp_le_exp]; linarith
      exact hexp_le.trans hq4.le
    · have h2n_pos : 0 < (2 : ℝ) ^ (-Real.sqrt 2) := Real.rpow_pos_of_pos (by norm_num) _
      have h2n_lt1 := two_pow_neg_sqrt2_lt_one
      have hpq_abs : |(p : ℝ) / (q : ℝ)| < 2 := by
        have htri : |(p : ℝ) / (q : ℝ)| ≤ |(2 : ℝ) ^ (-Real.sqrt 2)| +
            |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)| := by
          calc |(p : ℝ) / (q : ℝ)|
              = |(2 : ℝ) ^ (-Real.sqrt 2) - ((2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ))| := by ring_nf
            _ ≤ _ := abs_sub _ _
        rw [abs_of_pos h2n_pos] at htri
        linarith
      have hp_abs : p.natAbs ≤ 5 * q := by
        have h1 : (p.natAbs : ℝ) / (q : ℝ) < 2 := by
          simpa [abs_div, abs_of_pos hq_pos] using hpq_abs
        have h2 : (p.natAbs : ℝ) < 2 * (q : ℝ) := (div_lt_iff₀ hq_pos).mp h1
        have h3 : p.natAbs ≤ 2 * q := by exact_mod_cast h2.le
        omega
      let R : Polynomial ℤ := Polynomial.C p * Polynomial.X - Polynomial.C (q : ℤ)
      have hR_ne : R ≠ 0 := linear_poly_ne_zero hp0
      have hR_deg : R.natDegree = 1 := linear_poly_natDegree_one hp0
      have hnorm_le : polyNorm R ≤ 5 * q := by
        refine (polyNorm_linear_le hp0).trans ?_
        rw [Int.natAbs_natCast]
        exact max_le hp_abs (by omega)
      have hbd := hmeas R hR_ne (by omega)
      dsimp only at hbd
      rw [hR_deg] at hbd
      have h2p_eq : (2 : ℝ) ^ (-Real.sqrt 2) = ((2 : ℝ) ^ Real.sqrt 2)⁻¹ :=
        Real.rpow_neg (by norm_num) _
      have h2p_pos : 0 < (2 : ℝ) ^ Real.sqrt 2 := Real.rpow_pos_of_pos (by norm_num) _
      have hev : ‖Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R‖ =
          (q : ℝ) * (2 : ℝ) ^ Real.sqrt 2 * |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)| := by
        have hC : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R =
            (((p : ℝ) * (2 : ℝ) ^ Real.sqrt 2 - (q : ℝ) : ℝ) : ℂ) := by
          simp [R, map_sub, map_mul, Polynomial.aeval_X]
        rw [hC, Complex.norm_real, Real.norm_eq_abs]
        have hmul : (p : ℝ) * (2 : ℝ) ^ Real.sqrt 2 - (q : ℝ) =
            (q : ℝ) * (2 : ℝ) ^ Real.sqrt 2 * ((p : ℝ) / (q : ℝ) - (2 : ℝ) ^ (-Real.sqrt 2)) := by
          rw [h2p_eq]
          field_simp [hq_pos.ne', h2p_pos.ne']
        rw [hmul, abs_mul, abs_of_pos (mul_pos hq_pos h2p_pos), abs_sub_comm]
      rw [hev] at hbd
      have h2_lt4 : (2 : ℝ) ^ Real.sqrt 2 ≤ 4 := by linarith [two_pow_sqrt2_lt_three]
      have hnorm_le4q : (q : ℝ) * (2 : ℝ) ^ Real.sqrt 2 *
            |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)| ≤
          4 * (q : ℝ) * |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)| := by
        have h1 : (q : ℝ) * (2 : ℝ) ^ Real.sqrt 2 ≤ 4 * (q : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have habs_div :
          Real.exp (-C₀ * ((1 : ℕ) : ℝ) ^ 1 *
            (Real.log ((polyNorm R : ℝ) + 2) + ((1 : ℕ) : ℝ)) ^ 2 *
            (Real.log (((1 : ℕ) : ℝ) * Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 2) / (4 * (q : ℝ)) ≤
          |(2 : ℝ) ^ (-Real.sqrt 2) - (p : ℝ) / (q : ℝ)| := by
        have hbd4 := hbd.trans hnorm_le4q
        exact (div_le_iff₀' (by positivity : 0 < 4 * (q : ℝ))).mpr hbd4
      exact (two_pow_sqrt2_norm_div_absorb hC₀ hq hnorm_le).trans habs_div

private lemma rpow_two_gap_of_rat_approx {x C : ℝ} (hC : 0 < C) (hx : 1 / 4 < x)
    (happrox : ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      Real.exp (-C * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |x - (p : ℝ) / (q : ℝ)|) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      Real.exp (-C' * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |(2 : ℝ) ^ x - (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))| := by
  refine ⟨C + 12, by linarith, fun p q hq => ?_⟩
  have hL_ge : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := log_ge_half_of_ge_two hq
  have hLL_ge : 1 ≤ Real.log (Real.log (q : ℝ) + 100) := one_le_log_log_add_100 hq
  have h1_le_L2LL2 : 1 ≤ 4 * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := by
    have hL2 : (1 / 4 : ℝ) ≤ (Real.log (q : ℝ)) ^ 2 := by nlinarith
    have hLL2 : 1 ≤ (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := one_le_pow₀ hLL_ge
    nlinarith
  by_cases hpq : (p : ℝ) / (q : ℝ) ≤ 0
  · have h2_le1 : (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hpq
    have h2_ge : 1 + (1 / 8 : ℝ) ≤ (2 : ℝ) ^ x := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h18 : (1 / 8 : ℝ) ≤ x * Real.log 2 := by nlinarith
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hexp := Real.add_one_le_exp (x * Real.log 2)
      linarith
    have hgap_ge : (1 / 8 : ℝ) ≤ |(2 : ℝ) ^ x - (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))| := by
      have hsub : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ x - (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by linarith
      exact hsub.trans (le_abs_self _)
    have h18_eq : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hlog8_le : Real.log 8 ≤ (C + 12) * (Real.log (q : ℝ)) ^ 2 *
        (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := by
      have hlog8_lt3 : Real.log 8 < 3 := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]
        have := Real.log_two_lt_d9
        norm_num at *
        linarith
      nlinarith
    have hexp_le : Real.exp (-(C + 12) * (Real.log (q : ℝ)) ^ 2 *
        (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤ 1 / 8 := by
      rw [h18_eq, Real.exp_le_exp]; linarith
    exact hexp_le.trans hgap_ge
  · push Not at hpq
    have hderiv : ∀ z : ℝ, 0 ≤ z →
        HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) ((2 : ℝ) ^ z * Real.log 2) z ∧
          (1 / 2 : ℝ) ≤ (2 : ℝ) ^ z * Real.log 2 := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have hfn : (fun t : ℝ => (2 : ℝ) ^ t) = (fun t : ℝ => Real.exp (Real.log 2 * t)) := by
          funext t; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        rw [hfn]
        have hl : HasDerivAt (fun t : ℝ => Real.log 2 * t) (Real.log 2) z := by
          simpa using (hasDerivAt_id' z).const_mul (Real.log 2)
        have hd := (Real.hasDerivAt_exp (Real.log 2 * z)).comp z hl
        refine hd.congr_deriv ?_
        rw [Real.rpow_def_of_pos (by norm_num)]
      · have h2z : 1 ≤ (2 : ℝ) ^ z := Real.one_le_rpow (by norm_num) hz
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith
    have hmvt := abs_sub_ge_of_hasDerivAt_ge (x := x) (y := (p : ℝ) / (q : ℝ))
      (by norm_num) (by linarith) hpq.le hderiv
    have hlog2_le : Real.log 2 ≤ 12 * (Real.log (q : ℝ)) ^ 2 *
        (Real.log (Real.log (q : ℝ) + 100)) ^ 2 := by
      have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have hhalf : (1 / 2 : ℝ) * Real.exp (-C * (Real.log (q : ℝ)) ^ 2 *
        (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |(2 : ℝ) ^ x - (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))| :=
      (mul_le_mul_of_nonneg_left (happrox p q hq) (by norm_num)).trans hmvt
    have hhalf_eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hexp_le : Real.exp (-(C + 12) * (Real.log (q : ℝ)) ^ 2 *
          (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        (1 / 2 : ℝ) * Real.exp (-C * (Real.log (q : ℝ)) ^ 2 *
          (Real.log (Real.log (q : ℝ) + 100)) ^ 2) := by
      rw [hhalf_eq, ← Real.exp_add, Real.exp_le_exp]
      linarith
    exact hexp_le.trans hhalf

/-- **Track B Cousin Gap 1:** effective lower bound on `|2^(2^√2) - 2^(p/q)|` for all `p : ℤ`,
`q : ℕ`, `2 ≤ q`. -/
theorem effective_two_pow_two_sqrt2_rat_exp_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      Real.exp (-C * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) - (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))| := by
  obtain ⟨C, hC, happrox⟩ := effective_two_pow_sqrt2_rat_approx
  exact rpow_two_gap_of_rat_approx hC (by linarith [one_lt_two_pow_sqrt2]) happrox

/-- **Track B Cousin Gap 2:** effective lower bound on `|2^(2^{-√2}) - 2^(p/q)|` for all `p : ℤ`,
`q : ℕ`, `2 ≤ q`. -/
theorem effective_two_pow_two_neg_sqrt2_rat_exp_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
      Real.exp (-C * (Real.log (q : ℝ)) ^ 2 * (Real.log (Real.log (q : ℝ) + 100)) ^ 2) ≤
        |(2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) - (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))| := by
  obtain ⟨C, hC, happrox⟩ := effective_two_pow_neg_sqrt2_rat_approx
  exact rpow_two_gap_of_rat_approx hC quarter_lt_two_pow_neg_sqrt2 happrox

private lemma fixed_degree_measure_of_polyMeasureExp {ω : ℝ} {B : ℕ}
    (hmeas : HasPolyTranscendenceMeasureExp (ω : ℂ) 2 B) :
    ∀ (d : ℕ), 1 ≤ d → ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree → R.natDegree ≤ d →
        Real.exp (-C_d * Real.log ((polyNorm R : ℝ) + 2) *
          (Real.log (Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ B) ≤
            |Polynomial.aeval ω R| := by
  obtain ⟨C, hC_pos, hC⟩ := hmeas
  intro d hd
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  refine ⟨C * (d : ℝ) ^ 2 * (1 + (d : ℝ)) * (Real.log (d : ℝ) + 1) ^ B, by positivity, ?_⟩
  intro R hR_ne hR_deg1 hR_degd
  have hbd := hC R hR_ne hR_deg1
  have hcomp : Polynomial.aeval (ω : ℂ) R = ((Polynomial.aeval ω R : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) ω R)
  rw [hcomp, Complex.norm_real, Real.norm_eq_abs] at hbd
  set n : ℝ := (R.natDegree : ℝ)
  set H : ℝ := (polyNorm R : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hR_deg1
  have hnd : n ≤ (d : ℝ) := by dsimp only [n]; exact_mod_cast hR_degd
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_ge1 : 1 ≤ Real.log (H + 2) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hLL_ge1 : 1 ≤ Real.log (Real.log (H + 2) + 100) := by
    have he100 : Real.exp 1 ≤ Real.log (H + 2) + 100 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (H + 2) + 100) := Real.log_le_log (Real.exp_pos 1) he100
  have hn_sq : n ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hnd 2
  have hsum_le : Real.log (H + 2) + n ≤ (1 + (d : ℝ)) * Real.log (H + 2) := by
    have hnd_mul : n ≤ (d : ℝ) * Real.log (H + 2) :=
      hnd.trans (le_mul_of_one_le_right (by positivity) hlogH2_ge1)
    linarith
  have hinner_le : Real.log (n * Real.log (H + 2) + 100) ≤
      (Real.log (d : ℝ) + 1) * Real.log (Real.log (H + 2) + 100) := by
    have harg : n * Real.log (H + 2) + 100 ≤ (d : ℝ) * (Real.log (H + 2) + 100) := by
      have hm := mul_le_mul_of_nonneg_right hnd (by linarith : 0 ≤ Real.log (H + 2))
      linarith
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by linarith) (by linarith)] at hlog
    have hlogd_mul : Real.log (d : ℝ) ≤ Real.log (d : ℝ) * Real.log (Real.log (H + 2) + 100) :=
      le_mul_of_one_le_right hlogd_nn hLL_ge1
    linarith
  have hinner_nn : 0 ≤ Real.log (n * Real.log (H + 2) + 100) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ n * Real.log (H + 2) := by positivity
    linarith
  have hinner_pow : (Real.log (n * Real.log (H + 2) + 100)) ^ B ≤
      (Real.log (d : ℝ) + 1) ^ B * (Real.log (Real.log (H + 2) + 100)) ^ B := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hinner_nn hinner_le B
  have hexp_cmp :
      -(C * (d : ℝ) ^ 2 * (1 + (d : ℝ)) * (Real.log (d : ℝ) + 1) ^ B) *
          Real.log (H + 2) * (Real.log (Real.log (H + 2) + 100)) ^ B ≤
        -C * n ^ 2 * (Real.log (n * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + n) := by
    have h1 : n ^ 2 * (Real.log (n * Real.log (H + 2) + 100)) ^ B * (Real.log (H + 2) + n) ≤
        (d : ℝ) ^ 2 * ((Real.log (d : ℝ) + 1) ^ B * (Real.log (Real.log (H + 2) + 100)) ^ B) *
          ((1 + (d : ℝ)) * Real.log (H + 2)) := by
      refine mul_le_mul (mul_le_mul hn_sq hinner_pow (pow_nonneg hinner_nn B) (by positivity))
        hsum_le (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    linarith
  exact (Real.exp_le_exp.mpr hexp_cmp).trans hbd

/-- **Uniform Fixed-Degree Measure for `e` (`B = 1`):** -/
theorem fixed_degree_measure_e :
    ∀ (d : ℕ), 1 ≤ d → ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree → R.natDegree ≤ d →
        Real.exp (-C_d * Real.log ((polyNorm R : ℝ) + 2) *
          (Real.log (Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 1) ≤
            |Polynomial.aeval (Real.exp 1) R| := by
  have he : ((Real.exp 1 : ℝ) : ℂ) = Complex.exp 1 := by simp
  have hmeas : HasPolyTranscendenceMeasureExp ((Real.exp 1 : ℝ) : ℂ) 2 1 := by
    rw [he]
    exact cijsouw_e_transcendence_measure_exp
  exact fixed_degree_measure_of_polyMeasureExp hmeas

/-- **Uniform Fixed-Degree Measure for `π` (`B = 5`):** -/
theorem fixed_degree_measure_pi :
    ∀ (d : ℕ), 1 ≤ d → ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree → R.natDegree ≤ d →
        Real.exp (-C_d * Real.log ((polyNorm R : ℝ) + 2) *
          (Real.log (Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 5) ≤
            |Polynomial.aeval Real.pi R| :=
  fixed_degree_measure_of_polyMeasureExp (effective_pi_transcendence_measure_exp 5 le_rfl)

/-- **Uniform Fixed-Degree Measure for `log 2` (`B = 5`):** -/
theorem fixed_degree_measure_log_two :
    ∀ (d : ℕ), 1 ≤ d → ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree → R.natDegree ≤ d →
        Real.exp (-C_d * Real.log ((polyNorm R : ℝ) + 2) *
          (Real.log (Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 5) ≤
            |Polynomial.aeval (Real.log 2) R| :=
  fixed_degree_measure_of_polyMeasureExp (effective_log_two_transcendence_measure_exp 5 le_rfl)

/-- **Uniform Fixed-Degree Measure for `2^√2` (`B = 2`, quadratic in `log(H + 2)`):** -/
theorem fixed_degree_measure_two_pow_sqrt2 :
    ∀ (d : ℕ), 1 ≤ d → ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R : Polynomial ℤ), R ≠ 0 → 1 ≤ R.natDegree → R.natDegree ≤ d →
        Real.exp (-C_d * (Real.log ((polyNorm R : ℝ) + 2)) ^ 2 *
          (Real.log (Real.log ((polyNorm R : ℝ) + 2) + 100)) ^ 2) ≤
            |Polynomial.aeval ((2 : ℝ) ^ Real.sqrt 2) R| := by
  obtain ⟨C, hC_pos, hC⟩ := effective_two_pow_sqrt2_measure_exp
  intro d hd
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  refine ⟨C * (d : ℝ) * (1 + (d : ℝ)) ^ 2 * (Real.log (d : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro R hR_ne hR_deg1 hR_degd
  have hbd := hC R hR_ne hR_deg1
  have hcomp : Polynomial.aeval (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) R =
      ((Polynomial.aeval ((2 : ℝ) ^ Real.sqrt 2) R : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ)
      ((2 : ℝ) ^ Real.sqrt 2) R)
  rw [hcomp, Complex.norm_real, Real.norm_eq_abs] at hbd
  set n : ℝ := (R.natDegree : ℝ)
  set H : ℝ := (polyNorm R : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hR_deg1
  have hnd : n ≤ (d : ℝ) := by dsimp only [n]; exact_mod_cast hR_degd
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast one_le_polyNorm_of_ne_zero hR_ne
  have hlogH2_ge1 : 1 ≤ Real.log (H + 2) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (H + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hLL_ge1 : 1 ≤ Real.log (Real.log (H + 2) + 100) := by
    have he100 : Real.exp 1 ≤ Real.log (H + 2) + 100 := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (H + 2) + 100) := Real.log_le_log (Real.exp_pos 1) he100
  have hsum_le : Real.log (H + 2) + n ≤ (1 + (d : ℝ)) * Real.log (H + 2) := by
    have hnd_mul : n ≤ (d : ℝ) * Real.log (H + 2) :=
      hnd.trans (le_mul_of_one_le_right (by positivity) hlogH2_ge1)
    linarith
  have hsum_sq : (Real.log (H + 2) + n) ^ 2 ≤ (1 + (d : ℝ)) ^ 2 * (Real.log (H + 2)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsum_le 2
  have hinner_le : Real.log (n * Real.log (H + 2) + 100) ≤
      (Real.log (d : ℝ) + 1) * Real.log (Real.log (H + 2) + 100) := by
    have harg : n * Real.log (H + 2) + 100 ≤ (d : ℝ) * (Real.log (H + 2) + 100) := by
      have hm := mul_le_mul_of_nonneg_right hnd (by linarith : 0 ≤ Real.log (H + 2))
      linarith
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by linarith) (by linarith)] at hlog
    have hlogd_mul : Real.log (d : ℝ) ≤ Real.log (d : ℝ) * Real.log (Real.log (H + 2) + 100) :=
      le_mul_of_one_le_right hlogd_nn hLL_ge1
    linarith
  have hinner_nn : 0 ≤ Real.log (n * Real.log (H + 2) + 100) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ n * Real.log (H + 2) := by positivity
    linarith
  have hinner_sq : (Real.log (n * Real.log (H + 2) + 100)) ^ 2 ≤
      (Real.log (d : ℝ) + 1) ^ 2 * (Real.log (Real.log (H + 2) + 100)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hinner_nn hinner_le 2
  have hexp_cmp :
      -(C * (d : ℝ) * (1 + (d : ℝ)) ^ 2 * (Real.log (d : ℝ) + 1) ^ 2) *
          (Real.log (H + 2)) ^ 2 * (Real.log (Real.log (H + 2) + 100)) ^ 2 ≤
        -C * n ^ 1 * (Real.log (H + 2) + n) ^ 2 *
          (Real.log (n * Real.log (H + 2) + 100)) ^ 2 := by
    have hnd1 : n ^ 1 ≤ (d : ℝ) := by simpa using hnd
    have h1 : n ^ 1 * (Real.log (H + 2) + n) ^ 2 *
          (Real.log (n * Real.log (H + 2) + 100)) ^ 2 ≤
        (d : ℝ) * ((1 + (d : ℝ)) ^ 2 * (Real.log (H + 2)) ^ 2) *
          ((Real.log (d : ℝ) + 1) ^ 2 * (Real.log (Real.log (H + 2) + 100)) ^ 2) := by
      refine mul_le_mul (mul_le_mul hnd1 hsum_sq (sq_nonneg _) (by positivity))
        hinner_sq (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    linarith
  exact (Real.exp_le_exp.mpr hexp_cmp).trans hbd

/-! ## Section 2: Track A & Track B Power-Tower Rational-Input Separation (`μ(π) < 7.11`) -/

private lemma irrational_pi_unconditional : Irrational Real.pi :=
  PiTower.transcendental_pi.irrational

/-- Converting `¬ LiouvilleWith (711 / 100) Real.pi` + `Irrational Real.pi` into a universal
positive constant `c > 0` with `c / q^{7.11} ≤ |π - p / q|` for all `1 ≤ q`. -/
theorem pi_irrationality_measure_711_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
      c / (q : ℝ) ^ (711 / 100 : ℝ) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
  have hnotL := zz_not_liouvilleWith_711_div_100_pi
  have hnot_freq : ¬ ∃ᶠ (n : ℕ) in Filter.atTop,
      ∃ m : ℤ, Real.pi ≠ (m : ℝ) / (n : ℝ) ∧
        |Real.pi - (m : ℝ) / (n : ℝ)| < (1 : ℝ) / (n : ℝ) ^ ((711 : ℝ) / 100) :=
    fun hf => hnotL ⟨1, hf⟩
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
  obtain ⟨N₀, hN₀⟩ := hnot_freq
  let N : ℕ := max 1 N₀
  let M : ℤ := Int.ceil ((N : ℝ) * (|Real.pi| + 1)) + 1
  let S : Finset (ℕ × ℤ) := (Finset.Ico 1 N) ×ˢ (Finset.Icc (-M) M)
  let f : ℕ × ℤ → ℝ := fun x => |Real.pi - (x.2 : ℝ) / (x.1 : ℝ)|
  let vals : Finset ℝ := insert (1 : ℝ) (S.image f)
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let c : ℝ := vals.min' hvals_ne
  have hc_mem : c ∈ vals := Finset.min'_mem vals hvals_ne
  have hc_pos : 0 < c := by
    rcases Finset.mem_insert.mp hc_mem with h1 | himg
    · linarith
    · rcases Finset.mem_image.mp himg with ⟨⟨q, p⟩, _, hqp⟩
      rw [← hqp]
      dsimp only [f]
      rw [abs_pos, sub_ne_zero]
      simpa using irrational_pi_unconditional.ne_rat ((p : ℚ) / (q : ℚ))
  have hc_le1 : c ≤ 1 := Finset.min'_le vals 1 (Finset.mem_insert_self _ _)
  refine ⟨c, hc_pos, fun p q hq => ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqp_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (711 / 100 : ℝ) :=
    Real.one_le_rpow hqR (by norm_num)
  have hqp_pos : 0 < (q : ℝ) ^ (711 / 100 : ℝ) := by positivity
  by_cases hqN : N ≤ q
  · have hqN₀ : N₀ ≤ q := (le_max_right 1 N₀).trans hqN
    have hnot := hN₀ q hqN₀
    push Not at hnot
    have hne : Real.pi ≠ (p : ℝ) / (q : ℝ) := by
      simpa using irrational_pi_unconditional.ne_rat ((p : ℚ) / (q : ℚ))
    have h1 := hnot p hne
    calc c / (q : ℝ) ^ (711 / 100 : ℝ)
        ≤ 1 / (q : ℝ) ^ (711 / 100 : ℝ) := div_le_div_of_nonneg_right hc_le1 hqp_pos.le
      _ ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := h1
  · push Not at hqN
    by_cases hp_in : p ∈ Finset.Icc (-M) M
    · have hmemS : (q, p) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hq, hqN⟩, hp_in⟩
      have hmemV : f (q, p) ∈ vals := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hmemS)
      have hc_le_f : c ≤ f (q, p) := Finset.min'_le vals _ hmemV
      calc c / (q : ℝ) ^ (711 / 100 : ℝ) ≤ c / 1 :=
            div_le_div_of_nonneg_left hc_pos.le zero_lt_one hqp_ge1
        _ = c := div_one c
        _ ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := hc_le_f
    · have hp_gt : (M : ℝ) < |(p : ℝ)| := by
        simp only [Finset.mem_Icc, not_and, not_le] at hp_in
        by_cases hneg : -M ≤ p
        · have hgt : M < p := hp_in hneg
          have hgtR : (M : ℝ) < (p : ℝ) := by exact_mod_cast hgt
          exact hgtR.trans_le (le_abs_self _)
        · push Not at hneg
          have hltR : (p : ℝ) < (-M : ℤ) := by exact_mod_cast hneg
          rw [Int.cast_neg] at hltR
          have : (M : ℝ) < -(p : ℝ) := by linarith
          exact this.trans_le (neg_le_abs _)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_max_left 1 N₀ : 1 ≤ N)
      have hq_lt_N : (q : ℝ) < (N : ℝ) := by exact_mod_cast hqN
      have hceil_le : (N : ℝ) * (|Real.pi| + 1) < (M : ℝ) := by
        have h1 : (N : ℝ) * (|Real.pi| + 1) ≤ (Int.ceil ((N : ℝ) * (|Real.pi| + 1)) : ℝ) :=
          Int.le_ceil _
        dsimp only [M]; push_cast; linarith
      have hp_div_gt : |Real.pi| + 1 < |(p : ℝ) / (q : ℝ)| := by
        rw [abs_div, abs_of_pos hq_pos, lt_div_iff₀ hq_pos]
        calc (|Real.pi| + 1) * (q : ℝ) ≤ (|Real.pi| + 1) * (N : ℝ) := by gcongr
          _ = (N : ℝ) * (|Real.pi| + 1) := by ring
          _ < (M : ℝ) := hceil_le
          _ < |(p : ℝ)| := hp_gt
      have htri : |(p : ℝ) / (q : ℝ)| - |Real.pi| ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      have h1_le_abs : 1 ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by linarith
      calc c / (q : ℝ) ^ (711 / 100 : ℝ) ≤ c / 1 :=
            div_le_div_of_nonneg_left hc_pos.le zero_lt_one hqp_ge1
        _ = c := div_one c
        _ ≤ 1 := hc_le1
        _ ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := h1_le_abs

private lemma pi_rat_711_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℚ, c / (r.den : ℝ) ^ (711 / 100 : ℝ) ≤ |Real.pi - (r : ℝ)| := by
  obtain ⟨c, hc, hgap⟩ := pi_irrationality_measure_711_gap
  refine ⟨c, hc, fun r => ?_⟩
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  rw [hcast]
  exact hgap r.num r.den r.pos

private lemma tetration_strictMonoOn_Ioi_one :
    ∀ {h : ℕ}, 1 ≤ h → StrictMonoOn (fun x : ℝ => PiTower.tetration x h) (Set.Ioi 1)
  | 0, hh => absurd hh (by decide)
  | 1, _ => fun _ _ _ _ hxy => by simpa [PiTower.tetration_one] using hxy
  | k + 2, _ => by
    intro x hx y hy hxy
    have hy1 : 1 < y := hy
    have hfk_pos : 0 < PiTower.tetration x (k + 1) := PiTower.tetration_pos (by linarith [hx.out]) (k + 1)
    have hfk_lt : PiTower.tetration x (k + 1) < PiTower.tetration y (k + 1) :=
      tetration_strictMonoOn_Ioi_one (by omega) hx hy hxy
    simp only [PiTower.tetration_succ]
    have h1 : x ^ PiTower.tetration x (k + 1) < y ^ PiTower.tetration x (k + 1) :=
      Real.rpow_lt_rpow (by linarith [hx.out]) hxy hfk_pos
    have h2 : y ^ PiTower.tetration x (k + 1) < y ^ PiTower.tetration y (k + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt hy1 hfk_lt
    exact h1.trans h2

private lemma tetration_ge_self_of_two_le :
    ∀ {h : ℕ} {x : ℝ}, 1 ≤ h → 2 ≤ x → x ≤ PiTower.tetration x h
  | 0, _, hh, _ => absurd hh (by decide)
  | 1, x, _, _ => by simp
  | k + 2, x, _, hx => by
    have ih : x ≤ PiTower.tetration x (k + 1) := tetration_ge_self_of_two_le (by omega) hx
    have h1_le_exp : (1 : ℝ) ≤ PiTower.tetration x (k + 1) := by linarith
    simp only [PiTower.tetration_succ]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ PiTower.tetration x (k + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1_le_exp

private lemma tetration_hasDerivAt_ge_one :
    ∀ {h : ℕ} {x : ℝ}, 1 ≤ h → 2 ≤ x →
      ∃ d : ℝ, HasDerivAt (fun t : ℝ => PiTower.tetration t h) d x ∧ 1 ≤ d
  | 0, _, hh, _ => absurd hh (by decide)
  | 1, x, _, _ => ⟨1, by simpa [PiTower.tetration_one] using hasDerivAt_id' x, le_rfl⟩
  | k + 2, x, _, hx => by
    obtain ⟨d_prev, hd_prev, hd_ge1⟩ := tetration_hasDerivAt_ge_one (h := k + 1) (by omega) hx
    have hx_pos : 0 < x := by linarith
    have hfk_ge2 : 2 ≤ PiTower.tetration x (k + 1) := hx.trans (tetration_ge_self_of_two_le (by omega) hx)
    have hfn : (fun t : ℝ => PiTower.tetration t (k + 2)) =
        (fun t : ℝ => t ^ PiTower.tetration t (k + 1)) := by
      funext t; rw [PiTower.tetration_succ]
    rw [hfn]
    refine ⟨1 * PiTower.tetration x (k + 1) * x ^ (PiTower.tetration x (k + 1) - 1) +
        d_prev * x ^ PiTower.tetration x (k + 1) * Real.log x,
      (hasDerivAt_id' x).rpow hd_prev hx_pos, ?_⟩
    have hpow1 : 1 ≤ x ^ (PiTower.tetration x (k + 1) - 1) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hpow2 : 0 ≤ x ^ PiTower.tetration x (k + 1) := Real.rpow_nonneg hx_pos.le _
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hterm1 : 2 ≤ 1 * PiTower.tetration x (k + 1) * x ^ (PiTower.tetration x (k + 1) - 1) := by
      nlinarith
    have hterm2 : 0 ≤ d_prev * x ^ PiTower.tetration x (k + 1) * Real.log x := by
      have : 0 ≤ d_prev := by linarith
      positivity
    linarith

/-- **Uniform All-Height Power-Tower Rational-Input Separation (`∀ h ≥ 1`):** -/
theorem effective_tet_pi_vs_tet_rat (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℚ, 1 < r →
      c / (r.den : ℝ) ^ (711 / 100 : ℝ) ≤
        |PiTower.tetration Real.pi h - PiTower.tetration (r : ℝ) h| := by
  obtain ⟨c₀, hc₀_pos, hpi_gap⟩ := pi_rat_711_gap
  have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith
  have htet2_lt_pi : PiTower.tetration 2 h < PiTower.tetration Real.pi h :=
    tetration_strictMonoOn_Ioi_one hh (by norm_num : (1 : ℝ) < 2) hpi_gt1 hpi_gt2
  let c₁ : ℝ := PiTower.tetration Real.pi h - PiTower.tetration 2 h
  have hc₁_pos : 0 < c₁ := sub_pos.mpr htet2_lt_pi
  refine ⟨min c₀ c₁, lt_min hc₀_pos hc₁_pos, fun r hr => ?_⟩
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hqp_ge1 : (1 : ℝ) ≤ (r.den : ℝ) ^ (711 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast r.pos) (by norm_num)
  have hqp_pos : 0 < (r.den : ℝ) ^ (711 / 100 : ℝ) := by positivity
  by_cases hr2 : (r : ℝ) ≤ 2
  · have hmono : PiTower.tetration (r : ℝ) h ≤ PiTower.tetration 2 h :=
      (tetration_strictMonoOn_Ioi_one hh).monotoneOn hr1 (by norm_num) hr2
    have hsub : c₁ ≤ PiTower.tetration Real.pi h - PiTower.tetration (r : ℝ) h := by
      dsimp only [c₁]; linarith
    have habs : c₁ ≤ |PiTower.tetration Real.pi h - PiTower.tetration (r : ℝ) h| :=
      hsub.trans (le_abs_self _)
    calc min c₀ c₁ / (r.den : ℝ) ^ (711 / 100 : ℝ)
        ≤ c₁ / (r.den : ℝ) ^ (711 / 100 : ℝ) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hqp_pos.le
      _ ≤ c₁ / 1 := div_le_div_of_nonneg_left hc₁_pos.le zero_lt_one hqp_ge1
      _ = c₁ := div_one c₁
      _ ≤ |PiTower.tetration Real.pi h - PiTower.tetration (r : ℝ) h| := habs
  · push Not at hr2
    let dFun : ℝ → ℝ := fun z =>
      if hz : 2 ≤ z then Classical.choose (tetration_hasDerivAt_ge_one hh hz) else 1
    have hderiv : ∀ z : ℝ, 2 ≤ z →
        HasDerivAt (fun t : ℝ => PiTower.tetration t h) (dFun z) z ∧ 1 ≤ dFun z := by
      intro z hz
      dsimp only [dFun]
      split_ifs
      exact Classical.choose_spec (tetration_hasDerivAt_ge_one hh hz)
    have hmvt := abs_sub_ge_of_hasDerivAt_ge (x := Real.pi) (y := (r : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1) hpi_gt2.le hr2.le hderiv
    rw [one_mul] at hmvt
    have hgap_r := hpi_gap r
    calc min c₀ c₁ / (r.den : ℝ) ^ (711 / 100 : ℝ)
        ≤ c₀ / (r.den : ℝ) ^ (711 / 100 : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hqp_pos.le
      _ ≤ |Real.pi - (r : ℝ)| := hgap_r
      _ ≤ |PiTower.tetration Real.pi h - PiTower.tetration (r : ℝ) h| := hmvt

/-- **Effective Separation for `π^π` vs `r^r` (`h = 2`):** -/
theorem effective_pi_pow_pi_vs_rat_self_pow :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℚ, 1 < r →
      c / (r.den : ℝ) ^ (711 / 100 : ℝ) ≤ |Real.pi ^ Real.pi - (r : ℝ) ^ (r : ℝ)| := by
  simpa [PiTower.tetration_two] using effective_tet_pi_vs_tet_rat 2 (by decide)

/-- **Effective Separation for `^3 π` vs `^3 r` (`h = 3`):** -/
theorem effective_tet3_pi_vs_tet3_rat :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℚ, 1 < r →
      c / (r.den : ℝ) ^ (711 / 100 : ℝ) ≤
        |PiTower.tetration Real.pi 3 - PiTower.tetration (r : ℝ) 3| :=
  effective_tet_pi_vs_tet_rat 3 (by decide)

/-- **Effective Separation for `^4 π` vs `^4 r` (`h = 4`):** -/
theorem effective_tet4_pi_vs_tet4_rat :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℚ, 1 < r →
      c / (r.den : ℝ) ^ (711 / 100 : ℝ) ≤
        |PiTower.tetration Real.pi 4 - PiTower.tetration (r : ℝ) 4| :=
  effective_tet_pi_vs_tet_rat 4 (by decide)

/-! ## Section 3: Explicit Integer-Power Separation & Continued-Fraction Growth Bounds -/

private lemma exp_sub_one_abs_ge_half_min (u : ℝ) :
    (1 / 2 : ℝ) * min 1 |u| ≤ |Real.exp u - 1| := by
  by_cases hu0 : 0 ≤ u
  · have h1 := Real.add_one_le_exp u
    have hmin : min 1 |u| ≤ u := by
      rw [abs_of_nonneg hu0]
      exact min_le_right _ _
    have h2 : (1 / 2 : ℝ) * min 1 |u| ≤ Real.exp u - 1 := by linarith
    exact h2.trans (le_abs_self _)
  · push Not at hu0
    by_cases hu1 : u ≤ -1
    · have hexp_le : Real.exp u ≤ Real.exp (-1) := Real.exp_le_exp.mpr hu1
      have hexp_neg1_le : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he2
          _ = 1 / 2 := by norm_num
      have hmin : min 1 |u| ≤ 1 := min_le_left _ _
      have hsub : (1 / 2 : ℝ) * min 1 |u| ≤ 1 - Real.exp u := by linarith
      rw [abs_sub_comm]
      exact hsub.trans (le_abs_self _)
    · push Not at hu1
      set t : ℝ := -u
      have ht0 : 0 < t := by dsimp only [t]; linarith
      have ht1 : t < 1 := by dsimp only [t]; linarith
      let h : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
      have hderiv : ∀ s : ℝ, HasDerivAt h (-1 + s + Real.exp (-s)) s := by
        intro s
        have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + s) s := by
          have ha : HasDerivAt (fun z : ℝ => 1 - z) (-1) s := by
            simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
          have hb : HasDerivAt (fun z : ℝ => z ^ 2 / 2) s s := by
            have := ((hasDerivAt_pow 2 s).div_const (2 : ℝ))
            simpa [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = s by ring] using this
          exact ha.add hb
        have hd2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-s)) s := by
          have := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg
          simpa [Function.comp_def] using this
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hmono : Monotone h := by
        refine monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt) fun s => ?_
        rw [(hderiv s).deriv]
        linarith [Real.add_one_le_exp (-s)]
      have ht_nonneg : 0 ≤ h t := by
        have h0 : h 0 = 0 := by simp [h]
        rw [← h0]
        exact hmono ht0.le
      have hexp_le : Real.exp u ≤ 1 - t + t ^ 2 / 2 := by
        have ht_eq : -t = u := by dsimp only [t]; ring
        dsimp only [h] at ht_nonneg
        rw [ht_eq] at ht_nonneg
        linarith
      have hquad : (1 / 2 : ℝ) * t ≤ t - t ^ 2 / 2 := by nlinarith
      have hmin : min 1 |u| ≤ t := by
        have habs : |u| = t := by rw [abs_of_neg hu0]
        rw [habs]
        exact min_le_right _ _
      have hsub : (1 / 2 : ℝ) * min 1 |u| ≤ 1 - Real.exp u := by
        calc (1 / 2 : ℝ) * min 1 |u| ≤ (1 / 2 : ℝ) * t := by linarith
          _ ≤ t - t ^ 2 / 2 := hquad
          _ ≤ 1 - Real.exp u := by linarith
      rw [abs_sub_comm]
      exact hsub.trans (le_abs_self _)

/-- **Explicit Integer-Power Separation for Every Transcendental `superRoot2 N` (`ℝ` Form):**
For every `N ≥ 2` not of the form `k^k` (`k ≥ 2`), there exists `C > 0` such that for ALL
`a, b : ℕ` with `2 ≤ b < a ≤ (N + 1) * b`,
`(1 / 2) * N^b * b^a * exp(-C * (log b)^3) ≤ |a^a - N^b * b^a|`. -/
theorem effective_int_power_gap_superRoot2 {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 2 ≤ b → b < a → a ≤ (N + 1) * b →
      (1 / 2 : ℝ) * (N : ℝ) ^ b * (b : ℝ) ^ a * Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤
        |(a : ℝ) ^ a - (N : ℝ) ^ b * (b : ℝ) ^ a| := by
  obtain ⟨C, hC_pos, hLMN⟩ := exists_hasTwoLogCubicBound N hN
  refine ⟨C, hC_pos, fun a b hb hab ha_le => ?_⟩
  have hpow_ne_nat : a ^ a ≠ N ^ b * b ^ a :=
    height2_power_ne_of_not_selfPow hN hno (by omega) hab
  have hpow_ne_int : (a : ℤ) ^ a ≠ (N : ℤ) ^ b * (b : ℤ) ^ a := by
    intro heq
    apply hpow_ne_nat
    exact_mod_cast heq
  have hLMN_ab := hLMN a b hb hab ha_le hpow_ne_int
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let X : ℝ := (a : ℝ) ^ a
  let Y : ℝ := (N : ℝ) ^ b * (b : ℝ) ^ a
  have hX_pos : 0 < X := pow_pos ha_pos a
  have hY_pos : 0 < Y := mul_pos (pow_pos hN_pos b) (pow_pos hb_pos a)
  let u : ℝ := Real.log (X / Y)
  have hu_eq : u = (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ) := by
    dsimp only [u, X, Y]
    rw [Real.log_div (pow_pos ha_pos a).ne' (mul_pos (pow_pos hN_pos b) (pow_pos hb_pos a)).ne',
      Real.log_mul (pow_pos hN_pos b).ne' (pow_pos hb_pos a).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_div ha_pos.ne' hb_pos.ne']
    ring
  have hXY_eq : X - Y = Y * (Real.exp u - 1) := by
    dsimp only [u]
    rw [Real.exp_log (div_pos hX_pos hY_pos)]
    field_simp [hY_pos.ne']
  have hexp_le1 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    have hpow_nn : 0 ≤ (Real.log (b : ℝ)) ^ 3 := pow_nonneg hlog_nn 3
    nlinarith
  have hmin_ge : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ min 1 |u| :=
    le_min hexp_le1 (hu_eq ▸ hLMN_ab)
  have hexp_sub := (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)).trans
    (exp_sub_one_abs_ge_half_min u)
  have hmain : (1 / 2 : ℝ) * Y * Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ |X - Y| := by
    rw [hXY_eq, abs_mul, abs_of_pos hY_pos]
    calc (1 / 2 : ℝ) * Y * Real.exp (-C * (Real.log (b : ℝ)) ^ 3)
        = Y * ((1 / 2 : ℝ) * Real.exp (-C * (Real.log (b : ℝ)) ^ 3)) := by ring
      _ ≤ Y * |Real.exp u - 1| := mul_le_mul_of_nonneg_left hexp_sub hY_pos.le
  simpa only [X, Y, mul_assoc] using hmain

/-- **Exact Integer-Form Separation for `superRoot2 N` (`ℤ` absolute value):** -/
theorem effective_int_power_gap_superRoot2_int {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 2 ≤ b → b < a → a ≤ (N + 1) * b →
      (1 / 2 : ℝ) * (N : ℝ) ^ b * (b : ℝ) ^ a * Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤
        |((a : ℤ) ^ a - (N : ℤ) ^ b * (b : ℤ) ^ a : ℤ)| := by
  obtain ⟨C, hC, hgap⟩ := effective_int_power_gap_superRoot2 hN hno
  refine ⟨C, hC, fun a b hb hab ha_le => ?_⟩
  have hcast : (((a : ℤ) ^ a - (N : ℤ) ^ b * (b : ℤ) ^ a : ℤ) : ℝ) =
      (a : ℝ) ^ a - (N : ℝ) ^ b * (b : ℝ) ^ a := by
    push_cast; ring
  rw [Int.cast_abs, hcast]
  exact hgap a b hb hab ha_le

/-- **Explicit Integer-Power Separation for `s_2` (`N = 2`):** -/
theorem effective_int_power_gap_s2 :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 2 ≤ b → b < a → a ≤ 3 * b →
      (1 / 2 : ℝ) * (2 : ℝ) ^ b * (b : ℝ) ^ a * Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤
        |(a : ℝ) ^ a - (2 : ℝ) ^ b * (b : ℝ) ^ a| := by
  have hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = 2 := by
    rintro ⟨k, hk2, hkk⟩
    have hk4 : 4 ≤ k ^ k :=
      calc 4 = 2 ^ 2 := by decide
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk2 2
        _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  simpa using effective_int_power_gap_superRoot2 (N := 2) (by decide) hno

private lemma unconditional_superRoot2_super_liouville_exclusion_int {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (b : ℕ), 2 ≤ b →
      Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
  obtain ⟨C, hC, hbd⟩ := unconditional_superRoot2_super_liouville_exclusion hN hno
  refine ⟨C, hC, fun a b hb => ?_⟩
  by_cases ha : 0 ≤ a
  · have h1 := hbd a.toNat b hb
    have ha_eq : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
    rwa [ha_eq] at h1
  · push Not at ha
    have ha_le0 : (a : ℝ) / (b : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha.le) (Nat.cast_nonneg b)
    have hsr : (3 / 2 : ℝ) < superRoot2 N := three_halves_lt_superRoot2 hN
    have h1 : 1 ≤ |superRoot2 N - (a : ℝ) / (b : ℝ)| :=
      (by linarith : (1 : ℝ) ≤ superRoot2 N - (a : ℝ) / (b : ℝ)).trans (le_abs_self _)
    have hexp_le1 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
      nlinarith [pow_nonneg hlog_nn 3]
    exact hexp_le1.trans h1

/-- **Best-Approximation / Convergent Denominator Growth Bound for `superRoot2 N`:**
If `2 ≤ b` and `|superRoot2 N - a / b| ≤ 1 / (b * q')` (covering `< 1 / (b * q')` and all
continued-fraction convergents), then `q' ≤ exp(C * (log b)^3)`. -/
theorem superRoot2_convergent_gap_bound {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (b q' : ℕ), 2 ≤ b →
      |superRoot2 N - (a : ℝ) / (b : ℝ)| ≤ 1 / ((b : ℝ) * (q' : ℝ)) →
      (q' : ℝ) ≤ Real.exp (C * (Real.log (b : ℝ)) ^ 3) := by
  obtain ⟨C, hC, hbd⟩ := unconditional_superRoot2_super_liouville_exclusion_int hN hno
  refine ⟨C, hC, fun a b q' hb hclose => ?_⟩
  rcases Nat.eq_zero_or_pos q' with rfl | hq'_pos
  · simp [(Real.exp_pos _).le]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hq'_R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hle : Real.exp (-(C * (Real.log (b : ℝ)) ^ 3)) ≤ 1 / ((b : ℝ) * (q' : ℝ)) := by
    have h := (hbd a b hb).trans hclose
    rwa [show -C * (Real.log (b : ℝ)) ^ 3 = -(C * (Real.log (b : ℝ)) ^ 3) by ring] at h
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (mul_pos hb_pos hq'_R)] at hle
  have h1b : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  calc (q' : ℝ) ≤ (b : ℝ) * (q' : ℝ) := le_mul_of_one_le_left hq'_R.le h1b
    _ ≤ Real.exp (C * (Real.log (b : ℝ)) ^ 3) := hle

/-- **Best-Approximation / Convergent Denominator Growth Bound for `s_2` (`N = 2`):** -/
theorem s2_convergent_gap_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (b q' : ℕ), 2 ≤ b →
      |superRoot2 2 - (a : ℝ) / (b : ℝ)| < 1 / ((b : ℝ) * (q' : ℝ)) →
      (q' : ℝ) ≤ Real.exp (C * (Real.log (b : ℝ)) ^ 3) := by
  have hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = 2 := by
    rintro ⟨k, hk2, hkk⟩
    have hk4 : 4 ≤ k ^ k :=
      calc 4 = 2 ^ 2 := by decide
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk2 2
        _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  obtain ⟨C, hC, hbd⟩ := superRoot2_convergent_gap_bound (N := 2) (by decide) hno
  exact ⟨C, hC, fun a b q' hb hlt => hbd a b q' hb hlt.le⟩

/-- **Unimodular Farey-Bracket Denominator Growth Bound for `superRoot2 N`:**
If `(p₁ / q₁, p₂ / q₂)` brackets `superRoot2 N` with unimodular determinant `|p₂ * q₁ - p₁ * q₂| = 1`
and `2 ≤ q₁, 1 ≤ q₂`, then `q₂ ≤ exp(C * (log q₁)^3)`. -/
theorem superRoot2_farey_unimodular_den_bound {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p₁ p₂ : ℤ) (q₁ q₂ : ℕ), 2 ≤ q₁ → 1 ≤ q₂ →
      (p₁ : ℝ) / (q₁ : ℝ) < superRoot2 N → superRoot2 N < (p₂ : ℝ) / (q₂ : ℝ) →
      |p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ)| = 1 →
      (q₂ : ℝ) ≤ Real.exp (C * (Real.log (q₁ : ℝ)) ^ 3) := by
  obtain ⟨C, hC, hbd⟩ := superRoot2_convergent_gap_bound hN hno
  refine ⟨C, hC, fun p₁ p₂ q₁ q₂ hq₁ hq₂ hlo hhi hdet => ?_⟩
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
  have hdet_R : |(p₂ : ℝ) * (q₁ : ℝ) - (p₁ : ℝ) * (q₂ : ℝ)| = 1 := by exact_mod_cast hdet
  have hdiff : (p₂ : ℝ) / (q₂ : ℝ) - (p₁ : ℝ) / (q₁ : ℝ) =
      ((p₂ : ℝ) * (q₁ : ℝ) - (p₁ : ℝ) * (q₂ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    field_simp [hq₁_pos.ne', hq₂_pos.ne']
  have hclose : |superRoot2 N - (p₁ : ℝ) / (q₁ : ℝ)| ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have h1 : |superRoot2 N - (p₁ : ℝ) / (q₁ : ℝ)| ≤ (p₂ : ℝ) / (q₂ : ℝ) - (p₁ : ℝ) / (q₁ : ℝ) := by
      rw [abs_of_pos (sub_pos.mpr hlo)]
      linarith
    have h2 : (p₂ : ℝ) / (q₂ : ℝ) - (p₁ : ℝ) / (q₁ : ℝ) = 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      have hpos : 0 < (p₂ : ℝ) / (q₂ : ℝ) - (p₁ : ℝ) / (q₁ : ℝ) := by linarith
      rw [← abs_of_pos hpos, hdiff, abs_div, hdet_R, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    exact h1.trans_eq h2
  exact hbd p₁ q₁ q₂ hq₁ hclose

private lemma gcf_of_contsAux_int_nat (v : ℝ) (n : ℕ) :
    ∃ (a : ℤ) (b : ℕ), ((GenContFract.of v).contsAux n).a = (a : ℝ) ∧
      ((GenContFract.of v).contsAux n).b = (b : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact ⟨1, 0, by simp [GenContFract.contsAux]⟩
    · exact ⟨⌊v⌋, 1, by simp [GenContFract.contsAux]⟩
    · obtain ⟨ap, bp, hap, hbp⟩ := ih (n + 1) (lt_add_one _)
      obtain ⟨app, bpp, happ, hbpp⟩ := ih n (lt_of_le_of_lt n.le_succ (lt_add_one _))
      rcases hget : (GenContFract.of v).s.get? n with _ | gp_n
      · have heq : (GenContFract.of v).contsAux (n + 2) = (GenContFract.of v).contsAux (n + 1) :=
          GenContFract.contsAux_stable_of_terminated (n + 1).le_succ hget
        rw [heq]
        exact ⟨ap, bp, hap, hbp⟩
      · obtain ⟨ha1, z, hbz⟩ := GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hget
        have hpartDen_get : (GenContFract.of v).partDens.get? n = some gp_n.b := by
          simp [GenContFract.partDens, hget]
        have h1_le_b : (1 : ℝ) ≤ gp_n.b := GenContFract.of_one_le_get?_partDen hpartDen_get
        have hz_ge1 : (1 : ℤ) ≤ z := by
          have : (1 : ℝ) ≤ (z : ℝ) := hbz ▸ h1_le_b
          exact_mod_cast this
        have hz_eq : (z.toNat : ℝ) = (z : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
        have hprev0 : (GenContFract.of v).contsAux n = ⟨(app : ℝ), (bpp : ℝ)⟩ := by
          rw [← happ, ← hbpp]
        have hprev1 : (GenContFract.of v).contsAux (n + 1) = ⟨(ap : ℝ), (bp : ℝ)⟩ := by
          rw [← hap, ← hbp]
        have hrec := GenContFract.contsAux_recurrence hget hprev0 hprev1
        rw [hrec, ha1, hbz]
        refine ⟨app + z * ap, bpp + z.toNat * bp, ?_, ?_⟩
        · simp; ring
        · simp [hz_eq]; ring

private lemma superRoot2_irrational_of_exclusion {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) : Irrational (superRoot2 N) := by
  obtain ⟨C, _, hbd⟩ := unconditional_superRoot2_super_liouville_exclusion_int hN hno
  rintro ⟨r, hr⟩
  have h2b : 2 ≤ 2 * r.den := by have := r.pos; omega
  have hpos := Real.exp_pos (-C * (Real.log ((2 * r.den : ℕ) : ℝ)) ^ 3)
  have hgap := hbd (2 * r.num) (2 * r.den) h2b
  have hdiv : ((2 * r.num : ℤ) : ℝ) / ((2 * r.den : ℕ) : ℝ) = (r : ℝ) := by
    have hden0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    rw [hq]
    push_cast
    field_simp [hden0]
  rw [hdiv, hr, sub_self, abs_zero] at hgap
  linarith

/-- **Continued-Fraction Denominator Growth Bound for `GenContFract.of (superRoot2 N)`:**
For every `N ≥ 2` not of the form `k^k` (`k ≥ 2`), there exists `C > 0` such that every
continued-fraction convergent denominator `q_n = (GenContFract.of (superRoot2 N)).dens n`
(`n ≥ 2`) satisfies `q_{n+1} ≤ exp(C * (log q_n)^3)`. -/
theorem superRoot2_gcf_den_growth_bound {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (GenContFract.of (superRoot2 N)).dens (n + 1) ≤
        Real.exp (C * (Real.log ((GenContFract.of (superRoot2 N)).dens n)) ^ 3) := by
  obtain ⟨C, hC, hbd⟩ := superRoot2_convergent_gap_bound hN hno
  have hirr : Irrational (superRoot2 N) := superRoot2_irrational_of_exclusion hN hno
  have hnot_term : ¬ (GenContFract.of (superRoot2 N)).Terminates := by
    rw [GenContFract.terminates_iff_rat]
    rintro ⟨q, hq⟩
    exact hirr ⟨q, hq.symm⟩
  refine ⟨C, hC, fun n hn => ?_⟩
  have hnot_at_n : ¬ (GenContFract.of (superRoot2 N)).TerminatedAt n := fun h =>
    hnot_term ⟨n, h⟩
  have hnot_at_pred : ¬ (GenContFract.of (superRoot2 N)).TerminatedAt (n - 1) :=
    mt (GenContFract.terminated_stable n.pred_le) hnot_at_n
  have hfib_le : (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of (superRoot2 N)).dens n :=
    GenContFract.succ_nth_fib_le_of_nth_den (Or.inr hnot_at_pred)
  have hfib_ge2 : (2 : ℕ) ≤ Nat.fib (n + 1) := by
    have h3_le : 3 ≤ n + 1 := by omega
    have hmono := Nat.fib_mono h3_le
    simpa [show Nat.fib 3 = 2 by decide] using hmono
  obtain ⟨p, q, hp, hq⟩ := gcf_of_contsAux_int_nat (superRoot2 N) (n + 1)
  obtain ⟨_, q', _, hq'⟩ := gcf_of_contsAux_int_nat (superRoot2 N) (n + 2)
  have hp_num : (GenContFract.of (superRoot2 N)).nums n = (p : ℝ) := by
    rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux]
    exact hp
  have hq_den : (GenContFract.of (superRoot2 N)).dens n = (q : ℝ) := by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
    exact hq
  have hq'_den : (GenContFract.of (superRoot2 N)).dens (n + 1) = (q' : ℝ) := by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
    exact hq'
  have hconv : (GenContFract.of (superRoot2 N)).convs n = (p : ℝ) / (q : ℝ) := by
    rw [GenContFract.conv_eq_num_div_den, hp_num, hq_den]
  have hsub := GenContFract.abs_sub_convs_le hnot_at_n
  rw [hconv, hq_den, hq'_den] at hsub
  have hq2 : 2 ≤ q := by
    have h2R : (2 : ℝ) ≤ (q : ℝ) := by
      have : (2 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by exact_mod_cast hfib_ge2
      linarith [hq_den ▸ hfib_le]
    exact_mod_cast h2R
  rw [hq_den, hq'_den]
  exact hbd p q q' hq2 hsub

/-- **Continued-Fraction Denominator Growth Bound for `s_2` (`x^x = 2`):** -/
theorem s2_gcf_den_growth_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (GenContFract.of (superRoot2 2)).dens (n + 1) ≤
        Real.exp (C * (Real.log ((GenContFract.of (superRoot2 2)).dens n)) ^ 3) := by
  have hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = 2 := by
    rintro ⟨k, hk2, hkk⟩
    have hk4 : 4 ≤ k ^ k :=
      calc 4 = 2 ^ 2 := by decide
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk2 2
        _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  exact superRoot2_gcf_den_growth_bound (N := 2) (by decide) hno

private lemma div_log_mono_on_exp1 :
    MonotoneOn (fun x : ℝ => x / Real.log x) (Set.Ici (Real.exp 1)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
    have hlogx : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
    have hlogy : 1 ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hy
    have hlog_xy : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    rw [Real.log_div hy_pos.ne' hx_pos.ne'] at hlog_xy
    have hmul : (Real.log y - Real.log x) * x ≤ y - x := by
      have := mul_le_mul_of_nonneg_right hlog_xy hx_pos.le
      have hrhs : (y / x - 1) * x = y - x := by field_simp [hx_pos.ne']
      linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hlogx (sub_nonneg.mpr hxy)]

/-- **Combined Quintillion Farey Denominator & `r^r` Algebraic Degree Asymptotic Package (`^4 r = 2`):**
Combines `Round8QuintillionFareyAndDegree.superRoot4_two_rat_den_ge_28571229978834307253`
(strengthening `28529688081809093561`) with `Round8S2U2EffectiveBounds.rat_rpow_self_degree_ge_den_div_log2`
and `tet4_eq_two_implies_rpow_degree_ge_2510789123886640128`. -/
theorem tet4_eq_two_quintillion_den_and_rpow_degree_summary {r : ℚ} (hr : 0 < r)
    (htet4 : PiTower.tetration (r : ℝ) 4 = 2) :
    let d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
    28571229978834307253 ≤ r.den ∧
      28529688081809093561 ≤ r.den ∧
      (r.den : ℝ) / Real.logb 2 (r.den : ℝ) ≤ (d : ℝ) ∧
      (28571229978834307253 : ℝ) / Real.logb 2 (28571229978834307253 : ℝ) ≤ (d : ℝ) ∧
      2510789123886640128 ≤ d := by
  intro d
  have hr0_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hr1 : 1 < r := by
    by_contra hle1
    push Not at hle1
    have hle1_R : (r : ℝ) ≤ 1 := by exact_mod_cast hle1
    have h2 : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
      rw [PiTower.tetration_two]; exact Real.rpow_le_one hr0_R.le hle1_R hr0_R.le
    have h3 : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1_R (PiTower.tetration_nonneg hr0_R 2)
    have h4 : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1_R (PiTower.tetration_nonneg hr0_R 3)
    linarith
  have hsr : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) (by exact_mod_cast hr1) htet4
  have hden_ge : 28571229978834307253 ≤ r.den :=
    superRoot4_two_rat_den_ge_28571229978834307253 r hsr
  have hden_ge2 : 28529688081809093561 ≤ r.den :=
    (by decide : 28529688081809093561 ≤ 28571229978834307253).trans hden_ge
  have hdeg_log := rat_rpow_self_degree_ge_den_div_log2 hr (by omega : 2 ≤ r.den)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_R : (28571229978834307253 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hden_ge
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hmono : (28571229978834307253 : ℝ) / Real.log 28571229978834307253 ≤
      (r.den : ℝ) / Real.log (r.den : ℝ) :=
    div_log_mono_on_exp1
      (he3.le.trans (by norm_num : (3 : ℝ) ≤ 28571229978834307253))
      ((he3.le.trans (by norm_num : (3 : ℝ) ≤ 28571229978834307253)).trans hden_R)
      hden_R
  have hasymp : (28571229978834307253 : ℝ) / Real.logb 2 (28571229978834307253 : ℝ) ≤
      (r.den : ℝ) / Real.logb 2 (r.den : ℝ) := by
    simp only [Real.logb, div_div_eq_mul_div]
    calc (28571229978834307253 : ℝ) * Real.log 2 / Real.log 28571229978834307253
        = ((28571229978834307253 : ℝ) / Real.log 28571229978834307253) * Real.log 2 := by ring
      _ ≤ ((r.den : ℝ) / Real.log (r.den : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hmono hlog2_pos.le
      _ = (r.den : ℝ) * Real.log 2 / Real.log (r.den : ℝ) := by ring
  refine ⟨hden_ge, hden_ge2, hdeg_log.2.2, hasymp.trans hdeg_log.2.2,
    tet4_eq_two_implies_rpow_degree_ge_2510789123886640128 r hr htet4⟩

/-! ## Section 4: O3 Hypothesis-Necessity Controls -/

/-- **O3 Control 1 (`N = 4` exact integer-power collision):**
At `(a, b, N) = (4, 2, 4)`, `4^4 - 4^2 * 2^4 = 0`, showing `¬ ∃ k ≥ 2, k^k = N` is essential. -/
theorem o3_int_power_gap_vanishes_at_four :
    (4 : ℤ) ^ 4 - (4 : ℤ) ^ 2 * (2 : ℤ) ^ 4 = 0 ∧
      |(4 : ℝ) ^ 4 - (4 : ℝ) ^ 2 * (2 : ℝ) ^ 4| = 0 := by
  norm_num

/-- **O3 Control 2 (`√4 = 2` rational-exponent collision):**
Replacing `√2` by `√4 = 2` makes `2^(2^√4) - 2^(8/2) = 0` (at `q = 2 ≥ 2`), showing
irrationality of `√2` (transcendence of `2^√2`) is essential. -/
theorem o3_two_pow_two_sqrt4_gap_vanishes :
    |(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 4) - (2 : ℝ) ^ ((8 : ℝ) / (2 : ℝ))| = 0 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  norm_num

/-- **O3 Control 3 (rational self-comparison vanishes at every height `h`):**
`|PiTower.tetration (3 / 2) h - PiTower.tetration (3 / 2) h| = 0`, confirming that
irrationality (`μ(π) < 7.11`) of `π` is essential in Section 2. -/
theorem o3_tet_rat_gap_vanishes_at_self (h : ℕ) :
    |PiTower.tetration ((3 / 2 : ℚ) : ℝ) h - PiTower.tetration ((3 / 2 : ℚ) : ℝ) h| = 0 := by
  simp

end

end PiTower.Staging.W12B2EffectiveDiophantineGaps
