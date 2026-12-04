import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-
Beta integrals, Euler reflection and Legendre duplication identities for `Γ(1/4)` and `Γ(1/3)`,
and exact evaluations of the lemniscate and equianharmonic cubic integrals.
-/

namespace PiTower.Staging.W24A3BetaIntegralsAndGammaQuarter

open MeasureTheory Set

private theorem real_beta_integral_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) ha' hb'
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
  have h_congr :
      (∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)) =
        ∫ u in Ioo (0 : ℝ) 1, ((u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have ha1 : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    have hb1 : (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) := by push_cast; ring
    have h1u : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [ha1, hb1, h1u, ← Complex.ofReal_cpow hu0, ← Complex.ofReal_cpow hu1, ← Complex.ofReal_mul]
  rw [h_congr, integral_complex_ofReal, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  rw [← Complex.ofReal_add a b, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div] at h
  exact Complex.ofReal_inj.mp h

private theorem integral_inv_sqrt_one_sub_pow_eq_gamma {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ n) =
      (1 / (n : ℝ)) *
        (Real.Gamma (1 / (n : ℝ)) * Real.Gamma (1 / 2) / Real.Gamma (1 / (n : ℝ) + 1 / 2)) := by
  have hn_ne : n ≠ 0 := hn.ne'
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have himg : (fun t : ℝ => t ^ n) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨pow_pos ht.1 n, pow_lt_one₀ ht.1.le ht.2 hn_ne⟩
    · intro hu
      refine ⟨u ^ ((1 : ℝ) / (n : ℝ)),
        ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by positivity)⟩, ?_⟩
      dsimp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le, one_div_mul_cancel hn_real, Real.rpow_one]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => t ^ n) ((n : ℝ) * t ^ (n - 1)) (Ioo 0 1) t :=
    fun t _ => (hasDerivAt_pow n t).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t ^ n) (Ioo (0 : ℝ) 1) :=
    fun _ hx _ hy hxy => (pow_left_inj₀ hx.1.le hy.1.le hn_ne).mp hxy
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj
    (fun u : ℝ => u ^ (1 / (n : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1))
  rw [himg] at hsub
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1,
        |(n : ℝ) * t ^ (n - 1)| •
          ((t ^ n) ^ (1 / (n : ℝ) - 1) * (1 - t ^ n) ^ ((1 : ℝ) / 2 - 1))) =
        ∫ t in Ioo (0 : ℝ) 1, (n : ℝ) * (1 / Real.sqrt (1 - t ^ n)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1.le
    have hpow : t ^ (n - 1) * (t ^ n) ^ (1 / (n : ℝ) - 1) = 1 := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      have hexp : ((n - 1 : ℕ) : ℝ) + (n : ℝ) * (1 / (n : ℝ) - 1) = 0 := by
        rw [hn1]
        field_simp
        ring
      rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_natCast t n, ← Real.rpow_mul ht0,
        ← Real.rpow_add ht.1, hexp, Real.rpow_zero]
    have hsqrt : (1 - t ^ n) ^ ((1 : ℝ) / 2 - 1) = 1 / Real.sqrt (1 - t ^ n) := by
      have h1t : 0 ≤ 1 - t ^ n := sub_nonneg.mpr (pow_lt_one₀ ht0 ht.2 hn_ne).le
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1t,
        ← Real.sqrt_eq_rpow, ← one_div]
    rw [smul_eq_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * t ^ (n - 1)),
      mul_assoc, ← mul_assoc (t ^ (n - 1)), hpow, one_mul, hsqrt]
  rw [hcongr, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hsub
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    real_beta_integral_eq_gamma (by positivity : (0 : ℝ) < 1 / (n : ℝ)) (by norm_num)] at hsub
  rw [hsub, ← mul_assoc, one_div_mul_cancel hn_real, one_mul]

private theorem lemniscate_integral_bounds :
    1 ≤ (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ∧
      (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ≤ 2 := by
  let f : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 4)
  let g : ℝ → ℝ := fun t => (1 - t) ^ (-(1 / 2 : ℝ))
  have hg_int_iv : IntervalIntegrable g volume 0 1 := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    simpa only [sub_zero, sub_self] using h0.symm
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (zero_le_one : (0 : ℝ) ≤ 1)).mp hg_int_iv
  have ht4_le : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ 4 ≤ t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hfac : 0 ≤ t * (1 - t) * (1 + t + t ^ 2) := by positivity
    linarith
  have hf_lower : ∀ t ∈ Ioo (0 : ℝ) 1, (1 : ℝ) ≤ f t := by
    intro t ht
    have hpos : 0 < 1 - t ^ 4 := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 4) := Real.sqrt_pos.mpr hpos
    have hsq_le : Real.sqrt (1 - t ^ 4) ≤ 1 := by
      have hle : 1 - t ^ 4 ≤ 1 := by
        have ht4 : 0 ≤ t ^ 4 := by positivity
        linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one
    exact one_le_one_div hsq_pos hsq_le
  have hf_upper : ∀ t ∈ Ioo (0 : ℝ) 1, f t ≤ g t := by
    intro t ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hle : 1 - t ≤ 1 - t ^ 4 := by linarith [ht4_le t ht]
    have hle_div : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1t_pos) (Real.sqrt_le_sqrt hle)
    have h_eq : 1 / Real.sqrt (1 - t) = g t := by
      dsimp [g]
      rw [Real.rpow_neg h1t_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact hle_div.trans_eq h_eq
  have hf_meas : Measurable f :=
    measurable_const.div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 4)))
  have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    refine hg_int.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hf_upper t ht
  have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have h_lower := MeasureTheory.setIntegral_mono_on h1_int hf_int measurableSet_Ioo hf_lower
  have h_upper := MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Ioo hf_upper
  have h1_eq : (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const]
    norm_num
  have hg_eq : (∫ t in Ioo (0 : ℝ) 1, g t) = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    dsimp [g]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1,
      sub_self, sub_zero,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
  have hf_eq : (∫ t in Ioo (0 : ℝ) 1, f t) = ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [h1_eq, hf_eq] at h_lower
  rw [hf_eq, hg_eq] at h_upper
  exact ⟨h_lower, h_upper⟩

/-- Euler reflection identity for the real Gamma function at `s = 1 / 4`. -/
theorem gamma_quarter_mul_gamma_three_quarters :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  have harg : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, harg, Real.sin_pi_div_four] at h
  have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [h, div_div_eq_mul_div, div_eq_iff hpos.ne', mul_assoc, Real.mul_self_sqrt (by norm_num)]

/-- Exact evaluation of the lemniscate integral `∫ t in 0..1, (1 - t ^ 4) ^ (-1/2)` in terms of `Γ(1/4)`. -/
theorem lemniscate_integral_eq_gamma :
    ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt (2 * Real.pi)) := by
  rw [integral_inv_sqrt_one_sub_pow_eq_gamma (n := 4) (by norm_num)]
  norm_num
  rw [Real.Gamma_one_half_eq]
  have hg14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg34 : Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (1 / 4) :=
    (eq_div_iff hg14.ne').mpr (by rw [mul_comm]; exact gamma_quarter_mul_gamma_three_quarters)
  rw [hg34]
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp
  nlinarith [hsq_pi]

/-- Exact evaluation of the equianharmonic cubic integral `∫ t in 0..1, (1 - t ^ 3) ^ (-1/2)` in terms of `Γ(1/3)`. -/
theorem integral_inv_sqrt_one_sub_cube_eq_gamma :
    ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 3) = Real.Gamma (1 / 3) ^ 3 / (2 ^ ((4 : ℝ) / 3) * Real.sqrt 3 * Real.pi) := by
  rw [integral_inv_sqrt_one_sub_pow_eq_gamma (n := 3) (by norm_num)]
  norm_num
  rw [Real.Gamma_one_half_eq]
  have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg23 : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have harg : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, harg, Real.sin_pi_div_three] at hrefl
    have hdenom : Real.sqrt 3 * Real.Gamma (1 / 3) ≠ 0 := by positivity
    rw [eq_div_iff hdenom]
    have hrefl' : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * (Real.sqrt 3 / 2) = Real.pi := by
      rw [hrefl, div_mul_cancel₀ _ (by positivity)]
    nlinarith [hrefl']
  have hg56 : Real.Gamma (5 / 6) =
      Real.Gamma (2 / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma (1 / 3) := by
    have hdup := Real.Gamma_mul_Gamma_add_half (1 / 3 : ℝ)
    norm_num at hdup
    exact (eq_div_iff hg13.ne').mpr (by rw [mul_comm]; exact hdup)
  have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have : 0 < Real.pi := Real.pi_pos
  rw [hg56, hg23, h2pow]
  field_simp
  nlinarith [h3sq]

/-- Rearrangement expressing `Γ(1/4) ^ 2 / √π` in terms of the lemniscate integral. -/
theorem gamma_quarter_sq_div_sqrt_pi_eq :
    Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi = 4 * Real.sqrt 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) := by
  rw [lemniscate_integral_eq_gamma, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

/-- Numerical O3 control bracket `3 < Γ(1/4) < 5` derived from lemniscate integral bounds. -/
theorem o3_gamma_quarter_bracket :
    3 < Real.Gamma (1 / 4) ∧ Real.Gamma (1 / 4) < 5 := by
  obtain ⟨hI_ge, hI_le⟩ := lemniscate_integral_bounds
  have hc_pos : 0 < 4 * Real.sqrt (2 * Real.pi) := by positivity
  have hg_sq : Real.Gamma (1 / 4) ^ 2 =
      4 * Real.sqrt (2 * Real.pi) * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) := by
    rw [mul_comm]
    exact (div_eq_iff hc_pos.ne').mp lemniscate_integral_eq_gamma.symm
  have hsq_2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hsqrt_2pi_nn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hc_gt9 : 9 < 4 * Real.sqrt (2 * Real.pi) := by
    have hsq_gt : 81 < (4 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      have : (4 * Real.sqrt (2 * Real.pi)) ^ 2 = 32 * Real.pi := by nlinarith [hsq_2pi]
      linarith [Real.pi_gt_three]
    nlinarith [hc_pos, hsq_gt]
  have hc2_lt25 : 8 * Real.sqrt (2 * Real.pi) < 25 := by
    have hsq_lt : (8 * Real.sqrt (2 * Real.pi)) ^ 2 < 625 := by
      have : (8 * Real.sqrt (2 * Real.pi)) ^ 2 = 128 * Real.pi := by nlinarith [hsq_2pi]
      linarith [Real.pi_lt_four]
    nlinarith [hsqrt_2pi_nn, hsq_lt]
  have h9_lt : 9 < Real.Gamma (1 / 4) ^ 2 := by
    nlinarith [hg_sq, hI_ge, hc_pos, hc_gt9]
  have hlt_25 : Real.Gamma (1 / 4) ^ 2 < 25 := by
    nlinarith [hg_sq, hI_le, hc_pos, hc2_lt25]
  have hg_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  exact ⟨by nlinarith [h9_lt, hg_pos], by nlinarith [hlt_25, hg_pos]⟩

end PiTower.Staging.W24A3BetaIntegralsAndGammaQuarter
