import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotFareySuperRootAndRationalExclusion
import PiTower.Verified.MoonshotTrillionDenomAndSuperExpRationals
import PiTower.Verified.Round8SharpDegree293B
import PiTower.Verified.Round8Height2SuperRootTranscendence
import PiTower.Verified.Round8AllHeightSuperRootConvergence
import PiTower.Verified.Round8QuintillionFareyAndDegree

/-!
# Round 8 Wave 10 (`w10_b2_s2_u2_effective_bounds_and_farey`): Effective Diophantine Approximation & Quadrillion-Scale Farey Certification for `s_2` (`x^x = 2`) and `u_2` (`x^(x^x) = 2`)

Track B worker W10-B2.

Formalizes **unconditionally in Lean 4** (zero `sorry`, standard axioms
`{propext, Classical.choice, Quot.sound}` only):

1. **Part 1 — LMN Two-Logarithm Interface to Super-Liouville Exclusion for `superRoot2 N`:**
   - `HasTwoLogCubicBound N C`: clean linear-form-in-two-logarithms cubic lower bound
     `exp (-C * (log b)^3) ≤ |a * log (a / b) - b * log N|` for `2 ≤ b < a ≤ (N + 1) * b`.
   - `nonneg_of_hasTwoLogCubicBound`: proves `0 ≤ C` unconditionally from `HasTwoLogCubicBound N C`
     (via `floor(b * superRoot2 N) + 1`).
   - `super_liouville_exclusion_of_two_log_bound` & `super_liouville_exclusion_of_two_log_bound_two`
     (+ `super_liouville_exclusion_of_two_log_bound_two_sharp`): valid for **all** `a, b : ℕ` with `2 ≤ b`.

2. **Part 2 — Unconditional Height-3 Approximation Equivalence, Algebraic Coefficient Degree Floor, & Height `2 → 3` Effective-Measure Cliff:**
   - Re-exports the height-2 elementary lower bound `height2_elementary_approx_lower_bound_two` for `s_2`.
   - `height3_tetration_transcendental_of_rat_den_ge_two` and `height3_tetration_ne_nat_of_rat_den_ge_two`:
     for every rational `r > 1` with `r.den ≥ 2`, `^3 r` is transcendental (hence `≠ N` for all `N`).
   - `height3_approx_iff_alg_coeff_log_form` & `height3_approx_iff_alg_coeff_log_form_two`:
     exact two-sided MVT equivalence between `|superRoot 3 N - r|` and `|r^r * log r - log N|`
     with `c₁ = 1` and `c₂ = M^M * ((log M)^2 + log M + 1)` (`c₂ = 4 * ((log 2)^2 + log 2 + 1)` on `[1, 2]`).
   - `rat_rpow_self_degree_ge_den_div_log2` & `coprime_rat_rpow_self_degree_ge_den_div_log2`:
     for every `r = a / b > 0` (`gcd a b = 1`, `2 ≤ b`), `[ℚ(r^r) : ℚ] ≥ max 2 (b / log₂ b)`,
     formally capturing why height 3 escapes rational-coefficient 2-log bounds.

3. **Part 3 — Quadrillion-Scale Kernel-Certified Farey Denominator Bounds (`≥ 10^{15}`) for `s_2` & `u_2` + O3 Sharpness Controls:**
   - `superRoot2_two_farey_bracket_quadrillion` (`k = 31, 32`, `det = 1`):
     `2056041599595603 / 1318304563769929 < superRoot 2 2 < 310088843784628 / 198824546164737`,
     yielding `superRoot2_two_rat_den_ge_1517129109934666` (`≥ 10^{15}`).
   - `superRoot3_two_farey_bracket_quadrillion` (`k = 19, 20`, `det = 1`, via `exp_taylor_interval_halved`):
     `1878420639352567 / 1272052930901601 < superRoot 3 2 < 88921589524850 / 60217060122647`,
     yielding `superRoot3_two_rat_den_ge_1332269991024248` (`≥ 10^{15}`).
   - O3 sharpness controls: `o3_superRoot2_two_mediant_sharp`, `o3_superRoot3_two_mediant_sharp`,
     and `o3_superRoot2_four_and_superRoot3_sixteen_controls` (`superRoot 2 4 = 2`, `superRoot 3 16 = 2`).
-/

namespace PiTower.Staging.W10B2S2U2EffectiveBounds

open Filter Finset IntermediateField
  PiTower.Round8Height2SuperRootTranscendence
  PiTower.Round8AllHeightSuperRootConvergence
  PiTower.Round8QuintillionFareyAndDegree
  PiTower.Round8SharpDegree293B
  PiTower.MoonshotFareySuperRootAndRationalExclusion
  PiTower.MoonshotTrillionDenomAndSuperExpRationals

/-! ## Part 1: LMN Two-Logarithm Interface to Super-Liouville Exclusion for `superRoot2 N` -/

/-- Effective cubic two-logarithm linear-form lower bound predicate (LMN interface) for `x^x = N`. -/
def HasTwoLogCubicBound (N : ℕ) (C : ℝ) : Prop :=
  ∀ (a b : ℕ), 2 ≤ b → b < a → a ≤ (N + 1) * b →
    (a : ℤ) ^ a ≠ (N : ℤ) ^ b * (b : ℤ) ^ a →
    Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)|

/-- Elementary lower bound `3 / 2 < superRoot2 2` (since `(3/2)^3 = 27/8 < 4 = 2^2`). -/
theorem three_halves_lt_superRoot2_two : (3 / 2 : ℝ) < superRoot2 2 := by
  rw [lt_superRoot2_iff (by decide) (by norm_num)]
  have hsq_pos : 0 < ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) := by positivity
  have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith

/-- For every `N ≥ 2`, `3 / 2 < superRoot2 N` (hence `1 / 2 < superRoot2 N - 1`). -/
theorem three_halves_lt_superRoot2 {N : ℕ} (hN : 2 ≤ N) : (3 / 2 : ℝ) < superRoot2 N := by
  have h2_lt := three_halves_lt_superRoot2_two
  rcases eq_or_lt_of_le hN with rfl | hgt
  · exact h2_lt
  · have h_lhs : superRoot 2 2 = superRoot2 2 := superRoot_two_eq_superRoot2 (by decide)
    have h_rhs : superRoot 2 N = superRoot2 N := superRoot_two_eq_superRoot2 hN
    rw [← h_lhs] at h2_lt
    rw [← h_rhs]
    exact h2_lt.trans (superRoot_strictMono_target (by decide) (by decide) hgt)

/-- Upper bound `superRoot2 2 < 8 / 5` (since `(8/5)^8 > 32 = 2^5`). -/
theorem superRoot2_two_lt_eight_fifths : superRoot2 2 < (8 / 5 : ℝ) := by
  rw [superRoot2_lt_iff (by decide) (by norm_num)]
  have h5_lt : (2 : ℝ) ^ (5 : ℕ) < ((8 / 5 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((8 / 5 : ℝ) ^ (8 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hle
  push Not at hle
  have hpow : ((8 / 5 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hle 5
  linarith

/-- Any constant `C` witnessing `HasTwoLogCubicBound N C` (`N ≥ 2`) must satisfy `0 ≤ C`. -/
theorem nonneg_of_hasTwoLogCubicBound {N : ℕ} (hN : 2 ≤ N) {C : ℝ}
    (hLMN : HasTwoLogCubicBound N C) : 0 ≤ C := by
  by_contra hC_neg
  push Not at hC_neg
  set K : ℝ := Real.log (superRoot2 N + 1) + 1
  have hx1 : 1 < superRoot2 N := (superRoot2_spec hN).1
  have hx_lt_N : superRoot2 N < (N : ℝ) := superRoot2_lt_self hN
  have hK_pos : 0 < K := by
    have : 0 ≤ Real.log (superRoot2 N + 1) := Real.log_nonneg (by linarith)
    linarith
  have h_tend_log : Filter.Tendsto (fun b : ℕ => Real.log (b : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_tend_cub : Filter.Tendsto (fun y : ℝ => (-C) * y ^ 3) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr hC_neg) (tendsto_pow_atTop (by decide))
  have h_tend_exp : Filter.Tendsto (fun b : ℕ => Real.exp (-C * (Real.log (b : ℝ)) ^ 3))
      Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atTop.comp (h_tend_cub.comp h_tend_log)
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp h_tend_exp (K + 1)
  let b : ℕ := max B 2
  have hb2 : 2 ≤ b := le_max_right B 2
  have hbB : B ≤ b := le_max_left B 2
  have hK_lt_exp : K < Real.exp (-C * (Real.log (b : ℝ)) ^ 3) := by linarith [hB b hbB]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  let a : ℕ := Nat.floor ((b : ℝ) * superRoot2 N) + 1
  have hfloor_le : (Nat.floor ((b : ℝ) * superRoot2 N) : ℝ) ≤ (b : ℝ) * superRoot2 N :=
    Nat.floor_le (mul_nonneg hb_pos.le (by linarith))
  have hlt_a : (b : ℝ) * superRoot2 N < (a : ℝ) := by
    dsimp only [a]
    push_cast
    exact Nat.lt_floor_add_one _
  have hab_R : (b : ℝ) < (a : ℝ) := lt_trans (lt_mul_of_one_lt_right hb_pos hx1) hlt_a
  have hab : b < a := by exact_mod_cast hab_R
  have ha_le_R : (a : ℝ) ≤ (b : ℝ) * superRoot2 N + 1 := by
    dsimp only [a]
    push_cast
    linarith
  have ha_le : a ≤ (N + 1) * b := by
    have h1 : (a : ℝ) < ((N + 1 : ℕ) : ℝ) * (b : ℝ) := by
      have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
      push_cast
      nlinarith
    exact (Nat.lt_of_lt_of_le (by exact_mod_cast h1 : a < (N + 1) * b) le_rfl).le
  have hr_gt : superRoot2 N < (a : ℝ) / (b : ℝ) := (lt_div_iff₀ hb_pos).mpr (by linarith)
  have hr_le : (a : ℝ) / (b : ℝ) ≤ superRoot2 N + 1 := by
    rw [div_le_iff₀ hb_pos]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith
  have hpow_ne_Z : (a : ℤ) ^ a ≠ (N : ℤ) ^ b * (b : ℤ) ^ a := by
    intro heq
    have heq_R : (a : ℝ) ^ a = (N : ℝ) ^ b * (b : ℝ) ^ a := by exact_mod_cast heq
    have hr_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (by positivity) hb_pos
    have hpow_b : (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) ^ b = (N : ℝ) ^ b := by
      rw [← Real.rpow_natCast (((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ))) b,
        ← Real.rpow_mul hr_pos.le, div_mul_cancel₀ _ hb_pos.ne', Real.rpow_natCast, div_pow,
        heq_R, mul_div_cancel_right₀ _ (pow_ne_zero a hb_pos.ne')]
    have hrr_eq : ((a : ℝ) / (b : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = (N : ℝ) :=
      (pow_left_inj₀ (Real.rpow_pos_of_pos hr_pos _).le (by positivity) (by omega : b ≠ 0)).mp hpow_b
    have hr1 : (1 : ℝ) < (a : ℝ) / (b : ℝ) := (one_lt_div hb_pos).mpr hab_R
    have hsr : (a : ℝ) / (b : ℝ) = superRoot2 N := superRoot2_unique hN hr1 hrr_eq
    linarith
  have hLMN_b := hLMN a b hb2 hab ha_le hpow_ne_Z
  have hbridge := height2_approx_iff_two_log_form hN (by omega) hab hr_le
  dsimp only at hbridge
  obtain ⟨_, _, _, hupper⟩ := hbridge
  have hdiff_le : |superRoot2 N - (a : ℝ) / (b : ℝ)| ≤ 1 / (b : ℝ) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hr_gt), le_div_iff₀ hb_pos]
    have hmul_div : ((a : ℝ) / (b : ℝ) - superRoot2 N) * (b : ℝ) = (a : ℝ) - (b : ℝ) * superRoot2 N := by
      field_simp [hb_pos.ne']
    linarith
  have hupper_K :
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ) ≤
        K / (b : ℝ) := by
    calc |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ)
        ≤ K * |superRoot2 N - (a : ℝ) / (b : ℝ)| := hupper
      _ ≤ K * (1 / (b : ℝ)) := mul_le_mul_of_nonneg_left hdiff_le hK_pos.le
      _ = K / (b : ℝ) := by ring
  have hform_le_K :
      |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| ≤ K :=
    (div_le_div_iff_of_pos_right hb_pos).mp hupper_K
  linarith

/-- **Effective Super-Liouville Exclusion from a Two-Logarithm Cubic Bound (`∀ N ≥ 2`, `¬ ∃ k ≥ 2, k^k = N`):**
Combines `HasTwoLogCubicBound N C` with `height2_approx_iff_two_log_form` across ALL `a, b : ℕ`
with `2 ≤ b` (splitting `a / b ∈ (1, superRoot2 N + 1]` vs outside `(1, superRoot2 N + 1]`). -/
theorem super_liouville_exclusion_of_two_log_bound {N : ℕ} (hN : 2 ≤ N)
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = N) {C : ℝ} (hLMN : HasTwoLogCubicBound N C) :
    ∀ a b : ℕ, 2 ≤ b →
      Real.exp (-C * (Real.log (b : ℝ)) ^ 3) /
          ((b : ℝ) * (Real.log (superRoot2 N + 1) + 1)) ≤
        |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
  intro a b hb
  have hC : 0 ≤ C := nonneg_of_hasTwoLogCubicBound hN hLMN
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlogb_nonneg : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by linarith)
  have hexp_le1 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpow : 0 ≤ (Real.log (b : ℝ)) ^ 3 := pow_nonneg hlogb_nonneg 3
    nlinarith
  have hx_gt32 : (3 / 2 : ℝ) < superRoot2 N := three_halves_lt_superRoot2 hN
  have hx1 : 1 < superRoot2 N := by linarith
  have hlog_x1_nonneg : 0 ≤ Real.log (superRoot2 N + 1) := Real.log_nonneg (by linarith)
  set c₂ : ℝ := Real.log (superRoot2 N + 1) + 1
  have hc2_ge1 : 1 ≤ c₂ := by dsimp [c₂]; linarith
  have hc2_pos : 0 < c₂ := by linarith
  have hden_ge2 : 2 ≤ (b : ℝ) * c₂ := by nlinarith
  have hden_pos : 0 < (b : ℝ) * c₂ := by linarith
  have hlhs_le_half : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / ((b : ℝ) * c₂) ≤ 1 / 2 := by
    calc Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / ((b : ℝ) * c₂)
        ≤ 1 / ((b : ℝ) * c₂) := div_le_div_of_nonneg_right hexp_le1 hden_pos.le
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden_ge2
  by_cases hab : b < a
  · by_cases hr_le : (a : ℝ) / (b : ℝ) ≤ superRoot2 N + 1
    · have hx_lt_N : superRoot2 N < (N : ℝ) := superRoot2_lt_self hN
      have ha_le : a ≤ (N + 1) * b := by
        have h1 : (a : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (b : ℝ) := by
          have hmul := (div_le_iff₀ hb_pos).mp hr_le
          push_cast
          nlinarith
        exact_mod_cast h1
      have hpow_ne_nat : a ^ a ≠ N ^ b * b ^ a :=
        height2_power_ne_of_not_selfPow hN hno (by omega) hab
      have hpow_ne_int : (a : ℤ) ^ a ≠ (N : ℤ) ^ b * (b : ℤ) ^ a := by
        intro heq
        apply hpow_ne_nat
        exact_mod_cast heq
      have hLMN_ab := hLMN a b hb hab ha_le hpow_ne_int
      have hbridge := height2_approx_iff_two_log_form hN (by omega) hab hr_le
      dsimp only at hbridge
      obtain ⟨_, _, _, hupper⟩ := hbridge
      have h1 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / (b : ℝ) ≤
          |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (N : ℝ)| / (b : ℝ) :=
        div_le_div_of_nonneg_right hLMN_ab hb_pos.le
      have h2 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / (b : ℝ) ≤
          c₂ * |superRoot2 N - (a : ℝ) / (b : ℝ)| := h1.trans hupper
      rw [div_le_iff₀ hden_pos]
      have h2' := (div_le_iff₀ hb_pos).mp h2
      calc Real.exp (-C * (Real.log (b : ℝ)) ^ 3)
          ≤ c₂ * |superRoot2 N - (a : ℝ) / (b : ℝ)| * (b : ℝ) := h2'
        _ = |superRoot2 N - (a : ℝ) / (b : ℝ)| * ((b : ℝ) * c₂) := by ring
    · push Not at hr_le
      have h1_lt : 1 < |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
        rw [abs_sub_comm]
        exact (by linarith : 1 < (a : ℝ) / (b : ℝ) - superRoot2 N).trans_le (le_abs_self _)
      linarith
  · push Not at hab
    have hr_le1 : (a : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by exact_mod_cast hab)
    have hhalf_lt : 1 / 2 < |superRoot2 N - (a : ℝ) / (b : ℝ)| := by
      have hlt : 1 / 2 < superRoot2 N - (a : ℝ) / (b : ℝ) := by linarith
      exact hlt.trans_le (le_abs_self _)
    linarith

/-- Specialization of `super_liouville_exclusion_of_two_log_bound` to `N = 2` (`s_2`). -/
theorem super_liouville_exclusion_of_two_log_bound_two {C : ℝ}
    (hLMN : HasTwoLogCubicBound 2 C) :
    ∀ a b : ℕ, 2 ≤ b →
      Real.exp (-C * (Real.log (b : ℝ)) ^ 3) /
          ((b : ℝ) * (Real.log (superRoot2 2 + 1) + 1)) ≤
        |superRoot2 2 - (a : ℝ) / (b : ℝ)| :=
  super_liouville_exclusion_of_two_log_bound (N := 2) (by decide)
    (fun ⟨k, hk2, hkk⟩ => by
      have hirr : Irrational (superRoot2 2) := transcendental_superRoot2_two.irrational
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      have hkeq : (k : ℝ) ^ (k : ℝ) = (2 : ℝ) := by
        rw [Real.rpow_natCast, ← Nat.cast_pow, hkk]; norm_num
      have hsk : superRoot2 2 = (k : ℝ) := (superRoot2_unique (by decide) hk1 hkeq).symm
      exact hirr ⟨(k : ℚ), by simp [hsk]⟩) hLMN

/-- Sharper `N = 2` specialization using `[1, 2]` MVT constant `Real.log 2 + 1` in the denominator
(valid for ALL `a, b : ℕ` with `2 ≤ b`, since `3 / 2 < superRoot2 2 < 8 / 5`). -/
theorem super_liouville_exclusion_of_two_log_bound_two_sharp {C : ℝ}
    (hLMN : HasTwoLogCubicBound 2 C) :
    ∀ a b : ℕ, 2 ≤ b →
      Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / ((b : ℝ) * (Real.log 2 + 1)) ≤
        |superRoot2 2 - (a : ℝ) / (b : ℝ)| := by
  intro a b hb
  have hC : 0 ≤ C := nonneg_of_hasTwoLogCubicBound (by decide) hLMN
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlogb_nonneg : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by linarith)
  have hexp_le1 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (pow_nonneg hlogb_nonneg 3)
  have hlog2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := by
    exact le_trans (by norm_num) log_two_bounds_d28.1
  have hden_ge : (338 / 100 : ℝ) ≤ (b : ℝ) * (Real.log 2 + 1) := by nlinarith
  have hden_pos : 0 < (b : ℝ) * (Real.log 2 + 1) := by linarith
  have hlhs_le : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / ((b : ℝ) * (Real.log 2 + 1)) ≤
      (100 / 338 : ℝ) := by
    calc Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / ((b : ℝ) * (Real.log 2 + 1))
        ≤ 1 / ((b : ℝ) * (Real.log 2 + 1)) := div_le_div_of_nonneg_right hexp_le1 hden_pos.le
      _ ≤ 1 / (338 / 100 : ℝ) := one_div_le_one_div_of_le (by norm_num) hden_ge
      _ = 100 / 338 := by norm_num
  have h32 : (3 / 2 : ℝ) < superRoot2 2 := three_halves_lt_superRoot2_two
  have h85 : superRoot2 2 < (8 / 5 : ℝ) := superRoot2_two_lt_eight_fifths
  by_cases hab : b < a
  · by_cases hr_le2 : (a : ℝ) / (b : ℝ) ≤ 2
    · have ha_le : a ≤ (2 + 1) * b := by
        have h1 : (a : ℝ) ≤ ((2 + 1 : ℕ) : ℝ) * (b : ℝ) := by
          have := (div_le_iff₀ hb_pos).mp hr_le2
          push_cast
          linarith
        exact_mod_cast h1
      have hno2 : ¬ ∃ k : ℕ, 2 ≤ k ∧ k ^ k = 2 := by
        rintro ⟨k, hk2, hkk⟩
        have : 4 ≤ k ^ k :=
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
            _ ≤ k ^ k := Nat.pow_le_pow_left hk2 k
        omega
      have hpow_ne_nat : a ^ a ≠ 2 ^ b * b ^ a :=
        height2_power_ne_of_not_selfPow (N := 2) (by decide) hno2 (by omega) hab
      have hpow_ne_int : (a : ℤ) ^ a ≠ (2 : ℤ) ^ b * (b : ℤ) ^ a := by
        intro heq
        apply hpow_ne_nat
        exact_mod_cast heq
      have hLMN_ab := hLMN a b hb hab ha_le hpow_ne_int
      have hbridge := height2_approx_iff_two_log_form_two (by omega) hab hr_le2
      have h1 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / (b : ℝ) ≤
          |(a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) - (b : ℝ) * Real.log (2 : ℝ)| / (b : ℝ) :=
        div_le_div_of_nonneg_right hLMN_ab hb_pos.le
      have h2 : Real.exp (-C * (Real.log (b : ℝ)) ^ 3) / (b : ℝ) ≤
          (Real.log 2 + 1) * |superRoot2 2 - (a : ℝ) / (b : ℝ)| := h1.trans hbridge.2
      rw [div_le_iff₀ hden_pos]
      have h2' := (div_le_iff₀ hb_pos).mp h2
      calc Real.exp (-C * (Real.log (b : ℝ)) ^ 3)
          ≤ (Real.log 2 + 1) * |superRoot2 2 - (a : ℝ) / (b : ℝ)| * (b : ℝ) := h2'
        _ = |superRoot2 2 - (a : ℝ) / (b : ℝ)| * ((b : ℝ) * (Real.log 2 + 1)) := by ring
    · push Not at hr_le2
      have hgap : (4 / 10 : ℝ) < |superRoot2 2 - (a : ℝ) / (b : ℝ)| := by
        rw [abs_sub_comm]
        exact (by linarith : (4 / 10 : ℝ) < (a : ℝ) / (b : ℝ) - superRoot2 2).trans_le (le_abs_self _)
      linarith
  · push Not at hab
    have hr_le1 : (a : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by exact_mod_cast hab)
    have hgap : (1 / 2 : ℝ) < |superRoot2 2 - (a : ℝ) / (b : ℝ)| := by
      exact (by linarith : (1 / 2 : ℝ) < superRoot2 2 - (a : ℝ) / (b : ℝ)).trans_le (le_abs_self _)
    linarith


/-! ## Part 2: Height-3 Unconditional Non-Rationality, MVT Equivalence, Algebraic Degree Floor, & Height `2 → 3` Cliff -/

/-- Re-exported height-2 unconditional elementary lower bound for `s_2 = superRoot 2 2`. -/
theorem height2_elementary_approx_lower_bound_two {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) :
    0 < 1 / (3 * (b : ℝ) * max ((a : ℝ) ^ a) ((2 : ℝ) ^ b * (b : ℝ) ^ a)) ∧
      1 / (3 * (b : ℝ) * max ((a : ℝ) ^ a) ((2 : ℝ) ^ b * (b : ℝ) ^ a)) ≤
        |superRoot 2 2 - (a : ℝ) / (b : ℝ)| := by
  rw [superRoot_two_eq_superRoot2 (by decide)]
  exact height2_naive_liouville_lower_bound_two hb hab

/-- Unconditional height-3 transcendence of `^3 r` for every rational `r > 1` with `r.den ≥ 2`
(directly via Gelfond–Schneider corollary `t1_1b`). -/
theorem height3_tetration_transcendental_of_rat_den_ge_two {r : ℚ} (hr1 : 1 < r)
    (hden : 2 ≤ r.den) :
    Transcendental ℚ (PiTower.tetration (r : ℝ) 3) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) :=
    (rat_den_ne_one_iff_not_int r).mp (by omega)
  rw [PiTower.tetration_three]
  exact PiTower.GelfondSchneiderCorollaries.t1_1b r hr_pos hnonint

/-- Unconditional height-3 non-integrality: for EVERY `N : ℕ` and EVERY rational `r > 1` with
`2 ≤ r.den`, `PiTower.tetration (r : ℝ) 3 ≠ (N : ℝ)`. -/
theorem height3_tetration_ne_nat_of_rat_den_ge_two {r : ℚ} (hr1 : 1 < r)
    (hden : 2 ≤ r.den) (N : ℕ) :
    PiTower.tetration (r : ℝ) 3 ≠ (N : ℝ) := by
  intro heq
  apply height3_tetration_transcendental_of_rat_den_ge_two hr1 hden
  rw [heq]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (N : ℚ))

/-- Unconditional height-3 non-collision at `N = 2`: for EVERY nonnegative rational `r : ℚ`,
`PiTower.tetration (r : ℝ) 3 ≠ 2`. -/
theorem height3_tetration_ne_two_of_rat (r : ℚ) (hr0 : 0 ≤ r) :
    PiTower.tetration (r : ℝ) 3 ≠ 2 := by
  intro heq
  by_cases hr1 : 1 < r
  · have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hsr : (r : ℝ) = superRoot 3 2 := superRoot_unique (by decide) (by decide) hr1_R heq
    exact irrational_superRoot_three_two ⟨r, hsr⟩
  · push Not at hr1
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · have h0 : PiTower.tetration (0 : ℝ) 3 = 0 := by
        rw [PiTower.tetration_three]
        norm_num [Real.zero_rpow]
      rw [Rat.cast_zero, h0] at heq; norm_num at heq
    · have hrpos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
      have hrle1_R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
      have h2_le : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
        rw [PiTower.tetration_two]
        exact Real.rpow_le_one hrpos_R.le hrle1_R hrpos_R.le
      have h3_le : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hrpos_R.le hrle1_R (PiTower.tetration_nonneg hrpos_R 2)
      linarith

/-- Exact height-3 logarithmic residual identity:
`Real.log (PiTower.tetration x 3) - Real.log N = x ^ x * Real.log x - Real.log N`. -/
theorem height3_log_residual_eq {N : ℕ} {x : ℝ} (hx : 0 < x) :
    Real.log (PiTower.tetration x 3) - Real.log (N : ℝ) =
      x ^ x * Real.log x - Real.log (N : ℝ) := by
  rw [PiTower.tetration_three, Real.log_rpow hx]

/-- Derivative of `t ↦ t ^ t * Real.log t` at any `t > 0` is
`t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹)`. -/
theorem hasDerivAt_rpow_self_mul_log {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ s * Real.log s)
      (t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ s) (t ^ t * (Real.log t + 1)) t := by
    have h_eq : (fun s : ℝ => s ^ s) =ᶠ[nhds t] (fun s : ℝ => Real.exp (s * Real.log s)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [Real.rpow_def_of_pos hs, mul_comm]
    have h_exp : HasDerivAt (fun s : ℝ => Real.exp (s * Real.log s))
        (Real.exp (t * Real.log t) * (Real.log t + 1)) t :=
      (hasDerivAt_self_mul_log ht).exp
    rw [mul_comm t (Real.log t), ← Real.rpow_def_of_pos ht] at h_exp
    exact h_exp.congr_of_eventuallyEq h_eq
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hprod := h1.mul h2
  convert hprod using 1
  ring

/-- Uniform lower bound `1 ≤ g'(t)` for ALL `t ≥ 1` (since `t ^ t * t⁻¹ = t ^ (t - 1) ≥ 1`). -/
theorem one_le_deriv_rpow_self_mul_log {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htt_nonneg : 0 ≤ t ^ t := (Real.rpow_pos_of_pos ht_pos t).le
  have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have h_sq_add : 0 ≤ t ^ t * ((Real.log t) ^ 2 + Real.log t) :=
    mul_nonneg htt_nonneg (add_nonneg (sq_nonneg _) hlog_nonneg)
  have h_pow_sub : t ^ t * t⁻¹ = t ^ (t - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg ht_pos.le, Real.rpow_one]
  have h_one_le : 1 ≤ t ^ (t - 1) := Real.one_le_rpow ht (sub_nonneg.mpr ht)
  have h_split : t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹) =
      t ^ t * ((Real.log t) ^ 2 + Real.log t) + t ^ (t - 1) := by
    rw [← h_pow_sub]
    ring
  linarith

/-- Uniform upper bound `g'(t) ≤ M ^ M * ((Real.log M) ^ 2 + Real.log M + 1)` on `[1, M]`. -/
theorem deriv_rpow_self_mul_log_le {t M : ℝ} (ht : 1 ≤ t) (htM : t ≤ M) :
    t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹) ≤
      M ^ M * ((Real.log M) ^ 2 + Real.log M + 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hM1 : 1 ≤ M := le_trans ht htM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have htt_le : t ^ t ≤ M ^ M :=
    rpow_self_strictMonoOn_Ici_one.monotoneOn ht hM1 htM
  have hlogt_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlogt_le : Real.log t ≤ Real.log M := Real.log_le_log ht_pos htM
  have hsq_le : (Real.log t) ^ 2 ≤ (Real.log M) ^ 2 :=
    pow_le_pow_left₀ hlogt_nonneg hlogt_le 2
  have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hbr_nonneg : 0 ≤ (Real.log t) ^ 2 + Real.log t + t⁻¹ := by positivity
  have hbr_le : (Real.log t) ^ 2 + Real.log t + t⁻¹ ≤ (Real.log M) ^ 2 + Real.log M + 1 := by
    linarith
  exact mul_le_mul htt_le hbr_le hbr_nonneg (Real.rpow_pos_of_pos hM_pos M).le

private theorem rpow_self_mul_log_sub_bounds {u v M : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hvM : v ≤ M) :
    v - u ≤ v ^ v * Real.log v - u ^ u * Real.log u ∧
      v ^ v * Real.log v - u ^ u * Real.log u ≤
        M ^ M * ((Real.log M) ^ 2 + Real.log M + 1) * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hcont : ContinuousOn (fun t : ℝ => t ^ t * Real.log t) (Set.Icc u v) := by
      refine ContinuousOn.mul ?_ (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hu_pos ht.1).ne')
      exact (rpow_self_continuousOn_Ici_one).mono (fun t ht => le_trans hu ht.1)
    have hderiv : ∀ t ∈ Set.Ioo u v,
        HasDerivAt (fun s : ℝ => s ^ s * Real.log s)
          (t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹)) t :=
      fun t ht => hasDerivAt_rpow_self_mul_log (lt_trans hu_pos ht.1)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ t * Real.log t)
        (fun t : ℝ => t ^ t * ((Real.log t) ^ 2 + Real.log t + t⁻¹)) hlt hcont hderiv
    have hc1 : 1 ≤ c := le_trans hu hc.1.le
    have hcM : c ≤ M := le_trans hc.2.le hvM
    have hsub_pos : 0 < v - u := sub_pos.mpr hlt
    have hdiff_eq : v ^ v * Real.log v - u ^ u * Real.log u =
        (c ^ c * ((Real.log c) ^ 2 + Real.log c + c⁻¹)) * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    rw [hdiff_eq]
    exact ⟨le_mul_of_one_le_left hsub_pos.le (one_le_deriv_rpow_self_mul_log hc1),
      mul_le_mul_of_nonneg_right (deriv_rpow_self_mul_log_le hc1 hcM) hsub_pos.le⟩

/-- **Exact Height-3 Two-Sided MVT Equivalence (`∀ N ≥ 2`):**
For any `M ≥ superRoot 3 N` and `r ∈ [1, M]`, `|superRoot 3 N - r|` is equivalent up to
explicit positive MVT constants `c₁ = 1` and `c₂ = M^M * ((log M)^2 + log M + 1)` to the
algebraic-coefficient 2-logarithm form `|r ^ r * Real.log r - Real.log N|`. -/
theorem height3_approx_iff_alg_coeff_log_form {N : ℕ} (hN : 2 ≤ N) {M r : ℝ}
    (huM : superRoot 3 N ≤ M) (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    let u := superRoot 3 N
    let c₁ : ℝ := 1
    let c₂ : ℝ := M ^ M * ((Real.log M) ^ 2 + Real.log M + 1)
    0 < c₁ ∧ 0 < c₂ ∧
      c₁ * |u - r| ≤ |r ^ r * Real.log r - Real.log (N : ℝ)| ∧
      |r ^ r * Real.log r - Real.log (N : ℝ)| ≤ c₂ * |u - r| := by
  set u := superRoot 3 N
  have hu1 : 1 < u := one_lt_superRoot (by decide) hN
  have hu_pos : 0 < u := lt_trans zero_lt_one hu1
  have htet : PiTower.tetration u 3 = (N : ℝ) := tetration_superRoot (by decide) hN
  have hlogN : Real.log (N : ℝ) = u ^ u * Real.log u := by
    rw [← htet, PiTower.tetration_three, Real.log_rpow hu_pos]
  have hM1 : 1 ≤ M := le_trans hu1.le huM
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hc2_pos : 0 < M ^ M * ((Real.log M) ^ 2 + Real.log M + 1) := by
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
    positivity
  refine ⟨zero_lt_one, hc2_pos, ?_⟩
  rw [hlogN, one_mul]
  rcases le_total u r with hur | hru
  · obtain ⟨hlo, hhi⟩ := rpow_self_mul_log_sub_bounds hu1.le hur hrM
    have h1 : |u - r| = r - u := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hur)
    have h2 : |r ^ r * Real.log r - u ^ u * Real.log u| = r ^ r * Real.log r - u ^ u * Real.log u :=
      abs_of_nonneg (le_trans (sub_nonneg.mpr hur) hlo)
    rw [h1, h2]
    exact ⟨hlo, hhi⟩
  · obtain ⟨hlo, hhi⟩ := rpow_self_mul_log_sub_bounds hr1 hru huM
    have h1 : |u - r| = u - r := abs_of_nonneg (sub_nonneg.mpr hru)
    have h2 : |r ^ r * Real.log r - u ^ u * Real.log u| = u ^ u * Real.log u - r ^ r * Real.log r := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (le_trans (sub_nonneg.mpr hru) hlo)
    rw [h1, h2]
    exact ⟨hlo, hhi⟩

/-- Specialization of `height3_approx_iff_alg_coeff_log_form` to `N = 2` (`u_2 = superRoot 3 2`)
on `[1, 2]`: `c₁ = 1` and `c₂ = 4 * ((Real.log 2) ^ 2 + Real.log 2 + 1)`. -/
theorem height3_approx_iff_alg_coeff_log_form_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    |superRoot 3 2 - r| ≤ |r ^ r * Real.log r - Real.log (2 : ℝ)| ∧
      |r ^ r * Real.log r - Real.log (2 : ℝ)| ≤
        4 * ((Real.log 2) ^ 2 + Real.log 2 + 1) * |superRoot 3 2 - r| := by
  have hu_lt2 : superRoot 3 2 < 2 := by
    rw [superRoot_lt_iff (by decide) (by decide) (by norm_num)]
    rw [PiTower.tetration_three]
    norm_num
  have h := height3_approx_iff_alg_coeff_log_form (N := 2) (by decide) hu_lt2.le hr1 hr2
  dsimp only at h
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [one_mul, h4] at h
  exact ⟨h.2.2.1, by simpa using h.2.2.2⟩

/-- **Unbounded Algebraic Degree Floor for the Height-3 Coefficient `r^r`:**
For EVERY rational `r > 0` with `2 ≤ r.den`, `d := [ℚ(r^r) : ℚ]` satisfies BOTH
`2 ≤ d` AND `(r.den : ℝ) / Real.logb 2 (r.den : ℝ) ≤ (d : ℝ)`. -/
theorem rat_rpow_self_degree_ge_den_div_log2 {r : ℚ} (hr : 0 < r) (hden : 2 ≤ r.den) :
    let d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
    2 ≤ d ∧
      (r.den : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log (r.den : ℝ) ∧
      (r.den : ℝ) / Real.logb 2 (r.den : ℝ) ≤ (d : ℝ) := by
  intro d
  have hden_ne1 : r.den ≠ 1 := by omega
  obtain ⟨hdm, _, h2m⟩ := rpow_degree_dvd_den_and_two_pow_div_le_den hr hden_ne1
  set m : ℕ := r.den / d
  have hdm' : d * m = r.den := hdm
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq0, mul_zero] at hdm'
    exact r.den_ne_zero hdm'.symm
  have hd_ge2 : 2 ≤ d := by
    by_contra hd_lt2
    have hd_le1 : d ≤ 1 := by omega
    have hm_ge : r.den ≤ m := by
      calc r.den = d * m := hdm'.symm
        _ ≤ 1 * m := Nat.mul_le_mul_right m hd_le1
        _ = m := one_mul m
    have h2den : 2 ^ r.den ≤ r.den := (Nat.pow_le_pow_right (by decide) hm_ge).trans h2m
    have := Nat.lt_two_pow_self (n := r.den)
    omega
  have h2m_R : (2 : ℝ) ^ m ≤ (r.den : ℝ) := by exact_mod_cast h2m
  have hlog_ineq : (m : ℝ) * Real.log 2 ≤ Real.log (r.den : ℝ) := by
    have hlog := Real.log_le_log (by positivity) h2m_R
    rwa [Real.log_pow] at hlog
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hprod_ineq : (r.den : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log (r.den : ℝ) := by
    have hdm_R : (r.den : ℝ) = (d : ℝ) * (m : ℝ) := by exact_mod_cast hdm'.symm
    calc (r.den : ℝ) * Real.log 2
        = (d : ℝ) * ((m : ℝ) * Real.log 2) := by rw [hdm_R]; ring
      _ ≤ (d : ℝ) * Real.log (r.den : ℝ) := mul_le_mul_of_nonneg_left hlog_ineq hd_nonneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogden_pos : 0 < Real.log (r.den : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r.den by omega))
  have hlogb_pos : 0 < Real.logb 2 (r.den : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogden_pos hlog2_pos
  have hdiv_ineq : (r.den : ℝ) / Real.logb 2 (r.den : ℝ) ≤ (d : ℝ) := by
    rw [Real.logb, div_div_eq_mul_div, div_le_iff₀ hlogden_pos]
    exact hprod_ineq
  exact ⟨hd_ge2, hprod_ineq, hdiv_ineq⟩

/-- Coprime fraction version (`r = a / b`, `Nat.Coprime a b`, `1 ≤ a`, `2 ≤ b`):
`(r : ℝ) ^ (r : ℝ)` is irrational and has algebraic degree `d ≥ max 2 (b / log₂ b)`. -/
theorem coprime_rat_rpow_self_degree_ge_den_div_log2 {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    let r : ℚ := (a : ℚ) / (b : ℚ)
    let d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
    r.den = b ∧
      Irrational ((r : ℝ) ^ (r : ℝ)) ∧
      2 ≤ d ∧
      (b : ℝ) / Real.logb 2 (b : ℝ) ≤ (d : ℝ) := by
  intro r d
  have hb_pos : 0 < b := by omega
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hcross_Z : r.num * (b : ℤ) = (a : ℤ) * (r.den : ℤ) := by
    have hQ : (r.num : ℚ) / (r.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den r]
    have hmulQ : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_ne_zero) (Nat.cast_ne_zero.mpr hb_pos.ne')).mp hQ
    exact_mod_cast hmulQ
  have hcross_N : r.num.toNat * b = a * r.den := by
    have hnum_eq : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
    have hZ : ((r.num.toNat * b : ℕ) : ℤ) = ((a * r.den : ℕ) : ℤ) := by
      push_cast
      rw [hnum_eq]
      exact hcross_Z
    exact Int.ofNat.inj hZ
  have hcop_r : Nat.Coprime r.num.toNat r.den := by
    have habs : r.num.natAbs = r.num.toNat := by omega
    rw [← habs]
    exact r.reduced
  have hdvd1 : r.den ∣ b := hcop_r.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hdvd2 : b ∣ r.den := hcop.symm.dvd_of_dvd_mul_left ⟨r.num.toNat, by linarith⟩
  have hr_den : r.den = b := Nat.dvd_antisymm hdvd1 hdvd2
  have hnonint : ¬ ∃ m : ℤ, r = (m : ℚ) :=
    (rat_den_ne_one_iff_not_int r).mp (by omega)
  have hirr : Irrational ((r : ℝ) ^ (r : ℝ)) :=
    PiTower.GelfondSchneiderCorollaries.t1_1a r hr_pos hnonint
  have hdeg := rat_rpow_self_degree_ge_den_div_log2 hr_pos (by omega)
  dsimp only at hdeg
  rw [hr_den] at hdeg
  exact ⟨hr_den, hirr, hdeg.1, hdeg.2.2⟩

/-- **Unified Height `2 → 3` Effective-Measure Cliff (`s_2` vs `u_2`):**
1. At height 2 (`s_2 = superRoot 2 2`), every rational `a / b > 1` satisfies an unconditional
   explicit elementary lower bound via `|(a : ℤ)^a - 2^b * b^a| ≥ 1`, and rational approximation
   is MVT-equivalent to the *rational-coefficient* 2-log form `|a * log(a/b) - b * log 2| / b`.
2. At height 3 (`u_2 = superRoot 3 2`), `u_2` is unconditionally irrational and `^3 r` is
   transcendental for every non-integer `r > 1`, while rational approximation `|u_2 - a/b|` is
   MVT-equivalent on `[1, 2]` to `|(r^r) * log r - log 2|` whose coefficient `r^r` is algebraic
   irrational of unbounded degree `d ≥ max 2 (b / log₂ b)`. -/
theorem height2_vs_height3_effective_measure_cliff :
    (∀ a b : ℕ, 1 ≤ b → b < a →
      1 / (3 * (b : ℝ) * max ((a : ℝ) ^ a) ((2 : ℝ) ^ b * (b : ℝ) ^ a)) ≤
        |superRoot 2 2 - (a : ℝ) / (b : ℝ)|) ∧
    (Irrational (superRoot 3 2) ∧
      (∀ r : ℚ, 1 < r → 2 ≤ r.den → Transcendental ℚ (PiTower.tetration (r : ℝ) 3)) ∧
      (∀ r : ℝ, 1 ≤ r → r ≤ 2 →
        |superRoot 3 2 - r| ≤ |r ^ r * Real.log r - Real.log (2 : ℝ)| ∧
          |r ^ r * Real.log r - Real.log (2 : ℝ)| ≤
            4 * ((Real.log 2) ^ 2 + Real.log 2 + 1) * |superRoot 3 2 - r|) ∧
      (∀ a b : ℕ, 1 ≤ a → 2 ≤ b → Nat.Coprime a b →
        let r : ℚ := (a : ℚ) / (b : ℚ)
        let d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
        Irrational ((r : ℝ) ^ (r : ℝ)) ∧ 2 ≤ d ∧ (b : ℝ) / Real.logb 2 (b : ℝ) ≤ (d : ℝ))) :=
  ⟨fun _ _ hb hab => (height2_elementary_approx_lower_bound_two hb hab).2,
   irrational_superRoot_three_two,
   fun _ hr1 hden => height3_tetration_transcendental_of_rat_den_ge_two hr1 hden,
   fun _ hr1 hr2 => height3_approx_iff_alg_coeff_log_form_two hr1 hr2,
   fun _ _ ha hb hcop =>
     let h := coprime_rat_rpow_self_degree_ge_den_div_log2 ha hb hcop
     ⟨h.2.1, h.2.2.1, h.2.2.2⟩⟩


/-! ## Part 3: Quadrillion-Scale Kernel-Certified Farey Denominator Bounds (`≥ 10^{15}`) for `s_2` & `u_2` -/

/-! ### 3.1 Height-2 `s_2 = superRoot 2 2` (`≥ 1,517,129,109,934,666 > 10^{15}`) -/

private theorem tetration_two_s2_lo_lt_two :
    PiTower.tetration (2056041599595603 / 1318304563769929 : ℝ) 2 < 2 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl2_40 : (6931471805599453094172321214581765680755 / 10 ^ 40 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) hl2.1
  have hr := PiTower.log_ratio_bounds
    (a := (40659025773252891357421875 : ℝ)) (b := 40657803967979422199578624)
    (by norm_num) (by norm_num) 3
  have hr_hi :
      Real.log (40659025773252891357421875 / 40657803967979422199578624 : ℝ) ≤
        (30050489608341834694630142878493740163921 / 10 ^ 45 : ℝ) :=
    hr.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_eq : Real.log (2056041599595603 / 1318304563769929 : ℝ) =
      18 * Real.log 2 - 4 * Real.log 3 - 12 * Real.log 5 + 6 * Real.log 7 +
        Real.log (40659025773252891357421875 / 40657803967979422199578624 : ℝ) := by
    have hsplit : (2056041599595603 / 1318304563769929 : ℝ) =
        (((2 : ℝ) ^ 18 * (7 : ℝ) ^ 6) / ((3 : ℝ) ^ 4 * (5 : ℝ) ^ 12)) *
          (40659025773252891357421875 / 40657803967979422199578624 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_hi : Real.log (2056041599595603 / 1318304563769929 : ℝ) ≤
      (4444360910188604811868963306447806040245 / 10 ^ 40 : ℝ) := by
    rw [hlog_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.2, hr_hi]
  have hmul : (2056041599595603 / 1318304563769929 : ℝ) *
      Real.log (2056041599595603 / 1318304563769929 : ℝ) < Real.log 2 := by
    have hm : (2056041599595603 / 1318304563769929 : ℝ) *
        Real.log (2056041599595603 / 1318304563769929 : ℝ) ≤
        (2056041599595603 / 1318304563769929 : ℝ) *
          (4444360910188604811868963306447806040245 / 10 ^ 40 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_hi (by norm_num)
    have hn : (2056041599595603 / 1318304563769929 : ℝ) *
        (4444360910188604811868963306447806040245 / 10 ^ 40 : ℝ) <
        (6931471805599453094172321214581765680755 / 10 ^ 40 : ℝ) := by norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hl2_40)
  rw [PiTower.tetration_two, Real.rpow_def_of_pos (by norm_num), mul_comm]
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log (by norm_num))

private theorem two_lt_tetration_two_s2_hi :
    (2 : ℝ) < PiTower.tetration (310088843784628 / 198824546164737 : ℝ) 2 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl2_40 : Real.log 2 ≤ (6931471805599453094172321214581765680756 / 10 ^ 40 : ℝ) :=
    hl2.2.trans (by norm_num)
  have hr := PiTower.log_ratio_bounds
    (a := (511010667857968505859375 : ℝ)) (b := 510995311967931450720256)
    (by norm_num) (by norm_num) 3
  have hr_lo :
      (30050489608341834694630145324382564791968 / 10 ^ 45 : ℝ) ≤
        Real.log (511010667857968505859375 / 510995311967931450720256 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr.1
  have hlog_eq : Real.log (310088843784628 / 198824546164737 : ℝ) =
      18 * Real.log 2 - 4 * Real.log 3 - 12 * Real.log 5 + 6 * Real.log 7 +
        Real.log (511010667857968505859375 / 510995311967931450720256 : ℝ) := by
    have hsplit : (310088843784628 / 198824546164737 : ℝ) =
        (((2 : ℝ) ^ 18 * (7 : ℝ) ^ 6) / ((3 : ℝ) ^ 4 * (5 : ℝ) ^ 12)) *
          (511010667857968505859375 / 510995311967931450720256 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_lo : (4444360910188604811868963306472264928491 / 10 ^ 40 : ℝ) ≤
      Real.log (310088843784628 / 198824546164737 : ℝ) := by
    rw [hlog_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.1, hr_lo]
  have hmul : Real.log 2 < (310088843784628 / 198824546164737 : ℝ) *
      Real.log (310088843784628 / 198824546164737 : ℝ) := by
    have hm : (310088843784628 / 198824546164737 : ℝ) *
        (4444360910188604811868963306472264928491 / 10 ^ 40 : ℝ) ≤
        (310088843784628 / 198824546164737 : ℝ) *
          Real.log (310088843784628 / 198824546164737 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lo (by norm_num)
    have hn : (6931471805599453094172321214581765680756 / 10 ^ 40 : ℝ) <
        (310088843784628 / 198824546164737 : ℝ) *
          (4444360910188604811868963306472264928491 / 10 ^ 40 : ℝ) := by norm_num
    exact lt_of_le_of_lt hl2_40 (lt_of_lt_of_le hn hm)
  rw [PiTower.tetration_two, Real.rpow_def_of_pos (by norm_num), mul_comm]
  exact (Real.exp_log (by norm_num)).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

/-- **Certified Farey-Convergent Bracket (`k = 31, 32`, `det = 1`) for `s_2 = superRoot 2 2`:**
`2056041599595603 / 1318304563769929 < superRoot 2 2 < 310088843784628 / 198824546164737`,
with `q₁ + q₂ = 1,517,129,109,934,666 > 10^{15}`. -/
theorem superRoot2_two_farey_bracket_quadrillion :
    (2056041599595603 : ℝ) / 1318304563769929 < superRoot 2 2 ∧
      superRoot 2 2 < (310088843784628 : ℝ) / 198824546164737 :=
  ⟨(lt_superRoot_iff (by decide) (by decide) (by norm_num)).mpr tetration_two_s2_lo_lt_two,
   (superRoot_lt_iff (by decide) (by decide) (by norm_num)).mpr two_lt_tetration_two_s2_hi⟩

/-- Every rational equal to `s_2 = superRoot 2 2` satisfies `1,517,129,109,934,666 ≤ r.den`. -/
theorem superRoot2_two_rat_den_ge_1517129109934666 :
    ∀ r : ℚ, (r : ℝ) = superRoot 2 2 → 1517129109934666 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := superRoot2_two_farey_bracket_quadrillion
  exact farey_bracket_den_ge
    (p₁ := 2056041599595603) (q₁ := 1318304563769929)
    (p₂ := 310088843784628) (q₂ := 198824546164737)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi r hr

/-- Every rational equal to `s_2 = superRoot 2 2` satisfies `10^{15} ≤ r.den`. -/
theorem superRoot2_two_rat_den_ge_quadrillion :
    ∀ r : ℚ, (r : ℝ) = superRoot 2 2 → 1000000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000000 ≤ 1517129109934666).trans
    (superRoot2_two_rat_den_ge_1517129109934666 r hr)

/-! ### 3.2 Height-3 `u_2 = superRoot 3 2` (`≥ 1,332,269,991,024,248 > 10^{15}`) via `exp_taylor_interval_halved` -/

private theorem tetration_three_u2_lo_lt_two :
    PiTower.tetration (1878420639352567 / 1272052930901601 : ℝ) 3 < 2 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl2_40 : (6931471805599453094172321214581765680755 / 10 ^ 40 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) hl2.1
  have hr := PiTower.log_ratio_bounds
    (a := (135838855462978583349609375 : ℝ)) (b := 135835478483931023901230848)
    (by norm_num) (by norm_num) 3
  have hr_lo :
      (24860493802799214109816650050144900441674 / 10 ^ 45 : ℝ) ≤
        Real.log (135838855462978583349609375 / 135835478483931023901230848 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr.1
  have hlog_eq : Real.log (1878420639352567 / 1272052930901601 : ℝ) =
      7 * Real.log 3 + 11 * Real.log 5 - 8 * Real.log 2 - 10 * Real.log 7 -
        Real.log (135838855462978583349609375 / 135835478483931023901230848 : ℝ) := by
    have hsplit : (1878420639352567 / 1272052930901601 : ℝ) =
        (((3 : ℝ) ^ 7 * (5 : ℝ) ^ 11) / ((2 : ℝ) ^ 8 * (7 : ℝ) ^ 10)) /
          (135838855462978583349609375 / 135835478483931023901230848 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_hi : Real.log (1878420639352567 / 1272052930901601 : ℝ) ≤
      (3897992619253736347695751011984839814388 / 10 ^ 40 : ℝ) := by
    rw [hlog_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.1, hr_lo]
  have harg_hi : (1878420639352567 / 1272052930901601 : ℝ) *
      Real.log (1878420639352567 / 1272052930901601 : ℝ) ≤
      (5756104647988571505776467020311757 / 10 ^ 34 : ℝ) := by
    have hm : (1878420639352567 / 1272052930901601 : ℝ) *
        Real.log (1878420639352567 / 1272052930901601 : ℝ) ≤
        (1878420639352567 / 1272052930901601 : ℝ) *
          (3897992619253736347695751011984839814388 / 10 ^ 40 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_hi (by norm_num)
    exact hm.trans (by norm_num)
  have hexp_hi : Real.exp (5756104647988571505776467020311757 / 10 ^ 34 : ℝ) ≤
      (1778215733750278588835728505755246 / 10 ^ 33 : ℝ) :=
    (exp_taylor_interval_halved
      (x := (5756104647988571505776467020311757 / 10 ^ 34 : ℝ)) (k := 6) (n := 12)
      (lo₀ := 0) (hi₀ := (100903448027940846037088171691605953 / 10 ^ 35 : ℝ))
      (lo := 0) (hi := (1778215733750278588835728505755246 / 10 ^ 33 : ℝ))
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num) (by norm_num)).2
  have hyy_hi : (1878420639352567 / 1272052930901601 : ℝ) ^
      (1878420639352567 / 1272052930901601 : ℝ) ≤
      (1778215733750278588835728505755246 / 10 ^ 33 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact (Real.exp_le_exp.mpr harg_hi).trans hexp_hi
  have hmul : ((1878420639352567 / 1272052930901601 : ℝ) ^
      (1878420639352567 / 1272052930901601 : ℝ)) *
      Real.log (1878420639352567 / 1272052930901601 : ℝ) < Real.log 2 := by
    have hm : ((1878420639352567 / 1272052930901601 : ℝ) ^
          (1878420639352567 / 1272052930901601 : ℝ)) *
        Real.log (1878420639352567 / 1272052930901601 : ℝ) ≤
        (1778215733750278588835728505755246 / 10 ^ 33 : ℝ) *
          (3897992619253736347695751011984839814388 / 10 ^ 40 : ℝ) :=
      mul_le_mul hyy_hi hlog_hi (Real.log_nonneg (by norm_num)) (by norm_num)
    have hn : (1778215733750278588835728505755246 / 10 ^ 33 : ℝ) *
        (3897992619253736347695751011984839814388 / 10 ^ 40 : ℝ) <
        (6931471805599453094172321214581765680755 / 10 ^ 40 : ℝ) := by norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hl2_40)
  rw [PiTower.tetration_three, Real.rpow_def_of_pos (by norm_num), mul_comm]
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log (by norm_num))

private theorem two_lt_tetration_three_u2_hi :
    (2 : ℝ) < PiTower.tetration (88921589524850 / 60217060122647 : ℝ) 3 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl2_40 : Real.log 2 ≤ (6931471805599453094172321214581765680756 / 10 ^ 40 : ℝ) :=
    hl2.2.trans (by norm_num)
  have hr := PiTower.log_ratio_bounds
    (a := (257216231422322244140625 : ℝ)) (b := 257209836979279825281536)
    (by norm_num) (by norm_num) 3
  have hr_hi :
      Real.log (257216231422322244140625 / 257209836979279825281536 : ℝ) ≤
        (24860493802799214109816641209517343039277 / 10 ^ 45 : ℝ) :=
    hr.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_eq : Real.log (88921589524850 / 60217060122647 : ℝ) =
      7 * Real.log 3 + 11 * Real.log 5 - 8 * Real.log 2 - 10 * Real.log 7 -
        Real.log (257216231422322244140625 / 257209836979279825281536 : ℝ) := by
    have hsplit : (88921589524850 / 60217060122647 : ℝ) =
        (((3 : ℝ) ^ 7 * (5 : ℝ) ^ 11) / ((2 : ℝ) ^ 8 * (7 : ℝ) ^ 10)) /
          (257216231422322244140625 / 257209836979279825281536 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_lo : (3897992619253736347695751012073246089961 / 10 ^ 40 : ℝ) ≤
      Real.log (88921589524850 / 60217060122647 : ℝ) := by
    rw [hlog_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.2, hr_hi]
  have harg_lo : (5756104647988571505776467020493192 / 10 ^ 34 : ℝ) ≤
      (88921589524850 / 60217060122647 : ℝ) *
        Real.log (88921589524850 / 60217060122647 : ℝ) := by
    have hm : (88921589524850 / 60217060122647 : ℝ) *
        (3897992619253736347695751012073246089961 / 10 ^ 40 : ℝ) ≤
        (88921589524850 / 60217060122647 : ℝ) *
          Real.log (88921589524850 / 60217060122647 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lo (by norm_num)
    exact (by norm_num : (5756104647988571505776467020493192 / 10 ^ 34 : ℝ) ≤
      (88921589524850 / 60217060122647 : ℝ) *
        (3897992619253736347695751012073246089961 / 10 ^ 40 : ℝ)).trans hm
  have hexp_lo : (1778215733750278588835728505787365 / 10 ^ 33 : ℝ) ≤
      Real.exp (5756104647988571505776467020493192 / 10 ^ 34 : ℝ) :=
    (exp_taylor_interval_halved
      (x := (5756104647988571505776467020493192 / 10 ^ 34 : ℝ)) (k := 6) (n := 12)
      (lo₀ := (100903448027940846037088171691634431 / 10 ^ 35 : ℝ)) (hi₀ := 2)
      (lo := (1778215733750278588835728505787365 / 10 ^ 33 : ℝ)) (hi := (2 : ℝ) ^ 64)
      (by norm_num) (by decide) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) (by norm_num) (by norm_num)).1
  have hyy_lo : (1778215733750278588835728505787365 / 10 ^ 33 : ℝ) ≤
      (88921589524850 / 60217060122647 : ℝ) ^
        (88921589524850 / 60217060122647 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    exact hexp_lo.trans (Real.exp_le_exp.mpr harg_lo)
  have hmul : Real.log 2 < ((88921589524850 / 60217060122647 : ℝ) ^
      (88921589524850 / 60217060122647 : ℝ)) *
      Real.log (88921589524850 / 60217060122647 : ℝ) := by
    have hm : (1778215733750278588835728505787365 / 10 ^ 33 : ℝ) *
        (3897992619253736347695751012073246089961 / 10 ^ 40 : ℝ) ≤
        ((88921589524850 / 60217060122647 : ℝ) ^
          (88921589524850 / 60217060122647 : ℝ)) *
          Real.log (88921589524850 / 60217060122647 : ℝ) :=
      mul_le_mul hyy_lo hlog_lo (by norm_num) (by positivity)
    have hn : (6931471805599453094172321214581765680756 / 10 ^ 40 : ℝ) <
        (1778215733750278588835728505787365 / 10 ^ 33 : ℝ) *
          (3897992619253736347695751012073246089961 / 10 ^ 40 : ℝ) := by norm_num
    exact lt_of_le_of_lt hl2_40 (lt_of_lt_of_le hn hm)
  rw [PiTower.tetration_three, Real.rpow_def_of_pos (by norm_num), mul_comm]
  exact (Real.exp_log (by norm_num)).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

/-- **Certified Farey-Convergent Bracket (`k = 19, 20`, `det = 1`) for `u_2 = superRoot 3 2`:**
`1878420639352567 / 1272052930901601 < superRoot 3 2 < 88921589524850 / 60217060122647`,
with `q₁ + q₂ = 1,332,269,991,024,248 > 10^{15}`. -/
theorem superRoot3_two_farey_bracket_quadrillion :
    (1878420639352567 : ℝ) / 1272052930901601 < superRoot 3 2 ∧
      superRoot 3 2 < (88921589524850 : ℝ) / 60217060122647 :=
  ⟨(lt_superRoot_iff (by decide) (by decide) (by norm_num)).mpr tetration_three_u2_lo_lt_two,
   (superRoot_lt_iff (by decide) (by decide) (by norm_num)).mpr two_lt_tetration_three_u2_hi⟩

/-- Every rational equal to `u_2 = superRoot 3 2` satisfies `1,332,269,991,024,248 ≤ r.den`. -/
theorem superRoot3_two_rat_den_ge_1332269991024248 :
    ∀ r : ℚ, (r : ℝ) = superRoot 3 2 → 1332269991024248 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := superRoot3_two_farey_bracket_quadrillion
  exact farey_bracket_den_ge
    (p₁ := 1878420639352567) (q₁ := 1272052930901601)
    (p₂ := 88921589524850) (q₂ := 60217060122647)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi r hr

/-- Every rational equal to `u_2 = superRoot 3 2` satisfies `10^{15} ≤ r.den`. -/
theorem superRoot3_two_rat_den_ge_quadrillion :
    ∀ r : ℚ, (r : ℝ) = superRoot 3 2 → 1000000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000000 ≤ 1332269991024248).trans
    (superRoot3_two_rat_den_ge_1332269991024248 r hr)

/-! ### 3.3 Mandatory O3 Sharpness & Hypothesis-Necessity Controls -/

/-- **O3 Sharpness Control 1 (Mediant Attainment for `s_2`):**
The Farey mediant `2366130443380231 / 1517129109934666` lies strictly inside the `s_2` bracket
and attains exact reduced denominator `r.den = 1,517,129,109,934,666`. -/
theorem o3_superRoot2_two_mediant_sharp :
    let r : ℚ := 2366130443380231 / 1517129109934666
    (2056041599595603 : ℝ) / 1318304563769929 < (r : ℝ) ∧
      (r : ℝ) < (310088843784628 : ℝ) / 198824546164737 ∧
      r.den = 1517129109934666 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 2056041599595603) (q₁ := 1318304563769929)
    (p₂ := 310088843784628) (q₂ := 198824546164737)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · have hR : (((2056041599595603 : ℚ) / 1318304563769929 : ℚ) : ℝ) <
        ((2366130443380231 / 1517129109934666 : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h.1)
    simpa using hR
  · have hR : ((2366130443380231 / 1517129109934666 : ℚ) : ℝ) <
        (((310088843784628 : ℚ) / 198824546164737 : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h.2.1)
    simpa using hR
  · simpa using h.2.2

/-- **O3 Sharpness Control 2 (Mediant Attainment for `u_2`):**
The Farey mediant `1967342228877417 / 1332269991024248` lies strictly inside the `u_2` bracket
and attains exact reduced denominator `r.den = 1,332,269,991,024,248`. -/
theorem o3_superRoot3_two_mediant_sharp :
    let r : ℚ := 1967342228877417 / 1332269991024248
    (1878420639352567 : ℝ) / 1272052930901601 < (r : ℝ) ∧
      (r : ℝ) < (88921589524850 : ℝ) / 60217060122647 ∧
      r.den = 1332269991024248 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 1878420639352567) (q₁ := 1272052930901601)
    (p₂ := 88921589524850) (q₂ := 60217060122647)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · have hR : (((1878420639352567 : ℚ) / 1272052930901601 : ℚ) : ℝ) <
        ((1967342228877417 / 1332269991024248 : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h.1)
    simpa using hR
  · have hR : ((1967342228877417 / 1332269991024248 : ℚ) : ℝ) <
        (((88921589524850 : ℚ) / 60217060122647 : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h.2.1)
    simpa using hR
  · simpa using h.2.2

/-- **O3 Hypothesis-Necessity Controls (`N = 4` at height 2, `N = 16` at height 3):**
`superRoot 2 4 = 2` and `superRoot 3 16 = 2` fail irrationality, transcendence, and `r.den ≥ 10^{15}`
precisely when the `¬ ∃ k ≥ 2, ^h k = N` hypothesis is violated. -/
theorem o3_superRoot2_four_and_superRoot3_sixteen_controls :
    (superRoot 2 4 = 2 ∧ ¬ Irrational (superRoot 2 4) ∧
      ¬ Transcendental ℚ (superRoot 2 4) ∧ (2 : ℚ).den = 1) ∧
    (superRoot 3 16 = 2 ∧ ¬ Irrational (superRoot 3 16) ∧
      ¬ Transcendental ℚ (superRoot 3 16) ∧ (2 : ℚ).den = 1) := by
  have h24 := o3_superRoot_two_four_eq_two
  have h316 := o3_superRoot_three_sixteen_eq_two
  have htr24 : ¬ Transcendental ℚ (superRoot 2 4) := by
    rw [superRoot_two_eq_superRoot2 (by decide)]
    exact o3_superRoot2_four_eq_two.2.1
  have htr316 : ¬ Transcendental ℚ (superRoot 3 16) := by
    rw [h316.1]
    intro htr
    exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))
  exact ⟨⟨h24.1, h24.2, htr24, rfl⟩, ⟨h316.1, h316.2, htr316, rfl⟩⟩

end PiTower.Staging.W10B2S2U2EffectiveBounds
