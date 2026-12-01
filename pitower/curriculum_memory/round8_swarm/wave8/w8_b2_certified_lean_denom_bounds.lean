/-
Copyright (c) 2026 PiTower Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotFareySuperRootAndRationalExclusion
import PiTower.Verified.MoonshotTrillionDenomAndSuperExpRationals

/-!
# Round 8 Wave 8: Certified Farey-Neighbor Denominator Exclusion Engine & Million/Billion-Scale Bounds

This module builds a generic **Farey-Neighbor Denominator Exclusion Engine** (`farey_bracket_den_ge`,
`farey_gap_den_ge`, `farey_bracket_den_ge_of_unimodular`) and certifies unconditional Lean-kernel
denominator lower bounds (`≥ 10^6` and up to `2.4 × 10^{12}`) for:
1. `Real.pi ^ Real.pi` (`≥ 556,647,443,348`, hence `≥ 10^6`),
2. `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)` (`≥ 519,851,026,751`, hence `≥ 10^6`),
3. `(2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2))` (`≥ 2,793,425`, hence `≥ 10^6`),
4. `s_2 = superRoot2 2` (`≥ 1,658,920`, hence `≥ 10^6`),
5. `t_2 = superRoot4 2` (`≥ 2,406,306,770,200`, hence `≥ 10^6`),

together with the universal O3 mediant sharpness theorem `o3_farey_mediant_sharp`.
-/

namespace PiTower.Staging.W8B2CertifiedDenomBounds

open Finset PiTower.MoonshotSuperRootDichotomyAndBounds
  PiTower.MoonshotFareySuperRootAndRationalExclusion
  PiTower.MoonshotTrillionDenomAndSuperExpRationals

/-! ## Section 1: Generic Farey-Neighbor & Generalized Mediant Denominator Lower-Bound Engine -/

/-- **Generalized Mediant / Non-Unimodular Farey Denominator Exclusion:**
If `0 < q₁`, `0 < q₂`, `0 < D`, `p₂ * q₁ - p₁ * q₂ = D`, and `p₁ / q₁ < x < p₂ / q₂`, then every
rational `r : ℚ` with `(r : ℝ) = x` satisfies `q₁ + q₂ ≤ D * r.den`. -/
theorem farey_gap_den_ge {p₁ p₂ : ℤ} {q₁ q₂ D : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (_hD : 0 < D)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = (D : ℤ))
    {x : ℝ} (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x) (hhi : x < (p₂ : ℝ) / (q₂ : ℝ)) :
    ∀ r : ℚ, (r : ℝ) = x → q₁ + q₂ ≤ D * r.den := by
  intro r hr
  have hloQ : (p₁ : ℚ) / (q₁ : ℚ) < r := by exact_mod_cast (hr ▸ hlo)
  have hhiQ : r < (p₂ : ℚ) / (q₂ : ℚ) := by exact_mod_cast (hr ▸ hhi)
  have hq₁Q : (0 : ℚ) < (q₁ : ℚ) := Nat.cast_pos.mpr hq₁
  have hq₂Q : (0 : ℚ) < (q₂ : ℚ) := Nat.cast_pos.mpr hq₂
  have hdQ : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hloQ hhiQ
  have h1Z : p₁ * (r.den : ℤ) < r.num * (q₁ : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hq₁Q hdQ).mp hloQ
  have h2Z : r.num * (q₂ : ℤ) < p₂ * (r.den : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hdQ hq₂Q).mp hhiQ
  have ha : (1 : ℤ) ≤ r.num * (q₁ : ℤ) - p₁ * (r.den : ℤ) := by omega
  have hb : (1 : ℤ) ≤ p₂ * (r.den : ℤ) - r.num * (q₂ : ℤ) := by omega
  have hq₁Z : (0 : ℤ) ≤ (q₁ : ℤ) := Int.natCast_nonneg q₁
  have hq₂Z : (0 : ℤ) ≤ (q₂ : ℤ) := Int.natCast_nonneg q₂
  have hsum : (q₂ : ℤ) + (q₁ : ℤ) ≤
      (r.num * (q₁ : ℤ) - p₁ * (r.den : ℤ)) * (q₂ : ℤ) +
        (p₂ * (r.den : ℤ) - r.num * (q₂ : ℤ)) * (q₁ : ℤ) := by
    nlinarith
  have halg : (r.num * (q₁ : ℤ) - p₁ * (r.den : ℤ)) * (q₂ : ℤ) +
      (p₂ * (r.den : ℤ) - r.num * (q₂ : ℤ)) * (q₁ : ℤ) =
      (p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ)) * (r.den : ℤ) := by
    ring
  rw [halg, hdet] at hsum
  exact_mod_cast (show (q₁ : ℤ) + (q₂ : ℤ) ≤ (D : ℤ) * (r.den : ℤ) by linarith)

/-- **Farey-Neighbor Denominator Exclusion:**
For unimodular Farey neighbors `p₂ * q₁ - p₁ * q₂ = 1` (`0 < q₁, q₂`) enclosing `x`, every
rational `r : ℚ` equal to `x` has `q₁ + q₂ ≤ r.den`. -/
theorem farey_bracket_den_ge {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1)
    {x : ℝ} (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x) (hhi : x < (p₂ : ℝ) / (q₂ : ℝ)) :
    ∀ r : ℚ, (r : ℝ) = x → q₁ + q₂ ≤ r.den := by
  intro r hr
  simpa using farey_gap_den_ge hq₁ hq₂ one_pos (by simpa using hdet) hlo hhi r hr

/-- Cutoff specialization of `farey_bracket_den_ge` for `N ≤ q₁ + q₂`. -/
theorem farey_bracket_den_ge_of_cutoff {p₁ p₂ : ℤ} {q₁ q₂ N : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1)
    (hN : N ≤ q₁ + q₂)
    {x : ℝ} (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x) (hhi : x < (p₂ : ℝ) / (q₂ : ℝ)) :
    ∀ r : ℚ, (r : ℝ) = x → N ≤ r.den :=
  fun r hr => hN.trans (farey_bracket_den_ge hq₁ hq₂ hdet hlo hhi r hr)

/-- Left unimodular CF convergent step preserves determinant `1`. -/
theorem unimodular_step_left {p₁ p₂ : ℤ} {q₁ q₂ : ℕ} (a : ℕ)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1) :
    p₂ * ((q₁ + a * q₂ : ℕ) : ℤ) - (p₁ + (a : ℤ) * p₂) * (q₂ : ℤ) = 1 := by
  push_cast
  linarith

/-- Right unimodular CF convergent step preserves determinant `1`. -/
theorem unimodular_step_right {p₁ p₂ : ℤ} {q₁ q₂ : ℕ} (a : ℕ)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1) :
    ((a : ℤ) * p₁ + p₂) * (q₁ : ℤ) - p₁ * ((a * q₁ + q₂ : ℕ) : ℤ) = 1 := by
  push_cast
  linarith

/-- **Iterated CF Convergent Step Lemma (Left Step):**
From unimodular `(p₁, q₁), (p₂, q₂)` and partial quotient step `a : ℕ`, enclosing `x` in
`((p₁ + a * p₂) / (q₁ + a * q₂), p₂ / q₂)` gives `q₁ + (a + 1) * q₂ ≤ r.den`. -/
theorem farey_bracket_den_ge_of_unimodular {p₁ p₂ : ℤ} {q₁ q₂ a : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1)
    {x : ℝ}
    (hlo : ((p₁ + (a : ℤ) * p₂ : ℤ) : ℝ) / ((q₁ + a * q₂ : ℕ) : ℝ) < x)
    (hhi : x < (p₂ : ℝ) / (q₂ : ℝ)) :
    ∀ r : ℚ, (r : ℝ) = x → q₁ + (a + 1) * q₂ ≤ r.den := by
  intro r hr
  have hq_step : 0 < q₁ + a * q₂ := by omega
  have hden := farey_bracket_den_ge hq_step hq₂ (unimodular_step_left a hdet) hlo hhi r hr
  have hsum : q₁ + (a + 1) * q₂ = (q₁ + a * q₂) + q₂ := by ring
  omega

/-- **Iterated CF Convergent Step Lemma (Right Step):**
Symmetric right convergent step `(p₁ / q₁, (a * p₁ + p₂) / (a * q₁ + q₂))` giving
`(a + 1) * q₁ + q₂ ≤ r.den`. -/
theorem farey_bracket_den_ge_of_unimodular_right {p₁ p₂ : ℤ} {q₁ q₂ a : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1)
    {x : ℝ}
    (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x)
    (hhi : x < (((a : ℤ) * p₁ + p₂ : ℤ) : ℝ) / ((a * q₁ + q₂ : ℕ) : ℝ)) :
    ∀ r : ℚ, (r : ℝ) = x → (a + 1) * q₁ + q₂ ≤ r.den := by
  intro r hr
  have hq_step : 0 < a * q₁ + q₂ := by omega
  have hden := farey_bracket_den_ge hq₁ hq_step (unimodular_step_right a hdet) hlo hhi r hr
  have hsum : (a + 1) * q₁ + q₂ = q₁ + (a * q₁ + q₂) := by ring
  omega

/-! ## Section 2: Certified Enclosures & Million/Billion-Scale Denominator Lower Bounds -/

/-! ### 2.1 `π ^ π` (`≥ 556,647,443,348`, hence `≥ 10^6`) -/

/-- Certified Farey-convergent bracket for `Real.pi ^ Real.pi` (`det = 1`). -/
theorem pi_pow_pi_farey_bracket_d25 :
    (15197442793558 : ℝ) / 416800402315 < Real.pi ^ Real.pi ∧
      Real.pi ^ Real.pi < (5099125130741 : ℝ) / 139847041033 :=
  pi_rpow_pi_farey_bounds_d25

/-- Every rational equal to `Real.pi ^ Real.pi` satisfies `556,647,443,348 ≤ r.den`. -/
theorem pi_pow_pi_rat_den_ge_556647443348 :
    ∀ r : ℚ, (r : ℝ) = Real.pi ^ Real.pi → 556647443348 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := pi_pow_pi_farey_bracket_d25
  exact farey_bracket_den_ge_of_cutoff
    (p₁ := 15197442793558) (q₁ := 416800402315)
    (p₂ := 5099125130741) (q₂ := 139847041033)
    (N := 556647443348)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hlo) (by simpa using hhi) r hr

/-- Every rational equal to `Real.pi ^ Real.pi` satisfies `1,000,000 ≤ r.den`. -/
theorem pi_pow_pi_rat_den_ge_million :
    ∀ r : ℚ, (r : ℝ) = Real.pi ^ Real.pi → 1000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000 ≤ 556647443348).trans
    (pi_pow_pi_rat_den_ge_556647443348 r hr)

/-! ### 2.2 `2 ^ (2 ^ √2)` (`≥ 519,851,026,751`, hence `≥ 10^6`) -/

/-- Certified Farey-convergent bracket for `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)` (`det = 1`). -/
theorem two_pow_two_sqrt2_farey_bracket :
    (897069001471 : ℝ) / 141428690434 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < (2400297608162 : ℝ) / 378422336317 :=
  two_tower_sqrt2_farey_bounds_d23

/-- Every rational equal to `2 ^ (2 ^ √2)` satisfies `519,851,026,751 ≤ r.den`. -/
theorem two_pow_two_sqrt2_rat_den_ge_519851026751 :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) → 519851026751 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := two_pow_two_sqrt2_farey_bracket
  exact farey_bracket_den_ge_of_cutoff
    (p₁ := 897069001471) (q₁ := 141428690434)
    (p₂ := 2400297608162) (q₂ := 378422336317)
    (N := 519851026751)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hlo) (by simpa using hhi) r hr

/-- Every rational equal to `2 ^ (2 ^ √2)` satisfies `1,000,000 ≤ r.den`. -/
theorem two_pow_two_sqrt2_rat_den_ge :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) → 1000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000 ≤ 519851026751).trans
    (two_pow_two_sqrt2_rat_den_ge_519851026751 r hr)

/-! ### 2.3 `2 ^ (2 ^ (-√2))` (`≥ 2,793,425`, hence `≥ 10^6`) -/

private theorem lt_rpow_rpow_neg_of_log_chain {a mh b c : ℝ}
    (ha : 0 < a) (hmh : 0 < mh) (hb : 1 < b)
    (h1 : c * Real.log b < Real.log mh)
    (h2 : Real.log a < mh⁻¹ * Real.log b) :
    a < b ^ (b ^ (-c)) := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hmh_inv : mh⁻¹ < b ^ (-c) := by
    rw [Real.rpow_def_of_pos hbpos, mul_comm, neg_mul]
    have hexp : mh⁻¹ = Real.exp (-Real.log mh) := by
      rw [Real.exp_neg, Real.exp_log hmh]
    rw [hexp]
    exact Real.exp_lt_exp.mpr (neg_lt_neg h1)
  rw [Real.rpow_def_of_pos hbpos, mul_comm]
  have hmul : Real.log a < (b ^ (-c)) * Real.log b :=
    h2.trans (mul_lt_mul_of_pos_right hmh_inv hlogb)
  exact (Real.exp_log ha).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

private theorem rpow_rpow_neg_lt_of_log_chain {ml d b c : ℝ}
    (hml : 0 < ml) (hd : 0 < d) (hb : 1 < b)
    (h1 : Real.log ml < c * Real.log b)
    (h2 : ml⁻¹ * Real.log b < Real.log d) :
    b ^ (b ^ (-c)) < d := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlt_ml : b ^ (-c) < ml⁻¹ := by
    rw [Real.rpow_def_of_pos hbpos, mul_comm, neg_mul]
    have hexp : ml⁻¹ = Real.exp (-Real.log ml) := by
      rw [Real.exp_neg, Real.exp_log hml]
    rw [hexp]
    exact Real.exp_lt_exp.mpr (neg_lt_neg h1)
  rw [Real.rpow_def_of_pos hbpos, mul_comm]
  have hmul : (b ^ (-c)) * Real.log b < Real.log d :=
    (mul_lt_mul_of_pos_right hlt_ml hlogb).trans h2
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hd)

private theorem two_pow_two_neg_sqrt2_gt :
    (342803 : ℝ) / 264298 < (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d28
  set mh : ℝ := (((2 : ℝ) ^ 12 * (5 : ℝ) ^ 8) / ((3 : ℝ) ^ 6 * (7 : ℝ) ^ 7)) *
    (2387318513325 / 2387238652477 : ℝ)
  have hr_A := PiTower.log_ratio_bounds (a := (1943399712625 : ℝ)) (b := 1943248737312)
    (by norm_num) (by norm_num) 2
  have hr_A_b : (776892044755850851183 / 10 ^ 25 : ℝ) ≤
      Real.log (1943399712625 / 1943248737312 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_A.1
  have hlog_A_eq : Real.log ((342803 / 264298 : ℝ)) =
      -6 * Real.log 2 - 11 * Real.log 3 + 3 * Real.log 5 + 6 * Real.log 7 -
        Real.log (1943399712625 / 1943248737312 : ℝ) := by
    have hsplit : (342803 / 264298 : ℝ) =
        (((5 : ℝ) ^ 3 * (7 : ℝ) ^ 6) / ((2 : ℝ) ^ 6 * (3 : ℝ) ^ 11)) /
          (1943399712625 / 1943248737312 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_A_hi : Real.log ((342803 / 264298 : ℝ)) ≤
      (2600786837208269074981859 / 10 ^ 25 : ℝ) := by
    rw [hlog_A_eq]
    linarith only [hl2.1, hl3.1, hl5.2, hl7.2, hr_A_b]
  have hr_mh := PiTower.log_ratio_bounds (a := (2387318513325 : ℝ)) (b := 2387238652477)
    (by norm_num) (by norm_num) 3
  have hr_mh_b : (3345267225176600998231625 / 10 ^ 29 : ℝ) ≤
      Real.log (2387318513325 / 2387238652477 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_mh.1
  have hlog_mh_eq : Real.log mh =
      12 * Real.log 2 - 6 * Real.log 3 + 8 * Real.log 5 - 7 * Real.log 7 +
        Real.log (2387318513325 / 2387238652477 : ℝ) := by
    dsimp only [mh]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_mh_lo : (9802581434685471917139018139 / 10 ^ 28 : ℝ) ≤ Real.log mh := by
    rw [hlog_mh_eq]
    linarith only [hl2.1, hl3.2, hl5.1, hl7.2, hr_mh_b]
  have h1 : Real.sqrt 2 * Real.log 2 < Real.log mh := by
    have hm : Real.sqrt 2 * Real.log 2 <
        (14142135623730950488016887243 / 10 ^ 28 : ℝ) *
          (6931471805599453094172321215 / 10 ^ 28 : ℝ) :=
      mul_lt_mul hs2.2 hl2s.2 (Real.log_pos (by norm_num)) (by norm_num)
    have hn : (14142135623730950488016887243 / 10 ^ 28 : ℝ) *
        (6931471805599453094172321215 / 10 ^ 28 : ℝ) ≤
        (9802581434685471917139018139 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hn) hlog_mh_lo
  have h2 : Real.log ((342803 / 264298 : ℝ)) < mh⁻¹ * Real.log 2 := by
    have hm : mh⁻¹ * (6931471805599453094172321214 / 10 ^ 28 : ℝ) ≤ mh⁻¹ * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2s.1 (by positivity)
    have hn : (2600786837208269074981859 / 10 ^ 25 : ℝ) <
        mh⁻¹ * (6931471805599453094172321214 / 10 ^ 28 : ℝ) := by
      norm_num [mh]
    exact lt_of_le_of_lt hlog_A_hi (lt_of_lt_of_le hn hm)
  exact lt_rpow_rpow_neg_of_log_chain
    (a := 342803 / 264298) (mh := mh) (b := 2) (c := Real.sqrt 2)
    (by norm_num) (by positivity) (by norm_num) h1 h2

private theorem two_pow_two_neg_sqrt2_lt :
    (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) < (3280359 : ℝ) / 2529127 := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d28
  set ml : ℝ := (((2 : ℝ) ^ 12 * (5 : ℝ) ^ 8) / ((3 : ℝ) ^ 6 * (7 : ℝ) ^ 7)) *
    (2356900882947 / 2356822039633 : ℝ)
  have hr_B := PiTower.log_ratio_bounds (a := (37193657802875 : ℝ)) (b := 37190768369472)
    (by norm_num) (by norm_num) 2
  have hr_B_b : Real.log (37193657802875 / 37190768369472 : ℝ) ≤
      (776892033221723346943 / 10 ^ 25 : ℝ) :=
    hr_B.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_B_eq : Real.log ((3280359 / 2529127 : ℝ)) =
      -6 * Real.log 2 - 11 * Real.log 3 + 3 * Real.log 5 + 6 * Real.log 7 -
        Real.log (37193657802875 / 37190768369472 : ℝ) := by
    have hsplit : (3280359 / 2529127 : ℝ) =
        (((5 : ℝ) ^ 3 * (7 : ℝ) ^ 6) / ((2 : ℝ) ^ 6 * (3 : ℝ) ^ 11)) /
          (37193657802875 / 37190768369472 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_B_lo : (2600786837219803202486098 / 10 ^ 25 : ℝ) ≤
      Real.log ((3280359 / 2529127 : ℝ)) := by
    rw [hlog_B_eq]
    linarith only [hl2.2, hl3.2, hl5.1, hl7.1, hr_B_b]
  have hr_ml := PiTower.log_ratio_bounds (a := (2356900882947 : ℝ)) (b := 2356822039633)
    (by norm_num) (by norm_num) 3
  have hr_ml_b : Real.log (2356900882947 / 2356822039633 : ℝ) ≤
      (3345267225176600998124987 / 10 ^ 29 : ℝ) :=
    hr_ml.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_ml_eq : Real.log ml =
      12 * Real.log 2 - 6 * Real.log 3 + 8 * Real.log 5 - 7 * Real.log 7 +
        Real.log (2356900882947 / 2356822039633 : ℝ) := by
    dsimp only [ml]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_ml_hi : Real.log ml ≤ (9802581434685471917139007476 / 10 ^ 28 : ℝ) := by
    rw [hlog_ml_eq]
    linarith only [hl2.2, hl3.1, hl5.2, hl7.1, hr_ml_b]
  have h1 : Real.log ml < Real.sqrt 2 * Real.log 2 := by
    have hm : (14142135623730950488016887242 / 10 ^ 28 : ℝ) *
        (6931471805599453094172321214 / 10 ^ 28 : ℝ) < Real.sqrt 2 * Real.log 2 :=
      mul_lt_mul hs2.1 hl2s.1 (by norm_num) (Real.sqrt_nonneg 2)
    have hn : (9802581434685471917139007476 / 10 ^ 28 : ℝ) ≤
        (14142135623730950488016887242 / 10 ^ 28 : ℝ) *
          (6931471805599453094172321214 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_le_of_lt (hlog_ml_hi.trans hn) hm
  have h2 : ml⁻¹ * Real.log 2 < Real.log ((3280359 / 2529127 : ℝ)) := by
    have hm : ml⁻¹ * Real.log 2 ≤ ml⁻¹ * (6931471805599453094172321215 / 10 ^ 28 : ℝ) :=
      mul_le_mul_of_nonneg_left hl2s.2 (by positivity)
    have hn : ml⁻¹ * (6931471805599453094172321215 / 10 ^ 28 : ℝ) <
        (2600786837219803202486098 / 10 ^ 25 : ℝ) := by
      norm_num [ml]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_B_lo)
  exact rpow_rpow_neg_lt_of_log_chain
    (ml := ml) (d := 3280359 / 2529127) (b := 2) (c := Real.sqrt 2)
    (by positivity) (by norm_num) (by norm_num) h1 h2

/-- **Certified Farey-Convergent Bracket (`k = 12, 13`) for `2 ^ (2 ^ (-√2))`:**
`342803 / 264298 < 2 ^ (2 ^ (-√2)) < 3280359 / 2529127` (`det = 1`). -/
theorem two_pow_two_neg_sqrt2_farey_bracket :
    (342803 : ℝ) / 264298 < (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) < (3280359 : ℝ) / 2529127 :=
  ⟨two_pow_two_neg_sqrt2_gt, two_pow_two_neg_sqrt2_lt⟩

/-- Every rational equal to `2 ^ (2 ^ (-√2))` satisfies `2,793,425 ≤ r.den`. -/
theorem two_pow_two_neg_sqrt2_rat_den_ge_2793425 :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) → 2793425 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := two_pow_two_neg_sqrt2_farey_bracket
  exact farey_bracket_den_ge_of_cutoff
    (p₁ := 342803) (q₁ := 264298) (p₂ := 3280359) (q₂ := 2529127) (N := 2793425)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hlo) (by simpa using hhi) r hr

/-- Every rational equal to `2 ^ (2 ^ (-√2))` satisfies `1,000,000 ≤ r.den`. -/
theorem two_pow_two_neg_sqrt2_rat_den_ge :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) → 1000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000 ≤ 2793425).trans
    (two_pow_two_neg_sqrt2_rat_den_ge_2793425 r hr)

/-! ### 2.4 `s_2 = superRoot2 2` (`≥ 1,658,920`, hence `≥ 10^6`) -/

/-- The unique real height-2 super-root `superRoot2 y > 1` satisfying `x ^ x = y` for `y > 1`
(and `1` for `y ≤ 1`). -/
noncomputable def superRoot2 (y : ℝ) : ℝ :=
  if h : 1 < y then
    Classical.choose (existsUnique_superRoot (h := 2) (by decide) h).exists
  else 1

/-- Specification of `superRoot2 y` for `y > 1`: `1 < superRoot2 y` and `(superRoot2 y) ^ (superRoot2 y) = y`. -/
theorem superRoot2_spec {y : ℝ} (hy : 1 < y) :
    1 < superRoot2 y ∧ (superRoot2 y) ^ (superRoot2 y) = y := by
  simp only [superRoot2, hy, ↓reduceDIte]
  have hspec := Classical.choose_spec (existsUnique_superRoot (h := 2) (by decide) hy).exists
  simpa [PiTower.tetration_two] using hspec

/-- Order characterization for `superRoot2 y`: for `a ≥ 1`, `a < superRoot2 y ↔ a ^ a < y`. -/
theorem lt_superRoot2_iff {y a : ℝ} (hy : 1 < y) (ha : 1 ≤ a) :
    a < superRoot2 y ↔ a ^ a < y := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hy
  have hmono := tetration_strictMonoOn_Ici_one 2 (by decide)
  constructor
  · intro h
    rw [← hseq, ← PiTower.tetration_two, ← PiTower.tetration_two]
    exact hmono ha hs1.le h
  · intro h
    by_contra hle
    push Not at hle
    have hge : y ≤ a ^ a := by
      rw [← hseq, ← PiTower.tetration_two, ← PiTower.tetration_two]
      exact hmono.monotoneOn hs1.le ha hle
    linarith

/-- Order characterization for `superRoot2 y`: for `a ≥ 1`, `superRoot2 y < a ↔ y < a ^ a`. -/
theorem superRoot2_lt_iff {y a : ℝ} (hy : 1 < y) (ha : 1 ≤ a) :
    superRoot2 y < a ↔ y < a ^ a := by
  obtain ⟨hs1, hseq⟩ := superRoot2_spec hy
  have hmono := tetration_strictMonoOn_Ici_one 2 (by decide)
  constructor
  · intro h
    rw [← hseq, ← PiTower.tetration_two, ← PiTower.tetration_two]
    exact hmono hs1.le ha h
  · intro h
    by_contra hle
    push Not at hle
    have hge : a ^ a ≤ y := by
      rw [← hseq, ← PiTower.tetration_two, ← PiTower.tetration_two]
      exact hmono.monotoneOn ha hs1.le hle
    linarith

private theorem rpow_self_lt_two_of_mul_log {a : ℝ} (ha : 0 < a) (h : a * Real.log a < Real.log 2) :
    a ^ a < 2 := by
  rw [Real.rpow_def_of_pos ha, mul_comm]
  exact (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log (by norm_num))

private theorem two_lt_rpow_self_of_mul_log {b : ℝ} (hb : 0 < b) (h : Real.log 2 < b * Real.log b) :
    2 < b ^ b := by
  rw [Real.rpow_def_of_pos hb, mul_comm]
  exact (Real.exp_log (by norm_num)).symm.trans_lt (Real.exp_lt_exp.mpr h)

private theorem rpow_self_48206_div_30909_lt_two :
    ((48206 : ℝ) / 30909) ^ ((48206 : ℝ) / 30909) < 2 := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hr := PiTower.log_ratio_bounds (a := (2025652224 : ℝ)) (b := 2025495605)
    (by norm_num) (by norm_num) 2
  have hr_b : (773208022461571718634 / 10 ^ 25 : ℝ) ≤
      Real.log (2025652224 / 2025495605 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr.1
  have hlog_eq : Real.log ((48206 / 30909 : ℝ)) =
      17 * Real.log 2 - Real.log 5 - 5 * Real.log 7 -
        Real.log (2025652224 / 2025495605 : ℝ) := by
    have hsplit : (48206 / 30909 : ℝ) =
        ((2 : ℝ) ^ 17 / (5 * (7 : ℝ) ^ 5)) / (2025652224 / 2025495605 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_hi : Real.log ((48206 / 30909 : ℝ)) ≤
      (4444360910061572027935597 / 10 ^ 25 : ℝ) := by
    rw [hlog_eq]
    linarith only [hl2.2, hl5.1, hl7.1, hr_b]
  have hmul : (48206 / 30909 : ℝ) * Real.log ((48206 / 30909 : ℝ)) < Real.log 2 := by
    have hm : (48206 / 30909 : ℝ) * Real.log ((48206 / 30909 : ℝ)) ≤
        (48206 / 30909 : ℝ) * (4444360910061572027935597 / 10 ^ 25 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_hi (by norm_num)
    have hn : (48206 / 30909 : ℝ) * (4444360910061572027935597 / 10 ^ 25 : ℝ) <
        (6931471805599453094172321214 / 10 ^ 28 : ℝ) := by norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hl2s.1)
  exact rpow_self_lt_two_of_mul_log (by norm_num) hmul

private theorem two_lt_rpow_self_2539063_div_1628011 :
    (2 : ℝ) < ((2539063 : ℝ) / 1628011) ^ ((2539063 : ℝ) / 1628011) := by
  have hl2 := log_two_bounds_d62
  have hl2s := log_two_bounds_d28
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hr := PiTower.log_ratio_bounds (a := (30483808256 : ℝ)) (b := 30481451315)
    (by norm_num) (by norm_num) 2
  have hr_b : Real.log (30483808256 / 30481451315 : ℝ) ≤
      (773207895040407563876 / 10 ^ 25 : ℝ) :=
    hr.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_eq : Real.log ((2539063 / 1628011 : ℝ)) =
      17 * Real.log 2 - Real.log 5 - 5 * Real.log 7 -
        Real.log (30483808256 / 30481451315 : ℝ) := by
    have hsplit : (2539063 / 1628011 : ℝ) =
        ((2 : ℝ) ^ 17 / (5 * (7 : ℝ) ^ 5)) / (30483808256 / 30481451315 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_lo : (4444360910188993192090354 / 10 ^ 25 : ℝ) ≤
      Real.log ((2539063 / 1628011 : ℝ)) := by
    rw [hlog_eq]
    linarith only [hl2.1, hl5.2, hl7.2, hr_b]
  have hmul : Real.log 2 < (2539063 / 1628011 : ℝ) * Real.log ((2539063 / 1628011 : ℝ)) := by
    have hm : (2539063 / 1628011 : ℝ) * (4444360910188993192090354 / 10 ^ 25 : ℝ) ≤
        (2539063 / 1628011 : ℝ) * Real.log ((2539063 / 1628011 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_lo (by norm_num)
    have hn : (6931471805599453094172321215 / 10 ^ 28 : ℝ) <
        (2539063 / 1628011 : ℝ) * (4444360910188993192090354 / 10 ^ 25 : ℝ) := by norm_num
    exact lt_of_le_of_lt hl2s.2 (lt_of_lt_of_le hn hm)
  exact two_lt_rpow_self_of_mul_log (by norm_num) hmul

/-- **Certified Farey-Convergent Bracket (`k = 12, 13`, `a_{13} = 52`) for `s_2 = superRoot2 2`:**
`48206 / 30909 < superRoot2 2 < 2539063 / 1628011` (`det = 1`). -/
theorem superRoot2_two_farey_bracket :
    (48206 : ℝ) / 30909 < superRoot2 2 ∧ superRoot2 2 < (2539063 : ℝ) / 1628011 :=
  ⟨(lt_superRoot2_iff (by norm_num) (by norm_num)).mpr rpow_self_48206_div_30909_lt_two,
   (superRoot2_lt_iff (by norm_num) (by norm_num)).mpr two_lt_rpow_self_2539063_div_1628011⟩

/-- Every rational equal to `s_2 = superRoot2 2` satisfies `1,658,920 ≤ r.den`. -/
theorem superRoot2_two_rat_den_ge_1658920 :
    ∀ r : ℚ, (r : ℝ) = superRoot2 2 → 1658920 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := superRoot2_two_farey_bracket
  exact farey_bracket_den_ge_of_cutoff
    (p₁ := 48206) (q₁ := 30909) (p₂ := 2539063) (q₂ := 1628011) (N := 1658920)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hlo) (by simpa using hhi) r hr

/-- Every rational equal to `s_2 = superRoot2 2` satisfies `1,000,000 ≤ r.den`. -/
theorem superRoot2_two_rat_den_ge :
    ∀ r : ℚ, (r : ℝ) = superRoot2 2 → 1000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000 ≤ 1658920).trans
    (superRoot2_two_rat_den_ge_1658920 r hr)

/-! ### 2.5 `t_2 = superRoot4 2` (`≥ 2,406,306,770,200`, hence `≥ 10^6`) -/

/-- Every rational equal to `t_2 = superRoot4 2` satisfies `2,406,306,770,200 ≤ r.den`. -/
theorem superRoot4_two_rat_den_ge_2406306770200 :
    ∀ r : ℚ, (r : ℝ) = superRoot4 2 → 2406306770200 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := superRoot4_two_farey_bounds_trillion
  exact farey_bracket_den_ge_of_cutoff
    (p₁ := 1747377566824) (q₁ := 1207919145973)
    (p₂ := 1733589253813) (q₂ := 1198387624227)
    (N := 2406306770200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hlo) (by simpa using hhi) r hr

/-- Every rational equal to `t_2 = superRoot4 2` satisfies `1,000,000 ≤ r.den`. -/
theorem superRoot4_two_rat_den_ge :
    ∀ r : ℚ, (r : ℝ) = superRoot4 2 → 1000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000 ≤ 2406306770200).trans
    (superRoot4_two_rat_den_ge_2406306770200 r hr)

/-! ## Section 3: O3 Sharpness Control (`o3_farey_mediant_sharp`) -/

/-- **O3 Sharpness Control (Universal Mediant Attainment):**
For any unimodular Farey neighbor pair `p₂ * q₁ - p₁ * q₂ = 1` (`0 < q₁, q₂`), the mediant
`r = (p₁ + p₂) / (q₁ + q₂)` lies strictly inside `(p₁ / q₁, p₂ / q₂)` and achieves exact
reduced denominator `r.den = q₁ + q₂`. -/
theorem o3_farey_mediant_sharp_rat {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1) :
    let r : ℚ := ((p₁ + p₂ : ℤ) : ℚ) / ((q₁ + q₂ : ℕ) : ℚ)
    (p₁ : ℚ) / (q₁ : ℚ) < r ∧ r < (p₂ : ℚ) / (q₂ : ℚ) ∧ r.den = q₁ + q₂ := by
  intro r
  have hqsum_pos : 0 < q₁ + q₂ := by omega
  have hq₁Q : (0 : ℚ) < (q₁ : ℚ) := Nat.cast_pos.mpr hq₁
  have hq₂Q : (0 : ℚ) < (q₂ : ℚ) := Nat.cast_pos.mpr hq₂
  have hqsumQ : (0 : ℚ) < ((q₁ + q₂ : ℕ) : ℚ) := Nat.cast_pos.mpr hqsum_pos
  have hdetQ : (p₂ : ℚ) * (q₁ : ℚ) - (p₁ : ℚ) * (q₂ : ℚ) = 1 := by exact_mod_cast hdet
  have hlo : (p₁ : ℚ) / (q₁ : ℚ) < r := by
    dsimp only [r]
    rw [div_lt_div_iff₀ hq₁Q hqsumQ]
    push_cast
    linarith
  have hhi : r < (p₂ : ℚ) / (q₂ : ℚ) := by
    dsimp only [r]
    rw [div_lt_div_iff₀ hqsumQ hq₂Q]
    push_cast
    linarith
  have hcop : Nat.Coprime (p₁ + p₂).natAbs (q₁ + q₂) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g : ℕ := Nat.gcd (p₁ + p₂).natAbs (q₁ + q₂)
    have hg1_abs : (g : ℤ) ∣ ((p₁ + p₂).natAbs : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hg1 : (g : ℤ) ∣ p₁ + p₂ := by
      rcases Int.natAbs_eq (p₁ + p₂) with hpos | hneg
      · rwa [hpos]
      · have hneg' : p₁ + p₂ = -((p₁ + p₂).natAbs : ℤ) := hneg
        rw [hneg']
        exact dvd_neg.mpr hg1_abs
    have hg2 : (g : ℤ) ∣ ((q₁ + q₂ : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hcomb : p₂ * ((q₁ + q₂ : ℕ) : ℤ) - (p₁ + p₂) * (q₂ : ℤ) = 1 := by
      push_cast
      linarith
    have hgdvd1 : (g : ℤ) ∣ 1 := by
      rw [← hcomb]
      exact dvd_sub (dvd_mul_of_dvd_right hg2 _) (dvd_mul_of_dvd_left hg1 _)
    have hg_nat : g ∣ 1 := Int.natCast_dvd_natCast.mp hgdvd1
    exact Nat.eq_one_of_dvd_one hg_nat
  let r' : ℚ :=
    { num := p₁ + p₂
      den := q₁ + q₂
      den_nz := hqsum_pos.ne'
      reduced := hcop }
  have hr_eq : r = r' := by
    have hnum_div := Rat.num_div_den r'
    simpa [r, r'] using hnum_div
  refine ⟨hlo, hhi, ?_⟩
  rw [hr_eq]

/-- **O3 Sharpness Control (Real Interval Form):**
For any unimodular Farey neighbor pair `p₂ * q₁ - p₁ * q₂ = 1` (`0 < q₁, q₂`), the mediant
`r = (p₁ + p₂) / (q₁ + q₂)` lies strictly inside `((p₁ : ℝ) / q₁, (p₂ : ℝ) / q₂)` and achieves
exact reduced denominator `r.den = q₁ + q₂`. -/
theorem o3_farey_mediant_sharp {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1) :
    let r : ℚ := ((p₁ + p₂ : ℤ) : ℚ) / ((q₁ + q₂ : ℕ) : ℚ)
    (p₁ : ℝ) / (q₁ : ℝ) < (r : ℝ) ∧ (r : ℝ) < (p₂ : ℝ) / (q₂ : ℝ) ∧ r.den = q₁ + q₂ := by
  intro r
  obtain ⟨hlo, hhi, hden⟩ := o3_farey_mediant_sharp_rat hq₁ hq₂ hdet
  refine ⟨?_, ?_, hden⟩
  · have hR : (((p₁ : ℚ) / (q₁ : ℚ) : ℚ) : ℝ) < (r : ℝ) := Rat.cast_lt.mpr hlo
    simpa using hR
  · have hR : (r : ℝ) < (((p₂ : ℚ) / (q₂ : ℚ) : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
    simpa using hR

end PiTower.Staging.W8B2CertifiedDenomBounds
