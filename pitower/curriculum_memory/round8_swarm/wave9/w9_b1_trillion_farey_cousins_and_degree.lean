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
import PiTower.Verified.Round8SharpDegree293B

/-!
# Round 8 Wave 9 (`w9_b1_trillion_farey_cousins_and_degree`): Argument-Reduced `exp` Enclosure, Quadrillion/Quintillion Farey-Neighbor Denominator Bounds (`≥ 10^{15}`), & Sharp `> 2.51 × 10^{18}` Degree Floor for `t_2`

Track B (`t2_irrational`) | Wave 9 worker W9-B1.

## Summary of Formalized Results (`PiTower.Staging.W9B1TrillionFareyCousins`)

1. **Fast Argument-Reduced `Real.exp` Taylor Interval Engine (Section 1):**
   - `exp_eq_exp_div_two_pow_pow`: `Real.exp x = (Real.exp (x / (2 : ℝ) ^ k)) ^ (2 ^ k)`.
   - `exp_taylor_interval_halved`: for `|x / (2 : ℝ) ^ k| ≤ 1` and `0 < n`, certifies
     `lo ≤ Real.exp x ≤ hi` via `(2^k)`-th powers of `n`-term Taylor intervals on `x / 2^k`.
   - `exp_one_bounds_d23_halved`: 23-digit enclosure of `Real.exp 1` using `k = 6, n = 12`.

2. **Quintillion Farey-Neighbor Bracket & Sharp `2,510,789,123,886,640,128` Degree Floor for `t_2` (Section 2):**
   - `superRoot4_two_farey_bracket_quintillion` (`k = 36, 37`, `det = 1`):
     `8487296299955454483 / 5867059239461209040 < superRoot4 2 < 32843885913709332272 / 22704170739373098213`,
     yielding `superRoot4_two_rat_den_ge_28571229978834307253` (`≥ 2.857 × 10^{19} > 10^{15}`),
     and 100% gap-free `(1, 3/2]` height-4 non-integrality up to `r.den ≤ 28,571,229,978,834,307,252`.
   - `rpow_degree_ge_2510789123886640128_of_Ioo_one_three_halves` & `tet4_eq_two_implies_rpow_degree_ge_2510789123886640128`:
     upgrades the kernel-verified algebraic degree floor `[ℚ(r^r) : ℚ]` whenever `^4 r = 2` from
     `293,534,171,136` to **`2,510,789,123,886,640,128`** (`> 2.51 × 10^{18} > 10^{14}`).

3. **Quadrillion+ Farey-Neighbor Denominator Bounds for `2^(2^√2)`, `2^(2^(-√2))`, and `π^π` (Section 3):**
   - `two_pow_two_sqrt2_rat_den_ge_560834220585788344` (`k = 36, 35`, `≥ 5.608 × 10^{17} > 10^{15}`).
   - `two_pow_two_neg_sqrt2_rat_den_ge_12192037191085186` (`k = 36, 35`, `≥ 1.219 × 10^{16} > 10^{15}`).
   - `pi_bounds_d36`, `log_pi_bounds_d36`, and `pi_pow_pi_rat_den_ge_50197458842450211` (`k = 28, 27`, `≥ 5.019 × 10^{16} > 10^{15}`).

4. **O3 Sharpness & Witness Controls (Section 4):**
   - `o3_superRoot4_two_mediant_sharp`: mediant `41331182213664786755 / 28571229978834307253`
     lies strictly inside the `t_2` Farey bracket and attains `r.den = 28,571,229,978,834,307,253`.
   - `o3_rpow_degree_2510789123886640128_sharp_witness`: `r_* := ((43 : ℚ) / 42) ^ 12` attains
     `1 < r_* < 3 / 2`, `r_*.den = 42 ^ 12 ≥ 28571229978834307253`, and `[ℚ(r_*^{r_*}) : ℚ] = 2510789123886640128`.
-/

namespace PiTower.Staging.W9B1TrillionFareyCousins

open Finset IntermediateField
  PiTower.MoonshotSuperRootDichotomyAndBounds
  PiTower.MoonshotFareySuperRootAndRationalExclusion
  PiTower.MoonshotTrillionDenomAndSuperExpRationals
  PiTower.Round8SharpDegree293B

/-! ## Section 0: Generic Farey Denominator Exclusion Helpers -/

/-- For unimodular Farey neighbors `p₂ * q₁ - p₁ * q₂ = 1` (`0 < q₁, q₂`) enclosing `x`,
every rational `r : ℚ` equal to `x` satisfies `q₁ + q₂ ≤ r.den`. -/
theorem farey_bracket_den_ge {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1)
    {x : ℝ} (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x) (hhi : x < (p₂ : ℝ) / (q₂ : ℝ)) :
    ∀ r : ℚ, (r : ℝ) = x → q₁ + q₂ ≤ r.den := by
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
  rw [halg, hdet, one_mul] at hsum
  exact_mod_cast (show (q₁ : ℤ) + (q₂ : ℤ) ≤ (r.den : ℤ) by linarith)

/-! ## Section 1: Fast Argument-Reduced `Real.exp` Taylor Interval Engine -/

/-- Argument-reduction identity: `Real.exp x = (Real.exp (x / 2 ^ k)) ^ (2 ^ k)`. -/
theorem exp_eq_exp_div_two_pow_pow (x : ℝ) :
    ∀ k : ℕ, Real.exp x = (Real.exp (x / (2 : ℝ) ^ k)) ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := exp_eq_exp_div_two_pow_pow x k
    have hsplit : x / (2 : ℝ) ^ k = x / (2 : ℝ) ^ (k + 1) + x / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [ih, hsplit, Real.exp_add, ← pow_two, ← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]

/-- **Fast Argument-Reduced `Real.exp` Taylor Interval Lemma (`exp_taylor_interval_halved`):**
Given `|x / (2 : ℝ) ^ k| ≤ 1`, `0 < n`, and nonnegative rational/real bounds `lo₀, hi₀` enclosing the
`n`-term Taylor interval at `u = x / 2^k`, certifies `lo ≤ Real.exp x ≤ hi` via `(·) ^ (2^k)`. -/
theorem exp_taylor_interval_halved {x : ℝ} {k n : ℕ} {lo₀ hi₀ lo hi : ℝ}
    (hx : |x / (2 : ℝ) ^ k| ≤ 1) (hn : 0 < n)
    (hlo₀_nonneg : 0 ≤ lo₀)
    (hlo₀ : lo₀ ≤ (∑ j ∈ range n, (x / (2 : ℝ) ^ k) ^ j / j.factorial) -
      |x / (2 : ℝ) ^ k| ^ n * (n.succ / (n.factorial * n)))
    (hhi₀ : (∑ j ∈ range n, (x / (2 : ℝ) ^ k) ^ j / j.factorial) +
      |x / (2 : ℝ) ^ k| ^ n * (n.succ / (n.factorial * n)) ≤ hi₀)
    (hlo : lo ≤ lo₀ ^ (2 ^ k)) (hhi : hi₀ ^ (2 ^ k) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi := by
  have ht := PiTower.exp_taylor_bounds hx hn
  have hexp_lo : lo₀ ≤ Real.exp (x / (2 : ℝ) ^ k) := hlo₀.trans ht.1
  have hexp_hi : Real.exp (x / (2 : ℝ) ^ k) ≤ hi₀ := ht.2.trans hhi₀
  rw [exp_eq_exp_div_two_pow_pow x k]
  refine ⟨hlo.trans (pow_le_pow_left₀ hlo₀_nonneg hexp_lo (2 ^ k)),
    (pow_le_pow_left₀ (Real.exp_pos _).le hexp_hi (2 ^ k)).trans hhi⟩

/-- 23-digit kernel-checked enclosure of `Real.exp 1` via `k = 6` (`u = 1/64`) and `n = 12` Taylor terms. -/
theorem exp_one_bounds_d23_halved :
    (271828182845904523536027 / 10 ^ 23 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (271828182845904523536030 / 10 ^ 23 : ℝ) := by
  refine exp_taylor_interval_halved (x := 1) (k := 6) (n := 12)
    (lo₀ := (10157477085866857474585350 / 10 ^ 25 : ℝ))
    (hi₀ := (10157477085866857474585351 / 10 ^ 25 : ℝ))
    (by norm_num) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-! ## Section 2: Quintillion (`2.857 × 10^{19}`) Farey Bracket & Sharp `2.51 × 10^{18}` Degree Floor for `t_2` -/

private theorem tetration_8487296299955454483_div_5867059239461209040_four_lt_two :
    PiTower.tetration (8487296299955454483 / 5867059239461209040 : ℝ) 4 < 2 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl2_44 : (69314718055994530941723212145817656807550013 / 10 ^ 44 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) hl2.1
  have hr_x1 := PiTower.log_ratio_bounds
    (a := (290027328423797238647633918 : ℝ)) (b := 290026828250040296161265625)
    (by norm_num) (by norm_num) 3
  have hr_x1_lo :
      (1724576063072180775252212480218106097982 / 10 ^ 45 : ℝ) ≤
        Real.log (290027328423797238647633918 / 290026828250040296161265625 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_x1.1
  have hlog_x1_eq : Real.log (8487296299955454483 / 5867059239461209040 : ℝ) =
      11 * Real.log 7 - 3 * Real.log 2 - 7 * Real.log 3 - 7 * Real.log 5 -
        Real.log (290027328423797238647633918 / 290026828250040296161265625 : ℝ) := by
    have hsplit : (8487296299955454483 / 5867059239461209040 : ℝ) =
        ((7 : ℝ) ^ 11 / ((2 : ℝ) ^ 3 * (3 : ℝ) ^ 7 * (5 : ℝ) ^ 7)) /
          (290027328423797238647633918 / 290026828250040296161265625 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_x1_hi : Real.log (8487296299955454483 / 5867059239461209040 : ℝ) ≤
      (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) := by
    rw [hlog_x1_eq]
    linarith only [hl2.1, hl3.1, hl5.1, hl7.2, hr_x1_lo]
  set u2 : ℝ := ((2 : ℝ) ^ 12 / (7 : ℝ) ^ 4) *
    (164929535795347224122 / 164932138260480011097 : ℝ)
  set u3 : ℝ := ((7 : ℝ) ^ 12 / ((2 : ℝ) ^ 18 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 5)) *
    (321408822020454361087 / 321408981015090881472 : ℝ)
  have hr_u2 := PiTower.log_ratio_bounds
    (a := (164932138260480011097 : ℝ)) (b := 164929535795347224122)
    (by norm_num) (by norm_num) 4
  have hr_u2_b :
      Real.log (164932138260480011097 / 164929535795347224122 : ℝ) ≤
        (15779130087119605267195857964420679047748 / 10 ^ 45 : ℝ) :=
    hr_u2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_u2_eq : Real.log u2 =
      12 * Real.log 2 - 4 * Real.log 7 -
        Real.log (164932138260480011097 / 164929535795347224122 : ℝ) := by
    have hsplit : u2 = ((2 : ℝ) ^ 12 / (7 : ℝ) ^ 4) /
        (164932138260480011097 / 164929535795347224122 : ℝ) := by
      dsimp only [u2]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u2_lo :
      (53410979136800337298010728786743547767861494 / 10 ^ 44 : ℝ) ≤ Real.log u2 := by
    rw [hlog_u2_eq]; linarith only [hl2.1, hl7.2, hr_u2_b]
  have hr_u3 := PiTower.log_ratio_bounds
    (a := (321408981015090881472 : ℝ)) (b := 321408822020454361087)
    (by norm_num) (by norm_num) 3
  have hr_u3_b :
      Real.log (321408981015090881472 / 321408822020454361087 : ℝ) ≤
        (494680252381238039541110652472583114045 / 10 ^ 45 : ℝ) :=
    hr_u3.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_u3_eq : Real.log u3 =
      12 * Real.log 7 - 18 * Real.log 2 - 2 * Real.log 3 - 5 * Real.log 5 -
        Real.log (321408981015090881472 / 321408822020454361087 : ℝ) := by
    have hsplit : u3 = ((7 : ℝ) ^ 12 / ((2 : ℝ) ^ 18 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 5)) /
        (321408981015090881472 / 321408822020454361087 : ℝ) := by
      dsimp only [u3]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_u3_lo :
      (62985790439777045472172805398433645077991240 / 10 ^ 44 : ℝ) ≤ Real.log u3 := by
    rw [hlog_u3_eq]; linarith only [hl2.2, hl3.2, hl5.2, hl7.1, hr_u3_b]
  have h1 : (8487296299955454483 / 5867059239461209040 : ℝ) *
      Real.log (8487296299955454483 / 5867059239461209040 : ℝ) < Real.log u2 := by
    have hm : (8487296299955454483 / 5867059239461209040 : ℝ) *
        Real.log (8487296299955454483 / 5867059239461209040 : ℝ) ≤
        (8487296299955454483 / 5867059239461209040 : ℝ) *
          (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x1_hi (by norm_num)
    have hn : (8487296299955454483 / 5867059239461209040 : ℝ) *
        (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) <
        (53410979136800337298010728786743547767861494 / 10 ^ 44 : ℝ) := by norm_num
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u2_lo)
  have h2 : u2 * Real.log (8487296299955454483 / 5867059239461209040 : ℝ) < Real.log u3 := by
    have hm : u2 * Real.log (8487296299955454483 / 5867059239461209040 : ℝ) ≤
        u2 * (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x1_hi (by positivity)
    have hn : u2 * (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) <
        (62985790439777045472172805398433645077991240 / 10 ^ 44 : ℝ) := by
      norm_num [u2]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_u3_lo)
  have h3 : u3 * Real.log (8487296299955454483 / 5867059239461209040 : ℝ) < Real.log 2 := by
    have hm : u3 * Real.log (8487296299955454483 / 5867059239461209040 : ℝ) ≤
        u3 * (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x1_hi (by positivity)
    have hn : u3 * (36921696563707689375437657024697369446369026 / 10 ^ 44 : ℝ) <
        (69314718055994530941723212145817656807550013 / 10 ^ 44 : ℝ) := by
      norm_num [u3]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hl2_44)
  exact tetration_four_lt_of_log_chain
    (x := 8487296299955454483 / 5867059239461209040) (u2 := u2) (u3 := u3) (y := 2)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

private theorem two_lt_tetration_32843885913709332272_div_22704170739373098213_four :
    (2 : ℝ) < PiTower.tetration (32843885913709332272 / 22704170739373098213 : ℝ) 4 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hl2_44 : Real.log 2 ≤ (69314718055994530941723212145817656807550014 / 10 ^ 44 : ℝ) :=
    hl2.2.trans (by norm_num)
  have hr_x2 := PiTower.log_ratio_bounds
    (a := (14964521326866836717110136753 : ℝ)) (b := 14964495519433814516430000000)
    (by norm_num) (by norm_num) 3
  have hr_x2_b :
      Real.log (14964521326866836717110136753 / 14964495519433814516430000000 : ℝ) ≤
        (1724576063072180775252212480218100909198 / 10 ^ 45 : ℝ) :=
    hr_x2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_x2_eq : Real.log (32843885913709332272 / 22704170739373098213 : ℝ) =
      11 * Real.log 7 - 3 * Real.log 2 - 7 * Real.log 3 - 7 * Real.log 5 -
        Real.log (14964521326866836717110136753 / 14964495519433814516430000000 : ℝ) := by
    have hsplit : (32843885913709332272 / 22704170739373098213 : ℝ) =
        ((7 : ℝ) ^ 11 / ((2 : ℝ) ^ 3 * (3 : ℝ) ^ 7 * (5 : ℝ) ^ 7)) /
          (14964521326866836717110136753 / 14964495519433814516430000000 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_x2_lo : (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) ≤
      Real.log (32843885913709332272 / 22704170739373098213 : ℝ) := by
    rw [hlog_x2_eq]; linarith only [hl2.2, hl3.2, hl5.2, hl7.1, hr_x2_b]
  set l2 : ℝ := ((2 : ℝ) ^ 12 / (7 : ℝ) ^ 4) *
    (615846463623294451025 / 615856181221425076454 : ℝ)
  set l3 : ℝ := ((7 : ℝ) ^ 12 / ((2 : ℝ) ^ 18 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 5)) *
    (776171420136991985402 / 776171804093760957781 : ℝ)
  have hr_l2 := PiTower.log_ratio_bounds
    (a := (615856181221425076454 : ℝ)) (b := 615846463623294451025)
    (by norm_num) (by norm_num) 4
  have hr_l2_b :
      (15779130087119605267195857964420668838328 / 10 ^ 45 : ℝ) ≤
        Real.log (615856181221425076454 / 615846463623294451025 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_l2.1
  have hlog_l2_eq : Real.log l2 =
      12 * Real.log 2 - 4 * Real.log 7 -
        Real.log (615856181221425076454 / 615846463623294451025 : ℝ) := by
    have hsplit : l2 = ((2 : ℝ) ^ 12 / (7 : ℝ) ^ 4) /
        (615856181221425076454 / 615846463623294451025 : ℝ) := by
      dsimp only [l2]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l2_hi : Real.log l2 ≤
      (53410979136800337298010728786743547768882437 / 10 ^ 44 : ℝ) := by
    rw [hlog_l2_eq]; linarith only [hl2.2, hl7.1, hr_l2_b]
  have hr_l3 := PiTower.log_ratio_bounds
    (a := (776171804093760957781 : ℝ)) (b := 776171420136991985402)
    (by norm_num) (by norm_num) 3
  have hr_l3_b :
      (494680252381238039541110652472567893683 / 10 ^ 45 : ℝ) ≤
        Real.log (776171804093760957781 / 776171420136991985402 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_l3.1
  have hlog_l3_eq : Real.log l3 =
      12 * Real.log 7 - 18 * Real.log 2 - 2 * Real.log 3 - 5 * Real.log 5 -
        Real.log (776171804093760957781 / 776171420136991985402 : ℝ) := by
    have hsplit : l3 = ((7 : ℝ) ^ 12 / ((2 : ℝ) ^ 18 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 5)) /
        (776171804093760957781 / 776171420136991985402 : ℝ) := by
      dsimp only [l3]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_l3_hi : Real.log l3 ≤
      (62985790439777045472172805398433645079513277 / 10 ^ 44 : ℝ) := by
    rw [hlog_l3_eq]; linarith only [hl2.1, hl3.1, hl5.1, hl7.2, hr_l3_b]
  have h1 : Real.log l2 < (32843885913709332272 / 22704170739373098213 : ℝ) *
      Real.log (32843885913709332272 / 22704170739373098213 : ℝ) := by
    have hm : (32843885913709332272 / 22704170739373098213 : ℝ) *
        (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) ≤
        (32843885913709332272 / 22704170739373098213 : ℝ) *
          Real.log (32843885913709332272 / 22704170739373098213 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x2_lo (by norm_num)
    have hn : (53410979136800337298010728786743547768882437 / 10 ^ 44 : ℝ) <
        (32843885913709332272 / 22704170739373098213 : ℝ) *
          (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) := by norm_num
    exact lt_of_le_of_lt hlog_l2_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log l3 < l2 * Real.log (32843885913709332272 / 22704170739373098213 : ℝ) := by
    have hm : l2 * (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) ≤
        l2 * Real.log (32843885913709332272 / 22704170739373098213 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x2_lo (by positivity)
    have hn : (62985790439777045472172805398433645079513277 / 10 ^ 44 : ℝ) <
        l2 * (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) := by
      norm_num [l2]
    exact lt_of_le_of_lt hlog_l3_hi (lt_of_lt_of_le hn hm)
  have h3 : Real.log 2 < l3 * Real.log (32843885913709332272 / 22704170739373098213 : ℝ) := by
    have hm : l3 * (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) ≤
        l3 * Real.log (32843885913709332272 / 22704170739373098213 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_x2_lo (by positivity)
    have hn : (69314718055994530941723212145817656807550014 / 10 ^ 44 : ℝ) <
        l3 * (36921696563707689375437657024697369446887903 / 10 ^ 44 : ℝ) := by
      norm_num [l3]
    exact lt_of_le_of_lt hl2_44 (lt_of_lt_of_le hn hm)
  exact lt_tetration_four_of_log_chain
    (x := 32843885913709332272 / 22704170739373098213) (l2 := l2) (l3 := l3) (y := 2)
    (by norm_num) (by positivity) (by positivity) (by norm_num) h1 h2 h3

/-- **Quintillion Farey-Convergent Bracket (`k = 36, 37`, `det = 1`) for `t_2 = superRoot4 2`:**
`8487296299955454483 / 5867059239461209040 < superRoot4 2 < 32843885913709332272 / 22704170739373098213`,
with `q₁ + q₂ = 28,571,229,978,834,307,253` (`> 2.857 × 10^{19}`). -/
theorem superRoot4_two_farey_bracket_quintillion :
    (8487296299955454483 : ℝ) / 5867059239461209040 < superRoot4 2 ∧
      superRoot4 2 < (32843885913709332272 : ℝ) / 22704170739373098213 :=
  ⟨(lt_superRoot4_iff (by norm_num) (by norm_num)).mpr
      tetration_8487296299955454483_div_5867059239461209040_four_lt_two,
   (superRoot4_lt_iff (by norm_num) (by norm_num)).mpr
      two_lt_tetration_32843885913709332272_div_22704170739373098213_four⟩

/-- Every rational equal to `t_2 = superRoot4 2` satisfies `28,571,229,978,834,307,253 ≤ r.den`. -/
theorem superRoot4_two_rat_den_ge_28571229978834307253 :
    ∀ r : ℚ, (r : ℝ) = superRoot4 2 → 28571229978834307253 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := superRoot4_two_farey_bracket_quintillion
  exact farey_bracket_den_ge
    (p₁ := 8487296299955454483) (q₁ := 5867059239461209040)
    (p₂ := 32843885913709332272) (q₂ := 22704170739373098213)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi r hr

/-- Every rational equal to `t_2 = superRoot4 2` satisfies `10^{15} ≤ r.den`. -/
theorem superRoot4_two_rat_den_ge_quadrillion :
    ∀ r : ℚ, (r : ℝ) = superRoot4 2 → 1000000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000000 ≤ 28571229978834307253).trans
    (superRoot4_two_rat_den_ge_28571229978834307253 r hr)

/-- No non-negative rational `r` with `r.den ≤ 28,571,229,978,834,307,252` satisfies `^4 r = 2`. -/
theorem tetration_four_ne_two_of_nonneg_rat_den_le_28571229978834307252 :
    ∀ r : ℚ, 0 ≤ r → r.den ≤ 28571229978834307252 → PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  intro r hr0 hden heq
  by_cases hr1 : 1 < r
  · have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hsr : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) hr1_R heq
    have hge := superRoot4_two_rat_den_ge_28571229978834307253 r hsr
    omega
  · push Not at hr1
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · have h0 : PiTower.tetration (0 : ℝ) 4 = 1 := by simp [PiTower.tetration]
      rw [Rat.cast_zero, h0] at heq; norm_num at heq
    · have hrpos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
      have hrle1_R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
      have h2_le : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
        rw [PiTower.tetration_two]
        exact Real.rpow_le_one hrpos_R.le hrle1_R hrpos_R.le
      have h3_le : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hrpos_R.le hrle1_R (PiTower.tetration_nonneg hrpos_R 2)
      have h4_le : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
        rw [PiTower.tetration_succ]
        exact Real.rpow_le_one hrpos_R.le hrle1_R (PiTower.tetration_nonneg hrpos_R 3)
      linarith

/-- 100% gap-free rational height-4 non-integrality on `(1, 3 / 2]` for `r.den ≤ 28,571,229,978,834,307,252`. -/
theorem tetration_four_not_int_on_Ioc_three_half_den_le_28571229978834307252 :
    ∀ r : ℚ, 1 < r → r ≤ 3 / 2 → r.den ≤ 28571229978834307252 →
      ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := by
  intro r hr1 hrhi hden
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrhi_R : (r : ℝ) ≤ 3 / 2 := by
    have hq : (r : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast hrhi
    simpa using hq
  obtain ⟨hlo_sr, hhi_sr⟩ := superRoot4_two_farey_bracket_quintillion
  rcases farey_real_dichotomy_of_strict_bracket
      (p₁ := 8487296299955454483) (q₁ := 5867059239461209040)
      (p₂ := 32843885913709332272) (q₂ := 22704170739373098213)
      (by norm_num) (by norm_num) (by norm_num) hlo_sr hhi_sr (r := r) (by omega) with
    ⟨hr_le, _⟩ | ⟨_, hge_r⟩
  · have h1 : (1 : ℝ) < PiTower.tetration (r : ℝ) 4 := PiTower.one_lt_tetration hr1_R (by decide)
    have h2 : PiTower.tetration (r : ℝ) 4 < 2 :=
      lt_of_le_of_lt
        (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hr_le)
        tetration_8487296299955454483_div_5867059239461209040_four_lt_two
    exact PiTower.not_exists_int_of_strict_bracket (k := 1) (by simpa using h1) (by simpa using h2)
  · have h1 : (2 : ℝ) < PiTower.tetration (r : ℝ) 4 :=
      lt_of_lt_of_le two_lt_tetration_32843885913709332272_div_22704170739373098213_four
        (tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hr1_R.le hge_r)
    have h2 : PiTower.tetration (r : ℝ) 4 < 3 :=
      lt_of_le_of_lt
        (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hrhi_R)
        tetration_three_div_two_four_lt_three
    exact PiTower.not_exists_int_of_strict_bracket (k := 2) (by simpa using h1) (by simpa using h2)

/-! ### Upgraded Sharp Algebraic Degree Floor `[ℚ(r^r):ℚ] ≥ 2,510,789,123,886,640,128` (`> 2.51 × 10^{18}`) -/

private theorem mul_le_base_pow_of_ge_aux {b m₀ D m : ℕ}
    (hb : 2 ≤ b) (hm₀ : 1 ≤ m₀) (hbase : D * m₀ ≤ b ^ m₀) (hm : m₀ ≤ m) :
    D * m ≤ b ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    calc D * (k + 1)
        = D * k + D * 1 := by ring
      _ ≤ D * k + D * k := Nat.add_le_add_left (Nat.mul_le_mul_left D (by omega)) _
      _ = 2 * (D * k) := by ring
      _ ≤ b * (D * k) := Nat.mul_le_mul_right (D * k) hb
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b ih
      _ = b ^ (k + 1) := by ring

private theorem base_ge_of_pow_ge_aux {v m mhi B₀ v₀ : ℕ}
    (hm : m ≤ mhi) (hv₀ : 2 ≤ v₀) (hB : B₀ ≤ v ^ m) (hlt : (v₀ - 1) ^ mhi < B₀) :
    v₀ ≤ v := by
  by_contra hlt_v
  have hv_le : v ≤ v₀ - 1 := by omega
  have hpow_le : v ^ m ≤ (v₀ - 1) ^ mhi :=
    (Nat.pow_le_pow_left hv_le m).trans (Nat.pow_le_pow_right (by omega) hm)
  omega

/-- **Exact Sharp Degree Lower Bound (`2,510,789,123,886,640,128`) on `r ∈ (1, 3 / 2)`:**
For every rational `r ∈ (1, 3 / 2)` with `28,571,229,978,834,307,253 ≤ r.den`,
`2510789123886640128 ≤ [ℚ(r^r) : ℚ]`. -/
theorem rpow_degree_ge_2510789123886640128_of_Ioo_one_three_halves :
    ∀ r : ℚ, 1 < r → r < 3 / 2 → 28571229978834307253 ≤ r.den →
      2510789123886640128 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) := by
  intro r hr1 hr32 hden_ge
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hden_ne1 : r.den ≠ 1 := by omega
  set d : ℕ := Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))})
  set m : ℕ := r.den / d
  obtain ⟨hdm, ⟨q₀, hq₀_pos, hq₀_pow, hden_pow, _⟩, _⟩ :=
    rpow_degree_dvd_den_and_two_pow_div_le_den hr0 hden_ne1
  have hdm' : d * m = r.den := hdm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    simp only [not_le, Nat.lt_one_iff] at hm0
    rw [hm0, mul_zero] at hdm'
    exact r.den_ne_zero hdm'.symm
  have hconstraint := (rat_root_den_constraint_of_Ioo_one_three_halves hr1 hr32 hq₀_pos hm_pos hq₀_pow).2
  have hdm_pow : d * m = q₀.den ^ m := hdm'.trans hden_pow
  have hB_pow : 28571229978834307253 ≤ q₀.den ^ m := hden_pow ▸ hden_ge
  by_cases hm11 : m ≤ 11
  · have hmul_le : r.den ≤ d * 11 := hdm' ▸ Nat.mul_le_mul_left d hm11
    omega
  · by_cases hm12 : m = 12
    · have hden_ge42 : 42 ≤ q₀.den :=
        base_ge_of_pow_ge_aux (m := m) (mhi := 12) (B₀ := 28571229978834307253) (v₀ := 42)
          (by omega) (by decide) hB_pow (by norm_num)
      have hpow42 : 42 ^ 12 ≤ q₀.den ^ 12 := Nat.pow_le_pow_left hden_ge42 12
      have h12 : 42 ^ 12 ≤ d * 12 := by
        calc 42 ^ 12 ≤ q₀.den ^ 12 := hpow42
          _ = q₀.den ^ m := by rw [hm12]
          _ = d * m := hdm_pow.symm
          _ = d * 12 := by rw [hm12]
      omega
    · by_cases hm13 : m = 13
      · have hden_ge32 : 32 ≤ q₀.den :=
          base_ge_of_pow_ge_aux (m := m) (mhi := 13) (B₀ := 28571229978834307253) (v₀ := 32)
            (by omega) (by decide) hB_pow (by norm_num)
        have hpow32 : 32 ^ 13 ≤ q₀.den ^ 13 := Nat.pow_le_pow_left hden_ge32 13
        have h13 : 32 ^ 13 ≤ d * 13 := by
          calc 32 ^ 13 ≤ q₀.den ^ 13 := hpow32
            _ = q₀.den ^ m := by rw [hm13]
            _ = d * m := hdm_pow.symm
            _ = d * 13 := by rw [hm13]
        omega
      · have hm14 : 14 ≤ m := by omega
        have hden_ge29 : 29 ≤ q₀.den := by omega
        have h29_pow : 2510789123886640128 * m ≤ 29 ^ m :=
          mul_le_base_pow_of_ge_aux (b := 29) (m₀ := 14) (D := 2510789123886640128)
            (by decide) (by decide) (by norm_num) hm14
        have hle_dm : 2510789123886640128 * m ≤ d * m :=
          h29_pow.trans ((Nat.pow_le_pow_left hden_ge29 m).trans hdm_pow.symm.le)
        exact Nat.le_of_mul_le_mul_right hle_dm hm_pos

/-- **Upgraded Sharp `t_2` Algebraic Degree Floor (`2,510,789,123,886,640,128`):**
Every positive rational `r : ℚ` with `PiTower.tetration (r : ℝ) 4 = 2` satisfies
`2510789123886640128 ≤ [ℚ(r^r) : ℚ]` (`> 2.51 × 10^{18}`). -/
theorem tet4_eq_two_implies_rpow_degree_ge_2510789123886640128 :
    ∀ r : ℚ, 0 < r → PiTower.tetration (r : ℝ) 4 = 2 →
      2510789123886640128 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) := by
  intro r hr h4
  have hr0_R : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hr1 : 1 < r := by
    by_contra hle1
    push Not at hle1
    have hle1_R : (r : ℝ) ≤ 1 := by exact_mod_cast hle1
    have h2_le : PiTower.tetration (r : ℝ) 2 ≤ 1 := by
      rw [PiTower.tetration_two]
      exact Real.rpow_le_one hr0_R.le hle1_R hr0_R.le
    have h3_le : PiTower.tetration (r : ℝ) 3 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1_R (PiTower.tetration_nonneg hr0_R 2)
    have h4_le : PiTower.tetration (r : ℝ) 4 ≤ 1 := by
      rw [PiTower.tetration_succ]
      exact Real.rpow_le_one hr0_R.le hle1_R (PiTower.tetration_nonneg hr0_R 3)
    linarith
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hsr : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) hr1_R h4
  have hsr_lt : superRoot4 2 < 1447 / 1000 := superRoot4_two_bounds.2
  have hr32_R : (r : ℝ) < ((3 / 2 : ℚ) : ℝ) := by
    have h32_eq : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
    rw [h32_eq, hsr]
    linarith
  have hr32 : r < 3 / 2 := by exact_mod_cast hr32_R
  have hden_ge : 28571229978834307253 ≤ r.den :=
    superRoot4_two_rat_den_ge_28571229978834307253 r hsr
  exact rpow_degree_ge_2510789123886640128_of_Ioo_one_three_halves r hr1 hr32 hden_ge

/-- Corollary: `10^{14} ≤ [ℚ(r^r) : ℚ]` whenever `^4 r = 2` (`> 10^{14}`). -/
theorem tet4_eq_two_implies_rpow_degree_ge_hundred_trillion :
    ∀ r : ℚ, 0 < r → PiTower.tetration (r : ℝ) 4 = 2 →
      100000000000000 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) :=
  fun r hr h4 => (by norm_num : 100000000000000 ≤ 2510789123886640128).trans
    (tet4_eq_two_implies_rpow_degree_ge_2510789123886640128 r hr h4)

/-- Corollary: `10^{12} ≤ [ℚ(r^r) : ℚ]` whenever `^4 r = 2` (`> 10^{12}`). -/
theorem tet4_eq_two_implies_rpow_degree_ge_trillion :
    ∀ r : ℚ, 0 < r → PiTower.tetration (r : ℝ) 4 = 2 →
      1000000000000 ≤ Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r : ℝ) ^ (r : ℝ))}) :=
  fun r hr h4 => (by norm_num : 1000000000000 ≤ 2510789123886640128).trans
    (tet4_eq_two_implies_rpow_degree_ge_2510789123886640128 r hr h4)

/-! ## Section 3: Quadrillion+ Farey-Neighbor Denominator Bounds for `2^(2^√2)`, `2^(2^(-√2))`, and `π^π` -/

/-! ### 3.1 42-Digit `√2` Enclosure -/

/-- 42-decimal-digit enclosure of `Real.sqrt 2` by squaring rationals. -/
theorem sqrt_two_bounds_d42 :
    (1414213562373095048801688724209698078569671 / 10 ^ 42 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < (1414213562373095048801688724209698078569672 / 10 ^ 42 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlo_sq : (1414213562373095048801688724209698078569671 / 10 ^ 42 : ℝ) ^ 2 < 2 := by
    norm_num
  have hhi_sq : (2 : ℝ) < (1414213562373095048801688724209698078569672 / 10 ^ 42 : ℝ) ^ 2 := by
    norm_num
  constructor
  · nlinarith only [hsq, hnn, hlo_sq]
  · nlinarith only [hsq, hnn, hhi_sq]

/-! ### 3.2 `2 ^ (2 ^ √2)` (`≥ 560,834,220,585,788,344 > 10^{15}`) -/

private theorem two_pow_two_sqrt2_gt_d36 :
    (3524444905192907428 : ℝ) / 555651378690884431 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d42
  have hl2_42_lo : (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) hl2.1
  set ml : ℝ := (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) *
    (24424594424566707197 / 24424754238972858036 : ℝ)
  have hr_A := PiTower.log_ratio_bounds
    (a := (10043694515229083980609582809101551 : ℝ)) (b := 10043671125036485787345243347904000)
    (by norm_num) (by norm_num) 3
  have hr_A_b :
      Real.log (10043694515229083980609582809101551 / 10043671125036485787345243347904000 : ℝ) ≤
        (2328846202840822108627657464912204505247 / 10 ^ 45 : ℝ) :=
    hr_A.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_A_eq : Real.log (3524444905192907428 / 555651378690884431 : ℝ) =
      11 * Real.log 2 + 24 * Real.log 3 + 3 * Real.log 5 - 19 * Real.log 7 +
        Real.log (10043694515229083980609582809101551 / 10043671125036485787345243347904000 : ℝ) := by
    have hsplit : (3524444905192907428 / 555651378690884431 : ℝ) =
        (((2 : ℝ) ^ 11 * (3 : ℝ) ^ 24 * (5 : ℝ) ^ 3) / (7 : ℝ) ^ 19) *
          (10043694515229083980609582809101551 / 10043671125036485787345243347904000 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_A_hi : Real.log (3524444905192907428 / 555651378690884431 : ℝ) ≤
      (1847337148291582164698123524096172128046975 / 10 ^ 42 : ℝ) := by
    rw [hlog_A_eq]; linarith only [hl2.2, hl3.2, hl5.2, hl7.1, hr_A_b]
  have hr_ml := PiTower.log_ratio_bounds
    (a := (24424754238972858036 : ℝ)) (b := 24424594424566707197)
    (by norm_num) (by norm_num) 3
  have hr_ml_b :
      (6543154024515880445497107609784772475671 / 10 ^ 45 : ℝ) ≤
        Real.log (24424754238972858036 / 24424594424566707197 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_ml.1
  have hlog_ml_eq : Real.log ml =
      6 * Real.log 2 + 9 * Real.log 3 - 19 * Real.log 5 + 9 * Real.log 7 -
        Real.log (24424754238972858036 / 24424594424566707197 : ℝ) := by
    have hsplit : ml = (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) /
        (24424754238972858036 / 24424594424566707197 : ℝ) := by
      dsimp only [ml]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_ml_hi : Real.log ml ≤
      (980258143468547191713901723635233381255277 / 10 ^ 42 : ℝ) := by
    rw [hlog_ml_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.2, hr_ml_b]
  have h1 : Real.log (3524444905192907428 / 555651378690884431 : ℝ) < ml * Real.log 2 := by
    have hm : ml * (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) ≤ ml * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2_42_lo (by positivity)
    have hn : (1847337148291582164698123524096172128046975 / 10 ^ 42 : ℝ) <
        ml * (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) := by
      norm_num [ml]
    exact lt_of_le_of_lt hlog_A_hi (lt_of_lt_of_le hn hm)
  have h2 : Real.log ml < Real.sqrt 2 * Real.log 2 := by
    have hm : (1414213562373095048801688724209698078569671 / 10 ^ 42 : ℝ) *
        (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) <
        Real.sqrt 2 * Real.log 2 :=
      mul_lt_mul hs2.1 hl2_42_lo (by norm_num) (Real.sqrt_nonneg 2)
    have hn : (980258143468547191713901723635233381255277 / 10 ^ 42 : ℝ) ≤
        (1414213562373095048801688724209698078569671 / 10 ^ 42 : ℝ) *
          (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) := by norm_num
    exact lt_of_le_of_lt (hlog_ml_hi.trans hn) hm
  exact lt_rpow_rpow_of_log_chain
    (a := 3524444905192907428 / 555651378690884431) (m := ml) (b := 2) (c := Real.sqrt 2)
    (by norm_num) (by positivity) (by norm_num) h1 h2

private theorem two_pow_two_sqrt2_lt_d35 :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < (32874283069270315 : ℝ) / 5182841894903913 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d42
  have hl2_42_hi : Real.log 2 ≤ (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
    hl2.2.trans (by norm_num)
  set mh : ℝ := (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) *
    (3253484206403469134 / 3253505494521393603 : ℝ)
  have hr_B := PiTower.log_ratio_bounds
    (a := (74946101400179844744850001630009 : ℝ)) (b := 74945926862439417068705287833600)
    (by norm_num) (by norm_num) 3
  have hr_B_b :
      (2328846202840822108627657464966949102777 / 10 ^ 45 : ℝ) ≤
        Real.log (74946101400179844744850001630009 / 74945926862439417068705287833600 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_B.1
  have hlog_B_eq : Real.log (32874283069270315 / 5182841894903913 : ℝ) =
      11 * Real.log 2 + 24 * Real.log 3 + 3 * Real.log 5 - 19 * Real.log 7 +
        Real.log (74946101400179844744850001630009 / 74945926862439417068705287833600 : ℝ) := by
    have hsplit : (32874283069270315 / 5182841894903913 : ℝ) =
        (((2 : ℝ) ^ 11 * (3 : ℝ) ^ 24 * (5 : ℝ) ^ 3) / (7 : ℝ) ^ 19) *
          (74946101400179844744850001630009 / 74945926862439417068705287833600 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_B_lo : (1847337148291582164698123524096172182791571 / 10 ^ 42 : ℝ) ≤
      Real.log (32874283069270315 / 5182841894903913 : ℝ) := by
    rw [hlog_B_eq]; linarith only [hl2.1, hl3.1, hl5.1, hl7.2, hr_B_b]
  have hr_mh := PiTower.log_ratio_bounds
    (a := (3253505494521393603 : ℝ)) (b := 3253484206403469134)
    (by norm_num) (by norm_num) 3
  have hr_mh_b :
      Real.log (3253505494521393603 / 3253484206403469134 : ℝ) ≤
        (6543154024515880445497107609784365224267 / 10 ^ 45 : ℝ) :=
    hr_mh.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_mh_eq : Real.log mh =
      6 * Real.log 2 + 9 * Real.log 3 - 19 * Real.log 5 + 9 * Real.log 7 -
        Real.log (3253505494521393603 / 3253484206403469134 : ℝ) := by
    have hsplit : mh = (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) /
        (3253505494521393603 / 3253484206403469134 : ℝ) := by
      dsimp only [mh]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_mh_lo : (980258143468547191713901723635233381662528 / 10 ^ 42 : ℝ) ≤ Real.log mh := by
    rw [hlog_mh_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.1, hr_mh_b]
  have h1 : Real.sqrt 2 * Real.log 2 < Real.log mh := by
    have hm : Real.sqrt 2 * Real.log 2 <
        (1414213562373095048801688724209698078569672 / 10 ^ 42 : ℝ) *
          (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
      mul_lt_mul hs2.2 hl2_42_hi (Real.log_pos (by norm_num)) (by norm_num)
    have hn : (1414213562373095048801688724209698078569672 / 10 ^ 42 : ℝ) *
        (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) ≤
        (980258143468547191713901723635233381662528 / 10 ^ 42 : ℝ) := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hn) hlog_mh_lo
  have h2 : mh * Real.log 2 < Real.log (32874283069270315 / 5182841894903913 : ℝ) := by
    have hm : mh * Real.log 2 ≤ mh * (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
      mul_le_mul_of_nonneg_left hl2_42_hi (by positivity)
    have hn : mh * (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) <
        (1847337148291582164698123524096172182791571 / 10 ^ 42 : ℝ) := by
      norm_num [mh]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_B_lo)
  exact rpow_rpow_lt_of_log_chain
    (m := mh) (d := 32874283069270315 / 5182841894903913) (b := 2) (c := Real.sqrt 2)
    (by positivity) (by norm_num) (by norm_num) h1 h2

/-- **Certified Farey-Convergent Bracket (`k = 36, 35`, `det = 1`) for `2 ^ (2 ^ √2)`:**
`3524444905192907428 / 555651378690884431 < 2 ^ (2 ^ √2) < 32874283069270315 / 5182841894903913`. -/
theorem two_pow_two_sqrt2_farey_bracket_quadrillion :
    (3524444905192907428 : ℝ) / 555651378690884431 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < (32874283069270315 : ℝ) / 5182841894903913 :=
  ⟨two_pow_two_sqrt2_gt_d36, two_pow_two_sqrt2_lt_d35⟩

/-- Every rational equal to `2 ^ (2 ^ √2)` satisfies `560,834,220,585,788,344 ≤ r.den`. -/
theorem two_pow_two_sqrt2_rat_den_ge_560834220585788344 :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) → 560834220585788344 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := two_pow_two_sqrt2_farey_bracket_quadrillion
  exact farey_bracket_den_ge
    (p₁ := 3524444905192907428) (q₁ := 555651378690884431)
    (p₂ := 32874283069270315) (q₂ := 5182841894903913)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi r hr

/-- Every rational equal to `2 ^ (2 ^ √2)` satisfies `10^{15} ≤ r.den`. -/
theorem two_pow_two_sqrt2_rat_den_ge_quadrillion :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) → 1000000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000000 ≤ 560834220585788344).trans
    (two_pow_two_sqrt2_rat_den_ge_560834220585788344 r hr)

/-! ### 3.3 `2 ^ (2 ^ (-√2))` (`≥ 12,192,037,191,085,186 > 10^{15} > 10^{12}`) -/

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

private theorem two_pow_two_neg_sqrt2_gt_d36 :
    (15633197197213160 : ℝ) / 12053053073703273 < (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d42
  have hl2_42_lo : (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) hl2.1
  have hl2_42_hi : Real.log 2 ≤ (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
    hl2.2.trans (by norm_num)
  set mh : ℝ := (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) *
    (195758868476532148 / 195760149361150763 : ℝ)
  have hr_A := PiTower.log_ratio_bounds
    (a := (76631471576305266043663442496 : ℝ)) (b := 76631247671148128509521484375)
    (by norm_num) (by norm_num) 3
  have hr_A_b :
      Real.log (76631471576305266043663442496 / 76631247671148128509521484375 : ℝ) ≤
        (2921847638318133677334609075836333464819 / 10 ^ 45 : ℝ) :=
    hr_A.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_A_eq : Real.log (15633197197213160 / 12053053073703273 : ℝ) =
      20 * Real.log 5 - 3 * Real.log 2 - 13 * Real.log 3 - 8 * Real.log 7 +
        Real.log (76631471576305266043663442496 / 76631247671148128509521484375 : ℝ) := by
    have hsplit : (15633197197213160 / 12053053073703273 : ℝ) =
        ((5 : ℝ) ^ 20 / ((2 : ℝ) ^ 3 * (3 : ℝ) ^ 13 * (7 : ℝ) ^ 8)) *
          (76631471576305266043663442496 / 76631247671148128509521484375 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_A_hi : Real.log (15633197197213160 / 12053053073703273 : ℝ) ≤
      (260078683721877452916157607220026925104937 / 10 ^ 42 : ℝ) := by
    rw [hlog_A_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.1, hr_A_b]
  have hr_mh := PiTower.log_ratio_bounds
    (a := (195760149361150763 : ℝ)) (b := 195758868476532148)
    (by norm_num) (by norm_num) 3
  have hr_mh_b :
      Real.log (195760149361150763 / 195758868476532148 : ℝ) ≤
        (6543154024515880445497107609781225026466 / 10 ^ 45 : ℝ) :=
    hr_mh.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_mh_eq : Real.log mh =
      6 * Real.log 2 + 9 * Real.log 3 - 19 * Real.log 5 + 9 * Real.log 7 -
        Real.log (195760149361150763 / 195758868476532148 : ℝ) := by
    have hsplit : mh = (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) /
        (195760149361150763 / 195758868476532148 : ℝ) := by
      dsimp only [mh]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_mh_lo : (980258143468547191713901723635233384802726 / 10 ^ 42 : ℝ) ≤ Real.log mh := by
    rw [hlog_mh_eq]; linarith only [hl2.1, hl3.1, hl5.2, hl7.1, hr_mh_b]
  have h1 : Real.sqrt 2 * Real.log 2 < Real.log mh := by
    have hm : Real.sqrt 2 * Real.log 2 <
        (1414213562373095048801688724209698078569672 / 10 ^ 42 : ℝ) *
          (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
      mul_lt_mul hs2.2 hl2_42_hi (Real.log_pos (by norm_num)) (by norm_num)
    have hn : (1414213562373095048801688724209698078569672 / 10 ^ 42 : ℝ) *
        (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) ≤
        (980258143468547191713901723635233384802726 / 10 ^ 42 : ℝ) := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hn) hlog_mh_lo
  have h2 : Real.log (15633197197213160 / 12053053073703273 : ℝ) < mh⁻¹ * Real.log 2 := by
    have hm : mh⁻¹ * (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) ≤
        mh⁻¹ * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2_42_lo (by positivity)
    have hn : (260078683721877452916157607220026925104937 / 10 ^ 42 : ℝ) <
        mh⁻¹ * (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) := by
      norm_num [mh]
    exact lt_of_le_of_lt hlog_A_hi (lt_of_lt_of_le hn hm)
  exact lt_rpow_rpow_neg_of_log_chain
    (a := 15633197197213160 / 12053053073703273) (mh := mh) (b := 2) (c := Real.sqrt 2)
    (by norm_num) (by positivity) (by norm_num) h1 h2

private theorem two_pow_two_neg_sqrt2_lt_d35 :
    (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) < (180266866911297 : ℝ) / 138984117381913 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hs2 := sqrt_two_bounds_d42
  have hl2_42_lo : (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) hl2.1
  have hl2_42_hi : Real.log 2 ≤ (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
    hl2.2.trans (by norm_num)
  set ml : ℝ := (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) *
    (745827195057339901 / 745832075135518368 : ℝ)
  have hr_B := PiTower.log_ratio_bounds
    (a := (13254597041408672696188765848 : ℝ)) (b := 13254558313552188873291015625)
    (by norm_num) (by norm_num) 3
  have hr_B_b :
      (2921847638318133677334609536079151755868 / 10 ^ 45 : ℝ) ≤
        Real.log (13254597041408672696188765848 / 13254558313552188873291015625 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_B.1
  have hlog_B_eq : Real.log (180266866911297 / 138984117381913 : ℝ) =
      20 * Real.log 5 - 3 * Real.log 2 - 13 * Real.log 3 - 8 * Real.log 7 +
        Real.log (13254597041408672696188765848 / 13254558313552188873291015625 : ℝ) := by
    have hsplit : (180266866911297 / 138984117381913 : ℝ) =
        ((5 : ℝ) ^ 20 / ((2 : ℝ) ^ 3 * (3 : ℝ) ^ 13 * (7 : ℝ) ^ 8)) *
          (13254597041408672696188765848 / 13254558313552188873291015625 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_B_lo : (260078683721877452916157607220487167923227 / 10 ^ 42 : ℝ) ≤
      Real.log (180266866911297 / 138984117381913 : ℝ) := by
    rw [hlog_B_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.2, hr_B_b]
  have hr_ml := PiTower.log_ratio_bounds
    (a := (745832075135518368 : ℝ)) (b := 745827195057339901)
    (by norm_num) (by norm_num) 3
  have hr_ml_b :
      (6543154024515880445497107609788066166517 / 10 ^ 45 : ℝ) ≤
        Real.log (745832075135518368 / 745827195057339901 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_ml.1
  have hlog_ml_eq : Real.log ml =
      6 * Real.log 2 + 9 * Real.log 3 - 19 * Real.log 5 + 9 * Real.log 7 -
        Real.log (745832075135518368 / 745827195057339901 : ℝ) := by
    have hsplit : ml = (((2 : ℝ) ^ 6 * (3 : ℝ) ^ 9 * (7 : ℝ) ^ 9) / (5 : ℝ) ^ 19) /
        (745832075135518368 / 745827195057339901 : ℝ) := by
      dsimp only [ml]; field_simp
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_ml_hi : Real.log ml ≤
      (980258143468547191713901723635233377961587 / 10 ^ 42 : ℝ) := by
    rw [hlog_ml_eq]; linarith only [hl2.2, hl3.2, hl5.1, hl7.2, hr_ml_b]
  have h1 : Real.log ml < Real.sqrt 2 * Real.log 2 := by
    have hm : (1414213562373095048801688724209698078569671 / 10 ^ 42 : ℝ) *
        (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) <
        Real.sqrt 2 * Real.log 2 :=
      mul_lt_mul hs2.1 hl2_42_lo (by norm_num) (Real.sqrt_nonneg 2)
    have hn : (980258143468547191713901723635233377961587 / 10 ^ 42 : ℝ) ≤
        (1414213562373095048801688724209698078569671 / 10 ^ 42 : ℝ) *
          (693147180559945309417232121458176568075500 / 10 ^ 42 : ℝ) := by norm_num
    exact lt_of_le_of_lt (hlog_ml_hi.trans hn) hm
  have h2 : ml⁻¹ * Real.log 2 < Real.log (180266866911297 / 138984117381913 : ℝ) := by
    have hm : ml⁻¹ * Real.log 2 ≤
        ml⁻¹ * (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) :=
      mul_le_mul_of_nonneg_left hl2_42_hi (by positivity)
    have hn : ml⁻¹ * (693147180559945309417232121458176568075501 / 10 ^ 42 : ℝ) <
        (260078683721877452916157607220487167923227 / 10 ^ 42 : ℝ) := by
      norm_num [ml]
    exact lt_of_le_of_lt hm (lt_of_lt_of_le hn hlog_B_lo)
  exact rpow_rpow_neg_lt_of_log_chain
    (ml := ml) (d := 180266866911297 / 138984117381913) (b := 2) (c := Real.sqrt 2)
    (by positivity) (by norm_num) (by norm_num) h1 h2

/-- **Certified Farey-Convergent Bracket (`k = 36, 35`, `det = 1`) for `2 ^ (2 ^ (-√2))`:**
`15633197197213160 / 12053053073703273 < 2 ^ (2 ^ (-√2)) < 180266866911297 / 138984117381913`. -/
theorem two_pow_two_neg_sqrt2_farey_bracket_quadrillion :
    (15633197197213160 : ℝ) / 12053053073703273 < (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) < (180266866911297 : ℝ) / 138984117381913 :=
  ⟨two_pow_two_neg_sqrt2_gt_d36, two_pow_two_neg_sqrt2_lt_d35⟩

/-- Every rational equal to `2 ^ (2 ^ (-√2))` satisfies `12,192,037,191,085,186 ≤ r.den`. -/
theorem two_pow_two_neg_sqrt2_rat_den_ge_12192037191085186 :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) → 12192037191085186 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := two_pow_two_neg_sqrt2_farey_bracket_quadrillion
  exact farey_bracket_den_ge
    (p₁ := 15633197197213160) (q₁ := 12053053073703273)
    (p₂ := 180266866911297) (q₂ := 138984117381913)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi r hr

/-- Every rational equal to `2 ^ (2 ^ (-√2))` satisfies `10^{15} ≤ r.den`. -/
theorem two_pow_two_neg_sqrt2_rat_den_ge_quadrillion :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) → 1000000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000000 ≤ 12192037191085186).trans
    (two_pow_two_neg_sqrt2_rat_den_ge_12192037191085186 r hr)

/-- Every rational equal to `2 ^ (2 ^ (-√2))` satisfies `10^{12} ≤ r.den`. -/
theorem two_pow_two_neg_sqrt2_rat_den_ge_trillion :
    ∀ r : ℚ, (r : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2)) → 1000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000 ≤ 12192037191085186).trans
    (two_pow_two_neg_sqrt2_rat_den_ge_12192037191085186 r hr)

/-! ### 3.4 `π ^ π` (`≥ 50,197,458,842,450,211 > 10^{15}`) -/

/-- Kernel-checked 37-decimal-digit enclosure of `Real.pi` via Machin's formula (`k = 13, 4`). -/
theorem pi_bounds_d37 :
    (31415926535897932384626433832795028841 / 10 ^ 37 : ℝ) < Real.pi ∧
      Real.pi < (31415926535897932384626433832795028842 / 10 ^ 37 : ℝ) := by
  have h5_lo := PiTower.sum_range_even_le_arctan (x := (1 / 5 : ℝ)) (by norm_num) 13
  have h5_hi := PiTower.arctan_le_sum_range_odd (x := (1 / 5 : ℝ)) (by norm_num) 13
  have h239_lo := PiTower.sum_range_even_le_arctan (x := (1 / 239 : ℝ)) (by norm_num) 4
  have h239_hi := PiTower.arctan_le_sum_range_odd (x := (1 / 239 : ℝ)) (by norm_num) 4
  rw [PiTower.pi_eq_machin]
  constructor
  · have hstep :
        (31415926535897932384626433832795028841 / 10 ^ 37 : ℝ) <
          16 * (∑ i ∈ range (2 * 13), (-1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
            4 * (∑ i ∈ range (2 * 4 + 1), (-1 : ℝ) ^ i * (1 / 239 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith
  · have hstep :
        16 * (∑ i ∈ range (2 * 13 + 1), (-1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
          4 * (∑ i ∈ range (2 * 4), (-1 : ℝ) ^ i * (1 / 239 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) <
          (31415926535897932384626433832795028842 / 10 ^ 37 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

/-- Kernel-checked 36-decimal-digit enclosure of `Real.log Real.pi`. -/
theorem log_pi_bounds_d36 :
    (1144729885849400174143427351353058711 / 10 ^ 36 : ℝ) < Real.log Real.pi ∧
      Real.log Real.pi < (1144729885849400174143427351353058712 / 10 ^ 36 : ℝ) := by
  set p_lo : ℝ := 31415926535897932384626433832795028841 / 10 ^ 37
  set p_hi : ℝ := 31415926535897932384626433832795028842 / 10 ^ 37
  have hpi := pi_bounds_d37
  have hp_lo_pos : 0 < p_lo := by norm_num [p_lo]
  have hp_hi_pos : 0 < p_hi := by norm_num [p_hi]
  have hlog_lo_lt : Real.log p_lo < Real.log Real.pi := Real.log_lt_log hp_lo_pos hpi.1
  have hlog_lt_hi : Real.log Real.pi < Real.log p_hi := Real.log_lt_log Real.pi_pos hpi.2
  have hl2 := log_two_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hrem := PiTower.log_ratio_bounds
    (a := (31415926535897932384626433832795028841 : ℝ))
    (b := 31415672302246093750000000000000000000)
    (by norm_num) (by norm_num) 4
  have hrem_lo : (8092541222607916136333497978829515774143 / 10 ^ 45 : ℝ) ≤
      Real.log (31415926535897932384626433832795028841 / 31415672302246093750000000000000000000 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hrem.1
  have hrem_hi : Real.log (31415926535897932384626433832795028841 /
      31415672302246093750000000000000000000 : ℝ) ≤
      (8092541222607916136333497978829515774144 / 10 ^ 45 : ℝ) :=
    hrem.2.trans (by norm_num [Finset.sum_range_succ])
  have hdecomp : Real.log p_lo =
      7 * Real.log 7 - 18 * Real.log 2 +
        Real.log (31415926535897932384626433832795028841 /
          31415672302246093750000000000000000000 : ℝ) := by
    have hsplit : p_lo = ((7 : ℝ) ^ 7 / (2 : ℝ) ^ 18) *
        (31415926535897932384626433832795028841 /
          31415672302246093750000000000000000000 : ℝ) := by
      dsimp only [p_lo]; norm_num
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hdiff : Real.log p_hi - Real.log p_lo ≤ (p_hi - p_lo) / p_lo := by
    rw [← Real.log_div hp_hi_pos.ne' hp_lo_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hp_hi_pos hp_lo_pos)
    have heq : p_hi / p_lo - 1 = (p_hi - p_lo) / p_lo := by
      field_simp [hp_lo_pos.ne']
    linarith
  have hdiff_num : (p_hi - p_lo) / p_lo ≤ (1 / 3 / 10 ^ 37 : ℝ) := by
    norm_num [p_lo, p_hi]
  constructor
  · have hstep : (1144729885849400174143427351353058711 / 10 ^ 36 : ℝ) ≤ Real.log p_lo := by
      rw [hdecomp]; linarith only [hl2.2, hl7.1, hrem_lo]
    exact lt_of_le_of_lt hstep hlog_lo_lt
  · have hstep : Real.log p_lo ≤
        (1144729885849400174143427351353058712 / 10 ^ 36 : ℝ) - (1 / 3 / 10 ^ 37 : ℝ) := by
      rw [hdecomp]; linarith only [hl2.1, hl7.2, hrem_hi]
    have hhi : Real.log p_hi ≤ (1144729885849400174143427351353058712 / 10 ^ 36 : ℝ) := by
      linarith only [hstep, hdiff, hdiff_num]
    exact lt_of_lt_of_le hlog_lt_hi hhi

private theorem pi_pow_pi_gt_d28 :
    (1701468661139207985 : ℝ) / 46663957359312812 < Real.pi ^ Real.pi := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hpi := pi_bounds_d37
  have hlpi := log_pi_bounds_d36
  have hr_A := PiTower.log_ratio_bounds
    (a := (128166386790104769287109375 : ℝ)) (b := 128166075658931839793510204)
    (by norm_num) (by norm_num) 3
  have hr_A_b :
      (24275596618317879087040233401216211 / 10 ^ 40 : ℝ) ≤
        Real.log (128166386790104769287109375 / 128166075658931839793510204 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr_A.1
  have hlog_A_eq : Real.log (1701468661139207985 / 46663957359312812 : ℝ) =
      3 * Real.log 3 + 14 * Real.log 5 - 4 * Real.log 2 - 10 * Real.log 7 -
        Real.log (128166386790104769287109375 / 128166075658931839793510204 : ℝ) := by
    have hsplit : (1701468661139207985 / 46663957359312812 : ℝ) =
        (((3 : ℝ) ^ 3 * (5 : ℝ) ^ 14) / ((2 : ℝ) ^ 4 * (7 : ℝ) ^ 10)) /
          (128166386790104769287109375 / 128166075658931839793510204 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_A_hi : Real.log (1701468661139207985 / 46663957359312812 : ℝ) ≤
      (3596274999729158198086001751646360378 / 10 ^ 36 : ℝ) := by
    rw [hlog_A_eq]; linarith only [hl2.1, hl3.2, hl5.2, hl7.1, hr_A_b]
  have hmul : Real.log (1701468661139207985 / 46663957359312812 : ℝ) <
      Real.pi * Real.log Real.pi := by
    have hm : (31415926535897932384626433832795028841 / 10 ^ 37 : ℝ) *
        (1144729885849400174143427351353058711 / 10 ^ 36 : ℝ) <
        Real.pi * Real.log Real.pi :=
      mul_lt_mul hpi.1 hlpi.1.le (by norm_num) Real.pi_pos.le
    have hn : (3596274999729158198086001751646360378 / 10 ^ 36 : ℝ) ≤
        (31415926535897932384626433832795028841 / 10 ^ 37 : ℝ) *
          (1144729885849400174143427351353058711 / 10 ^ 36 : ℝ) := by norm_num
    exact lt_of_le_of_lt (hlog_A_hi.trans hn) hm
  rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  exact (Real.exp_log (by norm_num)).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

private theorem pi_pow_pi_lt_d27 :
    Real.pi ^ Real.pi < (128839095050461718 : ℝ) / 3533501483137399 := by
  have hl2 := log_two_bounds_d62
  have hl3 := log_three_bounds_d62
  have hl5 := log_five_bounds_d62
  have hl7 := log_seven_bounds_d62
  have hpi := pi_bounds_d37
  have hlpi := log_pi_bounds_d36
  have hr_B := PiTower.log_ratio_bounds
    (a := (582303100858824298095703125 : ℝ)) (b := 582301687285021461712284512)
    (by norm_num) (by norm_num) 3
  have hr_B_b :
      Real.log (582303100858824298095703125 / 582301687285021461712284512 : ℝ) ≤
        (24275596618317879087040233399552911 / 10 ^ 40 : ℝ) :=
    hr_B.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog_B_eq : Real.log (128839095050461718 / 3533501483137399 : ℝ) =
      3 * Real.log 3 + 14 * Real.log 5 - 4 * Real.log 2 - 10 * Real.log 7 -
        Real.log (582303100858824298095703125 / 582301687285021461712284512 : ℝ) := by
    have hsplit : (128839095050461718 / 3533501483137399 : ℝ) =
        (((3 : ℝ) ^ 3 * (5 : ℝ) ^ 14) / ((2 : ℝ) ^ 4 * (7 : ℝ) ^ 10)) /
          (582303100858824298095703125 / 582301687285021461712284512 : ℝ) := by norm_num
    conv_lhs => rw [hsplit]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_B_lo : (3596274999729158198086001751646360543 / 10 ^ 36 : ℝ) ≤
      Real.log (128839095050461718 / 3533501483137399 : ℝ) := by
    rw [hlog_B_eq]; linarith only [hl2.2, hl3.1, hl5.1, hl7.2, hr_B_b]
  have hmul : Real.pi * Real.log Real.pi <
      Real.log (128839095050461718 / 3533501483137399 : ℝ) := by
    have hm : Real.pi * Real.log Real.pi <
        (31415926535897932384626433832795028842 / 10 ^ 37 : ℝ) *
          (1144729885849400174143427351353058712 / 10 ^ 36 : ℝ) :=
      mul_lt_mul hpi.2 hlpi.2.le (Real.log_pos (by linarith [Real.pi_gt_three])) (by norm_num)
    have hn : (31415926535897932384626433832795028842 / 10 ^ 37 : ℝ) *
        (1144729885849400174143427351353058712 / 10 ^ 36 : ℝ) ≤
        (3596274999729158198086001751646360543 / 10 ^ 36 : ℝ) := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hm hn) hlog_B_lo
  rw [Real.rpow_def_of_pos Real.pi_pos, mul_comm]
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log (by norm_num))

/-- **Certified Farey-Convergent Bracket (`k = 28, 27`, `det = 1`) for `π ^ π`:**
`1701468661139207985 / 46663957359312812 < Real.pi ^ Real.pi < 128839095050461718 / 3533501483137399`. -/
theorem pi_pow_pi_farey_bracket_quadrillion :
    (1701468661139207985 : ℝ) / 46663957359312812 < Real.pi ^ Real.pi ∧
      Real.pi ^ Real.pi < (128839095050461718 : ℝ) / 3533501483137399 :=
  ⟨pi_pow_pi_gt_d28, pi_pow_pi_lt_d27⟩

/-- Every rational equal to `Real.pi ^ Real.pi` satisfies `50,197,458,842,450,211 ≤ r.den`. -/
theorem pi_pow_pi_rat_den_ge_50197458842450211 :
    ∀ r : ℚ, (r : ℝ) = Real.pi ^ Real.pi → 50197458842450211 ≤ r.den := by
  intro r hr
  obtain ⟨hlo, hhi⟩ := pi_pow_pi_farey_bracket_quadrillion
  exact farey_bracket_den_ge
    (p₁ := 1701468661139207985) (q₁ := 46663957359312812)
    (p₂ := 128839095050461718) (q₂ := 3533501483137399)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi r hr

/-- Every rational equal to `Real.pi ^ Real.pi` satisfies `10^{15} ≤ r.den`. -/
theorem pi_pow_pi_rat_den_ge_quadrillion :
    ∀ r : ℚ, (r : ℝ) = Real.pi ^ Real.pi → 1000000000000000 ≤ r.den :=
  fun r hr => (by norm_num : 1000000000000000 ≤ 50197458842450211).trans
    (pi_pow_pi_rat_den_ge_50197458842450211 r hr)

/-! ## Section 4: O3 Sharpness & Witness Controls -/

/-- **O3 Sharpness Control (Mediant Attainment for `t_2`):**
The Farey mediant `41331182213664786755 / 28571229978834307253` lies strictly inside the `t_2`
bracket `(8487296299955454483 / 5867059239461209040, 32843885913709332272 / 22704170739373098213)`
and attains exact reduced denominator `r.den = 28,571,229,978,834,307,253`. -/
theorem o3_superRoot4_two_mediant_sharp :
    let r : ℚ := 41331182213664786755 / 28571229978834307253
    (8487296299955454483 : ℝ) / 5867059239461209040 < (r : ℝ) ∧
      (r : ℝ) < (32843885913709332272 : ℝ) / 22704170739373098213 ∧
      r.den = 28571229978834307253 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 8487296299955454483) (q₁ := 5867059239461209040)
    (p₂ := 32843885913709332272) (q₂ := 22704170739373098213)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · have hR : (((8487296299955454483 : ℚ) / 5867059239461209040 : ℚ) : ℝ) <
        ((41331182213664786755 / 28571229978834307253 : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h.1)
    simpa using hR
  · have hR : ((41331182213664786755 / 28571229978834307253 : ℚ) : ℝ) <
        (((32843885913709332272 : ℚ) / 22704170739373098213 : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h.2.1)
    simpa using hR
  · simpa using h.2.2

/-- **O3 Sharpness Witness (`r_* = (43 / 42) ^ 12`):**
Certifies that `2,510,789,123,886,640,128` is exact to the integer over `r ∈ (1, 3 / 2)` with
`28,571,229,978,834,307,253 ≤ r.den`. -/
theorem o3_rpow_degree_2510789123886640128_sharp_witness :
    let r_star : ℚ := ((43 : ℚ) / 42) ^ 12
    1 < r_star ∧
      r_star < 3 / 2 ∧
      r_star.den = 42 ^ 12 ∧
      28571229978834307253 ≤ r_star.den ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_star : ℝ) ^ (r_star : ℝ))}) =
        2510789123886640128 := by
  intro r_star
  have hr1 : 1 < r_star := by norm_num [r_star]
  have hr32 : r_star < 3 / 2 := by norm_num [r_star]
  have hrden : r_star.den = 42 ^ 12 := by
    dsimp only [r_star]
    rw [Rat.den_pow]
    norm_num
  have hden_ge : 28571229978834307253 ≤ r_star.den := by
    rw [hrden]
    norm_num
  have hd_le :
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_star : ℝ) ^ (r_star : ℝ))}) ≤
        2510789123886640128 := by
    refine rpow_degree_le_of_eq_pow (r := r_star) (s := 43 / 42) (k := 12)
      (d₀ := 2510789123886640128) (zero_lt_one.trans hr1) (by norm_num) rfl (by decide) ?_
    rw [hrden]
    norm_num
  have hd_ge :
      2510789123886640128 ≤
        Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {((r_star : ℝ) ^ (r_star : ℝ))}) :=
    rpow_degree_ge_2510789123886640128_of_Ioo_one_three_halves r_star hr1 hr32 hden_ge
  exact ⟨hr1, hr32, hrden, hden_ge, le_antisymm hd_le hd_ge⟩

end PiTower.Staging.W9B1TrillionFareyCousins
