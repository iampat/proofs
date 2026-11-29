import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.Tet2Tet3NonInt

/-!
# Round 6 Moonshot Track `R6.M2d`: Universal Farey-Neighbor Denominator Exclusion Engine, Gap-Free `(1, 3/2]` Height-4 Non-Integrality (`q ≤ 19,110`), Higher Rational Enclosures (`5/3, 7/4, 9/5`), & Lean-Kernel Denominator Bounds for `π^π` and `2^{2^{√2}}`

This module formalizes five connected moonshot results for Farey-neighbor rational exclusion,
effective rational-base height-4 power towers `^4 r`, and explicit denominator lower bounds on
`superRoot4 2`, `π ^ π`, and `2 ^ (2 ^ √2)`:

1. **Universal Farey-Neighbor Open-Interval Denominator Exclusion Engine (`S1_FareyExclusionEngine`):**
   - `farey_open_interval_den_ge_int` & `farey_open_interval_den_ge`: whenever `0 < q₁`, `0 < q₂`,
     and `(p₂ : ℤ) * q₁ - (p₁ : ℤ) * q₂ = 1`, every rational `r` strictly between `p₁ / q₁` and
     `p₂ / q₂` satisfies `q₁ + q₂ ≤ r.den`.
   - `farey_rat_dichotomy_of_den_lt`, `farey_real_dichotomy_of_strict_bracket`, and
     `farey_ne_rat_of_strict_bracket`: any real `x` strictly enclosed by unimodular Farey neighbors
     `p₁ / q₁ < x < p₂ / q₂` cannot equal any rational `r` with `r.den < q₁ + q₂`, and every such
     rational lies either at or below `p₁ / q₁` or at or above `p₂ / q₂`.
   - `farey_mediant_mem_and_den_eq`: proves the denominator bound `q₁ + q₂` is universally sharp
     via the reduced mediant `(p₁ + p₂) / (q₁ + q₂)`.

2. **Tight Farey-Convergent Bracket for `t_2 = superRoot4 2` & 100% Gap-Free `(1, 3/2]` Rational
   Height-4 Non-Integrality up to `q ≤ 19,110` (`S2_SuperRoot4FareyAndGapFree`):**
   - Pure kernel-checked logarithmic-chain certification (reusing 29-digit `IntervalBounds`
     logarithms + 2-to-3-term `log_ratio_bounds`) proving `^4 (27497 / 19008) < 2 < ^4 (149 / 103)`
     where `149 * 19008 - 27497 * 103 = 1` (exploiting the large partial quotient `a_6 = 184` of
     `t_2 = superRoot4 2 = [1; 2, 4, 5, 1, 1, 184, ...]`).
   - `superRoot4_two_farey_bounds`: `27497 / 19008 < superRoot4 2 < 149 / 103`.
   - `superRoot4_two_ne_rat_den_le_19110` and `tetration_four_ne_two_of_nonneg_rat_den_le_19110`:
     no rational `r` with `r.den ≤ 19110` equals `superRoot4 2`, and no non-negative rational `r`
     with `r.den ≤ 19110` satisfies `^4 r = 2`.
   - `tetration_four_not_int_on_Ioc_three_half_den_le_19110`: **100% gap-free** unconditional
     height-4 non-integrality `^4 r ∉ ℤ` for every rational `r ∈ (1, 3 / 2]` with `r.den ≤ 19110`
     (completely closing the `(1446 / 1000, 1447 / 1000)` gap from `R6.M2c` up to `q ≤ 19,110`).

3. **Higher Concrete Rational Height-4 Non-Integrality (`5/3`, `7/4`, `9/5` in `(3/2, 2)`)
   (`S3_HigherRationalEnclosures`):**
   - Pure kernel-checked strict consecutive-integer enclosures `5 < ^4 (5/3) < 6`,
     `11 < ^4 (7/4) < 12`, and `24 < ^4 (9/5) < 25`, yielding unconditional non-integrality
     `tetration_five_div_three_four_not_int`, `tetration_seven_div_four_four_not_int`, and
     `tetration_nine_div_five_four_not_int`.

4. **Lean-Kernel Farey Denominator Lower Bounds (`q > 10,000`) on `π ^ π` and `2 ^ (2 ^ √2)`
   (`S4_PiTowerAndSqrt2FareyBounds`):**
   - `pi_rpow_pi_farey_bounds` & `pi_rpow_pi_ne_rat_den_le_11640`:
     `230295 / 6316 < π ^ π < 194161 / 5325` (`194161 * 6316 - 230295 * 5325 = 1`), excluding all
     rationals of denominator `≤ 11,640` (and bonus `pi_rpow_pi_ne_rat_den_le_556647443347`
     extracted directly from `PiTower.tet2_pi_bounds_d25`, excluding all denominators `≤ 5.56 × 10^11`).
   - `two_tower_sqrt2_farey_bounds` & `two_tower_sqrt2_ne_rat_den_le_10932`:
     `62059 / 9784 < 2 ^ (2 ^ √2) < 7288 / 1149` (`7288 * 9784 - 62059 * 1149 = 1`), excluding all
     rationals of denominator `≤ 10,932`.

5. **Mandatory `O3` Sharpness & Necessity Witnesses (`S5_O3Witnesses`):**
   - `o3_farey_det_gt_one_fails`: determinant `2` (`1/3 < 1/2 < 1/1`, `den = 2 < 3 + 1`), showing
     unimodularity `det = 1` is strictly necessary in `farey_open_interval_den_ge`.
   - `o3_farey_bound_19111_attained` (plus `o3_farey_bound_11641_attained`,
     `o3_farey_bound_10933_attained`): exact mediant witnesses proving the denominator cutoffs
     `19,110`, `11,640`, and `10,932` are sharp to the single integer.
   - `o3_tetration_two_four_is_int`: `PiTower.tetration 2 4 = 65536 ∈ ℤ`, showing `r < 2` (`r ≤ 3/2`)
     is strictly necessary for height-4 non-integrality.

## O5 Novelty & Evidence Ledger (dated check 2026-11-29)
- Universal Farey-neighbor open-interval denominator exclusion engine, gap-free `(1, 3/2]`
  height-4 rational non-integrality up to `q ≤ 19,110`, higher rational enclosures (`5/3, 7/4, 9/5`),
  Lean-kernel Farey denominator exclusions for `π^π` and `2^(2^√2)`, and `O3` witnesses:
  **first formalization** (unconditional; zero conjectures).
- Prior art: J. Farey (1816), A.-L. Cauchy (1816), G. H. Hardy & E. M. Wright (*An Introduction to
  the Theory of Numbers*, Ch. III).
- Evidence class: **Lean kernel**. External / Human Gate: **no**. No `new mathematics` claim.
-/

namespace PiTower.MoonshotFareySuperRootAndRationalExclusion

open Finset PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Universal Farey-Neighbor Open-Interval Denominator Exclusion Engine -/

section S1_FareyExclusionEngine

/-- **Universal Farey-Neighbor Open-Interval Denominator Lower Bound (signed integer numerators):**
If `0 < q₁`, `0 < q₂`, and `p₂ * q₁ - p₁ * q₂ = 1`, then every rational `r` strictly inside
`(p₁ / q₁, p₂ / q₂)` has denominator `r.den ≥ q₁ + q₂`. -/
theorem farey_open_interval_den_ge_int {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1)
    {r : ℚ} (hlo : (p₁ : ℚ) / (q₁ : ℚ) < r) (hhi : r < (p₂ : ℚ) / (q₂ : ℚ)) :
    q₁ + q₂ ≤ r.den := by
  have hq₁Q : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast hq₁
  have hq₂Q : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast hq₂
  have hdQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hlo hhi
  have h1Q : (p₁ : ℚ) * (r.den : ℚ) < (r.num : ℚ) * (q₁ : ℚ) :=
    (div_lt_div_iff₀ hq₁Q hdQ).mp hlo
  have h2Q : (r.num : ℚ) * (q₂ : ℚ) < (p₂ : ℚ) * (r.den : ℚ) :=
    (div_lt_div_iff₀ hdQ hq₂Q).mp hhi
  have h1Z : p₁ * (r.den : ℤ) < r.num * (q₁ : ℤ) := by exact_mod_cast h1Q
  have h2Z : r.num * (q₂ : ℤ) < p₂ * (r.den : ℤ) := by exact_mod_cast h2Q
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
      (p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ)) * (r.den : ℤ) := by ring
  rw [halg, hdet, one_mul] at hsum
  exact_mod_cast (show (q₁ : ℤ) + (q₂ : ℤ) ≤ (r.den : ℤ) by linarith)

/-- **Universal Farey-Neighbor Open-Interval Denominator Lower Bound (`ℕ` numerators/denominators):**
If `0 < q₁`, `0 < q₂`, and `(p₂ : ℤ) * q₁ - (p₁ : ℤ) * q₂ = 1`, then every rational `r` strictly
between `p₁ / q₁` and `p₂ / q₂` satisfies `q₁ + q₂ ≤ r.den`. -/
theorem farey_open_interval_den_ge {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1)
    {r : ℚ} (hlo : (p₁ : ℚ) / (q₁ : ℚ) < r) (hhi : r < (p₂ : ℚ) / (q₂ : ℚ)) :
    q₁ + q₂ ≤ r.den :=
  farey_open_interval_den_ge_int hq₁ hq₂ hdet (by simpa using hlo) (by simpa using hhi)

/-- **Farey Rational Dichotomy:** Every rational `r` with `r.den < q₁ + q₂` avoids the open Farey
interval `(p₁ / q₁, p₂ / q₂)`, so either `r ≤ p₁ / q₁` or `p₂ / q₂ ≤ r`. -/
theorem farey_rat_dichotomy_of_den_lt {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1)
    {r : ℚ} (hden : r.den < q₁ + q₂) :
    r ≤ (p₁ : ℚ) / (q₁ : ℚ) ∨ (p₂ : ℚ) / (q₂ : ℚ) ≤ r := by
  by_contra hnot
  push Not at hnot
  have hge := farey_open_interval_den_ge hq₁ hq₂ hdet hnot.1 hnot.2
  omega

/-- **Farey Real Dichotomy from Strict Real Bracket:** If `p₁ / q₁ < x < p₂ / q₂` in `ℝ` with
unimodular Farey neighbors `(p₂ : ℤ) * q₁ - (p₁ : ℤ) * q₂ = 1`, then every rational `r` with
`r.den < q₁ + q₂` satisfies either `(r : ℝ) ≤ p₁ / q₁ < x` or `x < p₂ / q₂ ≤ (r : ℝ)`. -/
theorem farey_real_dichotomy_of_strict_bracket {x : ℝ} {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1)
    (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x) (hhi : x < (p₂ : ℝ) / (q₂ : ℝ))
    {r : ℚ} (hden : r.den < q₁ + q₂) :
    ((r : ℝ) ≤ (p₁ : ℝ) / (q₁ : ℝ) ∧ (p₁ : ℝ) / (q₁ : ℝ) < x) ∨
      (x < (p₂ : ℝ) / (q₂ : ℝ) ∧ (p₂ : ℝ) / (q₂ : ℝ) ≤ (r : ℝ)) := by
  rcases farey_rat_dichotomy_of_den_lt hq₁ hq₂ hdet hden with hle | hge
  · left
    refine ⟨?_, hlo⟩
    have hR : (r : ℝ) ≤ (((p₁ : ℚ) / (q₁ : ℚ) : ℚ) : ℝ) := by exact_mod_cast hle
    simpa using hR
  · right
    refine ⟨hhi, ?_⟩
    have hR : (((p₂ : ℚ) / (q₂ : ℚ) : ℚ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hge
    simpa using hR

/-- **Universal Farey-Neighbor Rational Exclusion:** If `p₁ / q₁ < x < p₂ / q₂` in `ℝ` with
unimodular Farey neighbors `(p₂ : ℤ) * q₁ - (p₁ : ℤ) * q₂ = 1`, then for EVERY rational `r : ℚ`
with `r.den < q₁ + q₂`, `x ≠ (r : ℝ)`. -/
theorem farey_ne_rat_of_strict_bracket {x : ℝ} {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1)
    (hlo : (p₁ : ℝ) / (q₁ : ℝ) < x) (hhi : x < (p₂ : ℝ) / (q₂ : ℝ))
    {r : ℚ} (hden : r.den < q₁ + q₂) :
    x ≠ (r : ℝ) := by
  rcases farey_real_dichotomy_of_strict_bracket hq₁ hq₂ hdet hlo hhi hden with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

/-- **Universal Sharpness of the Farey Denominator Bound (`q₁ + q₂`):**
For any unimodular Farey neighbors `p₁ / q₁`, `p₂ / q₂` (`0 < q₁`, `0 < q₂`,
`(p₂ : ℤ) * q₁ - (p₁ : ℤ) * q₂ = 1`), the mediant `m = (p₁ + p₂) / (q₁ + q₂)` lies strictly inside
`(p₁ / q₁, p₂ / q₂)` and has exact reduced denominator `m.den = q₁ + q₂`. -/
theorem farey_mediant_mem_and_den_eq {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1) :
    let m : ℚ := ((p₁ + p₂ : ℕ) : ℚ) / ((q₁ + q₂ : ℕ) : ℚ)
    (p₁ : ℚ) / (q₁ : ℚ) < m ∧ m < (p₂ : ℚ) / (q₂ : ℚ) ∧ m.den = q₁ + q₂ := by
  intro m
  have hqsum_pos : 0 < q₁ + q₂ := by omega
  have hq₁Q : (0 : ℚ) < (q₁ : ℚ) := by exact_mod_cast hq₁
  have hq₂Q : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast hq₂
  have hqsumQ : (0 : ℚ) < ((q₁ + q₂ : ℕ) : ℚ) := by exact_mod_cast hqsum_pos
  have hdetQ : (p₂ : ℚ) * (q₁ : ℚ) - (p₁ : ℚ) * (q₂ : ℚ) = 1 := by exact_mod_cast hdet
  have hlo : (p₁ : ℚ) / (q₁ : ℚ) < m := by
    dsimp only [m]
    rw [div_lt_div_iff₀ hq₁Q hqsumQ]
    push_cast
    linarith
  have hhi : m < (p₂ : ℚ) / (q₂ : ℚ) := by
    dsimp only [m]
    rw [div_lt_div_iff₀ hqsumQ hq₂Q]
    push_cast
    linarith
  have hcop : Nat.Coprime (p₁ + p₂) (q₁ + q₂) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g : ℕ := Nat.gcd (p₁ + p₂) (q₁ + q₂)
    have hg1 : (g : ℤ) ∣ ((p₁ + p₂ : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hg2 : (g : ℤ) ∣ ((q₁ + q₂ : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hcomb : (p₂ : ℤ) * ((q₁ + q₂ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) * (q₂ : ℤ) = 1 := by
      push_cast; linarith
    have hgdvd1 : (g : ℤ) ∣ 1 := by
      rw [← hcomb]
      exact dvd_sub (dvd_mul_of_dvd_right hg2 _) (dvd_mul_of_dvd_left hg1 _)
    have hg_nat : g ∣ 1 := Int.natCast_dvd_natCast.mp hgdvd1
    exact Nat.eq_one_of_dvd_one hg_nat
  let m' : ℚ :=
    { num := ((p₁ + p₂ : ℕ) : ℤ)
      den := q₁ + q₂
      den_nz := hqsum_pos.ne'
      reduced := by rw [Int.natAbs_natCast]; exact hcop }
  have hm_eq : m = m' := by
    have hnum_div := Rat.num_div_den m'
    simpa [m, m'] using hnum_div
  refine ⟨hlo, hhi, ?_⟩
  rw [hm_eq]

end S1_FareyExclusionEngine

/-! ## Section 2: Certified Logarithmic Primitives, Tight Farey Bracket for `t_2 = superRoot4 2`, & Gap-Free `(1, 3/2]` Height-4 Non-Integrality (`q ≤ 19,110`) -/

section S2_SuperRoot4FareyAndGapFree

/-! ### Reusable Pure-Logarithm Enclosures (Built Directly on 29-Digit `IntervalBounds`) -/

/-- 20-decimal-digit enclosure of `Real.log 2` via `2 = (4 / 3) ^ 2 * (9 / 8)`. -/
theorem log_two_bounds_d20 :
    (69314718055994530941 / 10 ^ 20 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (69314718055994530942 / 10 ^ 20 : ℝ) := by
  have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
  have hlog : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h43 := PiTower.log_four_div_three_bounds
  have h98 := PiTower.log_nine_div_eight_bounds
  rw [hlog]
  constructor <;> linarith

/-- 20-decimal-digit enclosure of `Real.log 3` via `3 = (4 / 3) ^ 3 * (9 / 8) ^ 2`. -/
theorem log_three_bounds_d20 :
    (109861228866810969139 / 10 ^ 20 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (109861228866810969140 / 10 ^ 20 : ℝ) := by
  have h3 : (3 : ℝ) = (4 / 3 : ℝ) ^ 3 * (9 / 8 : ℝ) ^ 2 := by norm_num
  have hlog : Real.log 3 = 3 * Real.log (4 / 3) + 2 * Real.log (9 / 8) := by
    rw [h3, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have h43 := PiTower.log_four_div_three_bounds
  have h98 := PiTower.log_nine_div_eight_bounds
  rw [hlog]
  constructor <;> linarith

/-- 20-decimal-digit enclosure of `Real.log 5` via `5 = (4 / 3) ^ 4 * (9 / 8) ^ 2 * (5 / 4)`. -/
theorem log_five_bounds_d20 :
    (160943791243410037460 / 10 ^ 20 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ (160943791243410037461 / 10 ^ 20 : ℝ) := by
  have h5 : (5 : ℝ) = (4 / 3 : ℝ) ^ 4 * (9 / 8 : ℝ) ^ 2 * (5 / 4 : ℝ) := by norm_num
  have hlog : Real.log 5 = 4 * Real.log (4 / 3) + 2 * Real.log (9 / 8) + Real.log (5 / 4) := by
    rw [h5, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have h43 := PiTower.log_four_div_three_bounds
  have h98 := PiTower.log_nine_div_eight_bounds
  have h54 := PiTower.log_five_div_four_bounds
  rw [hlog]
  constructor <;> linarith

/-- Pure-logarithm upper-bound propagation for `PiTower.tetration x 4 < y`:
given intermediate positive bounds `u2, u3` with `x log x < log u2`, `u2 log x < log u3`, and
`u3 log x < log y`, we immediately obtain `^4 x < y` without any exponential Taylor expansion. -/
private theorem tetration_four_lt_of_log_chain {x u2 u3 y : ℝ}
    (hx : 1 < x) (hu2 : 0 < u2) (hu3 : 0 < u3) (hy : 0 < y)
    (h1 : x * Real.log x < Real.log u2)
    (h2 : u2 * Real.log x < Real.log u3)
    (h3 : u3 * Real.log x < Real.log y) :
    PiTower.tetration x 4 < y := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have ht2 : PiTower.tetration x 2 < u2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    exact (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log hu2)
  have ht3 : PiTower.tetration x 3 < u3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    have hmul : PiTower.tetration x 2 * Real.log x < Real.log u3 :=
      (mul_lt_mul_of_pos_right ht2 hlogx).trans h2
    exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hu3)
  rw [PiTower.tetration_exp_log hxpos 3]
  have hmul : PiTower.tetration x 3 * Real.log x < Real.log y :=
    (mul_lt_mul_of_pos_right ht3 hlogx).trans h3
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hy)

/-- Pure-logarithm lower-bound propagation for `y < PiTower.tetration x 4`:
given intermediate positive bounds `l2, l3` with `log l2 < x log x`, `log l3 < l2 log x`, and
`log y < l3 log x`, we immediately obtain `y < ^4 x` without any exponential Taylor expansion. -/
private theorem lt_tetration_four_of_log_chain {x l2 l3 y : ℝ}
    (hx : 1 < x) (hl2 : 0 < l2) (hl3 : 0 < l3) (hy : 0 < y)
    (h1 : Real.log l2 < x * Real.log x)
    (h2 : Real.log l3 < l2 * Real.log x)
    (h3 : Real.log y < l3 * Real.log x) :
    y < PiTower.tetration x 4 := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have ht2 : l2 < PiTower.tetration x 2 := by
    rw [PiTower.tetration_exp_log hxpos 1, PiTower.tetration_one]
    exact (Real.exp_log hl2).symm.trans_lt (Real.exp_lt_exp.mpr h1)
  have ht3 : l3 < PiTower.tetration x 3 := by
    rw [PiTower.tetration_exp_log hxpos 2]
    have hmul : Real.log l3 < PiTower.tetration x 2 * Real.log x :=
      h2.trans (mul_lt_mul_of_pos_right ht2 hlogx)
    exact (Real.exp_log hl3).symm.trans_lt (Real.exp_lt_exp.mpr hmul)
  rw [PiTower.tetration_exp_log hxpos 3]
  have hmul : Real.log y < PiTower.tetration x 3 * Real.log x :=
    h3.trans (mul_lt_mul_of_pos_right ht3 hlogx)
  exact (Real.exp_log hy).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

/-! ### Certified Farey-Convergent Bounds on `t_2 = superRoot4 2` (`27497 / 19008` and `149 / 103`) -/

/-- Certified upper bound `PiTower.tetration (27497 / 19008) 4 < 2` via 2-to-3-term `log_ratio_bounds`
around 5-smooth anchors `45 / 32`, `128 / 75`, and `15 / 8`. -/
theorem tetration_27497_div_19008_four_lt_two :
    PiTower.tetration (27497 / 19008 : ℝ) 4 < 2 := by
  have hl2 := log_two_bounds_d20
  have hl3 := log_three_bounds_d20
  have hl5 := log_five_bounds_d20
  -- 1. Upper bound on `log (27497 / 19008)` via `27497 / 19008 = (45 / 32) * (27497 / 26730)`.
  have hrx := PiTower.log_ratio_bounds (a := (27497 : ℝ)) (b := 26730)
    (by norm_num) (by norm_num) 3
  have hrx_hi : Real.log (27497 / 26730 : ℝ) ≤ (282903776620 / 10 ^ 13 : ℝ) :=
    hrx.2.trans (by norm_num [Finset.sum_range_succ])
  have hlogx_eq : Real.log (27497 / 19008 : ℝ) =
      2 * Real.log 3 + Real.log 5 - 5 * Real.log 2 + Real.log (27497 / 26730 : ℝ) := by
    have hsplit : (27497 / 19008 : ℝ) = ((3 : ℝ) ^ 2 * 5 / (2 : ℝ) ^ 5) * (27497 / 26730 : ℝ) := by
      norm_num
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlogx_hi : Real.log (27497 / 19008 : ℝ) ≤ (3692169646326 / 10 ^ 13 : ℝ) := by
    rw [hlogx_eq]; linarith
  -- 2. Lower bound on `log (105568 / 61883)` via `105568 / 61883 = (128 / 75) / (247532 / 247425)`.
  have hru2 := PiTower.log_ratio_bounds (a := (247532 : ℝ)) (b := 247425)
    (by norm_num) (by norm_num) 2
  have hru2_hi : Real.log (247532 / 247425 : ℝ) ≤ (43236079768 / 10 ^ 14 : ℝ) :=
    hru2.2.trans (by norm_num [Finset.sum_range_succ])
  have hlogu2_eq : Real.log (105568 / 61883 : ℝ) =
      7 * Real.log 2 - Real.log 3 - 2 * Real.log 5 - Real.log (247532 / 247425 : ℝ) := by
    have hsplit : (105568 / 61883 : ℝ) =
        ((2 : ℝ) ^ 7 / (3 * (5 : ℝ) ^ 2)) / (247532 / 247425 : ℝ) := by norm_num
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num; ring
  have hlogu2_lo : (53410978958562 / 10 ^ 14 : ℝ) ≤ Real.log (105568 / 61883 : ℝ) := by
    rw [hlogu2_eq]; linarith
  -- 3. Lower bound on `log (67483 / 35946)` via `67483 / 35946 = (15 / 8) * (269932 / 269595)`.
  have hru3 := PiTower.log_ratio_bounds (a := (269932 : ℝ)) (b := 269595)
    (by norm_num) (by norm_num) 2
  have hru3_lo : (124924255441 / 10 ^ 14 : ℝ) ≤ Real.log (269932 / 269595 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hru3.1
  have hlogu3_eq : Real.log (67483 / 35946 : ℝ) =
      Real.log 3 + Real.log 5 - 3 * Real.log 2 + Real.log (269932 / 269595 : ℝ) := by
    have hsplit : (67483 / 35946 : ℝ) = ((3 * 5 : ℝ) / (2 : ℝ) ^ 3) * (269932 / 269595 : ℝ) := by
      norm_num
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogu3_lo : (62985790197678 / 10 ^ 14 : ℝ) ≤ Real.log (67483 / 35946 : ℝ) := by
    rw [hlogu3_eq]; linarith
  -- 4. Close all three logarithmic chain inequalities by `linarith`.
  exact tetration_four_lt_of_log_chain
    (x := 27497 / 19008) (u2 := 105568 / 61883) (u3 := 67483 / 35946) (y := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith)

/-- Certified lower bound `2 < PiTower.tetration (149 / 103) 4` via 2-to-3-term `log_ratio_bounds`
around 5-smooth anchors `45 / 32`, `128 / 75`, and `15 / 8`. -/
theorem two_lt_tetration_149_div_103_four :
    (2 : ℝ) < PiTower.tetration (149 / 103 : ℝ) 4 := by
  have hl2 := log_two_bounds_d20
  have hl3 := log_three_bounds_d20
  have hl5 := log_five_bounds_d20
  -- 1. Lower bound on `log (149 / 103)` via `149 / 103 = (45 / 32) * (4768 / 4635)`.
  have hrx := PiTower.log_ratio_bounds (a := (4768 : ℝ)) (b := 4635)
    (by norm_num) (by norm_num) 3
  have hrx_lo : (282907307451 / 10 ^ 13 : ℝ) ≤ Real.log (4768 / 4635 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hrx.1
  have hlogx_eq : Real.log (149 / 103 : ℝ) =
      2 * Real.log 3 + Real.log 5 - 5 * Real.log 2 + Real.log (4768 / 4635 : ℝ) := by
    have hsplit : (149 / 103 : ℝ) = ((3 : ℝ) ^ 2 * 5 / (2 : ℝ) ^ 5) * (4768 / 4635 : ℝ) := by
      norm_num
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlogx_lo : (3692173177156 / 10 ^ 13 : ℝ) ≤ Real.log (149 / 103 : ℝ) := by
    rw [hlogx_eq]; linarith
  -- 2. Upper bound on `log (12629 / 7403)` via `12629 / 7403 = (128 / 75) / (947584 / 947175)`.
  have hrl2 := PiTower.log_ratio_bounds (a := (947584 : ℝ)) (b := 947175)
    (by norm_num) (by norm_num) 2
  have hrl2_lo : (43171718023 / 10 ^ 14 : ℝ) ≤ Real.log (947584 / 947175 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hrl2.1
  have hlogl2_eq : Real.log (12629 / 7403 : ℝ) =
      7 * Real.log 2 - Real.log 3 - 2 * Real.log 5 - Real.log (947584 / 947175 : ℝ) := by
    have hsplit : (12629 / 7403 : ℝ) =
        ((2 : ℝ) ^ 7 / (3 * (5 : ℝ) ^ 2)) / (947584 / 947175 : ℝ) := by norm_num
    rw [hsplit, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num; ring
  have hlogl2_hi : Real.log (12629 / 7403 : ℝ) ≤ (53411043320308 / 10 ^ 14 : ℝ) := by
    rw [hlogl2_eq]; linarith
  -- 3. Upper bound on `log (11005 / 5862)` via `11005 / 5862 = (15 / 8) * (8804 / 8793)`.
  have hrl3 := PiTower.log_ratio_bounds (a := (8804 : ℝ)) (b := 8793)
    (by norm_num) (by norm_num) 2
  have hrl3_hi : Real.log (8804 / 8793 : ℝ) ≤ (125021326736 / 10 ^ 14 : ℝ) :=
    hrl3.2.trans (by norm_num [Finset.sum_range_succ])
  have hlogl3_eq : Real.log (11005 / 5862 : ℝ) =
      Real.log 3 + Real.log 5 - 3 * Real.log 2 + Real.log (8804 / 8793 : ℝ) := by
    have hsplit : (11005 / 5862 : ℝ) = ((3 * 5 : ℝ) / (2 : ℝ) ^ 3) * (8804 / 8793 : ℝ) := by
      norm_num
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogl3_hi : Real.log (11005 / 5862 : ℝ) ≤ (62985887268974 / 10 ^ 14 : ℝ) := by
    rw [hlogl3_eq]; linarith
  -- 4. Close all three logarithmic chain inequalities by `linarith`.
  exact lt_tetration_four_of_log_chain
    (x := 149 / 103) (l2 := 12629 / 7403) (l3 := 11005 / 5862) (y := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith)

/-- **Tight Farey-Convergent Enclosure of `t_2 = superRoot4 2`:**
`27497 / 19008 < superRoot4 2 < 149 / 103`, where `149 * 19008 - 27497 * 103 = 1`. -/
theorem superRoot4_two_farey_bounds :
    (27497 : ℝ) / 19008 < superRoot4 2 ∧ superRoot4 2 < (149 : ℝ) / 103 :=
  ⟨(lt_superRoot4_iff (by norm_num) (by norm_num)).mpr tetration_27497_div_19008_four_lt_two,
   (superRoot4_lt_iff (by norm_num) (by norm_num)).mpr two_lt_tetration_149_div_103_four⟩

/-- **Lean-Kernel Denominator Exclusion for `t_2 = superRoot4 2` (`q ≤ 19,110`):**
No rational number `r` of denominator `≤ 19,110` equals `superRoot4 2`. -/
theorem superRoot4_two_ne_rat_den_le_19110 (r : ℚ) (hr : r.den ≤ 19110) :
    superRoot4 2 ≠ (r : ℝ) := by
  obtain ⟨hlo, hhi⟩ := superRoot4_two_farey_bounds
  exact farey_ne_rat_of_strict_bracket
    (p₁ := 27497) (q₁ := 19008) (p₂ := 149) (q₂ := 103)
    (by decide) (by decide) (by norm_num) hlo hhi (by omega)

/-- **Non-Negative Rational Exclusion for `^4 r = 2` (`q ≤ 19,110`):**
No non-negative rational `r : ℚ` with `r.den ≤ 19,110` satisfies `PiTower.tetration (r : ℝ) 4 = 2`. -/
theorem tetration_four_ne_two_of_nonneg_rat_den_le_19110 (r : ℚ) (hr0 : 0 ≤ r)
    (hden : r.den ≤ 19110) :
    PiTower.tetration (r : ℝ) 4 ≠ 2 := by
  by_cases hr1 : 1 < r
  · intro heq
    have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hsr : (r : ℝ) = superRoot4 2 := superRoot4_unique (by norm_num) hr1_R heq
    exact superRoot4_two_ne_rat_den_le_19110 r hden hsr.symm
  · push Not at hr1
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · have h0 : PiTower.tetration (0 : ℝ) 4 = 1 := by simp [PiTower.tetration]
      rw [Rat.cast_zero, h0]; norm_num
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

/-- **100% Gap-Free Rational Height-4 Non-Integrality on `(1, 3 / 2]` (`q ≤ 19,110`):**
For EVERY rational `r ∈ (1, 3 / 2]` with `r.den ≤ 19,110`, `PiTower.tetration (r : ℝ) 4` is not an
integer (completely closing the `(1446 / 1000, 1447 / 1000)` gap around `t_2 = superRoot4 2`). -/
theorem tetration_four_not_int_on_Ioc_three_half_den_le_19110 (r : ℚ)
    (hr1 : 1 < r) (hrhi : r ≤ 3 / 2) (hden : r.den ≤ 19110) :
    ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := by
  have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrhi_R : (r : ℝ) ≤ 3 / 2 := by
    have hq : (r : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast hrhi
    simpa using hq
  obtain ⟨hlo_sr, hhi_sr⟩ := superRoot4_two_farey_bounds
  rcases farey_real_dichotomy_of_strict_bracket
      (p₁ := 27497) (q₁ := 19008) (p₂ := 149) (q₂ := 103)
      (by decide) (by decide) (by norm_num) hlo_sr hhi_sr (r := r) (by omega) with
    ⟨hr_le, _⟩ | ⟨_, hge_r⟩
  · -- Branch 1: `1 < r ≤ 27497 / 19008` ⇒ `1 < ^4 r < 2`.
    have h1 : (1 : ℝ) < PiTower.tetration (r : ℝ) 4 := PiTower.one_lt_tetration hr1_R (by decide)
    have h2 : PiTower.tetration (r : ℝ) 4 < 2 :=
      lt_of_le_of_lt
        (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hr_le)
        tetration_27497_div_19008_four_lt_two
    exact PiTower.not_exists_int_of_strict_bracket (k := 1) (by simpa using h1) (by simpa using h2)
  · -- Branch 2: `149 / 103 ≤ r ≤ 3 / 2` ⇒ `2 < ^4 r < 3`.
    have h1 : (2 : ℝ) < PiTower.tetration (r : ℝ) 4 :=
      lt_of_lt_of_le two_lt_tetration_149_div_103_four
        (tetration_four_strictMonoOn_Ici_one.monotoneOn (by norm_num) hr1_R.le hge_r)
    have h2 : PiTower.tetration (r : ℝ) 4 < 3 :=
      lt_of_le_of_lt
        (tetration_four_strictMonoOn_Ici_one.monotoneOn hr1_R.le (by norm_num) hrhi_R)
        tetration_three_div_two_four_lt_three
    exact PiTower.not_exists_int_of_strict_bracket (k := 2) (by simpa using h1) (by simpa using h2)

end S2_SuperRoot4FareyAndGapFree

/-! ## Section 3: Higher Concrete Rational Height-4 Non-Integrality (`5/3`, `7/4`, `9/5` in `(3/2, 2)`) -/

section S3_HigherRationalEnclosures

/-- Certified strict integer bracket `5 < PiTower.tetration (5 / 3) 4 < 6` (`^4 (5/3) ≈ 5.4226`). -/
theorem tetration_five_div_three_four_bounds :
    (5 : ℝ) < PiTower.tetration (5 / 3 : ℝ) 4 ∧ PiTower.tetration (5 / 3 : ℝ) 4 < 6 := by
  have hl2 := log_two_bounds_d20
  have hl3 := log_three_bounds_d20
  have hl5 := log_five_bounds_d20
  have hlog53 : Real.log (5 / 3 : ℝ) = Real.log 5 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  constructor
  · -- Lower chain: `l2 = 125 / 54`, `l3 = 16 / 5`, `y = 5` (all 5-smooth!).
    have hlog_l2 : Real.log (125 / 54 : ℝ) = 3 * Real.log 5 - Real.log 2 - 3 * Real.log 3 := by
      have hs : (125 / 54 : ℝ) = (5 : ℝ) ^ 3 / (2 * (3 : ℝ) ^ 3) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num; ring
    have hlog_l3 : Real.log (16 / 5 : ℝ) = 4 * Real.log 2 - Real.log 5 := by
      have hs : (16 / 5 : ℝ) = (2 : ℝ) ^ 4 / 5 := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    exact lt_tetration_four_of_log_chain
      (x := 5 / 3) (l2 := 125 / 54) (l3 := 16 / 5) (y := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlog53, hlog_l2]; linarith)
      (by rw [hlog53, hlog_l3]; linarith)
      (by rw [hlog53]; linarith)
  · -- Upper chain: `u2 = 12 / 5`, `u3 = 125 / 36`, `y = 6` (all 5-smooth!).
    have hlog_u2 : Real.log (12 / 5 : ℝ) = 2 * Real.log 2 + Real.log 3 - Real.log 5 := by
      have hs : (12 / 5 : ℝ) = ((2 : ℝ) ^ 2 * 3) / 5 := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlog_u3 : Real.log (125 / 36 : ℝ) = 3 * Real.log 5 - 2 * Real.log 2 - 2 * Real.log 3 := by
      have hs : (125 / 36 : ℝ) = (5 : ℝ) ^ 3 / ((2 : ℝ) ^ 2 * (3 : ℝ) ^ 2) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num; ring
    have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      have hs : (6 : ℝ) = 2 * 3 := by norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity)]
    exact tetration_four_lt_of_log_chain
      (x := 5 / 3) (u2 := 12 / 5) (u3 := 125 / 36) (y := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlog53, hlog_u2]; linarith)
      (by rw [hlog53, hlog_u3]; linarith)
      (by rw [hlog53, hlog6]; linarith)

/-- Unconditional height-4 non-integrality at `r = 5 / 3`. -/
theorem tetration_five_div_three_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (5 / 3 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_five_div_three_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 5) (by simpa using hlo) (by simpa using hhi)

/-- Certified strict integer bracket `11 < PiTower.tetration (7 / 4) 4 < 12` (`^4 (7/4) ≈ 11.9800`). -/
theorem tetration_seven_div_four_four_bounds :
    (11 : ℝ) < PiTower.tetration (7 / 4 : ℝ) 4 ∧ PiTower.tetration (7 / 4 : ℝ) 4 < 12 := by
  have hl2 := log_two_bounds_d20
  have hl3 := log_three_bounds_d20
  have hl5 := log_five_bounds_d20
  -- Shared 8-digit enclosure of `log (7 / 4)` via `7 / 4 = (9 / 5) / (36 / 35)`.
  have hr74 := PiTower.log_ratio_bounds (a := (36 : ℝ)) (b := 35) (by norm_num) (by norm_num) 2
  have hr74_lo : (2817087 / 10 ^ 8 : ℝ) ≤ Real.log (36 / 35 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ]) hr74.1
  have hr74_hi : Real.log (36 / 35 : ℝ) ≤ (2817088 / 10 ^ 8 : ℝ) :=
    hr74.2.trans (by norm_num [Finset.sum_range_succ])
  have hlog74_eq : Real.log (7 / 4 : ℝ) = 2 * Real.log 3 - Real.log 5 - Real.log (36 / 35 : ℝ) := by
    have hs : (7 / 4 : ℝ) = ((3 : ℝ) ^ 2 / 5) / (36 / 35 : ℝ) := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlog74_lo : (55961578 / 10 ^ 8 : ℝ) ≤ Real.log (7 / 4 : ℝ) := by rw [hlog74_eq]; linarith
  have hlog74_hi : Real.log (7 / 4 : ℝ) ≤ (55961580 / 10 ^ 8 : ℝ) := by rw [hlog74_eq]; linarith
  constructor
  · -- Lower chain: `l2 = 133 / 50`, `l3 = 108 / 25`, `y = 11`.
    have hrl2 := PiTower.log_ratio_bounds (a := (400 : ℝ)) (b := 399) (by norm_num) (by norm_num) 1
    have hrl2_lo : (250312 / 10 ^ 8 : ℝ) ≤ Real.log (400 / 399 : ℝ) :=
      le_trans (by norm_num [Finset.sum_range_succ]) hrl2.1
    have hlog_l2 : Real.log (133 / 50 : ℝ) = 3 * Real.log 2 - Real.log 3 - Real.log (400 / 399 : ℝ) := by
      have hs : (133 / 50 : ℝ) = ((2 : ℝ) ^ 3 / 3) / (400 / 399 : ℝ) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlog_l2_hi : Real.log (133 / 50 : ℝ) ≤ (97832614 / 10 ^ 8 : ℝ) := by
      rw [hlog_l2]; linarith
    have hlog_l3 : Real.log (108 / 25 : ℝ) = 2 * Real.log 2 + 3 * Real.log 3 - 2 * Real.log 5 := by
      have hs : (108 / 25 : ℝ) = ((2 : ℝ) ^ 2 * (3 : ℝ) ^ 3) / (5 : ℝ) ^ 2 := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
    have hr11 := PiTower.log_ratio_bounds (a := (11 : ℝ)) (b := 10) (by norm_num) (by norm_num) 2
    have hr11_hi : Real.log (11 / 10 : ℝ) ≤ (95311 / 10 ^ 6 : ℝ) :=
      hr11.2.trans (by norm_num [Finset.sum_range_succ])
    have hlog11 : Real.log (11 : ℝ) = Real.log 2 + Real.log 5 + Real.log (11 / 10 : ℝ) := by
      have hs : (11 : ℝ) = (2 * 5 : ℝ) * (11 / 10 : ℝ) := by norm_num
      conv_lhs => rw [hs]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have hlog11_hi : Real.log (11 : ℝ) ≤ (2397897 / 10 ^ 6 : ℝ) := by rw [hlog11]; linarith
    exact lt_tetration_four_of_log_chain
      (x := 7 / 4) (l2 := 133 / 50) (l3 := 108 / 25) (y := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by rw [hlog_l3]; linarith) (by linarith)
  · -- Upper chain: `u2 = 2663 / 1000`, `u3 = 4439 / 1000`, `y = 12`.
    have hru2 := PiTower.log_ratio_bounds (a := (8000 : ℝ)) (b := 7989) (by norm_num) (by norm_num) 1
    have hru2_hi : Real.log (8000 / 7989 : ℝ) ≤ (137595 / 10 ^ 8 : ℝ) :=
      hru2.2.trans (by norm_num [Finset.sum_range_succ])
    have hlog_u2 : Real.log (2663 / 1000 : ℝ) =
        3 * Real.log 2 - Real.log 3 - Real.log (8000 / 7989 : ℝ) := by
      have hs : (2663 / 1000 : ℝ) = ((2 : ℝ) ^ 3 / 3) / (8000 / 7989 : ℝ) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlog_u2_lo : (97945330 / 10 ^ 8 : ℝ) ≤ Real.log (2663 / 1000 : ℝ) := by
      rw [hlog_u2]; linarith
    have hru3 := PiTower.log_ratio_bounds (a := (40000 : ℝ)) (b := 39951) (by norm_num) (by norm_num) 1
    have hru3_hi : Real.log (40000 / 39951 : ℝ) ≤ (122576 / 10 ^ 8 : ℝ) :=
      hru3.2.trans (by norm_num [Finset.sum_range_succ])
    have hlog_u3 : Real.log (4439 / 1000 : ℝ) =
        3 * Real.log 2 + Real.log 5 - 2 * Real.log 3 - Real.log (40000 / 39951 : ℝ) := by
      have hs : (4439 / 1000 : ℝ) = ((2 : ℝ) ^ 3 * 5 / (3 : ℝ) ^ 2) / (40000 / 39951 : ℝ) := by
        norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hlog_u3_lo : (149042911 / 10 ^ 8 : ℝ) ≤ Real.log (4439 / 1000 : ℝ) := by
      rw [hlog_u3]; linarith
    have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
      have hs : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    exact tetration_four_lt_of_log_chain
      (x := 7 / 4) (u2 := 2663 / 1000) (u3 := 4439 / 1000) (y := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by rw [hlog12]; linarith)

/-- Unconditional height-4 non-integrality at `r = 7 / 4`. -/
theorem tetration_seven_div_four_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (7 / 4 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_seven_div_four_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 11) (by simpa using hlo) (by simpa using hhi)

/-- Certified strict integer bracket `24 < PiTower.tetration (9 / 5) 4 < 25` (`^4 (9/5) ≈ 24.4281`). -/
theorem tetration_nine_div_five_four_bounds :
    (24 : ℝ) < PiTower.tetration (9 / 5 : ℝ) 4 ∧ PiTower.tetration (9 / 5 : ℝ) 4 < 25 := by
  have hl2 := log_two_bounds_d20
  have hl3 := log_three_bounds_d20
  have hl5 := log_five_bounds_d20
  have hlog95 : Real.log (9 / 5 : ℝ) = 2 * Real.log 3 - Real.log 5 := by
    have hs : (9 / 5 : ℝ) = (3 : ℝ) ^ 2 / 5 := by norm_num
    rw [hs, Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  constructor
  · -- Lower chain: `l2 = 72 / 25`, `l3 = 271 / 50`, `y = 24`.
    have hlog_l2 : Real.log (72 / 25 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 - 2 * Real.log 5 := by
      have hs : (72 / 25 : ℝ) = ((2 : ℝ) ^ 3 * (3 : ℝ) ^ 2) / (5 : ℝ) ^ 2 := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
    have hrl3 := PiTower.log_ratio_bounds (a := (271 : ℝ)) (b := 270) (by norm_num) (by norm_num) 1
    have hrl3_hi : Real.log (271 / 270 : ℝ) ≤ (3697 / 10 ^ 6 : ℝ) :=
      hrl3.2.trans (by norm_num [Finset.sum_range_succ])
    have hlog_l3 : Real.log (271 / 50 : ℝ) = 3 * Real.log 3 - Real.log 5 + Real.log (271 / 270 : ℝ) := by
      have hs : (271 / 50 : ℝ) = ((3 : ℝ) ^ 3 / 5) * (271 / 270 : ℝ) := by norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlog_l3_hi : Real.log (271 / 50 : ℝ) ≤ (1690096 / 10 ^ 6 : ℝ) := by
      rw [hlog_l3]; linarith
    have hlog24 : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
      have hs : (24 : ℝ) = (2 : ℝ) ^ 3 * 3 := by norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    exact lt_tetration_four_of_log_chain
      (x := 9 / 5) (l2 := 72 / 25) (l3 := 271 / 50) (y := 24)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlog95, hlog_l2]; linarith)
      (by rw [hlog95]; linarith)
      (by rw [hlog95, hlog24]; linarith)
  · -- Upper chain: `u2 = 1441 / 500`, `u3 = 2187 / 400`, `y = 25`.
    have hru2 := PiTower.log_ratio_bounds (a := (1441 : ℝ)) (b := 1440) (by norm_num) (by norm_num) 1
    have hru2_lo : (69420 / 10 ^ 8 : ℝ) ≤ Real.log (1441 / 1440 : ℝ) :=
      le_trans (by norm_num [Finset.sum_range_succ]) hru2.1
    have hlog_u2 : Real.log (1441 / 500 : ℝ) =
        3 * Real.log 2 + 2 * Real.log 3 - 2 * Real.log 5 + Real.log (1441 / 1440 : ℝ) := by
      have hs : (1441 / 500 : ℝ) =
          (((2 : ℝ) ^ 3 * (3 : ℝ) ^ 2) / (5 : ℝ) ^ 2) * (1441 / 1440 : ℝ) := by norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
    have hlog_u2_lo : (105848449 / 10 ^ 8 : ℝ) ≤ Real.log (1441 / 500 : ℝ) := by
      rw [hlog_u2]; linarith
    have hlog_u3 : Real.log (2187 / 400 : ℝ) =
        7 * Real.log 3 - 4 * Real.log 2 - 2 * Real.log 5 := by
      have hs : (2187 / 400 : ℝ) = (3 : ℝ) ^ 7 / ((2 : ℝ) ^ 4 * (5 : ℝ) ^ 2) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num; ring
    have hlog25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
      have hs : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
      rw [hs, Real.log_pow]; norm_num
    exact tetration_four_lt_of_log_chain
      (x := 9 / 5) (u2 := 1441 / 500) (u3 := 2187 / 400) (y := 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlog95]; linarith)
      (by rw [hlog95, hlog_u3]; linarith)
      (by rw [hlog95, hlog25]; linarith)

/-- Unconditional height-4 non-integrality at `r = 9 / 5`. -/
theorem tetration_nine_div_five_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (9 / 5 : ℝ) 4 = (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := tetration_nine_div_five_four_bounds
  exact PiTower.not_exists_int_of_strict_bracket (k := 24) (by simpa using hlo) (by simpa using hhi)

end S3_HigherRationalEnclosures

/-! ## Section 4: Lean-Kernel Farey Denominator Lower Bounds (`q > 10,000`) on `π ^ π` and `2 ^ (2 ^ √2)` -/

section S4_PiTowerAndSqrt2FareyBounds

/-- **Farey-Convergent Bracket (`k = 8, 7`) for `π ^ π`:**
`230295 / 6316 < Real.pi ^ Real.pi < 194161 / 5325` (`194161 * 6316 - 230295 * 5325 = 1`),
certified directly from the 25-digit kernel enclosure `PiTower.tet2_pi_bounds_d25`. -/
theorem pi_rpow_pi_farey_bounds :
    (230295 : ℝ) / 6316 < Real.pi ^ Real.pi ∧ Real.pi ^ Real.pi < (194161 : ℝ) / 5325 := by
  have h25 := PiTower.tet2_pi_bounds_d25
  rw [PiTower.tetration_two] at h25
  constructor <;> linarith

/-- **Lean-Kernel Farey Denominator Exclusion for `π ^ π` (`q ≤ 11,640`):**
No rational number `q` with `q.den ≤ 11,640` equals `Real.pi ^ Real.pi`. -/
theorem pi_rpow_pi_ne_rat_den_le_11640 (q : ℚ) (hq : q.den ≤ 11640) :
    Real.pi ^ Real.pi ≠ (q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := pi_rpow_pi_farey_bounds
  exact farey_ne_rat_of_strict_bracket
    (p₁ := 230295) (q₁ := 6316) (p₂ := 194161) (q₂ := 5325)
    (by decide) (by decide) (by norm_num) hlo hhi (by omega)

/-- **Deep Farey-Convergent Bracket (`k = 18, 17`) for `π ^ π` from `tet2_pi_bounds_d25`:**
`15197442793558 / 416800402315 < Real.pi ^ Real.pi < 5099125130741 / 139847041033`
with exact Farey determinant `1`. -/
theorem pi_rpow_pi_farey_bounds_d25 :
    (15197442793558 : ℝ) / 416800402315 < Real.pi ^ Real.pi ∧
      Real.pi ^ Real.pi < (5099125130741 : ℝ) / 139847041033 := by
  have h25 := PiTower.tet2_pi_bounds_d25
  rw [PiTower.tetration_two] at h25
  constructor <;> linarith

/-- **Half-Trillion Lean-Kernel Denominator Exclusion for `π ^ π` (`q ≤ 556,647,443,347`):**
No rational number `q` with `q.den ≤ 556,647,443,347` equals `Real.pi ^ Real.pi`. -/
theorem pi_rpow_pi_ne_rat_den_le_556647443347 (q : ℚ) (hq : q.den ≤ 556647443347) :
    Real.pi ^ Real.pi ≠ (q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := pi_rpow_pi_farey_bounds_d25
  exact farey_ne_rat_of_strict_bracket
    (p₁ := 15197442793558) (q₁ := 416800402315)
    (p₂ := 5099125130741) (q₂ := 139847041033)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi (by omega)

/-- Pure-logarithm lower-bound helper for `a < b ^ (b ^ c)`. -/
private theorem lt_rpow_rpow_of_log_chain {a m b c : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hb : 1 < b)
    (h1 : Real.log a < m * Real.log b)
    (h2 : Real.log m < c * Real.log b) :
    a < b ^ (b ^ c) := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hm_lt : m < b ^ c := by
    rw [Real.rpow_def_of_pos hbpos, mul_comm]
    exact (Real.exp_log hm).symm.trans_lt (Real.exp_lt_exp.mpr h2)
  rw [Real.rpow_def_of_pos hbpos, mul_comm]
  have hmul : Real.log a < (b ^ c) * Real.log b :=
    h1.trans (mul_lt_mul_of_pos_right hm_lt hlogb)
  exact (Real.exp_log ha).symm.trans_lt (Real.exp_lt_exp.mpr hmul)

/-- Pure-logarithm upper-bound helper for `b ^ (b ^ c) < d`. -/
private theorem rpow_rpow_lt_of_log_chain {m d b c : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hb : 1 < b)
    (h1 : c * Real.log b < Real.log m)
    (h2 : m * Real.log b < Real.log d) :
    b ^ (b ^ c) < d := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlt_m : b ^ c < m := by
    rw [Real.rpow_def_of_pos hbpos, mul_comm]
    exact (Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log hm)
  rw [Real.rpow_def_of_pos hbpos, mul_comm]
  have hmul : (b ^ c) * Real.log b < Real.log d :=
    (mul_lt_mul_of_pos_right hlt_m hlogb).trans h2
  exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hd)

/-- 15-decimal-digit enclosure of `Real.sqrt 2`. -/
theorem sqrt_two_bounds_d15 :
    (1414213562373095 / 10 ^ 15 : ℝ) < Real.sqrt 2 ∧
      Real.sqrt 2 < (1414213562373096 / 10 ^ 15 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- **Farey-Convergent Bracket (`k = 8, 7`) for `2 ^ (2 ^ √2)`:**
`62059 / 9784 < 2 ^ (2 ^ √2) < 7288 / 1149` (`7288 * 9784 - 62059 * 1149 = 1`),
certified purely via 2-term `log_ratio_bounds` around 5-smooth anchors `512 / 81` and `8 / 3`. -/
theorem two_tower_sqrt2_farey_bounds :
    (62059 : ℝ) / 9784 < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < (7288 : ℝ) / 1149 := by
  have hl2 := log_two_bounds_d20
  have hl3 := log_three_bounds_d20
  have hs2 := sqrt_two_bounds_d15
  constructor
  · -- Lower bound via `m_lo = 151708 / 56923`: `log (62059 / 9784) < m_lo * log 2` & `log m_lo < √2 * log 2`.
    have hrA := PiTower.log_ratio_bounds (a := (5026779 : ℝ)) (b := 5009408)
      (by norm_num) (by norm_num) 2
    have hrA_hi : Real.log (5026779 / 5009408 : ℝ) ≤ (34616766999 / 10 ^ 13 : ℝ) :=
      hrA.2.trans (by norm_num [Finset.sum_range_succ])
    have hlogA_eq : Real.log (62059 / 9784 : ℝ) =
        9 * Real.log 2 - 4 * Real.log 3 + Real.log (5026779 / 5009408 : ℝ) := by
      have hs : (62059 / 9784 : ℝ) = ((2 : ℝ) ^ 9 / (3 : ℝ) ^ 4) * (5026779 / 5009408 : ℝ) := by
        norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hlogA_hi : Real.log (62059 / 9784 : ℝ) ≤ (18473371470670 / 10 ^ 13 : ℝ) := by
      rw [hlogA_eq]; linarith
    have hrm := PiTower.log_ratio_bounds (a := (113846 : ℝ)) (b := 113781)
      (by norm_num) (by norm_num) 2
    have hrm_lo : (57110976963 / 10 ^ 14 : ℝ) ≤ Real.log (113846 / 113781 : ℝ) :=
      le_trans (by norm_num [Finset.sum_range_succ]) hrm.1
    have hlogm_eq : Real.log (151708 / 56923 : ℝ) =
        3 * Real.log 2 - Real.log 3 - Real.log (113846 / 113781 : ℝ) := by
      have hs : (151708 / 56923 : ℝ) = ((2 : ℝ) ^ 3 / 3) / (113846 / 113781 : ℝ) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlogm_hi : Real.log (151708 / 56923 : ℝ) ≤ (98025814324210 / 10 ^ 14 : ℝ) := by
      rw [hlogm_eq]; linarith
    have hs2_mul : (98025814324210 / 10 ^ 14 : ℝ) < Real.sqrt 2 * Real.log 2 := by
      have h1 : (1414213562373095 / 10 ^ 15 : ℝ) * (69314718055994530941 / 10 ^ 20 : ℝ) <
          Real.sqrt 2 * Real.log 2 :=
        mul_lt_mul hs2.1 hl2.1 (by norm_num) (Real.sqrt_nonneg 2)
      have h2 : (98025814324210 / 10 ^ 14 : ℝ) ≤
          (1414213562373095 / 10 ^ 15 : ℝ) * (69314718055994530941 / 10 ^ 20 : ℝ) := by norm_num
      exact lt_of_le_of_lt h2 h1
    exact lt_rpow_rpow_of_log_chain
      (a := 62059 / 9784) (m := 151708 / 56923) (b := 2) (c := Real.sqrt 2)
      (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (lt_of_le_of_lt hlogm_hi hs2_mul)
  · -- Upper bound via `m_hi = 54265 / 20361`: `√2 * log 2 < log m_hi` & `m_hi * log 2 < log (7288 / 1149)`.
    have hrB := PiTower.log_ratio_bounds (a := (24597 : ℝ)) (b := 24512)
      (by norm_num) (by norm_num) 2
    have hrB_lo : (34616907239 / 10 ^ 13 : ℝ) ≤ Real.log (24597 / 24512 : ℝ) :=
      le_trans (by norm_num [Finset.sum_range_succ]) hrB.1
    have hlogB_eq : Real.log (7288 / 1149 : ℝ) =
        9 * Real.log 2 - 4 * Real.log 3 + Real.log (24597 / 24512 : ℝ) := by
      have hs : (7288 / 1149 : ℝ) = ((2 : ℝ) ^ 9 / (3 : ℝ) ^ 4) * (24597 / 24512 : ℝ) := by
        norm_num
      rw [hs, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hlogB_lo : (18473371610909 / 10 ^ 13 : ℝ) ≤ Real.log (7288 / 1149 : ℝ) := by
      rw [hlogB_eq]; linarith
    have hrm := PiTower.log_ratio_bounds (a := (54296 : ℝ)) (b := 54265)
      (by norm_num) (by norm_num) 2
    have hrm_hi : Real.log (54296 / 54265 : ℝ) ≤ (57110750348 / 10 ^ 14 : ℝ) :=
      hrm.2.trans (by norm_num [Finset.sum_range_succ])
    have hlogm_eq : Real.log (54265 / 20361 : ℝ) =
        3 * Real.log 2 - Real.log 3 - Real.log (54296 / 54265 : ℝ) := by
      have hs : (54265 / 20361 : ℝ) = ((2 : ℝ) ^ 3 / 3) / (54296 / 54265 : ℝ) := by norm_num
      rw [hs, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlogm_lo : (98025814550824 / 10 ^ 14 : ℝ) ≤ Real.log (54265 / 20361 : ℝ) := by
      rw [hlogm_eq]; linarith
    have hs2_mul : Real.sqrt 2 * Real.log 2 < (98025814550824 / 10 ^ 14 : ℝ) := by
      have h1 : Real.sqrt 2 * Real.log 2 <
          (1414213562373096 / 10 ^ 15 : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) :=
        mul_lt_mul hs2.2 hl2.2 (by linarith) (by norm_num)
      have h2 : (1414213562373096 / 10 ^ 15 : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) ≤
          (98025814550824 / 10 ^ 14 : ℝ) := by norm_num
      exact lt_of_lt_of_le h1 h2
    exact rpow_rpow_lt_of_log_chain
      (m := 54265 / 20361) (d := 7288 / 1149) (b := 2) (c := Real.sqrt 2)
      (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le hs2_mul hlogm_lo) (by linarith)

/-- **Lean-Kernel Farey Denominator Exclusion for `2 ^ (2 ^ √2)` (`q ≤ 10,932`):**
No rational number `q` with `q.den ≤ 10,932` equals `(2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)`. -/
theorem two_tower_sqrt2_ne_rat_den_le_10932 (q : ℚ) (hq : q.den ≤ 10932) :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ (q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := two_tower_sqrt2_farey_bounds
  exact farey_ne_rat_of_strict_bracket
    (p₁ := 62059) (q₁ := 9784) (p₂ := 7288) (q₂ := 1149)
    (by decide) (by decide) (by norm_num) hlo hhi (by omega)

end S4_PiTowerAndSqrt2FareyBounds

/-! ## Section 5: Mandatory `O3` Sharpness & Hypothesis-Necessity Witnesses -/

section S5_O3Witnesses

/-- **`O3` Necessity Witness (Unimodularity `p₂ * q₁ - p₁ * q₂ = 1` is Strictly Necessary):**
For `p₁ / q₁ = 1 / 3` and `p₂ / q₂ = 1 / 1`, the determinant is `1 * 3 - 1 * 1 = 2 > 1`, and
`r = 1 / 2` lies strictly inside `(1 / 3, 1 / 1)` with `r.den = 2 < 3 + 1 = 4`. -/
theorem o3_farey_det_gt_one_fails :
    ((1 : ℤ) * (3 : ℤ) - (1 : ℤ) * (1 : ℤ) = 2) ∧
      ∃ r : ℚ, (1 : ℚ) / 3 < r ∧ r < (1 : ℚ) / 1 ∧ r.den < 3 + 1 := by
  let r : ℚ := ⟨1, 2, by decide, by decide⟩
  have hr_eq : r = 1 / 2 := by
    have h := Rat.num_div_den r
    simpa [r] using h.symm
  refine ⟨by norm_num, r, ?_, ?_, by decide⟩
  · rw [hr_eq]; norm_num
  · rw [hr_eq]; norm_num

/-- **`O3` Exact Sharpness Witness (`19,110` is Exact to the Single Integer):**
The `k = 7` mediant `r = 27646 / 19111` lies strictly inside `(27497 / 19008, 149 / 103)` and
attains exact reduced denominator `r.den = 19111 = 19008 + 103`. -/
theorem o3_farey_bound_19111_attained :
    let r : ℚ := 27646 / 19111
    (27497 : ℚ) / 19008 < r ∧ r < (149 : ℚ) / 103 ∧ r.den = 19111 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 27497) (q₁ := 19008) (p₂ := 149) (q₂ := 103)
    (by decide) (by decide) (by norm_num)
  simpa using h

/-- **`O3` Exact Sharpness Witness for `π ^ π` (`11,640` is Exact to the Single Integer):**
The mediant `r = 424456 / 11641` lies strictly inside `(230295 / 6316, 194161 / 5325)` and attains
exact reduced denominator `r.den = 11641 = 6316 + 5325`. -/
theorem o3_farey_bound_11641_attained :
    let r : ℚ := 424456 / 11641
    (230295 : ℚ) / 6316 < r ∧ r < (194161 : ℚ) / 5325 ∧ r.den = 11641 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 230295) (q₁ := 6316) (p₂ := 194161) (q₂ := 5325)
    (by decide) (by decide) (by norm_num)
  simpa using h

/-- **`O3` Exact Sharpness Witness for `2 ^ (2 ^ √2)` (`10,932` is Exact to the Single Integer):**
The mediant `r = 69347 / 10933` lies strictly inside `(62059 / 9784, 7288 / 1149)` and attains
exact reduced denominator `r.den = 10933 = 9784 + 1149`. -/
theorem o3_farey_bound_10933_attained :
    let r : ℚ := 69347 / 10933
    (62059 : ℚ) / 9784 < r ∧ r < (7288 : ℚ) / 1149 ∧ r.den = 10933 := by
  have h := farey_mediant_mem_and_den_eq
    (p₁ := 62059) (q₁ := 9784) (p₂ := 7288) (q₂ := 1149)
    (by decide) (by decide) (by norm_num)
  simpa using h

/-- **`O3` Necessity Witness (`r < 2` / `r ≤ 3 / 2` Necessary for `^4 r ∉ ℤ`):**
At the right endpoint `r = 2` of `(1, 2)`, `PiTower.tetration (2 : ℝ) 4 = 65536 ∈ ℤ`. -/
theorem o3_tetration_two_four_is_int :
    PiTower.tetration (2 : ℝ) 4 = 65536 ∧ ∃ N : ℤ, PiTower.tetration (2 : ℝ) 4 = (N : ℝ) :=
  ⟨tetration_two_four_eq, ⟨65536, by simpa using tetration_two_four_eq⟩⟩

end S5_O3Witnesses

end PiTower.MoonshotFareySuperRootAndRationalExclusion
