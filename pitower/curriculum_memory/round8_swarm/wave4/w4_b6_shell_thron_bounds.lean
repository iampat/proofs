import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import PiTower.Verified.Defs
import PiTower.Verified.IntervalBounds
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 4 (`w4_b6_shell_thron_bounds`): Euler–Shell–Thron Threshold & Exact Separation of `t_2 = superRoot4 2`

This module formalizes:
1. **Core identities & Euler–Shell–Thron Universal Bound (`^k (e^(1/e)) < e` for all `k : ℕ`):**
   - Definition `shellThron := Real.exp (Real.exp (-1))` (`e^(1/e)`).
   - `shellThron_pos : 0 < shellThron`, `one_lt_shellThron : 1 < shellThron`.
   - `shellThron_rpow (x : ℝ) : shellThron ^ x = Real.exp (x / Real.exp 1)`.
   - `tetration_shellThron_lt_exp_one (k : ℕ) : PiTower.tetration shellThron k < Real.exp 1`.
   - `tetration_shellThron_strictMono : StrictMono (fun k => PiTower.tetration shellThron k)`.
2. **Exact Separation `√2 < e^(1/e) < t_2 < s_2`:**
   - `sqrt_two_lt_shellThron : Real.sqrt 2 < shellThron` via `Real.exp 1 * Real.log 2 < 2`.
   - `tetration_shellThron_four_lt_two : PiTower.tetration shellThron 4 < 2` via certified Taylor bounds.
   - `shellThron_lt_superRoot4_two : shellThron < PiTower.superRoot4 2`.
   - `sqrt_two_lt_shellThron_lt_superRoot4_lt_superRoot3 : Real.sqrt 2 < shellThron ∧ shellThron < superRoot4 2 ∧ superRoot4 2 < superRoot3 2`.
3. **Exact Height-4/Height-5 Boundary (`^4 (e^(1/e)) < 2 < ^5 (e^(1/e))`):**
   - `two_lt_tetration_shellThron_five : 2 < PiTower.tetration shellThron 5`.
   - `height_four_is_last_below_two_at_shellThron : ∀ k : ℕ, PiTower.tetration shellThron k < 2 ↔ k ≤ 4`.
4. **O3 Control:**
   - `tetration_sqrt_two_lt_two (k : ℕ) : PiTower.tetration (Real.sqrt 2) k < 2`.
   - `tetration_sqrt_two_five_lt_two : PiTower.tetration (Real.sqrt 2) 5 < 2`.
-/

namespace PiTower

noncomputable abbrev superRoot4 : ℝ → ℝ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4
noncomputable abbrev superRoot3 : ℝ → ℝ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3

end PiTower

namespace PiTower.Staging.W4B6ShellThron

open Finset
open PiTower
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Core Definitions, `rpow` Identity & Universal Euler–Shell–Thron Bound -/

/-- Euler–Shell–Thron threshold base `e^(1/e) = exp (exp (-1))`. -/
noncomputable def shellThron : ℝ := Real.exp (Real.exp (-1))

theorem shellThron_pos : 0 < shellThron :=
  Real.exp_pos (Real.exp (-1))

theorem one_lt_shellThron : 1 < shellThron := by
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h : Real.exp 0 < Real.exp (Real.exp (-1)) := Real.exp_lt_exp.mpr hpos
  rw [Real.exp_zero] at h
  exact h

theorem shellThron_rpow (x : ℝ) : shellThron ^ x = Real.exp (x / Real.exp 1) := by
  rw [shellThron, Real.rpow_def_of_pos (Real.exp_pos _)]
  rw [Real.log_exp, Real.exp_neg 1]
  congr 1
  rw [mul_comm, div_eq_mul_inv]

/-- Universal bound for iterated powers of the Euler–Shell–Thron base:
for every `k : ℕ`, `^k (e^(1/e)) < e`. -/
theorem tetration_shellThron_lt_exp_one (k : ℕ) :
    PiTower.tetration shellThron k < Real.exp 1 := by
  induction k with
  | zero =>
    rw [PiTower.tetration_zero]
    linarith [Real.exp_one_gt_two]
  | succ k ih =>
    rw [PiTower.tetration_succ, shellThron_rpow]
    have hdiv : PiTower.tetration shellThron k / Real.exp 1 < 1 :=
      (div_lt_one (Real.exp_pos 1)).mpr ih
    exact Real.exp_lt_exp.mpr hdiv

/-- Strict monotonicity of tetration at `shellThron`: `k < m → ^k shellThron < ^m shellThron`. -/
theorem tetration_shellThron_strictMono :
    StrictMono (fun k => PiTower.tetration shellThron k) :=
  PiTower.tetration_strictMono_nat one_lt_shellThron

/-! ## Section 2: Exact Separation `√2 < e^(1/e) < t_2 < s_2` -/

/-- Auxiliary arithmetic bound `e * log 2 < 2`. -/
theorem exp_one_mul_log_two_lt_two : Real.exp 1 * Real.log 2 < 2 := by
  have he : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hl : Real.log 2 < 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hl_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  nlinarith

/-- Exact lower bound `√2 < e^(1/e)` via `e * log 2 < 2`. -/
theorem sqrt_two_lt_shellThron : Real.sqrt 2 < shellThron := by
  have he_log : Real.exp 1 * Real.log 2 < 2 := exp_one_mul_log_two_lt_two
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv : Real.log 2 / 2 < 1 / Real.exp 1 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) he_pos]
    linarith [mul_comm (Real.exp 1) (Real.log 2)]
  have h_log_sqrt : Real.log (Real.sqrt 2) = Real.log 2 / 2 :=
    Real.log_sqrt (by norm_num)
  have h_log_st : Real.log shellThron = 1 / Real.exp 1 := by
    rw [shellThron, Real.log_exp, Real.exp_neg 1, one_div]
  have h_lt : Real.log (Real.sqrt 2) < Real.log shellThron := by
    rw [h_log_sqrt, h_log_st]
    exact hdiv
  have h_sqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rwa [Real.log_lt_log_iff h_sqrt_pos shellThron_pos] at h_lt

/-- Taylor order-6 upper bound wrapper for `Real.exp x`. -/
theorem exp_le_of_taylor6 {x b : ℝ} (hx : |x| ≤ 1)
    (hb : (∑ m ∈ range 6, x ^ m / m.factorial) + |x| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * 6)) ≤ b) :
    Real.exp x ≤ b :=
  (PiTower.exp_taylor_bounds hx (n := 6) (by decide)).2.trans hb

/-- Taylor order-6 lower bound wrapper for `Real.exp x`. -/
theorem le_exp_of_taylor6 {x a : ℝ} (hx : |x| ≤ 1)
    (ha : a ≤ (∑ m ∈ range 6, x ^ m / m.factorial) - |x| ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * 6))) :
    a ≤ Real.exp x :=
  ha.trans (PiTower.exp_taylor_bounds hx (n := 6) (by decide)).1

/-- Certified upper bound `^1 shellThron ≤ 1445 / 1000`. -/
theorem tetration_shellThron_one_le :
    PiTower.tetration shellThron 1 ≤ 1445 / 1000 := by
  rw [PiTower.tetration_one, shellThron]
  have h1 : Real.exp (-1) ≤ 36788 / 100000 := by linarith [Real.exp_neg_one_lt_d9]
  refine (Real.exp_le_exp.mpr h1).trans ?_
  refine exp_le_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Certified upper bound `^2 shellThron ≤ 1702 / 1000`. -/
theorem tetration_shellThron_two_le :
    PiTower.tetration shellThron 2 ≤ 1702 / 1000 := by
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hfrac2 : PiTower.tetration shellThron 1 / Real.exp 1 ≤ (1445 / 1000) / (27182 / 10000) := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ he_pos (by norm_num)]
    have h1 := tetration_shellThron_one_le
    have h1_pos := (PiTower.tetration_pos shellThron_pos 1).le
    nlinarith
  rw [PiTower.tetration_succ, shellThron_rpow]
  refine (Real.exp_le_exp.mpr hfrac2).trans ?_
  refine exp_le_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Certified upper bound `^3 shellThron ≤ 1871 / 1000`. -/
theorem tetration_shellThron_three_le :
    PiTower.tetration shellThron 3 ≤ 1871 / 1000 := by
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hfrac3 : PiTower.tetration shellThron 2 / Real.exp 1 ≤ (1702 / 1000) / (27182 / 10000) := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ he_pos (by norm_num)]
    have h2 := tetration_shellThron_two_le
    have h2_pos := (PiTower.tetration_pos shellThron_pos 2).le
    nlinarith
  rw [PiTower.tetration_succ, shellThron_rpow]
  refine (Real.exp_le_exp.mpr hfrac3).trans ?_
  refine exp_le_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Certified upper bound `^4 shellThron < 2`: height-4 tetration at `e^(1/e)` is strictly below 2. -/
theorem tetration_shellThron_four_lt_two :
    PiTower.tetration shellThron 4 < 2 := by
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hfrac4 : PiTower.tetration shellThron 3 / Real.exp 1 ≤ (1871 / 1000) / (27182 / 10000) := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ he_pos (by norm_num)]
    have h3 := tetration_shellThron_three_le
    have h3_pos := (PiTower.tetration_pos shellThron_pos 3).le
    nlinarith
  rw [PiTower.tetration_succ, shellThron_rpow]
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr hfrac4) ?_
  have htaylor : Real.exp ((1871 / 1000 : ℝ) / (27182 / 10000)) ≤ 1991 / 1000 := by
    refine exp_le_of_taylor6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

/-- Exact separation: `shellThron < superRoot4 2`. -/
theorem shellThron_lt_superRoot4_two :
    shellThron < PiTower.superRoot4 2 :=
  (lt_superRoot4_iff (by norm_num) one_lt_shellThron.le).mpr tetration_shellThron_four_lt_two

/-- Complete chain of strict inequalities: `√2 < e^(1/e) < superRoot4 2 < superRoot3 2`. -/
theorem sqrt_two_lt_shellThron_lt_superRoot4_lt_superRoot3 :
    Real.sqrt 2 < shellThron ∧ shellThron < PiTower.superRoot4 2 ∧ PiTower.superRoot4 2 < PiTower.superRoot3 2 :=
  ⟨sqrt_two_lt_shellThron, shellThron_lt_superRoot4_two, superRoot4_two_lt_superRoot3_two⟩

/-! ## Section 3: Exact Height-4 / Height-5 Boundary (`^4 (e^(1/e)) < 2 < ^5 (e^(1/e))`) -/

/-- Certified lower bound `1444 / 1000 ≤ ^1 shellThron`. -/
theorem le_tetration_shellThron_one :
    (1444 / 1000 : ℝ) ≤ PiTower.tetration shellThron 1 := by
  rw [PiTower.tetration_one, shellThron]
  have h1 : (36787 / 100000 : ℝ) ≤ Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  refine le_trans ?_ (Real.exp_le_exp.mpr h1)
  refine le_exp_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Certified lower bound `17 / 10 ≤ ^2 shellThron`. -/
theorem le_tetration_shellThron_two :
    (17 / 10 : ℝ) ≤ PiTower.tetration shellThron 2 := by
  have he_hi : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hfrac2 : (1444 / 1000 : ℝ) / (27183 / 10000) ≤ PiTower.tetration shellThron 1 / Real.exp 1 := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by norm_num) he_pos]
    have h1 := le_tetration_shellThron_one
    have he_lo : (0 : ℝ) < 27183 / 10000 := by norm_num
    nlinarith
  rw [PiTower.tetration_succ, shellThron_rpow]
  refine le_trans ?_ (Real.exp_le_exp.mpr hfrac2)
  refine le_exp_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Certified lower bound `186 / 100 ≤ ^3 shellThron`. -/
theorem le_tetration_shellThron_three :
    (186 / 100 : ℝ) ≤ PiTower.tetration shellThron 3 := by
  have he_hi : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hfrac3 : (17 / 10 : ℝ) / (27183 / 10000) ≤ PiTower.tetration shellThron 2 / Real.exp 1 := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by norm_num) he_pos]
    have h2 := le_tetration_shellThron_two
    nlinarith
  rw [PiTower.tetration_succ, shellThron_rpow]
  refine le_trans ?_ (Real.exp_le_exp.mpr hfrac3)
  refine le_exp_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Certified lower bound `197 / 100 ≤ ^4 shellThron`. -/
theorem le_tetration_shellThron_four :
    (197 / 100 : ℝ) ≤ PiTower.tetration shellThron 4 := by
  have he_hi : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hfrac4 : (186 / 100 : ℝ) / (27183 / 10000) ≤ PiTower.tetration shellThron 3 / Real.exp 1 := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by norm_num) he_pos]
    have h3 := le_tetration_shellThron_three
    nlinarith
  rw [PiTower.tetration_succ, shellThron_rpow]
  refine le_trans ?_ (Real.exp_le_exp.mpr hfrac4)
  refine le_exp_of_taylor6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- Exact height-5 threshold crossing: `2 < ^5 shellThron`.
Since `^4 shellThron / e > log 2`, exponentiating yields `^5 shellThron > 2`. -/
theorem two_lt_tetration_shellThron_five :
    (2 : ℝ) < PiTower.tetration shellThron 5 := by
  have he_hi : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hfrac5 : (197 / 100 : ℝ) / (27183 / 10000) ≤ PiTower.tetration shellThron 4 / Real.exp 1 := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by norm_num) he_pos]
    have h4 := le_tetration_shellThron_four
    nlinarith
  have hlog2_lt : Real.log 2 < (197 / 100 : ℝ) / (27183 / 10000) := by
    have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hlog2_lt_exp_arg : Real.log 2 < PiTower.tetration shellThron 4 / Real.exp 1 :=
    lt_of_lt_of_le hlog2_lt hfrac5
  have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2_eq, PiTower.tetration_succ, shellThron_rpow]
  exact Real.exp_lt_exp.mpr hlog2_lt_exp_arg

/-- Height 4 is the exact last height where tetration at `shellThron` stays below 2:
for all `k : ℕ`, `^k shellThron < 2 ↔ k ≤ 4`. -/
theorem height_four_is_last_below_two_at_shellThron (k : ℕ) :
    PiTower.tetration shellThron k < 2 ↔ k ≤ 4 := by
  constructor
  · intro h
    by_contra! hgt
    have h5le : 5 ≤ k := hgt
    have hmono := tetration_shellThron_strictMono.monotone h5le
    have h2lt := two_lt_tetration_shellThron_five
    linarith
  · intro hk
    exact (tetration_shellThron_strictMono.monotone hk).trans_lt tetration_shellThron_four_lt_two

/-! ## Section 4: `O3` Controls & Square-Root Comparison -/

/-- Universal bound for iterated powers of `√2`: `∀ k : ℕ, tetration (√2) k < 2`. -/
theorem tetration_sqrt_two_lt_two (k : ℕ) :
    PiTower.tetration (Real.sqrt 2) k < 2 := by
  induction k with
  | zero =>
    simp only [PiTower.tetration_zero]
    norm_num
  | succ k ih =>
    rw [PiTower.tetration_succ]
    have h1 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
    have h2 : (Real.sqrt 2) ^ (2 : ℝ) = 2 := by
      rw [Real.rpow_two, Real.sq_sqrt (by norm_num)]
    calc PiTower.tetration (Real.sqrt 2) (k + 1)
        = (Real.sqrt 2) ^ (PiTower.tetration (Real.sqrt 2) k) := rfl
      _ < (Real.sqrt 2) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 ih
      _ = 2 := h2

/-- O3 Control: `√2` stays strictly below `2` at `k = 5` (and all `k`),
whereas `shellThron` crosses `2` between `k = 4` and `k = 5`. -/
theorem o3_tetration_sqrt_two_five_lt_two :
    PiTower.tetration (Real.sqrt 2) 5 < 2 :=
  tetration_sqrt_two_lt_two 5

/-- O3 Control alias: `tetration (√2) 5 < 2`. -/
theorem tetration_sqrt_two_five_lt_two :
    PiTower.tetration (Real.sqrt 2) 5 < 2 :=
  tetration_sqrt_two_lt_two 5

end PiTower.Staging.W4B6ShellThron
