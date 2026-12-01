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
import PiTower.Verified.MoonshotFareySuperRootAndRationalExclusion
import PiTower.Verified.Tet2Tet3NonInt

/-!
# Round 8 Wave 5 (`w5_b6_cousin_nonint_brackets`): Size-Free Cousin Non-Integrality Package

Track B (`two_pow_two_sqrt2_irrational`), Niche `N1_backward_reduction`.

Formalizes clean, self-contained, zero-sorry Lean 4 numerical brackets and unconditional
non-integrality (`∉ ℤ` and `∉ (1/2) ℤ`) proofs for all three size-free Track B cousins:
1. `2^(2^√2) ∉ ℤ` (`6 < 2^(2^√2) < 7`, plus `63/10 < 2^(2^√2) < 64/10`);
2. `π^π ∉ ℤ` (`36 < π^π < 37`, plus `364/10 < π^π < 366/10`);
3. Unified package: `all_three_size_free_cousins_not_int` for `superRoot4 2`, `π^π`, and `2^(2^√2)`;
4. `O3` Controls: `2^(2^2) = 16 ∈ ℤ` and `2^2 = 4 ∈ ℤ`.
-/

namespace PiTower.Staging.W5B6CousinBrackets

open Finset
open PiTower.MoonshotSuperRootDichotomyAndBounds
open PiTower.MoonshotFareySuperRootAndRationalExclusion

/-- Any real strictly between two consecutive integers `k` and `k + 1` is not an integer. -/
theorem not_exists_int_of_strict_bracket {x : ℝ} {k : ℤ}
    (hlo : (k : ℝ) < x) (hhi : x < ((k + 1 : ℤ) : ℝ)) :
    ¬ ∃ N : ℤ, x = (N : ℝ) := by
  rintro ⟨N, rfl⟩
  have h1 : k < N := by exact_mod_cast hlo
  have h2 : N < k + 1 := by exact_mod_cast hhi
  omega

/-! ## Section 1: Numerical Brackets and Non-Integrality for `2^(2^√2)` -/

/-- Elementary lower bound `1414 / 1000 < Real.sqrt 2`. -/
theorem fourteen_fourteen_div_thousand_lt_sqrt_two : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Elementary upper bound `Real.sqrt 2 < 1415 / 1000`. -/
theorem sqrt_two_lt_fourteen_fifteen_div_thousand : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Certified decimal enclosure `2.66 < 2^√2 < 2.67`. -/
theorem two_rpow_sqrt_two_bounds :
    (266 / 100 : ℝ) < (2 : ℝ) ^ Real.sqrt 2 ∧ (2 : ℝ) ^ Real.sqrt 2 < 267 / 100 := by
  have hl2 := log_two_bounds_d20
  have hs2 := sqrt_two_bounds_d15
  have hs2_mul_lo : (98 / 100 : ℝ) < Real.sqrt 2 * Real.log 2 := by
    have h1 : (1414213562373095 / 10 ^ 15 : ℝ) * (69314718055994530941 / 10 ^ 20 : ℝ) <
        Real.sqrt 2 * Real.log 2 :=
      mul_lt_mul hs2.1 hl2.1 (by norm_num) (Real.sqrt_nonneg 2)
    have h2 : (98 / 100 : ℝ) ≤
        (1414213562373095 / 10 ^ 15 : ℝ) * (69314718055994530941 / 10 ^ 20 : ℝ) := by norm_num
    exact lt_of_le_of_lt h2 h1
  have hs2_mul_hi : Real.sqrt 2 * Real.log 2 < (9809 / 10000 : ℝ) := by
    have h1 : Real.sqrt 2 * Real.log 2 <
        (1414213562373096 / 10 ^ 15 : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) :=
      mul_lt_mul hs2.2 hl2.2 (by linarith) (by norm_num)
    have h2 : (1414213562373096 / 10 ^ 15 : ℝ) * (69314718055994530942 / 10 ^ 20 : ℝ) ≤
        (9809 / 10000 : ℝ) := by norm_num
    exact lt_of_lt_of_le h1 h2
  have ht_lo := exp_taylor_bounds (x := (98 / 100 : ℝ)) (by norm_num) (n := 8) (by decide)
  have ht_hi := exp_taylor_bounds (x := (9809 / 10000 : ℝ)) (by norm_num) (n := 8) (by decide)
  have hed_lo : (266 / 100 : ℝ) ≤ Real.exp (98 / 100 : ℝ) :=
    le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial_succ]) ht_lo.1
  have hed_hi : Real.exp (9809 / 10000 : ℝ) ≤ (267 / 100 : ℝ) :=
    le_trans ht_hi.2 (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
  have hrpow_eq : (2 : ℝ) ^ Real.sqrt 2 = Real.exp (Real.sqrt 2 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hrpow_eq]
  constructor
  · exact lt_of_le_of_lt hed_lo (Real.exp_lt_exp.mpr hs2_mul_lo)
  · exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hs2_mul_hi) hed_hi

/-- Tight decimal enclosure `63 / 10 < 2^(2^√2) < 64 / 10` via Farey bounds. -/
theorem two_pow_two_sqrt2_bounds_tight :
    (63 / 10 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < 64 / 10 := by
  have hf := two_tower_sqrt2_farey_bounds
  constructor
  · have hlo : (63 / 10 : ℝ) < (62059 : ℝ) / 9784 := by norm_num
    exact lt_trans hlo hf.1
  · have hhi : (7288 : ℝ) / 1149 < (64 / 10 : ℝ) := by norm_num
    exact lt_trans hf.2 hhi

/-- Strict integer lower bound `6 < 2^(2^√2)`. -/
theorem six_lt_two_pow_two_sqrt2 :
    (6 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) := by
  have h := two_pow_two_sqrt2_bounds_tight.1
  linarith

/-- Strict integer upper bound `2^(2^√2) < 7`. -/
theorem two_pow_two_sqrt2_lt_seven :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) < 7 := by
  have h := two_pow_two_sqrt2_bounds_tight.2
  linarith

/-- **Unconditional Non-Integrality of `2^(2^√2)`**: `2^(2^√2) ∉ ℤ`. -/
theorem not_exists_int_two_pow_two_sqrt2 :
    ¬ ∃ N : ℤ, (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (N : ℝ) := by
  have hlo := six_lt_two_pow_two_sqrt2
  have hhi := two_pow_two_sqrt2_lt_seven
  refine not_exists_int_of_strict_bracket (k := 6) ?_ ?_
  · push_cast; exact hlo
  · have hcast : (((6 : ℤ) + 1 : ℤ) : ℝ) = (7 : ℝ) := by norm_num
    rw [hcast]; exact hhi

/-- **Unconditional Half-Integer Exclusion for `2^(2^√2)`**:
Ruling out denominator 2 via `63/10 < 2^(2^√2) < 64/10`. -/
theorem not_half_int_two_pow_two_sqrt2 :
    ¬ ∃ N : ℤ, (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (N : ℝ) / 2 := by
  rintro ⟨N, hN⟩
  have hb := two_pow_two_sqrt2_bounds_tight
  have hlo : (63 / 10 : ℝ) < (N : ℝ) / 2 := by
    rw [← hN]
    exact hb.1
  have hhi : (N : ℝ) / 2 < (64 / 10 : ℝ) := by
    rw [← hN]
    exact hb.2
  have h1 : (63 : ℝ) < 5 * (N : ℝ) := by linarith
  have h2 : 5 * (N : ℝ) < (64 : ℝ) := by linarith
  have h1' : 63 < 5 * N := by exact_mod_cast h1
  have h2' : 5 * N < 64 := by exact_mod_cast h2
  omega

/-- Strict lower bound `1 < 2^(2^(-√2))`. -/
theorem one_lt_two_pow_two_neg_sqrt2 :
    (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ (- Real.sqrt 2)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (- Real.sqrt 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hpos
  rwa [Real.rpow_zero] at h

/-- Strict upper bound `2^(2^(-√2)) < 2`. -/
theorem two_pow_two_neg_sqrt2_lt_two :
    (2 : ℝ) ^ ((2 : ℝ) ^ (- Real.sqrt 2)) < 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : - Real.sqrt 2 < 0 := neg_lt_zero.mpr hsqrt2_pos
  have h_inner_lt_one : (2 : ℝ) ^ (- Real.sqrt 2) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hneg
    rwa [Real.rpow_zero] at h
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) h_inner_lt_one
  rwa [Real.rpow_one] at h

/-- **Unconditional Non-Integrality of `2^(2^(-√2))`**: `2^(2^(-√2)) ∉ ℤ`. -/
theorem not_exists_int_two_pow_two_neg_sqrt2 :
    ¬ ∃ N : ℤ, (2 : ℝ) ^ ((2 : ℝ) ^ (- Real.sqrt 2)) = (N : ℝ) := by
  have hlo := one_lt_two_pow_two_neg_sqrt2
  have hhi := two_pow_two_neg_sqrt2_lt_two
  refine not_exists_int_of_strict_bracket (k := 1) ?_ ?_
  · push_cast; exact hlo
  · have hcast : (((1 : ℤ) + 1 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast]; exact hhi

/-! ## Section 2: Numerical Brackets and Non-Integrality for `π^π` -/

/-- Decimal lower bound `364 / 10 < π^π`. -/
theorem thirty_six_four_div_ten_lt_pi_pow_pi :
    (364 / 10 : ℝ) < Real.pi ^ Real.pi := by
  have htet2 := PiTower.tet2_pi_bounds_d25
  have hnum : (364 / 10 : ℝ) < (364621596072079117709908257 / 10 ^ 25 : ℝ) := by norm_num
  rw [← PiTower.tetration_two]
  exact lt_trans hnum htet2.1

/-- Decimal upper bound `π^π < 365 / 10`. -/
theorem pi_pow_pi_lt_thirty_six_five_div_ten :
    Real.pi ^ Real.pi < (365 / 10 : ℝ) := by
  have htet2 := PiTower.tet2_pi_bounds_d25
  have hnum : (364621596072079117709908265 / 10 ^ 25 : ℝ) < (365 / 10 : ℝ) := by norm_num
  rw [← PiTower.tetration_two]
  exact lt_trans htet2.2 hnum

/-- Tight decimal enclosure `364 / 10 < π^π < 366 / 10`. -/
theorem pi_pow_pi_bounds_tight :
    (364 / 10 : ℝ) < Real.pi ^ Real.pi ∧ Real.pi ^ Real.pi < 366 / 10 := by
  refine ⟨thirty_six_four_div_ten_lt_pi_pow_pi, ?_⟩
  have h := pi_pow_pi_lt_thirty_six_five_div_ten
  linarith

/-- Strict integer lower bound `36 < π^π`. -/
theorem thirty_six_lt_pi_pow_pi :
    (36 : ℝ) < Real.pi ^ Real.pi := by
  have h := thirty_six_four_div_ten_lt_pi_pow_pi
  linarith

/-- Strict integer upper bound `π^π < 37`. -/
theorem pi_pow_pi_lt_thirty_seven :
    Real.pi ^ Real.pi < 37 := by
  have h := pi_pow_pi_lt_thirty_six_five_div_ten
  linarith

/-- **Unconditional Non-Integrality of `π^π`**: `π^π ∉ ℤ`. -/
theorem not_exists_int_pi_pow_pi :
    ¬ ∃ N : ℤ, Real.pi ^ Real.pi = (N : ℝ) := by
  have hlo := thirty_six_lt_pi_pow_pi
  have hhi := pi_pow_pi_lt_thirty_seven
  refine not_exists_int_of_strict_bracket (k := 36) ?_ ?_
  · push_cast; exact hlo
  · have hcast : (((36 : ℤ) + 1 : ℤ) : ℝ) = (37 : ℝ) := by norm_num
    rw [hcast]; exact hhi

/-- **Unconditional Half-Integer Exclusion for `π^π`**:
Ruling out denominator 2 via `364/10 < π^π < 365/10`. -/
theorem not_half_int_pi_pow_pi :
    ¬ ∃ N : ℤ, Real.pi ^ Real.pi = (N : ℝ) / 2 := by
  rintro ⟨N, hN⟩
  have hlo : (364 / 10 : ℝ) < (N : ℝ) / 2 := by
    rw [← hN]
    exact thirty_six_four_div_ten_lt_pi_pow_pi
  have hhi : (N : ℝ) / 2 < (365 / 10 : ℝ) := by
    rw [← hN]
    exact pi_pow_pi_lt_thirty_six_five_div_ten
  have h1 : (364 : ℝ) < 5 * (N : ℝ) := by linarith
  have h2 : 5 * (N : ℝ) < (365 : ℝ) := by linarith
  have h1' : 364 < 5 * N := by exact_mod_cast h1
  have h2' : 5 * N < 365 := by exact_mod_cast h2
  omega

/-! ## Section 3: Fourth Super-Root and Unified Package -/

/-- Strict integer bracket `1 < superRoot4 2 < 2`. -/
theorem one_lt_superRoot4_two : (1 : ℝ) < superRoot4 2 := by
  have h := superRoot4_two_bounds
  linarith [h.1]

/-- Strict integer upper bound `superRoot4 2 < 2`. -/
theorem superRoot4_two_lt_two : superRoot4 2 < 2 := by
  have h := superRoot4_two_bounds
  linarith [h.2]

/-- **Unconditional Non-Integrality of `superRoot4 2`**: `superRoot4 2 ∉ ℤ`. -/
theorem not_exists_int_superRoot4_two :
    ¬ ∃ N : ℤ, superRoot4 2 = (N : ℝ) := by
  have hlo := one_lt_superRoot4_two
  have hhi := superRoot4_two_lt_two
  refine not_exists_int_of_strict_bracket (k := 1) ?_ ?_
  · push_cast; exact hlo
  · have hcast : (((1 : ℤ) + 1 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast]; exact hhi

/-- **Unified Non-Integrality Package for All Three Size-Free Track B Cousins:**
Each of the three size-free cousins:
1. Fourth super-root `superRoot4 2` (`1 < superRoot4 2 < 2`),
2. Base-transcendence cousin `π^π` (`36 < π^π < 37`),
3. Height-3 cousin `2^(2^√2)` (`6 < 2^(2^√2) < 7`),
is unconditionally proven NOT to be an integer via tight decimal bracketing.

### Mathematical Barrier Contrast:
- **`∉ ℤ` (Non-Integrality):** Trivial and unconditionally solved by elementary decimal
  intervals in standard Lean 4 kernel logic.
- **`∉ ℚ` (Irrationality):** Hits the exact Lock-1 / Schanuel barrier:
  * `superRoot4 2 ∉ ℚ` is conditional on `RealSchanuelProp 3`;
  * `π^π ∉ ℚ` is conditional on 3-variable Schanuel;
  * `2^(2^√2) ∉ ℚ` is conditional on Schanuel at `(log 2, √2 log 2)`.
-/
theorem all_three_size_free_cousins_not_int :
    (¬ ∃ N : ℤ, superRoot4 2 = (N : ℝ)) ∧
    (¬ ∃ N : ℤ, Real.pi ^ Real.pi = (N : ℝ)) ∧
    (¬ ∃ N : ℤ, (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (N : ℝ)) :=
  ⟨not_exists_int_superRoot4_two, not_exists_int_pi_pow_pi, not_exists_int_two_pow_two_sqrt2⟩

/-! ## Section 4: Mandatory `O3` Control Witnesses -/

/-- **O3 Control Witness 1**: The height-3 rational-exponent tower `2^(2^2) = 16` IS an integer,
confirming that non-integrality of `2^(2^√2)` is an essential consequence of `√2 ∉ ℚ` and not a
formalization artifact. -/
theorem o3_control_two_pow_two_pow_two_int :
    ∃ N : ℤ, (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℝ)) = (N : ℝ) := by
  use 16
  have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have h4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  have h_step1 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [← h2, Real.rpow_natCast]
    norm_num
  rw [h_step1, ← h4, Real.rpow_natCast]
  norm_num

/-- **O3 Control Witness 2**: The base tower `2^2 = 4` IS an integer. -/
theorem o3_control_two_pow_two_int :
    ∃ N : ℤ, (2 : ℝ) ^ (2 : ℝ) = (N : ℝ) := by
  use 4
  have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [← h2, Real.rpow_natCast]
  norm_num

end PiTower.Staging.W5B6CousinBrackets
