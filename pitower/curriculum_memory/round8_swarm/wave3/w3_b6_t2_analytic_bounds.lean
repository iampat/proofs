import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.Defs
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 3 (`w3_b6_t2_analytic_bounds`): Exact Analytic Derivatives & Arithmetic Bounds for Tetration Towers

Exact derivatives, strict monotonicity, and unconditional radical bounds for
`tetration x k` (`k = 2, 3, 4`), `t_2 = superRoot4 2`, and `s_2 = superRoot3 2`.
-/

namespace PiTower

/-- Forward alias for `superRoot4` in namespace `PiTower`. -/
noncomputable abbrev superRoot4 : ℝ → ℝ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4

/-- Forward alias for `superRoot3` in namespace `PiTower`. -/
noncomputable abbrev superRoot3 : ℝ → ℝ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3

end PiTower

namespace PiTower.Staging.W3B6T2AnalyticBounds

open PiTower
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Exact `HasDerivAt` Formulas for `tetration x k` (`k = 2, 3, 4`) on `(0, ∞)` -/

/-- Exact derivative of `tetration t 2 = t ^ t` on `(0, ∞)`. -/
theorem hasDerivAt_tetration_two {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => PiTower.tetration t 2) (x ^ x * (Real.log x + 1)) x := by
  have h_id : HasDerivAt id 1 x := hasDerivAt_id x
  have h_pow := HasDerivAt.rpow h_id h_id hx
  have h_eq : (fun t : ℝ => id t ^ id t) = fun t => PiTower.tetration t 2 := by
    funext t
    exact (PiTower.tetration_two t).symm
  rw [h_eq] at h_pow
  have hd_eq : (1 : ℝ) * id x * (id x) ^ (id x - 1) + (1 : ℝ) * (id x) ^ id x * Real.log (id x) =
      x ^ x * (Real.log x + 1) := by
    dsimp [id]
    rw [one_mul, one_mul, Real.rpow_sub_one hx.ne', mul_div_cancel₀ (x ^ x) hx.ne']
    ring
  rw [hd_eq] at h_pow
  exact h_pow

/-- Exact derivative of `tetration t 3 = t ^ (t ^ t)` on `(0, ∞)`. -/
theorem hasDerivAt_tetration_three {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => PiTower.tetration t 3)
      (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) x := by
  have h_id : HasDerivAt id 1 x := hasDerivAt_id x
  have h_two := hasDerivAt_tetration_two hx
  have h_pow := HasDerivAt.rpow h_id h_two hx
  have h_eq : (fun t : ℝ => id t ^ PiTower.tetration t 2) = fun t => PiTower.tetration t 3 := rfl
  rw [h_eq] at h_pow
  have hd_eq : (1 : ℝ) * PiTower.tetration x 2 * (id x) ^ (PiTower.tetration x 2 - 1) +
      (x ^ x * (Real.log x + 1)) * (id x) ^ PiTower.tetration x 2 * Real.log (id x) =
      PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x) := by
    dsimp [id]
    rw [one_mul, Real.rpow_sub_one hx.ne']
    change PiTower.tetration x 2 * (PiTower.tetration x 3 / x) +
        (x ^ x * (Real.log x + 1)) * PiTower.tetration x 3 * Real.log x =
        PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)
    ring
  rw [hd_eq] at h_pow
  exact h_pow

/-- Exact derivative of `tetration t 4 = t ^ (t ^ (t ^ t))` on `(0, ∞)`. -/
theorem hasDerivAt_tetration_four {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => PiTower.tetration t 4)
      (PiTower.tetration x 4 * (PiTower.tetration x 3 / x +
        (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x)) x := by
  have h_id : HasDerivAt id 1 x := hasDerivAt_id x
  have h_three := hasDerivAt_tetration_three hx
  have h_pow := HasDerivAt.rpow h_id h_three hx
  have h_eq : (fun t : ℝ => id t ^ PiTower.tetration t 3) = fun t => PiTower.tetration t 4 := rfl
  rw [h_eq] at h_pow
  have hd_eq : (1 : ℝ) * PiTower.tetration x 3 * (id x) ^ (PiTower.tetration x 3 - 1) +
      (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) *
        (id x) ^ PiTower.tetration x 3 * Real.log (id x) =
      PiTower.tetration x 4 * (PiTower.tetration x 3 / x +
        (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x) := by
    dsimp [id]
    rw [one_mul, Real.rpow_sub_one hx.ne']
    change PiTower.tetration x 3 * (PiTower.tetration x 4 / x) +
        (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) *
          PiTower.tetration x 4 * Real.log x =
        PiTower.tetration x 4 * (PiTower.tetration x 3 / x +
          (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x)
    ring
  rw [hd_eq] at h_pow
  exact h_pow

/-- Derivative value formula for `tetration t 4` on `(0, ∞)`. -/
theorem deriv_tetration_four_eq {x : ℝ} (hx : 0 < x) :
    deriv (fun t => PiTower.tetration t 4) x =
      PiTower.tetration x 4 * (PiTower.tetration x 3 / x +
        (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x) :=
  (hasDerivAt_tetration_four hx).deriv

/-! ## Section 2: Strict Positivity & Quantitative Lower Bounds on `[1, ∞)` -/

lemma le_tetration_two_of_one_le {x : ℝ} (hx : 1 ≤ x) : x ≤ PiTower.tetration x 2 := by
  have h_rpow : x ^ (1 : ℝ) ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le hx hx
  rw [Real.rpow_one] at h_rpow
  rw [PiTower.tetration_two]
  exact h_rpow

lemma one_le_tetration_two_div_self {x : ℝ} (hx : 1 ≤ x) : 1 ≤ PiTower.tetration x 2 / x := by
  have hpos : 0 < x := by linarith
  rw [le_div_iff₀ hpos, one_mul]
  exact le_tetration_two_of_one_le hx

lemma one_le_tetration_two {x : ℝ} (hx : 1 ≤ x) : 1 ≤ PiTower.tetration x 2 := by
  have hx_pos : 0 ≤ x := by linarith
  rw [PiTower.tetration_two]
  exact Real.one_le_rpow hx hx_pos

lemma le_tetration_three_of_one_le {x : ℝ} (hx : 1 ≤ x) : x ≤ PiTower.tetration x 3 := by
  have h1 : 1 ≤ PiTower.tetration x 2 := one_le_tetration_two hx
  have h_rpow : x ^ (1 : ℝ) ≤ x ^ (PiTower.tetration x 2) :=
    Real.rpow_le_rpow_of_exponent_le hx h1
  rw [Real.rpow_one] at h_rpow
  change x ≤ PiTower.tetration x 3
  exact h_rpow

lemma one_le_tetration_three_div_self {x : ℝ} (hx : 1 ≤ x) : 1 ≤ PiTower.tetration x 3 / x := by
  have hpos : 0 < x := by linarith
  rw [le_div_iff₀ hpos, one_mul]
  exact le_tetration_three_of_one_le hx

lemma one_le_tetration_three {x : ℝ} (hx : 1 ≤ x) : 1 ≤ PiTower.tetration x 3 := by
  have h2 : 0 ≤ PiTower.tetration x 2 := by linarith [one_le_tetration_two hx]
  change 1 ≤ x ^ (PiTower.tetration x 2)
  exact Real.one_le_rpow hx h2

lemma one_le_tetration_four {x : ℝ} (hx : 1 ≤ x) : 1 ≤ PiTower.tetration x 4 := by
  have h3 : 0 ≤ PiTower.tetration x 3 := by linarith [one_le_tetration_three hx]
  change 1 ≤ x ^ (PiTower.tetration x 3)
  exact Real.one_le_rpow hx h3

/-- Quantitative lower bound `1 ≤ deriv (fun t => tetration t 4) x` for every `x ≥ 1`. -/
theorem one_le_deriv_tetration_four {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ deriv (fun t => PiTower.tetration t 4) x := by
  have hx_pos : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1_tet4 : 1 ≤ PiTower.tetration x 4 := one_le_tetration_four hx
  have h1_div3 : 1 ≤ PiTower.tetration x 3 / x := one_le_tetration_three_div_self hx
  have h1_tet3 : 1 ≤ PiTower.tetration x 3 := one_le_tetration_three hx
  have h1_div2 : 1 ≤ PiTower.tetration x 2 / x := one_le_tetration_two_div_self hx
  have h_term2 : 0 ≤ (x ^ x * (Real.log x + 1)) * Real.log x :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [hlog_nonneg])) hlog_nonneg
  have h_inner3 : 1 ≤ PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x := by
    linarith [h1_div2, h_term2]
  have h_d3_nonneg : 0 ≤ PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x) :=
    mul_nonneg (by linarith [h1_tet3]) (by linarith [h_inner3])
  have h_term3 : 0 ≤ (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x :=
    mul_nonneg h_d3_nonneg hlog_nonneg
  have h_inner4 : 1 ≤ PiTower.tetration x 3 / x +
      (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x := by
    linarith [h1_div3, h_term3]
  rw [deriv_tetration_four_eq hx_pos]
  have : (1 : ℝ) * 1 ≤ PiTower.tetration x 4 * (PiTower.tetration x 3 / x +
      (PiTower.tetration x 3 * (PiTower.tetration x 2 / x + (x ^ x * (Real.log x + 1)) * Real.log x)) * Real.log x) :=
    mul_le_mul h1_tet4 h_inner4 (by norm_num) (by linarith [h1_tet4])
  linarith

/-- Strict positivity of `deriv (fun t => tetration t 4) x` for every `x ≥ 1`. -/
theorem deriv_tetration_four_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < deriv (fun t => PiTower.tetration t 4) x :=
  lt_of_lt_of_le zero_lt_one (one_le_deriv_tetration_four hx)

/-- Quantitative lower bound `2 ≤ deriv (fun t => tetration t 4) t_2` at `t_2 = superRoot4 2`. -/
theorem deriv_tetration_four_at_superRoot4_two_ge_two :
    2 ≤ deriv (fun t => PiTower.tetration t 4) (PiTower.superRoot4 2) := by
  have ht_spec := superRoot4_spec (y := 2) (by norm_num)
  have ht1 : 1 ≤ PiTower.superRoot4 2 := ht_spec.1.le
  have hteq : PiTower.tetration (PiTower.superRoot4 2) 4 = 2 := ht_spec.2
  have hpos : 0 < PiTower.superRoot4 2 := by linarith
  have h1_div3 := one_le_tetration_three_div_self ht1
  have hlog_nonneg : 0 ≤ Real.log (PiTower.superRoot4 2) := Real.log_nonneg ht1
  have h1_tet3 := one_le_tetration_three ht1
  have h1_div2 := one_le_tetration_two_div_self ht1
  have h_term2 : 0 ≤ ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [hlog_nonneg])) hlog_nonneg
  have h_inner3 : 1 ≤ PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
      ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2) := by
    linarith [h1_div2, h_term2]
  have h_d3_nonneg : 0 ≤ PiTower.tetration (PiTower.superRoot4 2) 3 *
      (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
        ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2)) :=
    mul_nonneg (by linarith [h1_tet3]) (by linarith [h_inner3])
  have h_term3 : 0 ≤ (PiTower.tetration (PiTower.superRoot4 2) 3 *
      (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
        ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2))) * Real.log (PiTower.superRoot4 2) :=
    mul_nonneg h_d3_nonneg hlog_nonneg
  have h_inner4 : 1 ≤ PiTower.tetration (PiTower.superRoot4 2) 3 / (PiTower.superRoot4 2) +
      (PiTower.tetration (PiTower.superRoot4 2) 3 *
        (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
          ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2))) * Real.log (PiTower.superRoot4 2) := by
    linarith [h1_div3, h_term3]
  rw [deriv_tetration_four_eq hpos, hteq]
  calc (2 : ℝ) = 2 * 1 := by ring
    _ ≤ 2 * (PiTower.tetration (PiTower.superRoot4 2) 3 / (PiTower.superRoot4 2) +
        (PiTower.tetration (PiTower.superRoot4 2) 3 *
          (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
            ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2))) * Real.log (PiTower.superRoot4 2)) :=
      mul_le_mul_of_nonneg_left h_inner4 (by norm_num)

/-- Strict lower bound `2 < deriv (fun t => tetration t 4) t_2` at `t_2 = superRoot4 2`. -/
theorem deriv_tetration_four_at_superRoot4_two_gt_two :
    2 < deriv (fun t => PiTower.tetration t 4) (PiTower.superRoot4 2) := by
  have ht_spec := superRoot4_spec (y := 2) (by norm_num)
  have ht1 : 1 ≤ PiTower.superRoot4 2 := ht_spec.1.le
  have ht1_lt : 1 < PiTower.superRoot4 2 := ht_spec.1
  have hteq : PiTower.tetration (PiTower.superRoot4 2) 4 = 2 := ht_spec.2
  have hpos : 0 < PiTower.superRoot4 2 := by linarith
  have h1_div3 := one_le_tetration_three_div_self ht1
  have hlog_pos : 0 < Real.log (PiTower.superRoot4 2) := Real.log_pos ht1_lt
  have hlog_nonneg : 0 ≤ Real.log (PiTower.superRoot4 2) := hlog_pos.le
  have h1_tet3 := one_le_tetration_three ht1
  have h1_div2 := one_le_tetration_two_div_self ht1
  have h_term2 : 0 ≤ ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [hlog_nonneg])) hlog_nonneg
  have h_inner3 : 1 ≤ PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
      ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2) := by
    linarith [h1_div2, h_term2]
  have h_d3_pos : 0 < PiTower.tetration (PiTower.superRoot4 2) 3 *
      (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
        ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2)) :=
    mul_pos (by linarith [h1_tet3]) (by linarith [h_inner3])
  have h_term3_pos : 0 < (PiTower.tetration (PiTower.superRoot4 2) 3 *
      (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
        ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2))) * Real.log (PiTower.superRoot4 2) :=
    mul_pos h_d3_pos hlog_pos
  have h_inner4_gt : 1 < PiTower.tetration (PiTower.superRoot4 2) 3 / (PiTower.superRoot4 2) +
      (PiTower.tetration (PiTower.superRoot4 2) 3 *
        (PiTower.tetration (PiTower.superRoot4 2) 2 / (PiTower.superRoot4 2) +
          ((PiTower.superRoot4 2) ^ (PiTower.superRoot4 2) * (Real.log (PiTower.superRoot4 2) + 1)) * Real.log (PiTower.superRoot4 2))) * Real.log (PiTower.superRoot4 2) := by
    linarith [h1_div3, h_term3_pos]
  rw [deriv_tetration_four_eq hpos, hteq]
  linarith [h_inner4_gt]

/-! ## Section 3: Unconditional Comparison & Radical-Power Exclusions -/

/-- Unconditional comparison `t_2 < s_2`: `superRoot4 2 < superRoot3 2`. -/
theorem superRoot4_two_lt_superRoot3_two : PiTower.superRoot4 2 < PiTower.superRoot3 2 := by
  have ht_spec := superRoot4_spec (y := 2) (by norm_num)
  have ht1 : 1 < PiTower.superRoot4 2 := ht_spec.1
  have hteq : PiTower.tetration (PiTower.superRoot4 2) 4 = 2 := ht_spec.2
  rw [lt_superRoot3_iff (by norm_num) ht1.le]
  calc PiTower.tetration (PiTower.superRoot4 2) 3
      < PiTower.tetration (PiTower.superRoot4 2) 4 := PiTower.tetration_lt_succ ht1 3
    _ = 2 := hteq

/-- Universal bound for iterated powers of `√2`: `∀ k : ℕ, tetration (√2) k < 2`. -/
theorem tetration_sqrt_two_lt_two (k : ℕ) : PiTower.tetration (Real.sqrt 2) k < 2 := by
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

/-- Unconditional radical lower bound: `√2 < superRoot4 2`. -/
theorem sqrt_two_lt_superRoot4_two : Real.sqrt 2 < PiTower.superRoot4 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_lt_sqrt_two.le
  rw [lt_superRoot4_iff (by norm_num) h1]
  exact tetration_sqrt_two_lt_two 4

/-- Unconditional radical lower bound: `√2 < superRoot3 2`. -/
theorem sqrt_two_lt_superRoot3_two : Real.sqrt 2 < PiTower.superRoot3 2 :=
  lt_trans sqrt_two_lt_superRoot4_two superRoot4_two_lt_superRoot3_two

/-- Infinite family of radical-power lower bounds: `∀ k : ℕ, 2 ^ (1 / (k + 2)) < superRoot4 2`. -/
theorem two_rpow_inv_succ_succ_lt_superRoot4_two (k : ℕ) :
    (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 2)) < PiTower.superRoot4 2 := by
  have h_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h_rpow_le : (2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 2)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h_le
  have h_sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  rw [h_sqrt] at h_rpow_le
  exact lt_of_le_of_lt h_rpow_le sqrt_two_lt_superRoot4_two

/-- Non-integrality / radical exclusion: `∀ n ≥ 2, superRoot4 2 ≠ 2 ^ (1 / n)`. -/
theorem superRoot4_two_ne_two_rpow_inv_nat {n : ℕ} (hn : 2 ≤ n) :
    PiTower.superRoot4 2 ≠ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_le : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn_real
  have h_rpow_le : (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h_le
  have h_sqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  rw [h_sqrt] at h_rpow_le
  have h_lt : (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) < PiTower.superRoot4 2 :=
    lt_of_le_of_lt h_rpow_le sqrt_two_lt_superRoot4_two
  exact h_lt.ne'

/-- General radical-power exclusion: any `n`-th root `a ^ (1 / n)` with `a ≤ 2 ^ (n / 2)` is strictly less than `t_2`. -/
theorem nat_root_lt_superRoot4_two {a n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (h_bound : (a : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2)) :
    (a : ℝ) ^ ((1 : ℝ) / (n : ℝ)) < PiTower.superRoot4 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h_rpow_le : (a : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (by exact_mod_cast ha.le) h_bound (one_div_nonneg.mpr hn_pos.le)
  have h_mul : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ ((1 : ℝ) / (n : ℝ)) = (2 : ℝ) ^ (((n : ℝ) / 2) * (1 / (n : ℝ))) :=
    (Real.rpow_mul (by norm_num) ((n : ℝ) / 2) (1 / (n : ℝ))).symm
  have h_cancel : ((n : ℝ) / 2) * (1 / (n : ℝ)) = 1 / 2 := by
    field_simp
  rw [h_mul, h_cancel, (Real.sqrt_eq_rpow 2).symm] at h_rpow_le
  exact lt_of_le_of_lt h_rpow_le sqrt_two_lt_superRoot4_two

/-- Corollary: `superRoot4 2` cannot be expressed as `a ^ (1 / n)` for any integers `a, n` with `a ≤ 2 ^ (n / 2)`. -/
theorem superRoot4_two_ne_nat_root {a n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (h_bound : (a : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2)) :
    PiTower.superRoot4 2 ≠ (a : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
  (nat_root_lt_superRoot4_two ha hn h_bound).ne'

/-! ## Section 4: `O3` Controls & Canonical Evaluation Witnesses -/

/-- O3 Control 1: `tetration 1 4 = 1`. -/
theorem o3_tetration_one_four : PiTower.tetration 1 4 = 1 :=
  tetration_one_base 4

/-- O3 Control 2: `tetration 2 4 = 65536`. -/
theorem o3_tetration_two_four : PiTower.tetration (2 : ℝ) 4 = 65536 :=
  tetration_two_four_eq

/-- O3 Control 3: `hasDerivAt_tetration_two` evaluated at `x = 1` yields `1`. -/
theorem o3_hasDerivAt_tetration_two_at_one :
    HasDerivAt (fun t => PiTower.tetration t 2) 1 1 := by
  have hd := hasDerivAt_tetration_two zero_lt_one
  have h_eval : (1 : ℝ) ^ (1 : ℝ) * (Real.log 1 + 1) = 1 := by
    rw [Real.log_one, zero_add, Real.rpow_one, mul_one]
  rw [h_eval] at hd
  exact hd

/-- O3 Control 4: `deriv (fun t => tetration t 2) 1 = 1` (matching `f_2'(0) = 1`). -/
theorem o3_deriv_tetration_two_at_one :
    deriv (fun t => PiTower.tetration t 2) 1 = 1 :=
  o3_hasDerivAt_tetration_two_at_one.deriv

end PiTower.Staging.W3B6T2AnalyticBounds
