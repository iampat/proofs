import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.Defs
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.MoonshotRationalTowerGaloisAndBounds

namespace PiTower

/-- Canonical fourth super-root on `(1, ∞)` from `MoonshotSuperRootDichotomyAndBounds`. -/
noncomputable def superRoot4 (y : ℝ) : ℝ :=
  PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 y

end PiTower

namespace PiTower.Staging.W2B6T2LogRatio

open PiTower.MoonshotSuperRootDichotomyAndBounds

/-- A rational number `r` has denominator `≠ 1` if and only if it is not an integer. -/
theorem rat_den_ne_one_iff_not_int (r : ℚ) :
    r.den ≠ 1 ↔ ¬ ∃ m : ℤ, r = (m : ℚ) := by
  constructor
  · rintro hne ⟨m, rfl⟩
    exact hne (Rat.den_intCast m)
  · intro hno h1
    apply hno
    refine ⟨r.num, ?_⟩
    have hmul := Rat.mul_den_eq_num r
    rw [h1, Nat.cast_one, mul_one] at hmul
    exact hmul

/-- Every rational `r` strictly between `1` and `2` has denominator `r.den ≠ 1`. -/
theorem rat_den_ne_one_of_one_lt_lt_two {r : ℚ} (h1 : 1 < r) (h2 : r < 2) : r.den ≠ 1 := by
  rw [rat_den_ne_one_iff_not_int]
  rintro ⟨m, rfl⟩
  have hm1 : (1 : ℤ) < m := by exact_mod_cast h1
  have hm2 : m < 2 := by exact_mod_cast h2
  omega

theorem rpow_eq_two_iff {r : ℝ} (hr : 1 < r) (y : ℝ) :
    r ^ y = 2 ↔ y = Real.log 2 / Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hlogr_ne : Real.log r ≠ 0 := ne_of_gt hlogr_pos
  constructor
  · intro h
    have hlog : Real.log (r ^ y) = Real.log 2 := by rw [h]
    rw [Real.log_rpow hr0] at hlog
    rw [← hlog]
    exact (mul_div_cancel_right₀ y hlogr_ne).symm
  · intro h
    rw [h]
    rw [Real.rpow_def_of_pos hr0]
    rw [mul_comm (Real.log r)]
    rw [div_mul_cancel₀ (Real.log 2) hlogr_ne]
    exact Real.exp_log (by norm_num : (0 : ℝ) < 2)

/-- 1. Equivalence between `PiTower.tetration r 4 = 2` and `PiTower.tetration r 3 = Real.log 2 / Real.log r`
for any base `r > 1`. -/
theorem tet4_eq_two_iff_tet3_eq_log2_div_log {r : ℝ} (hr : 1 < r) :
    PiTower.tetration r 4 = 2 ↔ PiTower.tetration r 3 = Real.log 2 / Real.log r := by
  change r ^ (PiTower.tetration r 3) = 2 ↔ PiTower.tetration r 3 = Real.log 2 / Real.log r
  exact rpow_eq_two_iff hr (PiTower.tetration r 3)

theorem log_eq_log_iff_of_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A = B ↔ Real.log A = Real.log B := by
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← Real.exp_log hA, ← Real.exp_log hB, h]

/-- 2. Equivalence between `PiTower.tetration r 4 = 2` and the iterated-logarithmic form
`(r ^ r) * Real.log r + Real.log (Real.log r) = Real.log (Real.log 2)` for any base `r > 1`. -/
theorem tet4_eq_two_iff_iterated_log {r : ℝ} (hr : 1 < r) :
    PiTower.tetration r 4 = 2 ↔
      (r ^ r) * Real.log r + Real.log (Real.log r) = Real.log (Real.log 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have htet3_pos : 0 < PiTower.tetration r 3 := PiTower.tetration_pos hr0 3
  have hdiv_pos : 0 < Real.log 2 / Real.log r := div_pos hlog2_pos hlogr_pos
  rw [tet4_eq_two_iff_tet3_eq_log2_div_log hr]
  rw [log_eq_log_iff_of_pos htet3_pos hdiv_pos]
  rw [PiTower.tetration_three]
  rw [Real.log_rpow hr0 (r ^ r)]
  rw [Real.log_div (ne_of_gt hlog2_pos) (ne_of_gt hlogr_pos)]
  exact eq_sub_iff_add_eq

/-- 3. Backward reduction and exact equivalence between `Irrational (PiTower.superRoot4 2)`
and non-equality of `PiTower.tetration r 3` to `Real.log 2 / Real.log r` for all rationals
`r > 1` with `r.den ≠ 1`. -/
theorem irrational_superRoot4_two_iff_forall_rat_tet3_ne_log_ratio :
    Irrational (PiTower.superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 → PiTower.tetration (r : ℝ) 3 ≠ Real.log 2 / Real.log (r : ℝ) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num : (1 : ℝ) < 2)
  constructor
  · intro hirr r hr hden heq
    have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have heq4 : PiTower.tetration (r : ℝ) 4 = 2 :=
      (tet4_eq_two_iff_tet3_eq_log2_div_log hr1_R).mpr heq
    have hrt : (r : ℝ) = superRoot4 2 :=
      superRoot4_unique (by norm_num : (1 : ℝ) < 2) hr1_R heq4
    exact hirr ⟨r, hrt⟩
  · rintro hall ⟨r, hrt⟩
    have hr_eq : (r : ℝ) = superRoot4 2 := hrt
    have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact ht1
    have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
    have hlt2_R : (r : ℝ) < 2 := by
      rw [hr_eq]
      exact lt_trans superRoot4_two_bounds.2 (by norm_num : (1447 / 1000 : ℝ) < 2)
    have hlt2 : r < 2 := by exact_mod_cast hlt2_R
    have hden : r.den ≠ 1 := rat_den_ne_one_of_one_lt_lt_two hr1 hlt2
    have heq4 : PiTower.tetration (r : ℝ) 4 = 2 := by
      rw [hr_eq]
      exact hteq
    have heq3 : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) :=
      (tet4_eq_two_iff_tet3_eq_log2_div_log hr1_R).mp heq4
    exact hall r hr1 hden heq3

/-- 4. Backward reduction and exact equivalence between `Irrational (PiTower.superRoot4 2)`
and non-equality in the iterated-logarithmic form for all rationals `r > 1` with `r.den ≠ 1`. -/
theorem irrational_superRoot4_two_iff_forall_rat_iterated_log_ne :
    Irrational (PiTower.superRoot4 2) ↔
      ∀ r : ℚ, 1 < r → r.den ≠ 1 →
        ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) + Real.log (Real.log (r : ℝ)) ≠ Real.log (Real.log 2) := by
  rw [irrational_superRoot4_two_iff_forall_rat_tet3_ne_log_ratio]
  constructor
  · intro hall r hr hden heq
    have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have heq4 : PiTower.tetration (r : ℝ) 4 = 2 :=
      (tet4_eq_two_iff_iterated_log hr1_R).mpr heq
    have heq3 : PiTower.tetration (r : ℝ) 3 = Real.log 2 / Real.log (r : ℝ) :=
      (tet4_eq_two_iff_tet3_eq_log2_div_log hr1_R).mp heq4
    exact hall r hr hden heq3
  · intro hall r hr hden heq3
    have hr1_R : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have heq4 : PiTower.tetration (r : ℝ) 4 = 2 :=
      (tet4_eq_two_iff_tet3_eq_log2_div_log hr1_R).mpr heq3
    have heq : ((r : ℝ) ^ (r : ℝ)) * Real.log (r : ℝ) + Real.log (Real.log (r : ℝ)) = Real.log (Real.log 2) :=
      (tet4_eq_two_iff_iterated_log hr1_R).mp heq4
    exact hall r hr hden heq

/-! ## Section 5: O3 Controls and Hypothesis-Necessity Witnesses -/

/-- O3 Control 5a: Height-3 tetration of `2` is exactly `16`. -/
theorem o3_control_integer_two_tet3 : PiTower.tetration (2 : ℝ) 3 = 16 := by
  rw [PiTower.tetration_three]
  norm_num

/-- O3 Control 5b: The log-ratio `log 2 / log r` at `r = 2` is exactly `1`. -/
theorem o3_control_integer_two_log_ratio :
    Real.log 2 / Real.log (2 : ℝ) = 1 := by
  exact div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

/-- O3 Control 5c: Why `r.den ≠ 1` is necessary — at integer `r = 2`, `tetration 2 3 = 16 ≠ 1 = log 2 / log 2`. -/
theorem o3_control_integer_two_ne :
    PiTower.tetration (2 : ℝ) 3 ≠ Real.log 2 / Real.log (2 : ℝ) := by
  rw [o3_control_integer_two_tet3, o3_control_integer_two_log_ratio]
  norm_num

/-- O3 Control 5d: Why `r.den ≠ 1` is necessary in iterated-log form — at `r = 2`, the equality fails. -/
theorem o3_control_integer_two_iterated_log_ne :
    ((2 : ℝ) ^ (2 : ℝ)) * Real.log (2 : ℝ) + Real.log (Real.log (2 : ℝ)) ≠ Real.log (Real.log 2) := by
  intro heq
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have htet4 : PiTower.tetration (2 : ℝ) 4 = 2 :=
    (tet4_eq_two_iff_iterated_log h2_gt1).mpr heq
  have htet3 : PiTower.tetration (2 : ℝ) 3 = Real.log 2 / Real.log (2 : ℝ) :=
    (tet4_eq_two_iff_tet3_eq_log2_div_log h2_gt1).mp htet4
  exact o3_control_integer_two_ne htet3

/-- O3 Control 5e: At the true real super-root `superRoot4 2`, the log-ratio equality holds identically. -/
theorem o3_control_real_superRoot4_two_tet3_eq :
    PiTower.tetration (superRoot4 2) 3 = Real.log 2 / Real.log (superRoot4 2) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num : (1 : ℝ) < 2)
  exact (tet4_eq_two_iff_tet3_eq_log2_div_log ht1).mp hteq

/-- O3 Control 5f: At the true real super-root `superRoot4 2`, the iterated-log equality holds identically. -/
theorem o3_control_real_superRoot4_two_iterated_log_eq :
    ((superRoot4 2) ^ (superRoot4 2)) * Real.log (superRoot4 2) +
      Real.log (Real.log (superRoot4 2)) = Real.log (Real.log 2) := by
  obtain ⟨ht1, hteq⟩ := superRoot4_spec (y := 2) (by norm_num : (1 : ℝ) < 2)
  exact (tet4_eq_two_iff_iterated_log ht1).mp hteq

/-- O3 Control 5g: Why `1 < r` is necessary — at `r = 1`, `Real.log 1 = 0` so `Real.log 2 / Real.log 1 = 0`,
while `tetration 1 3 = 1 ≠ 0`. -/
theorem o3_control_base_one_ne :
    PiTower.tetration (1 : ℝ) 3 ≠ Real.log 2 / Real.log (1 : ℝ) := by
  rw [Real.log_one, div_zero]
  rw [PiTower.tetration_three]
  norm_num

end PiTower.Staging.W2B6T2LogRatio
