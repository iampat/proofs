import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import PiTower.Verified.Defs
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds
import PiTower.Verified.GelfondSchneiderCorollaries

/-!
# Round 8 Wave 4 (`w4_a6_height_k_duality`): Universal Height-k Tetration Integrality Duality & O3 Barrier

Track A (`tet4_pi`), Niche `N1_backward_reduction`.

This module formalizes clean, self-contained, zero-sorry Lean 4 theorems establishing:
1. **Universal Height-k Tetration Integrality Duality (for ALL `k ≥ 1`, `b > 1`, `N : ℤ`, `N ≥ 2`):**
   - Exact logarithmic-ratio equivalence:
     `tetration b (k + 1) = N ↔ tetration b k = log N / log b`
   - Log-multiplication corollary:
     `tetration b (k + 1) = N → tetration b k * log b = log N`
   - Real super-root inverse power representation:
     `tetration b (k + 1) = N → N ^ (1 / tetration b k) = b`
   - Universal backward reduction criterion:
     `not_exists_int_tetration_succ_of_forall_ne_log_ratio`
     (if `tetration b k ≠ log N / log b` for all `N ≥ 2`, then `^ (k+1) b` cannot be an integer).

2. **Height-3 vs Height-4 Irrationality-Insufficiency Witness (Lean O3 Barrier):**
   - Unconditional existence of an irrational base whose height-3 tower is an integer:
     `exists_irrational_base_with_int_tetration_three`
     (witnessed by `b = superRoot3 2 > 1`, with `Irrational (superRoot3 2)` and `^3 b = 2`).
   - Sharp barrier deduction:
     `irrational_alone_does_not_imply_tet3_not_int`
     (proves unconditionally that `Irrational b` alone does NOT rule out `∃ N : ℤ, tetration b 3 = N`).
   - Height-2 transcendental-base witness via `superRoot2 2`:
     `exists_irrational_base_with_int_tetration_two`
     and `irrational_alone_does_not_imply_tet2_not_int`.

3. **O3 True-Negative Controls:**
   - Numerical baseline evaluations: `^1 2 = 2`, `^2 2 = 4`, `^3 2 = 16`, `^4 2 = 65536`.
   - Exact duality verification at `b = 2, k = 3, N = 65536`:
     `tetration 2 3 = log 65536 / log 2`.
-/

namespace PiTower.Staging.W4A6HeightKDuality

open Real
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## 1. Universal Height-k Tetration Integrality Duality -/

/-- **Universal Height-`k` Tetration Integrality Duality:**
For any base `b > 1`, height `k : ℕ`, and integer `N ≥ 2`, the height-`(k + 1)` tower
takes the integer value `N` if and only if the height-`k` tower equals `log N / log b`. -/
theorem tetration_succ_eq_int_iff_log_ratio {b : ℝ} (hb : 1 < b) (k : ℕ) {N : ℤ} (hN : 2 ≤ N) :
    PiTower.tetration b (k + 1) = (N : ℝ) ↔
    PiTower.tetration b k = Real.log (N : ℝ) / Real.log b := by
  have hb0 : 0 < b := by linarith
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have hlogb_ne : Real.log b ≠ 0 := hlogb_pos.ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hTk_pos : 0 < PiTower.tetration b k := PiTower.tetration_pos hb0 k
  have hsucc_pos : 0 < PiTower.tetration b (k + 1) := PiTower.tetration_pos hb0 (k + 1)
  constructor
  · intro h
    have hlog : Real.log (PiTower.tetration b (k + 1)) = Real.log (N : ℝ) := by rw [h]
    rw [PiTower.tetration_succ, Real.log_rpow hb0] at hlog
    rw [← hlog, mul_div_cancel_right₀ _ hlogb_ne]
  · intro h
    have hmul : PiTower.tetration b k * Real.log b = Real.log (N : ℝ) := by
      rw [h, div_mul_cancel₀ _ hlogb_ne]
    have hlog_eq : Real.log (PiTower.tetration b (k + 1)) = Real.log (N : ℝ) := by
      rw [PiTower.tetration_succ, Real.log_rpow hb0, hmul]
    have hexp := congr_arg Real.exp hlog_eq
    rwa [Real.exp_log hsucc_pos, Real.exp_log hN_pos] at hexp

/-- If `tetration b (k + 1) = N`, then `tetration b k * log b = log N`. -/
theorem tetration_succ_eq_int_implies_log_mul {b : ℝ} (hb : 1 < b) (k : ℕ) {N : ℤ} (hN : 2 ≤ N)
    (h : PiTower.tetration b (k + 1) = (N : ℝ)) :
    PiTower.tetration b k * Real.log b = Real.log (N : ℝ) := by
  have hratio := (tetration_succ_eq_int_iff_log_ratio hb k hN).mp h
  have hlogb_ne : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [hratio, div_mul_cancel₀ _ hlogb_ne]

/-- If `tetration b (k + 1) = N`, then the base `b` is recovered as `N ^ (1 / tetration b k)`. -/
theorem tetration_succ_eq_int_implies_rpow_inv {b : ℝ} (hb : 1 < b) (k : ℕ) {N : ℤ} (_hN : 2 ≤ N)
    (h : PiTower.tetration b (k + 1) = (N : ℝ)) :
    (N : ℝ) ^ (1 / PiTower.tetration b k) = b := by
  have hb0 : 0 < b := by linarith
  have hTk_pos : 0 < PiTower.tetration b k := PiTower.tetration_pos hb0 k
  have hsucc : b ^ (PiTower.tetration b k) = (N : ℝ) := h
  rw [← hsucc, ← Real.rpow_mul hb0.le, mul_one_div_cancel hTk_pos.ne', Real.rpow_one]

/-- **Universal Backward Reduction Criterion:**
If for every integer `N ≥ 2`, the height-`k` tower is not equal to `log N / log b`,
then the height-`(k + 1)` tower is NOT an integer. -/
theorem not_exists_int_tetration_succ_of_forall_ne_log_ratio {b : ℝ} (hb : 1 < b) (k : ℕ)
    (h : ∀ N : ℤ, 2 ≤ N → PiTower.tetration b k ≠ Real.log (N : ℝ) / Real.log b) :
    ¬ ∃ N : ℤ, PiTower.tetration b (k + 1) = (N : ℝ) := by
  rintro ⟨N, hN_eq⟩
  have h1lt : 1 < PiTower.tetration b (k + 1) :=
    PiTower.one_lt_tetration hb (by omega : 1 ≤ k + 1)
  rw [hN_eq] at h1lt
  have hN_ge2 : 2 ≤ N := by
    have : (1 : ℤ) < N := by exact_mod_cast h1lt
    omega
  have h_ratio := (tetration_succ_eq_int_iff_log_ratio hb k hN_ge2).mp hN_eq
  exact h N hN_ge2 h_ratio

/-! ## 2. Height-Specific Duality Specializations (Height 4, Height 3, Height 2) -/

/-- **Height-4 Duality:** `^4 b = N ↔ ^3 b = log N / log b`. -/
theorem tet4_eq_int_iff_tet3_eq_log_ratio {b : ℝ} (hb : 1 < b) {N : ℤ} (hN : 2 ≤ N) :
    PiTower.tetration b 4 = (N : ℝ) ↔
    PiTower.tetration b 3 = Real.log (N : ℝ) / Real.log b :=
  tetration_succ_eq_int_iff_log_ratio hb 3 hN

/-- **Height-4 Log-Multiplication Corollary:** `^4 b = N → ^3 b * log b = log N`. -/
theorem tet4_eq_int_implies_tet3_log_mul {b : ℝ} (hb : 1 < b) {N : ℤ} (hN : 2 ≤ N)
    (h : PiTower.tetration b 4 = (N : ℝ)) :
    PiTower.tetration b 3 * Real.log b = Real.log (N : ℝ) :=
  tetration_succ_eq_int_implies_log_mul hb 3 hN h

/-- **Height-4 Base Recovery:** `^4 b = N → N ^ (1 / ^3 b) = b`. -/
theorem tet4_eq_int_implies_rpow_inv {b : ℝ} (hb : 1 < b) {N : ℤ} (hN : 2 ≤ N)
    (h : PiTower.tetration b 4 = (N : ℝ)) :
    (N : ℝ) ^ (1 / PiTower.tetration b 3) = b :=
  tetration_succ_eq_int_implies_rpow_inv hb 3 hN h

/-- **Height-4 Backward Reduction Criterion:**
If `^3 b ≠ log N / log b` for all `N ≥ 2`, then `^4 b` is not an integer. -/
theorem not_exists_int_tet4_of_forall_ne_log_ratio {b : ℝ} (hb : 1 < b)
    (h : ∀ N : ℤ, 2 ≤ N → PiTower.tetration b 3 ≠ Real.log (N : ℝ) / Real.log b) :
    ¬ ∃ N : ℤ, PiTower.tetration b 4 = (N : ℝ) :=
  not_exists_int_tetration_succ_of_forall_ne_log_ratio hb 3 h

/-- **Height-3 Duality:** `^3 b = N ↔ ^2 b = log N / log b`. -/
theorem tet3_eq_int_iff_tet2_eq_log_ratio {b : ℝ} (hb : 1 < b) {N : ℤ} (hN : 2 ≤ N) :
    PiTower.tetration b 3 = (N : ℝ) ↔
    PiTower.tetration b 2 = Real.log (N : ℝ) / Real.log b :=
  tetration_succ_eq_int_iff_log_ratio hb 2 hN

/-- **Height-3 Backward Reduction Criterion:**
If `^2 b ≠ log N / log b` for all `N ≥ 2`, then `^3 b` is not an integer. -/
theorem not_exists_int_tet3_of_forall_ne_log_ratio {b : ℝ} (hb : 1 < b)
    (h : ∀ N : ℤ, 2 ≤ N → PiTower.tetration b 2 ≠ Real.log (N : ℝ) / Real.log b) :
    ¬ ∃ N : ℤ, PiTower.tetration b 3 = (N : ℝ) :=
  not_exists_int_tetration_succ_of_forall_ne_log_ratio hb 2 h

/-- **Height-2 Duality:** `^2 b = N ↔ b = log N / log b`. -/
theorem tet2_eq_int_iff_b_eq_log_ratio {b : ℝ} (hb : 1 < b) {N : ℤ} (hN : 2 ≤ N) :
    PiTower.tetration b 2 = (N : ℝ) ↔
    b = Real.log (N : ℝ) / Real.log b := by
  have h := tetration_succ_eq_int_iff_log_ratio hb 1 hN
  rwa [PiTower.tetration_one] at h

/-! ## 3. Height-3 & Height-2 Irrationality-Insufficiency Witnesses (Lean O3 Barrier) -/

/-- **Unconditional Height-3 Witness:**
There exists a real base `b > 1` such that `Irrational b` holds and `^3 b = 2` (an integer).
Witnessed by `b = superRoot3 2`. -/
theorem exists_irrational_base_with_int_tetration_three :
    ∃ b : ℝ, 1 < b ∧ Irrational b ∧ ∃ N : ℤ, PiTower.tetration b 3 = (N : ℝ) := by
  use superRoot3 2
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hspec := superRoot3_spec h12
  refine ⟨hspec.1, irrational_superRoot3_two, 2, ?_⟩
  exact_mod_cast hspec.2

/-- **Irrationality-Alone Insufficiency Barrier (Height 3):**
Proving `Irrational b` alone for `b > 1` does NOT rule out `∃ N : ℤ, tetration b 3 = N`. -/
theorem irrational_alone_does_not_imply_tet3_not_int :
    ¬ (∀ b : ℝ, 1 < b → Irrational b → ¬ ∃ N : ℤ, PiTower.tetration b 3 = (N : ℝ)) := by
  intro h
  obtain ⟨b, hb1, hbirr, N, hN⟩ := exists_irrational_base_with_int_tetration_three
  exact h b hb1 hbirr ⟨N, hN⟩

/-- Alternative formulation of height-3 irrationality insufficiency with conjoined hypotheses. -/
theorem irrational_alone_does_not_imply_tet3_not_int' :
    ¬ (∀ b : ℝ, 1 < b ∧ Irrational b → ¬ ∃ N : ℤ, PiTower.tetration b 3 = (N : ℝ)) := by
  intro h
  obtain ⟨b, hb1, hbirr, N, hN⟩ := exists_irrational_base_with_int_tetration_three
  exact h b ⟨hb1, hbirr⟩ ⟨N, hN⟩

/-- The unique real second super-root `superRoot2 y > 1` satisfying `^2 (superRoot2 y) = y`
for `y > 1` (and `1` for `y ≤ 1`). -/
noncomputable def superRoot2 (y : ℝ) : ℝ :=
  if h : 1 < y then Classical.choose (existsUnique_superRoot (h := 2) (by decide) h).exists else 1

/-- Specification of `superRoot2 y` for `y > 1`: `1 < superRoot2 y` and
`PiTower.tetration (superRoot2 y) 2 = y`. -/
theorem superRoot2_spec {y : ℝ} (hy : 1 < y) :
    1 < superRoot2 y ∧ PiTower.tetration (superRoot2 y) 2 = y := by
  simp only [superRoot2, hy, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_superRoot (h := 2) (by decide) hy).exists

/-- Unconditional irrationality of `superRoot2 2` (the unique real solution `s > 1` of `s ^ s = 2`). -/
theorem irrational_superRoot2_two : Irrational (superRoot2 2) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨hb1, hbtet⟩ := superRoot2_spec h12
  rintro ⟨r, hr_eq⟩
  have hr1_R : (1 : ℝ) < (r : ℝ) := by rw [hr_eq]; exact hb1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast hr1_R
  have hr_pos : (0 : ℚ) < r := lt_trans zero_lt_one hr1
  have h2_mem : (2 : ℕ) ∈ ({1, 2, 3} : Finset ℕ) := by decide
  have hN_int : ∃ N : ℤ, PiTower.tetration (r : ℝ) 2 = (N : ℝ) := by
    refine ⟨2, ?_⟩
    rw [hr_eq]
    exact hbtet
  have h_int := PiTower.GelfondSchneiderCorollaries.t1_1c r hr_pos 2 h2_mem hN_int
  rcases h_int with ⟨m, rfl⟩
  have hm_gt1 : (1 : ℤ) < m := by exact_mod_cast hr1
  have hm_ge2 : (2 : ℤ) ≤ m := by omega
  have htet2_two : PiTower.tetration (2 : ℝ) 2 = 4 := by
    norm_num [PiTower.tetration_two]
  have htet_m : PiTower.tetration (m : ℝ) 2 = 2 := by
    have : (m : ℝ) = ((m : ℚ) : ℝ) := rfl
    rw [this, hr_eq]
    exact hbtet
  rcases eq_or_lt_of_le hm_ge2 with rfl | hlt
  · norm_num [PiTower.tetration_two] at htet_m
  · have h2_Ici : (2 : ℝ) ∈ Set.Ici (1 : ℝ) := by norm_num
    have hm_Ici : (m : ℝ) ∈ Set.Ici (1 : ℝ) := by
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt1
      exact this.le
    have hmR_lt : (2 : ℝ) < (m : ℝ) := by exact_mod_cast hlt
    have hmono := tetration_strictMonoOn_Ici_one 2 (by decide) h2_Ici hm_Ici hmR_lt
    change PiTower.tetration 2 2 < PiTower.tetration (m : ℝ) 2 at hmono
    rw [htet2_two, htet_m] at hmono
    linarith

/-- **Unconditional Height-2 Witness:**
There exists a real base `b > 1` such that `Irrational b` holds and `^2 b = 2` (an integer).
Witnessed by `b = superRoot2 2`. -/
theorem exists_irrational_base_with_int_tetration_two :
    ∃ b : ℝ, 1 < b ∧ Irrational b ∧ ∃ N : ℤ, PiTower.tetration b 2 = (N : ℝ) := by
  use superRoot2 2
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hspec := superRoot2_spec h12
  refine ⟨hspec.1, irrational_superRoot2_two, 2, ?_⟩
  exact_mod_cast hspec.2

/-- **Irrationality-Alone Insufficiency Barrier (Height 2):**
Proving `Irrational b` alone for `b > 1` does NOT rule out `∃ N : ℤ, tetration b 2 = N`. -/
theorem irrational_alone_does_not_imply_tet2_not_int :
    ¬ (∀ b : ℝ, 1 < b → Irrational b → ¬ ∃ N : ℤ, PiTower.tetration b 2 = (N : ℝ)) := by
  intro h
  obtain ⟨b, hb1, hbirr, N, hN⟩ := exists_irrational_base_with_int_tetration_two
  exact h b hb1 hbirr ⟨N, hN⟩

/-! ## 4. O3 Controls -/

/-- `O3` Base-2 Height-1 Evaluation: `^1 2 = 2`. -/
theorem o3_tetration_two_one : PiTower.tetration (2 : ℝ) 1 = 2 := by
  norm_num [PiTower.tetration_one]

/-- `O3` Base-2 Height-2 Evaluation: `^2 2 = 4`. -/
theorem o3_tetration_two_two : PiTower.tetration (2 : ℝ) 2 = 4 := by
  norm_num [PiTower.tetration_two]

/-- `O3` Base-2 Height-3 Evaluation: `^3 2 = 16`. -/
theorem o3_tetration_two_three : PiTower.tetration (2 : ℝ) 3 = 16 := by
  norm_num [PiTower.tetration_three]

/-- `O3` Base-2 Height-4 Evaluation: `^4 2 = 65536`. -/
theorem o3_tetration_two_four : PiTower.tetration (2 : ℝ) 4 = 65536 := by
  norm_num [PiTower.tetration_four]

/-- `O3` Joint Base-2 Tower Evaluations: heights 1, 2, 3, 4. -/
theorem o3_base2_tetration_values :
    PiTower.tetration (2 : ℝ) 1 = 2 ∧
    PiTower.tetration (2 : ℝ) 2 = 4 ∧
    PiTower.tetration (2 : ℝ) 3 = 16 ∧
    PiTower.tetration (2 : ℝ) 4 = 65536 :=
  ⟨o3_tetration_two_one, o3_tetration_two_two, o3_tetration_two_three, o3_tetration_two_four⟩

/-- `O3` Duality Equivalence at `b = 2, k = 3, N = 65536`. -/
theorem o3_verify_duality_b2_k3_N65536 :
    (PiTower.tetration (2 : ℝ) (3 + 1) = (65536 : ℝ) ↔
     PiTower.tetration (2 : ℝ) 3 = Real.log (65536 : ℝ) / Real.log (2 : ℝ)) :=
  tetration_succ_eq_int_iff_log_ratio (by norm_num) 3 (by norm_num)

/-- `O3` Verification of Log-Ratio Value at `b = 2, k = 3, N = 65536`. -/
theorem o3_tetration_two_three_eq_log_ratio :
    PiTower.tetration (2 : ℝ) 3 = Real.log (65536 : ℝ) / Real.log (2 : ℝ) := by
  rw [← o3_verify_duality_b2_k3_N65536]
  exact o3_tetration_two_four

end PiTower.Staging.W4A6HeightKDuality
