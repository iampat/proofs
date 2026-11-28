import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Core Definitions for Real Tetration (`PiTower.Verified.Defs`)

Defines right-associative real tetration `tetration x n` (`^n x`) and proves basic
positivity, monotonicity, and lower-bound properties specialized to `Real.pi`.
-/

namespace PiTower

/-- Right-associative real tetration: `tetration x 0 = 1` and
`tetration x (n + 1) = x ^ (tetration x n)`. -/
noncomputable def tetration (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => x ^ (tetration x n)

@[simp]
theorem tetration_zero (x : ℝ) : tetration x 0 = 1 := rfl

@[simp]
theorem tetration_succ (x : ℝ) (n : ℕ) : tetration x (n + 1) = x ^ (tetration x n) := rfl

@[simp]
theorem tetration_one (x : ℝ) : tetration x 1 = x := by
  simp [tetration]

theorem tetration_two (x : ℝ) : tetration x 2 = x ^ x := by
  simp [tetration]

theorem tetration_three (x : ℝ) : tetration x 3 = x ^ (x ^ x) := by
  simp [tetration]

theorem tetration_four (x : ℝ) : tetration x 4 = x ^ (x ^ (x ^ x)) := by
  simp [tetration]

theorem tetration_pos {x : ℝ} (hx : 0 < x) : ∀ n : ℕ, 0 < tetration x n
  | 0 => by simp
  | n + 1 => Real.rpow_pos_of_pos hx (tetration x n)

theorem tetration_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ tetration x n :=
  (tetration_pos hx n).le

theorem one_lt_tetration {x : ℝ} (hx : 1 < x) : ∀ {n : ℕ}, 1 ≤ n → 1 < tetration x n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simpa using hx
  | n + 2, _ => by
    rw [tetration_succ]
    have hpos : 0 < tetration x (n + 1) := tetration_pos (by linarith) (n + 1)
    exact Real.one_lt_rpow hx hpos

theorem tetration_lt_succ {x : ℝ} (hx : 1 < x) : ∀ n : ℕ, tetration x n < tetration x (n + 1)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [tetration_succ, tetration_succ]
    exact Real.rpow_lt_rpow_of_exponent_lt hx (tetration_lt_succ hx n)

theorem tetration_strictMono_nat {x : ℝ} (hx : 1 < x) : StrictMono (tetration x) :=
  strictMono_nat_of_lt_succ (tetration_lt_succ hx)

theorem tetration_pi_pos (n : ℕ) : 0 < tetration Real.pi n :=
  tetration_pos Real.pi_pos n

theorem one_lt_pi : (1 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_three]

theorem one_lt_tetration_pi {n : ℕ} (hn : 1 ≤ n) : 1 < tetration Real.pi n :=
  one_lt_tetration one_lt_pi hn

theorem tetration_pi_gt_one {n : ℕ} (hn : 1 ≤ n) : 1 < tetration Real.pi n :=
  one_lt_tetration_pi hn

theorem tetration_pi_gt_three {n : ℕ} (hn : 1 ≤ n) : (3 : ℝ) < tetration Real.pi n := by
  have hle : Real.pi ≤ tetration Real.pi n := by
    simpa [tetration_one] using (tetration_strictMono_nat one_lt_pi).monotone hn
  linarith [Real.pi_gt_three]

theorem tetration_exp_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    tetration x (n + 1) = Real.exp (tetration x n * Real.log x) := by
  rw [tetration_succ, Real.rpow_def_of_pos hx, mul_comm]

end PiTower
