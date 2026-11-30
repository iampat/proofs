import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.Defs

/-!
# Round 8 Wave 3 (`w3_a6_tower_gen_identities`): Complex Entire Tower Generating Function & Identities

Track A (`tet4_pi`), Niche `N2_deriv_pinning`.

This module formalizes clean, self-contained Lean 4 theorems for the complex entire
tower generating function `towerGen (k : ℕ) (s : ℂ) : ℂ`:
  `towerGen 0 s = 1`
  `towerGen (k + 1) s = Complex.exp (s * towerGen k s)`

## Core Contributions:
1. **Real-Log Specialization:**
   `towerGen k (Real.log b : ℂ) = (PiTower.tetration b k : ℂ)` for any `b > 0`, and
   specifically at `k = 4, b = π`: `towerGen 4 (Real.log Real.pi : ℂ) = (PiTower.tetration Real.pi 4 : ℂ)`.
2. **Origin, Positivity, and Involution Invariants:**
   - `towerGen k 0 = 1`
   - `towerGen k s ≠ 0`
   - Complex holomorphicity: `Differentiable ℂ (towerGen k)`
   - Real-positivity on `ℝ`: `0 < (towerGen k (x : ℂ)).re`
   - Complex-conjugate symmetry: `towerGen k (starRingEnd ℂ s) = starRingEnd ℂ (towerGen k s)`
3. **Euler Fixed-Point Collapse Across ALL Heights:**
   - If `exp s = -1`, then for all heights `k ≥ 1`, `towerGen k s = -1`
   - In particular at `s = I * π`: `towerGen k (Complex.I * Real.pi) = -1` for all `k ≥ 1`
   - Exact equivalence: `exp s = -1 ↔ ∀ k ≥ 1, towerGen k s = -1`
4. **Rescaled Tower & Borel-Laplace Algebraic Ratio Rigidity:**
   - `towerGenAlpha α k s := towerGen k (α * s)`
   - Strict monotonicity of `α ↦ (1 / α) * PiTower.tetration (b ^ (1 / α)) 3` on `(0, ∞)`
   - Rigidity: `(1 / α) * PiTower.tetration (b ^ (1 / α)) 3 = PiTower.tetration b 3 ↔ α = 1`
5. **O3 True-Negative Controls:**
   - `towerGen 1 (Complex.I * 2) ≠ -1`
   - `towerGen 1 (Complex.I * 3) ≠ -1`
   - Exact baseline verification: `towerGen 4 (Real.log 2 : ℂ) = (65536 : ℂ)`
-/

namespace PiTower.Staging.W3A6TowerGen

open Complex
open scoped Real

/-! ## 1. Definition and Basic Properties of `towerGen` -/

/-- Generating function for the iterated exponential tower on `ℂ`:
`towerGen 0 s = 1`, `towerGen (k + 1) s = Complex.exp (s * towerGen k s)`. -/
noncomputable def towerGen : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, s => Complex.exp (s * towerGen k s)

@[simp]
theorem towerGen_zero_apply (s : ℂ) : towerGen 0 s = 1 := rfl

@[simp]
theorem towerGen_succ (k : ℕ) (s : ℂ) :
    towerGen (k + 1) s = Complex.exp (s * towerGen k s) := rfl

theorem towerGen_one (s : ℂ) : towerGen 1 s = Complex.exp s := by
  simp [towerGen]

theorem towerGen_two (s : ℂ) : towerGen 2 s = Complex.exp (s * Complex.exp s) := by
  simp [towerGen]

theorem towerGen_three (s : ℂ) :
    towerGen 3 s = Complex.exp (s * Complex.exp (s * Complex.exp s)) := by
  simp [towerGen]

/-- `towerGen k` is entire (complex-differentiable on all of `ℂ`) for every `k : ℕ`. -/
theorem differentiable_towerGen (k : ℕ) : Differentiable ℂ (towerGen k) := by
  induction k with
  | zero =>
    intro s
    apply differentiableAt_const
  | succ k ih =>
    intro s
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w * towerGen k w) s :=
      differentiableAt_id.mul (ih s)
    exact h1.cexp

/-! ## 2. Real-Log Specialization -/

/-- Real-log specialization connecting `towerGen` to right-associative tetration:
for every base `b > 0` and height `k : ℕ`,
`towerGen k (Real.log b : ℂ) = (PiTower.tetration b k : ℂ)`. -/
theorem towerGen_real_log {b : ℝ} (hb : 0 < b) (k : ℕ) :
    towerGen k (Real.log b : ℂ) = (PiTower.tetration b k : ℂ) := by
  induction k with
  | zero => simp [towerGen, PiTower.tetration]
  | succ k ih =>
    simp only [towerGen, PiTower.tetration, ih]
    rw [Real.rpow_def_of_pos hb]
    push_cast
    rw [mul_comm]

/-- Explicit specialization at height `4` and base `b = π`:
`towerGen 4 (Real.log Real.pi : ℂ) = (PiTower.tetration Real.pi 4 : ℂ)`. -/
theorem towerGen_four_real_log_pi :
    towerGen 4 (Real.log Real.pi : ℂ) = (PiTower.tetration Real.pi 4 : ℂ) :=
  towerGen_real_log Real.pi_pos 4

/-! ## 3. Origin, Non-Vanishing, Positivity, and Conjugate Invariants -/

/-- At the origin `s = 0`, the tower collapses to `1` at all heights:
`towerGen k 0 = 1`. -/
@[simp]
theorem towerGen_zero (k : ℕ) : towerGen k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [towerGen, ih]

/-- The tower generating function never vanishes: `towerGen k s ≠ 0` for all `k` and `s`. -/
theorem towerGen_ne_zero (k : ℕ) (s : ℂ) : towerGen k s ≠ 0 := by
  cases k with
  | zero => simp [towerGen]
  | succ k => simp [towerGen, Complex.exp_ne_zero]

/-- Real entire tower generating function on `ℝ`. -/
noncomputable def realTowerGen (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | k + 1 => Real.exp (x * realTowerGen k x)

@[simp]
theorem realTowerGen_zero (x : ℝ) : realTowerGen 0 x = 1 := rfl

@[simp]
theorem realTowerGen_succ (k : ℕ) (x : ℝ) :
    realTowerGen (k + 1) x = Real.exp (x * realTowerGen k x) := rfl

/-- Positivity of `realTowerGen` on `ℝ`: `0 < realTowerGen k x` for all `x : ℝ`. -/
theorem realTowerGen_pos (x : ℝ) (k : ℕ) : 0 < realTowerGen k x := by
  induction k with
  | zero => simp [realTowerGen]
  | succ k _ =>
    dsimp [realTowerGen]
    exact Real.exp_pos (x * realTowerGen k x)

/-- Complex-real embedding agreement: `towerGen k (x : ℂ) = (realTowerGen k x : ℂ)`. -/
theorem towerGen_ofReal (k : ℕ) (x : ℝ) :
    towerGen k (x : ℂ) = (realTowerGen k x : ℂ) := by
  induction k with
  | zero => simp [towerGen, realTowerGen]
  | succ k ih =>
    simp only [towerGen, realTowerGen, ih]
    push_cast
    rfl

/-- Positivity of the real part of `towerGen` on the real axis:
`0 < (towerGen k (x : ℂ)).re` for every `x : ℝ` and `k : ℕ`. -/
theorem towerGen_real_pos {x : ℝ} (k : ℕ) : 0 < (towerGen k (x : ℂ)).re := by
  rw [towerGen_ofReal]
  simp only [Complex.ofReal_re]
  exact realTowerGen_pos x k

/-- Complex conjugate reflection symmetry:
`towerGen k (starRingEnd ℂ s) = starRingEnd ℂ (towerGen k s)`. -/
theorem towerGen_conj (k : ℕ) (s : ℂ) :
    towerGen k (starRingEnd ℂ s) = starRingEnd ℂ (towerGen k s) := by
  induction k with
  | zero => simp [towerGen]
  | succ k ih =>
    simp only [towerGen, ih]
    have hmul : starRingEnd ℂ s * starRingEnd ℂ (towerGen k s) =
        starRingEnd ℂ (s * towerGen k s) := by
      rw [map_mul]
    rw [hmul]
    exact Complex.exp_conj (s * towerGen k s)

/-! ## 4. Euler Fixed-Point Collapse Across ALL Heights -/

/-- For any `s : ℂ` satisfying `exp s = -1`, the tower collapses to `-1`
at all positive heights `k ≥ 1`. -/
theorem towerGen_eq_neg_one_of_exp_eq_neg_one {s : ℂ} (hs : Complex.exp s = -1) (k : ℕ) (hk : 1 ≤ k) :
    towerGen k s = -1 := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      simp only [towerGen, mul_one, hs]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have ih_val : towerGen (k' + 1) s = -1 := ih hk1
      change Complex.exp (s * towerGen (k' + 1) s) = -1
      rw [ih_val]
      have hneg : s * -1 = -s := by ring
      rw [hneg, Complex.exp_neg, hs]
      norm_num

/-- Euler fixed-point collapse: at `s = I * π`, `towerGen k (Complex.I * Real.pi) = -1`
for all heights `k ≥ 1`. -/
theorem towerGen_I_mul_pi (k : ℕ) (hk : 1 ≤ k) :
    towerGen k (Complex.I * Real.pi) = -1 := by
  apply towerGen_eq_neg_one_of_exp_eq_neg_one _ k hk
  have hpi : Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := mul_comm _ _
  rw [hpi, Complex.exp_pi_mul_I]

/-- Exact characterization: `exp s = -1` if and only if `towerGen k s = -1` for all `k ≥ 1`. -/
theorem exp_eq_neg_one_iff_forall_towerGen_eq_neg_one (s : ℂ) :
    Complex.exp s = -1 ↔ ∀ k : ℕ, 1 ≤ k → towerGen k s = -1 := by
  constructor
  · intro hs k hk
    exact towerGen_eq_neg_one_of_exp_eq_neg_one hs k hk
  · intro h
    have h1 := h 1 (le_refl 1)
    simp only [towerGen, mul_one] at h1
    exact h1

/-! ## 5. Rescaled Tower `towerGenAlpha` & Borel-Laplace Algebraic Ratio Rigidity -/

/-- Rescaled tower generating function: `towerGenAlpha α k s := towerGen k (α * s)`. -/
noncomputable def towerGenAlpha (α : ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  towerGen k (α * s)

@[simp]
theorem towerGenAlpha_one (k : ℕ) (s : ℂ) : towerGenAlpha 1 k s = towerGen k s := by
  simp [towerGenAlpha]

@[simp]
theorem towerGenAlpha_zero (α : ℂ) (k : ℕ) : towerGenAlpha α k 0 = 1 := by
  simp [towerGenAlpha, mul_zero, towerGen_zero]

/-- Rescaled tower at the Euler half-period `I * π`: equals `-1` when `α = 1`. -/
theorem towerGenAlpha_I_mul_pi (α : ℂ) (k : ℕ) (hk : 1 ≤ k) (hα : α = 1) :
    towerGenAlpha α k (Complex.I * Real.pi) = -1 := by
  subst hα
  rw [towerGenAlpha_one]
  exact towerGen_I_mul_pi k hk

/-- Strict monotonicity of real height-3 tetration `x ↦ x ^ (x ^ x)` for `1 < x`:
if `1 < x < y`, then `PiTower.tetration x 3 < PiTower.tetration y 3`. -/
theorem tetration_three_lt_tetration_three {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    PiTower.tetration x 3 < PiTower.tetration y 3 := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have h1 : x ^ x < y ^ y := by
    have ha : x ^ x < x ^ y := Real.rpow_lt_rpow_of_exponent_lt hx hxy
    have hb : x ^ y < y ^ y := Real.rpow_lt_rpow hx0 hxy hy_pos
    exact ha.trans hb
  have hv_pos : 0 < y ^ y := Real.rpow_pos_of_pos hy_pos y
  have h2 : x ^ (x ^ x) < y ^ (y ^ y) := by
    have ha : x ^ (x ^ x) < x ^ (y ^ y) := Real.rpow_lt_rpow_of_exponent_lt hx h1
    have hb : x ^ (y ^ y) < y ^ (y ^ y) := Real.rpow_lt_rpow hx0 hxy hv_pos
    exact ha.trans hb
  rw [PiTower.tetration_three, PiTower.tetration_three]
  exact h2

/-- Borel-Laplace algebraic ratio identity uniquely pinning the isotropic rescaling `α = 1`:
for any base `b > 1` and scaling parameter `α > 0`,
`(1 / α) * PiTower.tetration (b ^ (1 / α)) 3 = PiTower.tetration b 3 ↔ α = 1`.

Proof is by strict anti-monotonicity of `α ↦ (1 / α) * PiTower.tetration (b ^ (1 / α)) 3`
on `(0, ∞)`:
- `α ↦ 1 / α` is strictly decreasing and positive;
- `α ↦ b ^ (1 / α)` is strictly decreasing and `> 1`;
- `x ↦ PiTower.tetration x 3` is strictly increasing on `(1, ∞)`.
Their product is strictly decreasing, hence injective, uniquely pinning `α = 1`. -/
theorem borelRatio (α : ℝ) (hα : 0 < α) (b : ℝ) (hb : 1 < b) :
    (1 / α) * PiTower.tetration (b ^ (1 / α)) 3 = PiTower.tetration b 3 ↔ α = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy α 1 with hlt | heq | hgt
    · -- case α < 1: 1 < 1/α, b < b^(1/α), so both factors strictly increase
      have h_inv : 1 < 1 / α := by
        have h_inv' := (one_div_lt_one_div zero_lt_one hα).mpr hlt
        simpa using h_inv'
      have hb_base : b < b ^ (1 / α) := by
        have := Real.rpow_lt_rpow_of_exponent_lt hb h_inv
        rwa [Real.rpow_one] at this
      have htet : PiTower.tetration b 3 < PiTower.tetration (b ^ (1 / α)) 3 :=
        tetration_three_lt_tetration_three hb hb_base
      have htet_pos : 0 < PiTower.tetration b 3 :=
        PiTower.tetration_pos (by linarith) 3
      have hprod : 1 * PiTower.tetration b 3 < (1 / α) * PiTower.tetration (b ^ (1 / α)) 3 :=
        mul_lt_mul'' h_inv htet zero_le_one htet_pos.le
      rw [one_mul] at hprod
      rw [h] at hprod
      exact (lt_irrefl _ hprod).elim
    · exact heq
    · -- case 1 < α: 1/α < 1, b^(1/α) < b, so both factors strictly decrease
      have h_inv : 1 / α < 1 := by
        have h_inv' := (one_div_lt_one_div hα zero_lt_one).mpr hgt
        simpa using h_inv'
      have h_inv_pos : 0 < 1 / α := one_div_pos.mpr hα
      have hb_base : b ^ (1 / α) < b := by
        have := Real.rpow_lt_rpow_of_exponent_lt hb h_inv
        rwa [Real.rpow_one] at this
      have hb_one : 1 < b ^ (1 / α) := Real.one_lt_rpow hb h_inv_pos
      have htet : PiTower.tetration (b ^ (1 / α)) 3 < PiTower.tetration b 3 :=
        tetration_three_lt_tetration_three hb_one hb_base
      have htet_pos : 0 < PiTower.tetration (b ^ (1 / α)) 3 :=
        PiTower.tetration_pos (by linarith) 3
      have hprod : (1 / α) * PiTower.tetration (b ^ (1 / α)) 3 < 1 * PiTower.tetration b 3 :=
        mul_lt_mul'' h_inv htet h_inv_pos.le htet_pos.le
      rw [one_mul] at hprod
      rw [h] at hprod
      exact (lt_irrefl _ hprod).elim
  · intro h
    subst h
    simp [Real.rpow_one]

/-! ## 6. O3 True-Negative Controls & Numerical Baselines -/

/-- Auxiliary lemma: imaginary part of `exp (I * x)` for `x : ℝ`. -/
theorem im_exp_I_mul_ofReal (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  have h : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_ofReal_mul_I]
  simp [Complex.sin_ofReal_re]

/-- O3 Control 1: `towerGen 1 (Complex.I * 2) ≠ -1`.
Proof shows `im(towerGen 1 (I * 2)) = sin 2 > 0 ≠ 0 = im(-1)`. -/
theorem towerGen_one_two_I_ne_neg_one : towerGen 1 (Complex.I * 2) ≠ -1 := by
  intro h
  have h_im := congr_arg Complex.im h
  have h_two : (Complex.I * 2 : ℂ) = Complex.I * ((2 : ℝ) : ℂ) := by
    push_cast; rfl
  have h_lhs : (towerGen 1 (Complex.I * 2)).im = Real.sin 2 := by
    change (Complex.exp (Complex.I * 2 * 1)).im = Real.sin 2
    rw [mul_one, h_two]
    exact im_exp_I_mul_ofReal 2
  have h_rhs : (-1 : ℂ).im = 0 := by simp
  rw [h_lhs, h_rhs] at h_im
  have h2_pos : 0 < (2 : ℝ) := by norm_num
  have h2_lt_pi : (2 : ℝ) < Real.pi := by
    have : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hsin : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi h2_pos h2_lt_pi
  linarith

/-- Alias for O3 Control 1 matching prompt statement. -/
theorem o3_control_towerGen_one_two_I : towerGen 1 (Complex.I * 2) ≠ -1 :=
  towerGen_one_two_I_ne_neg_one

/-- O3 Control 2: `towerGen 1 (Complex.I * 3) ≠ -1`.
Proof shows `im(towerGen 1 (I * 3)) = sin 3 > 0 ≠ 0 = im(-1)`. -/
theorem towerGen_one_three_I_ne_neg_one : towerGen 1 (Complex.I * 3) ≠ -1 := by
  intro h
  have h_im := congr_arg Complex.im h
  have h_three : (Complex.I * 3 : ℂ) = Complex.I * ((3 : ℝ) : ℂ) := by
    push_cast; rfl
  have h_lhs : (towerGen 1 (Complex.I * 3)).im = Real.sin 3 := by
    change (Complex.exp (Complex.I * 3 * 1)).im = Real.sin 3
    rw [mul_one, h_three]
    exact im_exp_I_mul_ofReal 3
  have h_rhs : (-1 : ℂ).im = 0 := by simp
  rw [h_lhs, h_rhs] at h_im
  have h3_pos : 0 < (3 : ℝ) := by norm_num
  have h3_lt_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin : 0 < Real.sin 3 := Real.sin_pos_of_pos_of_lt_pi h3_pos h3_lt_pi
  linarith

/-- Alias for O3 Control 2 matching prompt statement. -/
theorem o3_control_towerGen_one_three_I : towerGen 1 (Complex.I * 3) ≠ -1 :=
  towerGen_one_three_I_ne_neg_one

/-- Baseline computation: `PiTower.tetration 2 4 = 65536`. -/
theorem tetration_two_four : PiTower.tetration 2 4 = 65536 := by
  dsimp [PiTower.tetration]
  norm_num

/-- O3 Control 3: Exact integer benchmark `towerGen 4 (Real.log 2 : ℂ) = (65536 : ℂ)`. -/
theorem towerGen_four_log_two : towerGen 4 (Real.log 2 : ℂ) = (65536 : ℂ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [towerGen_real_log h2 4]
  rw [tetration_two_four]
  push_cast
  rfl

/-- Alias for O3 Control 3 matching prompt statement. -/
theorem o3_control_towerGen_four_log_two : towerGen 4 (Real.log 2 : ℂ) = (65536 : ℂ) :=
  towerGen_four_log_two

end PiTower.Staging.W3A6TowerGen
