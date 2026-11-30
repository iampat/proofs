import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import PiTower.Verified.ConditionalReductions
import PiTower.Verified.Defs
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 4 (`w4_a3_tower_ode_rootspacing`): Exact Differential Ring & Log-Derivative Law for `towerGen k`, Real Mean-Value Root-Spacing & Separation Inequalities, and Unconditional Degree-`d` Algebraic Obstruction for `^3 π`

Track A (`tet4_pi`), Niche `N3_integral_functional`.

This module formalizes four clean, self-contained packages:

1. **Exact Differential Ring & Log-Derivative Law for `towerGen k` (`Section 1`):**
   - Defines `towerGen : ℕ → ℂ → ℂ` (`0 ↦ 1`, `k+1 ↦ exp(s * towerGen k s)`) and its logarithmic
     derivative `towerLogDeriv : ℕ → ℂ → ℂ` (`0 ↦ 0`, `k+1 ↦ towerGen k s * (1 + s * towerLogDeriv k s)`).
   - Proves `hasDerivAt_towerGen_eq_mul_logDeriv`:
     `HasDerivAt (towerGen k) (towerLogDeriv k s * towerGen k s) s` for all `k : ℕ` and `s : ℂ`,
     together with `deriv_towerGen_eq_mul_logDeriv` and `div_deriv_towerGen_eq_logDeriv`.
   - Proves the explicit polynomial formulas for `towerLogDeriv 1 s`, `towerLogDeriv 2 s`,
     `towerLogDeriv 3 s`, and `towerLogDeriv 4 s` in terms of `s, towerGen 1 s, towerGen 2 s, towerGen 3 s`
     (both factored and expanded), evaluates `towerLogDeriv k 0 = 1` for all `k ≥ 1`, and evaluates
     `towerLogDeriv k (Complex.I * Real.pi)` for `k = 1, 2, 3, 4`.

2. **Exact Real Mean-Value Root-Spacing & Separation Inequality (`^4 π` vs `superRoot4 N`) (`Section 2`):**
   - Defines `realTowerGen : ℕ → ℝ → ℝ`, `realTowerLogDeriv : ℕ → ℝ → ℝ`,
     `u3 (s : ℝ) := s * realTowerGen 3 s`, and `realTet4 (s : ℝ) := Real.exp (s * realTowerGen 3 s)`
     (satisfying `realTet4 (Real.log b) = PiTower.tetration b 4` for `b > 0`).
   - Proves `hasDerivAt_realTet4`, `1 ≤ realTet4 s`, `Real.exp s ≤ realTet4 s`, `1 + s ≤ realTet4 s`,
     `realTet4 s ≤ deriv realTet4 s`, `(1 + s) * realTet4 s ≤ deriv realTet4 s`, and
     `1 ≤ deriv realTet4 s` for all `s ≥ 0`.
   - Using the Mean Value Theorem (`exists_hasDerivAt_eq_slope`) on `u3`, `Real.log`, and `realTet4`,
     proves the exact log-coordinate separation chain for every `N : ℕ` with `2 ≤ N`:
     - `|Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤ |PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)|`
     - `|PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)| ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ)`
     - `|Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ)`
     - `|Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)|`
     - Exact logarithmic-residue equivalence:
       `PiTower.tetration Real.pi 4 ≠ (N : ℝ) ↔ Real.log Real.pi ≠ Real.log (PiTower.superRoot4 N)`.

3. **Unconditional Degree-`d` Algebraic Obstruction for `^3 π` under `^4 π = N` (`Section 3`):**
   - Proves that if `PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`), then for ANY `P : ℤ[X]` with
     `P.natDegree = 1` (or `P ≠ 0` with `P.natDegree ≤ 1`), `Polynomial.aeval (PiTower.tetration Real.pi 3) P ≠ 0`.
   - Proves that if `PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`) and `P : ℤ[X]` is irreducible
     with `Polynomial.aeval (PiTower.tetration Real.pi 3) P = 0`, then `2 ≤ P.natDegree` and
     `∀ q : ℚ, Polynomial.aeval q P ≠ 0`.

4. **O3 Negative Controls (`Section 4`):**
   - Verifies `realTet4 0 = 1`, `realTet4 (Real.log 2) = 65536`, and `towerLogDeriv 4 0 = 1`.
-/

namespace PiTower

/-- Forward alias for `superRoot4` in namespace `PiTower`. -/
noncomputable abbrev superRoot4 : ℝ → ℝ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4

/-- Forward alias for `superRoot3` in namespace `PiTower`. -/
noncomputable abbrev superRoot3 : ℝ → ℝ := PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot3

end PiTower

namespace PiTower.Staging.W4A3TowerOdeRootSpacing

open Complex
open scoped Polynomial
open PiTower
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Exact Differential Ring & Log-Derivative Law for `towerGen k` -/

/-- The complex entire tower generating function `f_k(s) = ^k(e^s)`:
`towerGen 0 s = 1` and `towerGen (k + 1) s = Complex.exp (s * towerGen k s)`. -/
noncomputable def towerGen : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, s => Complex.exp (s * towerGen k s)

@[simp]
theorem towerGen_zero (s : ℂ) : towerGen 0 s = 1 := rfl

@[simp]
theorem towerGen_succ (k : ℕ) (s : ℂ) :
    towerGen (k + 1) s = Complex.exp (s * towerGen k s) := rfl

@[simp]
theorem towerGen_one (s : ℂ) : towerGen 1 s = Complex.exp s := by
  simp [towerGen]

@[simp]
theorem towerGen_at_zero (k : ℕ) : towerGen k 0 = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [towerGen]

/-- `towerGen k s` never vanishes on `ℂ`. -/
theorem towerGen_ne_zero (k : ℕ) (s : ℂ) : towerGen k s ≠ 0 := by
  cases k with
  | zero => simp [towerGen]
  | succ k => simp [towerGen, Complex.exp_ne_zero]

/-- Recursive logarithmic derivative `L_k(s) = f_k'(s) / f_k(s)` of `towerGen k`:
`towerLogDeriv 0 s = 0` and
`towerLogDeriv (k + 1) s = towerGen k s * (1 + s * towerLogDeriv k s)`. -/
noncomputable def towerLogDeriv : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, s => towerGen k s * (1 + s * towerLogDeriv k s)

@[simp]
theorem towerLogDeriv_zero (s : ℂ) : towerLogDeriv 0 s = 0 := rfl

@[simp]
theorem towerLogDeriv_succ (k : ℕ) (s : ℂ) :
    towerLogDeriv (k + 1) s = towerGen k s * (1 + s * towerLogDeriv k s) := rfl

/-- **Exact Log-Derivative Differential Law for `towerGen k`:**
for every height `k : ℕ` and every `s : ℂ`,
`HasDerivAt (towerGen k) (towerLogDeriv k s * towerGen k s) s`. -/
theorem hasDerivAt_towerGen_eq_mul_logDeriv : ∀ (k : ℕ) (s : ℂ),
    HasDerivAt (towerGen k) (towerLogDeriv k s * towerGen k s) s
  | 0, s => by
    simpa [towerGen, towerLogDeriv] using hasDerivAt_const s (1 : ℂ)
  | k + 1, s => by
    have ih := hasDerivAt_towerGen_eq_mul_logDeriv k s
    have hmul : HasDerivAt (fun w : ℂ => w * towerGen k w)
        (1 * towerGen k s + s * (towerLogDeriv k s * towerGen k s)) s :=
      (hasDerivAt_id s).mul ih
    have hexp := hmul.cexp
    convert hexp using 1
    · rfl
    · rw [towerLogDeriv_succ, towerGen_succ]
      ring

/-- `towerGen k` is complex-differentiable on all of `ℂ` for every `k : ℕ`. -/
theorem differentiable_towerGen (k : ℕ) : Differentiable ℂ (towerGen k) :=
  fun s => (hasDerivAt_towerGen_eq_mul_logDeriv k s).differentiableAt

/-- `deriv (towerGen k) s = towerLogDeriv k s * towerGen k s`. -/
theorem deriv_towerGen_eq_mul_logDeriv (k : ℕ) (s : ℂ) :
    deriv (towerGen k) s = towerLogDeriv k s * towerGen k s :=
  (hasDerivAt_towerGen_eq_mul_logDeriv k s).deriv

/-- Exact logarithmic derivative identity `deriv (towerGen k) s / towerGen k s = towerLogDeriv k s`. -/
theorem div_deriv_towerGen_eq_logDeriv (k : ℕ) (s : ℂ) :
    deriv (towerGen k) s / towerGen k s = towerLogDeriv k s := by
  rw [deriv_towerGen_eq_mul_logDeriv, mul_div_cancel_right₀ _ (towerGen_ne_zero k s)]

/-- Explicit formula for `towerLogDeriv 1 s`: `towerLogDeriv 1 s = 1`. -/
@[simp]
theorem towerLogDeriv_one (s : ℂ) : towerLogDeriv 1 s = 1 := by
  simp [towerLogDeriv, towerGen]

/-- Explicit factored polynomial formula for `towerLogDeriv 2 s` in terms of `s` and `f_1 = towerGen 1 s`:
`towerLogDeriv 2 s = towerGen 1 s * (1 + s)`. -/
theorem towerLogDeriv_two (s : ℂ) :
    towerLogDeriv 2 s = towerGen 1 s * (1 + s) := by
  rw [towerLogDeriv_succ 1, towerLogDeriv_one, mul_one]

/-- Explicit expanded polynomial formula for `towerLogDeriv 2 s`:
`towerLogDeriv 2 s = towerGen 1 s + s * towerGen 1 s`. -/
theorem towerLogDeriv_two_expanded (s : ℂ) :
    towerLogDeriv 2 s = towerGen 1 s + s * towerGen 1 s := by
  rw [towerLogDeriv_two]
  ring

/-- Explicit factored polynomial formula for `towerLogDeriv 3 s` in terms of `s, f_1, f_2`:
`towerLogDeriv 3 s = towerGen 2 s * (1 + s * towerGen 1 s * (1 + s))`. -/
theorem towerLogDeriv_three (s : ℂ) :
    towerLogDeriv 3 s = towerGen 2 s * (1 + s * towerGen 1 s * (1 + s)) := by
  rw [towerLogDeriv_succ 2, towerLogDeriv_two]
  ring

/-- Explicit expanded polynomial formula for `towerLogDeriv 3 s` in `ℂ[s, f_1, f_2]`:
`towerLogDeriv 3 s = towerGen 2 s + s * towerGen 1 s * towerGen 2 s + s ^ 2 * towerGen 1 s * towerGen 2 s`. -/
theorem towerLogDeriv_three_expanded (s : ℂ) :
    towerLogDeriv 3 s =
      towerGen 2 s + s * towerGen 1 s * towerGen 2 s + s ^ 2 * towerGen 1 s * towerGen 2 s := by
  rw [towerLogDeriv_three]
  ring

/-- Explicit factored polynomial formula for `towerLogDeriv 4 s` in terms of `s, f_1, f_2, f_3`:
`towerLogDeriv 4 s = towerGen 3 s * (1 + s * towerGen 2 s * (1 + s * towerGen 1 s * (1 + s)))`. -/
theorem towerLogDeriv_four (s : ℂ) :
    towerLogDeriv 4 s =
      towerGen 3 s * (1 + s * towerGen 2 s * (1 + s * towerGen 1 s * (1 + s))) := by
  rw [towerLogDeriv_succ 3, towerLogDeriv_three]
  ring

/-- Explicit expanded polynomial formula for `towerLogDeriv 4 s` in `ℂ[s, f_1, f_2, f_3]`:
`towerLogDeriv 4 s = f_3 + s * f_2 * f_3 + s^2 * f_1 * f_2 * f_3 + s^3 * f_1 * f_2 * f_3`. -/
theorem towerLogDeriv_four_expanded (s : ℂ) :
    towerLogDeriv 4 s =
      towerGen 3 s +
        s * towerGen 2 s * towerGen 3 s +
        s ^ 2 * towerGen 1 s * towerGen 2 s * towerGen 3 s +
        s ^ 3 * towerGen 1 s * towerGen 2 s * towerGen 3 s := by
  rw [towerLogDeriv_four]
  ring

/-- Differential ring closure for `deriv (towerGen 4) s` in `ℂ[s, f_1, f_2, f_3, f_4]`. -/
theorem deriv_towerGen_four_expanded (s : ℂ) :
    deriv (towerGen 4) s =
      (towerGen 3 s +
        s * towerGen 2 s * towerGen 3 s +
        s ^ 2 * towerGen 1 s * towerGen 2 s * towerGen 3 s +
        s ^ 3 * towerGen 1 s * towerGen 2 s * towerGen 3 s) * towerGen 4 s := by
  rw [deriv_towerGen_eq_mul_logDeriv 4 s, towerLogDeriv_four_expanded]

/-- At `s = 0`, `towerLogDeriv k 0 = 1` for every height `k ≥ 1`. -/
theorem towerLogDeriv_at_zero (k : ℕ) (hk : 1 ≤ k) :
    towerLogDeriv k 0 = 1 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k =>
    rw [towerLogDeriv_succ, towerGen_at_zero]
    ring

/-- At `s = 0`, `deriv (towerGen k) 0 = 1` for every height `k ≥ 1`. -/
theorem deriv_towerGen_at_zero (k : ℕ) (hk : 1 ≤ k) :
    deriv (towerGen k) 0 = 1 := by
  rw [deriv_towerGen_eq_mul_logDeriv, towerLogDeriv_at_zero k hk, towerGen_at_zero, mul_one]

/-- Whenever `Complex.exp s = -1`, we have `Complex.exp (-s) = -1`. -/
theorem exp_neg_eq_neg_one_of_exp_eq_neg_one {s : ℂ} (hs : Complex.exp s = -1) :
    Complex.exp (-s) = -1 := by
  rw [Complex.exp_neg, hs]
  norm_num

/-- Imaginary fixed-point collapse: if `Complex.exp s = -1`, then `towerGen k s = -1` for all `k ≥ 1`. -/
theorem towerGen_eq_neg_one_of_exp_eq_neg_one {s : ℂ} (hs : Complex.exp s = -1) :
    ∀ (k : ℕ), 1 ≤ k → towerGen k s = -1
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa using hs
  | k + 2, _ => by
    have ih : towerGen (k + 1) s = -1 :=
      towerGen_eq_neg_one_of_exp_eq_neg_one hs (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [towerGen_succ, ih, mul_neg_one]
    exact exp_neg_eq_neg_one_of_exp_eq_neg_one hs

/-- Euler's identity in `I * π` order: `Complex.exp (Complex.I * Real.pi) = -1`. -/
theorem exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

/-- At `s = I * π`, `towerGen k (Complex.I * Real.pi) = -1` for every height `k ≥ 1`. -/
theorem towerGen_I_mul_pi (k : ℕ) (hk : 1 ≤ k) :
    towerGen k (Complex.I * (Real.pi : ℂ)) = -1 :=
  towerGen_eq_neg_one_of_exp_eq_neg_one exp_I_mul_pi k hk

/-- Recurrence for `towerLogDeriv` at any `s` with `Complex.exp s = -1` and any `k ≥ 1`:
`towerLogDeriv (k + 1) s = -1 - s * towerLogDeriv k s`. -/
theorem towerLogDeriv_succ_of_exp_eq_neg_one {s : ℂ} (hs : Complex.exp s = -1)
    {k : ℕ} (hk : 1 ≤ k) :
    towerLogDeriv (k + 1) s = -1 - s * towerLogDeriv k s := by
  rw [towerLogDeriv_succ, towerGen_eq_neg_one_of_exp_eq_neg_one hs k hk]
  ring

/-- Evaluation of `towerLogDeriv 1` at `s = I * π`:
`towerLogDeriv 1 (Complex.I * Real.pi) = 1`. -/
theorem towerLogDeriv_one_at_I_pi :
    towerLogDeriv 1 (Complex.I * (Real.pi : ℂ)) = 1 :=
  towerLogDeriv_one _

/-- Evaluation of `towerLogDeriv 2` at `s = I * π`:
`towerLogDeriv 2 (Complex.I * Real.pi) = -1 - Complex.I * Real.pi`. -/
theorem towerLogDeriv_two_at_I_pi :
    towerLogDeriv 2 (Complex.I * (Real.pi : ℂ)) =
      -1 - Complex.I * (Real.pi : ℂ) := by
  rw [towerLogDeriv_succ_of_exp_eq_neg_one exp_I_mul_pi (k := 1) le_rfl,
    towerLogDeriv_one_at_I_pi]
  ring

/-- Evaluation of `towerLogDeriv 3` at `s = I * π`:
`towerLogDeriv 3 (Complex.I * Real.pi) = -1 - Real.pi ^ 2 + Complex.I * Real.pi`. -/
theorem towerLogDeriv_three_at_I_pi :
    towerLogDeriv 3 (Complex.I * (Real.pi : ℂ)) =
      -1 - (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) := by
  rw [towerLogDeriv_succ_of_exp_eq_neg_one exp_I_mul_pi (k := 2) (by decide),
    towerLogDeriv_two_at_I_pi]
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  calc -1 - Complex.I * (Real.pi : ℂ) * (-1 - Complex.I * (Real.pi : ℂ))
      = -1 + Complex.I * (Real.pi : ℂ) + Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
    _ = -1 + Complex.I * (Real.pi : ℂ) + (-1 : ℂ) * (Real.pi : ℂ) ^ 2 := by rw [hI2]
    _ = -1 - (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) := by ring

/-- Evaluation of `towerLogDeriv 4` at `s = I * π`:
`towerLogDeriv 4 (Complex.I * Real.pi) = -1 + Real.pi ^ 2 + Complex.I * Real.pi * (1 + Real.pi ^ 2)`. -/
theorem towerLogDeriv_four_at_I_pi :
    towerLogDeriv 4 (Complex.I * (Real.pi : ℂ)) =
      -1 + (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2) := by
  rw [towerLogDeriv_succ_of_exp_eq_neg_one exp_I_mul_pi (k := 3) (by decide),
    towerLogDeriv_three_at_I_pi]
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  calc -1 - Complex.I * (Real.pi : ℂ) * (-1 - (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ))
      = -1 + Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2) -
          Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
    _ = -1 + Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2) -
          (-1 : ℂ) * (Real.pi : ℂ) ^ 2 := by rw [hI2]
    _ = -1 + (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2) := by ring

/-- At `s = I * π`, `deriv (towerGen k) (I * π) = -towerLogDeriv k (I * π)` for all `k ≥ 1`. -/
theorem deriv_towerGen_at_I_pi_eq_neg_logDeriv (k : ℕ) (hk : 1 ≤ k) :
    deriv (towerGen k) (Complex.I * (Real.pi : ℂ)) =
      -towerLogDeriv k (Complex.I * (Real.pi : ℂ)) := by
  rw [deriv_towerGen_eq_mul_logDeriv, towerGen_I_mul_pi k hk, mul_neg_one]

/-- Exact derivative of `towerGen 4` at `s = I * π` via `towerLogDeriv 4`. -/
theorem deriv_towerGen_four_at_I_pi :
    deriv (towerGen 4) (Complex.I * (Real.pi : ℂ)) =
      1 - (Real.pi : ℂ) ^ 2 - Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2) := by
  rw [deriv_towerGen_at_I_pi_eq_neg_logDeriv 4 (by decide), towerLogDeriv_four_at_I_pi]
  ring

/-! ## Section 2: Exact Real Mean-Value Root-Spacing & Separation Inequality (`^4 π` vs `superRoot4 N`) -/

/-- Real tower generating function on `ℝ`:
`realTowerGen 0 s = 1` and `realTowerGen (k + 1) s = Real.exp (s * realTowerGen k s)`. -/
noncomputable def realTowerGen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s => Real.exp (s * realTowerGen k s)

@[simp]
theorem realTowerGen_zero (s : ℝ) : realTowerGen 0 s = 1 := rfl

@[simp]
theorem realTowerGen_succ (k : ℕ) (s : ℝ) :
    realTowerGen (k + 1) s = Real.exp (s * realTowerGen k s) := rfl

@[simp]
theorem realTowerGen_at_zero (k : ℕ) : realTowerGen k 0 = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [realTowerGen]

/-- Real logarithmic derivative `realTowerLogDeriv k s`:
`realTowerLogDeriv 0 s = 0` and
`realTowerLogDeriv (k + 1) s = realTowerGen k s * (1 + s * realTowerLogDeriv k s)`. -/
noncomputable def realTowerLogDeriv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, s => realTowerGen k s * (1 + s * realTowerLogDeriv k s)

@[simp]
theorem realTowerLogDeriv_zero (s : ℝ) : realTowerLogDeriv 0 s = 0 := rfl

@[simp]
theorem realTowerLogDeriv_succ (k : ℕ) (s : ℝ) :
    realTowerLogDeriv (k + 1) s = realTowerGen k s * (1 + s * realTowerLogDeriv k s) := rfl

@[simp]
theorem realTowerLogDeriv_one (s : ℝ) : realTowerLogDeriv 1 s = 1 := by
  simp [realTowerLogDeriv, realTowerGen]

/-- Real height-4 tower in logarithmic coordinate `s = log b`:
`realTet4 s := Real.exp (s * realTowerGen 3 s)`. -/
noncomputable def realTet4 (s : ℝ) : ℝ :=
  Real.exp (s * realTowerGen 3 s)

/-- `realTet4 s` coincides with `realTowerGen 4 s`. -/
theorem realTet4_eq_realTowerGen_four (s : ℝ) :
    realTet4 s = realTowerGen 4 s := rfl

/-- Exponent coordinate `u3 s := s * realTowerGen 3 s` so that `realTet4 s = Real.exp (u3 s)`. -/
noncomputable def u3 (s : ℝ) : ℝ :=
  s * realTowerGen 3 s

theorem realTet4_eq_exp_u3 (s : ℝ) :
    realTet4 s = Real.exp (u3 s) := rfl

theorem log_realTet4 (s : ℝ) :
    Real.log (realTet4 s) = u3 s :=
  Real.log_exp (u3 s)

/-- Complex-real consistency for `towerGen` and `realTowerGen`. -/
theorem towerGen_ofReal (k : ℕ) (s : ℝ) :
    towerGen k (s : ℂ) = (realTowerGen k s : ℂ) := by
  induction k with
  | zero => simp [towerGen, realTowerGen]
  | succ k ih =>
    simp only [towerGen, realTowerGen, ih]
    push_cast
    rfl

/-- Complex-real consistency for `towerLogDeriv` and `realTowerLogDeriv`. -/
theorem towerLogDeriv_ofReal (k : ℕ) (s : ℝ) :
    towerLogDeriv k (s : ℂ) = (realTowerLogDeriv k s : ℂ) := by
  induction k with
  | zero => simp [towerLogDeriv, realTowerLogDeriv]
  | succ k ih =>
    simp only [towerLogDeriv, realTowerLogDeriv, towerGen_ofReal, ih]
    push_cast
    rfl

/-- For every positive base `b > 0` and height `k : ℕ`,
`realTowerGen k (Real.log b) = PiTower.tetration b k`. -/
theorem realTowerGen_log {b : ℝ} (hb : 0 < b) (k : ℕ) :
    realTowerGen k (Real.log b) = PiTower.tetration b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [realTowerGen_succ, ih, PiTower.tetration_succ, Real.rpow_def_of_pos hb, mul_comm]

/-- For every positive base `b > 0`, `realTet4 (Real.log b) = PiTower.tetration b 4`. -/
theorem realTet4_log {b : ℝ} (hb : 0 < b) :
    realTet4 (Real.log b) = PiTower.tetration b 4 :=
  realTowerGen_log hb 4

/-- At `s = Real.log Real.pi`, `realTet4 (Real.log Real.pi) = PiTower.tetration Real.pi 4`. -/
theorem realTet4_log_pi :
    realTet4 (Real.log Real.pi) = PiTower.tetration Real.pi 4 :=
  realTet4_log Real.pi_pos

/-- At `s = Real.log b` (`b > 0`), `u3 (Real.log b) = PiTower.tetration b 3 * Real.log b`. -/
theorem u3_log {b : ℝ} (hb : 0 < b) :
    u3 (Real.log b) = PiTower.tetration b 3 * Real.log b := by
  unfold u3
  rw [realTowerGen_log hb 3, mul_comm]

/-- At `s = Real.log Real.pi`, `u3 (Real.log Real.pi) = PiTower.tetration Real.pi 3 * Real.log Real.pi`. -/
theorem u3_log_pi :
    u3 (Real.log Real.pi) = PiTower.tetration Real.pi 3 * Real.log Real.pi :=
  u3_log Real.pi_pos

/-- Every `realTowerGen k s` is strictly positive on `ℝ`. -/
theorem realTowerGen_pos (k : ℕ) (s : ℝ) : 0 < realTowerGen k s := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact Real.exp_pos _

/-- `realTet4 s` is strictly positive on `ℝ`. -/
theorem realTet4_pos (s : ℝ) : 0 < realTet4 s :=
  Real.exp_pos _

/-- Exact `HasDerivAt` for `realTowerGen k` on `ℝ`:
`HasDerivAt (realTowerGen k) (realTowerLogDeriv k s * realTowerGen k s) s`. -/
theorem hasDerivAt_realTowerGen : ∀ (k : ℕ) (s : ℝ),
    HasDerivAt (realTowerGen k) (realTowerLogDeriv k s * realTowerGen k s) s
  | 0, s => by
    simpa [realTowerGen, realTowerLogDeriv] using hasDerivAt_const s (1 : ℝ)
  | k + 1, s => by
    have ih := hasDerivAt_realTowerGen k s
    have hmul : HasDerivAt (fun w : ℝ => w * realTowerGen k w)
        (1 * realTowerGen k s + s * (realTowerLogDeriv k s * realTowerGen k s)) s :=
      (hasDerivAt_id s).mul ih
    have hexp := hmul.exp
    convert hexp using 1
    · rfl
    · rw [realTowerLogDeriv_succ, realTowerGen_succ]
      ring

/-- Exact `HasDerivAt` for `u3 s = s * realTowerGen 3 s`:
`HasDerivAt u3 (realTowerLogDeriv 4 s) s`. -/
theorem hasDerivAt_u3 (s : ℝ) :
    HasDerivAt u3 (realTowerLogDeriv 4 s) s := by
  have h3 := hasDerivAt_realTowerGen 3 s
  have hmul : HasDerivAt (fun w : ℝ => w * realTowerGen 3 w)
      (1 * realTowerGen 3 s + s * (realTowerLogDeriv 3 s * realTowerGen 3 s)) s :=
    (hasDerivAt_id s).mul h3
  convert hmul using 1
  · rfl
  · rw [realTowerLogDeriv_succ 3]
    ring

/-- `u3` is differentiable on all of `ℝ`. -/
theorem differentiable_u3 : Differentiable ℝ u3 :=
  fun s => (hasDerivAt_u3 s).differentiableAt

/-- `deriv u3 s = realTowerLogDeriv 4 s`. -/
theorem deriv_u3 (s : ℝ) : deriv u3 s = realTowerLogDeriv 4 s :=
  (hasDerivAt_u3 s).deriv

/-- Exact `HasDerivAt` for `realTet4`:
`HasDerivAt realTet4 (realTowerLogDeriv 4 s * realTet4 s) s`. -/
theorem hasDerivAt_realTet4 (s : ℝ) :
    HasDerivAt realTet4 (realTowerLogDeriv 4 s * realTet4 s) s :=
  hasDerivAt_realTowerGen 4 s

/-- Explicit expanded `HasDerivAt` for `realTet4` in terms of `realTowerGen 1, 2, 3`:
`HasDerivAt realTet4 (realTowerGen 3 s * (1 + s * realTowerGen 2 s * (1 + s * realTowerGen 1 s * (1 + s))) * realTet4 s) s`. -/
theorem hasDerivAt_realTet4_explicit (s : ℝ) :
    HasDerivAt realTet4
      (realTowerGen 3 s * (1 + s * realTowerGen 2 s * (1 + s * realTowerGen 1 s * (1 + s))) *
        realTet4 s) s := by
  have h := hasDerivAt_realTet4 s
  have hlog : realTowerLogDeriv 4 s =
      realTowerGen 3 s * (1 + s * realTowerGen 2 s * (1 + s * realTowerGen 1 s * (1 + s))) := by
    rw [realTowerLogDeriv_succ 3, realTowerLogDeriv_succ 2, realTowerLogDeriv_succ 1,
      realTowerLogDeriv_one]
    ring
  rwa [hlog] at h

/-- `realTet4` is differentiable on all of `ℝ`. -/
theorem differentiable_realTet4 : Differentiable ℝ realTet4 :=
  fun s => (hasDerivAt_realTet4 s).differentiableAt

/-- `deriv realTet4 s = realTowerLogDeriv 4 s * realTet4 s`. -/
theorem deriv_realTet4 (s : ℝ) :
    deriv realTet4 s = realTowerLogDeriv 4 s * realTet4 s :=
  (hasDerivAt_realTet4 s).deriv

/-- For `s ≥ 0` and any height `k : ℕ`, `1 ≤ realTowerGen k s`. -/
theorem one_le_realTowerGen_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    ∀ k : ℕ, 1 ≤ realTowerGen k s
  | 0 => le_rfl
  | k + 1 => by
    rw [realTowerGen_succ, Real.one_le_exp_iff]
    exact mul_nonneg hs (le_trans zero_le_one (one_le_realTowerGen_of_nonneg hs k))

/-- For `s ≥ 0`, `1 ≤ realTet4 s`. -/
theorem one_le_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ realTet4 s :=
  one_le_realTowerGen_of_nonneg hs 4

/-- Stronger exponential lower bound for `realTet4 s` when `s ≥ 0`:
`Real.exp s ≤ realTet4 s`. -/
theorem exp_le_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    Real.exp s ≤ realTet4 s := by
  unfold realTet4
  apply Real.exp_le_exp.mpr
  calc s = s * 1 := (mul_one s).symm
    _ ≤ s * realTowerGen 3 s :=
      mul_le_mul_of_nonneg_left (one_le_realTowerGen_of_nonneg hs 3) hs

/-- Explicit linear lower bound `1 + s ≤ realTet4 s` for all `s ≥ 0`. -/
theorem one_add_le_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    1 + s ≤ realTet4 s := by
  calc 1 + s = s + 1 := add_comm 1 s
    _ ≤ Real.exp s := Real.add_one_le_exp s
    _ ≤ realTet4 s := exp_le_realTet4_of_nonneg hs

/-- Explicit double-exponential lower bound `Real.exp (s * Real.exp s) ≤ realTet4 s` for `s ≥ 0`. -/
theorem exp_mul_exp_le_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (s * Real.exp s) ≤ realTet4 s := by
  unfold realTet4
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hs
  rw [realTowerGen_succ 2]
  apply Real.exp_le_exp.mpr
  calc s = s * 1 := (mul_one s).symm
    _ ≤ s * realTowerGen 2 s :=
      mul_le_mul_of_nonneg_left (one_le_realTowerGen_of_nonneg hs 2) hs

/-- For `s ≥ 0` and any `k : ℕ`, `0 ≤ realTowerLogDeriv k s`. -/
theorem realTowerLogDeriv_nonneg_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    ∀ k : ℕ, 0 ≤ realTowerLogDeriv k s
  | 0 => le_rfl
  | k + 1 => by
    rw [realTowerLogDeriv_succ]
    refine mul_nonneg (realTowerGen_pos k s).le ?_
    linarith [mul_nonneg hs (realTowerLogDeriv_nonneg_of_nonneg hs k)]

/-- For `s ≥ 0` and any height `k ≥ 1`, `1 ≤ realTowerLogDeriv k s`. -/
theorem one_le_realTowerLogDeriv_of_nonneg {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ realTowerLogDeriv k s := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k =>
    rw [realTowerLogDeriv_succ]
    have h1 : 1 ≤ realTowerGen k s := one_le_realTowerGen_of_nonneg hs k
    have h2 : 1 ≤ 1 + s * realTowerLogDeriv k s := by
      linarith [mul_nonneg hs (realTowerLogDeriv_nonneg_of_nonneg hs k)]
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ realTowerGen k s * (1 + s * realTowerLogDeriv k s) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)

/-- Stronger lower bound `1 + s ≤ realTowerLogDeriv 4 s` for `s ≥ 0`. -/
theorem one_add_le_realTowerLogDeriv_four_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    1 + s ≤ realTowerLogDeriv 4 s := by
  rw [realTowerLogDeriv_succ 3]
  have h1 : 1 ≤ realTowerGen 3 s := one_le_realTowerGen_of_nonneg hs 3
  have h2 : 1 ≤ realTowerLogDeriv 3 s :=
    one_le_realTowerLogDeriv_of_nonneg hs (by decide)
  have h3 : 1 + s ≤ 1 + s * realTowerLogDeriv 3 s := by
    linarith [mul_le_mul_of_nonneg_left h2 hs]
  calc 1 + s = 1 * (1 + s) := (one_mul (1 + s)).symm
    _ ≤ realTowerGen 3 s * (1 + s * realTowerLogDeriv 3 s) :=
      mul_le_mul h1 h3 (by linarith) (by linarith)

/-- For `s ≥ 0`, `(1 + s) * realTet4 s ≤ deriv realTet4 s`. -/
theorem one_add_mul_realTet4_le_deriv_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) * realTet4 s ≤ deriv realTet4 s := by
  rw [deriv_realTet4]
  exact mul_le_mul_of_nonneg_right
    (one_add_le_realTowerLogDeriv_four_of_nonneg hs) (realTet4_pos s).le

/-- For `s ≥ 0`, `realTet4 s ≤ deriv realTet4 s`. -/
theorem realTet4_le_deriv_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    realTet4 s ≤ deriv realTet4 s := by
  rw [deriv_realTet4]
  calc realTet4 s = 1 * realTet4 s := (one_mul _).symm
    _ ≤ realTowerLogDeriv 4 s * realTet4 s :=
      mul_le_mul_of_nonneg_right
        (one_le_realTowerLogDeriv_of_nonneg hs (by decide)) (realTet4_pos s).le

/-- For `s ≥ 0`, `1 ≤ deriv realTet4 s`. -/
theorem one_le_deriv_realTet4_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ deriv realTet4 s :=
  le_trans (one_le_realTet4_of_nonneg hs) (realTet4_le_deriv_realTet4_of_nonneg hs)

/-- Strict monotonicity of `u3` on `[0, ∞)`: if `0 ≤ a < b`, then `b - a ≤ u3 b - u3 a`
via the Mean Value Theorem (`exists_hasDerivAt_eq_slope`). -/
theorem sub_le_u3_sub_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    b - a ≤ u3 b - u3 a := by
  have hcont : ContinuousOn u3 (Set.Icc a b) :=
    differentiable_u3.continuous.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt u3 (realTowerLogDeriv 4 x) x :=
    fun x _ => hasDerivAt_u3 x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u3 (realTowerLogDeriv 4) hab hcont hderiv
  have hc_nonneg : 0 ≤ c := le_trans ha hc.1.le
  have h1 : 1 ≤ realTowerLogDeriv 4 c :=
    one_le_realTowerLogDeriv_of_nonneg hc_nonneg (by decide)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [hslope, le_div_iff₀ hba, one_mul] at h1
  exact h1

/-- **Mean-Value Contraction for `u3` on `[0, ∞)`:**
for any `a, b ≥ 0`, `|a - b| ≤ |u3 a - u3 b|`. -/
theorem abs_sub_le_abs_u3_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ |u3 a - u3 b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := sub_le_u3_sub_of_lt ha hab
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hu_pos : 0 < u3 b - u3 a := lt_of_lt_of_le hpos h
    rw [abs_sub_comm a b, abs_sub_comm (u3 a) (u3 b),
      abs_of_pos hpos, abs_of_pos hu_pos]
    exact h
  · simp
  · have h := sub_le_u3_sub_of_lt hb hba
    have hpos : 0 < a - b := sub_pos.mpr hba
    have hu_pos : 0 < u3 a - u3 b := lt_of_lt_of_le hpos h
    rw [abs_of_pos hpos, abs_of_pos hu_pos]
    exact h

/-- Direct Mean-Value Contraction for `realTet4` on `[0, ∞)`:
if `0 ≤ a < b`, then `b - a ≤ realTet4 b - realTet4 a` via `exists_hasDerivAt_eq_slope`. -/
theorem sub_le_realTet4_sub_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    b - a ≤ realTet4 b - realTet4 a := by
  have hcont : ContinuousOn realTet4 (Set.Icc a b) :=
    differentiable_realTet4.continuous.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt realTet4 (deriv realTet4 x) x :=
    fun x _ => (hasDerivAt_realTet4 x).deriv ▸ hasDerivAt_realTet4 x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope realTet4 (deriv realTet4) hab hcont hderiv
  have hc_nonneg : 0 ≤ c := le_trans ha hc.1.le
  have h1 : 1 ≤ deriv realTet4 c := one_le_deriv_realTet4_of_nonneg hc_nonneg
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [hslope, le_div_iff₀ hba, one_mul] at h1
  exact h1

/-- For any `a, b ≥ 0`, `|a - b| ≤ |realTet4 a - realTet4 b|`. -/
theorem abs_sub_le_abs_realTet4_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ |realTet4 a - realTet4 b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := sub_le_realTet4_sub_of_lt ha hab
    have hpos : 0 < b - a := sub_pos.mpr hab
    have htet_pos : 0 < realTet4 b - realTet4 a := lt_of_lt_of_le hpos h
    rw [abs_sub_comm a b, abs_sub_comm (realTet4 a) (realTet4 b),
      abs_of_pos hpos, abs_of_pos htet_pos]
    exact h
  · simp
  · have h := sub_le_realTet4_sub_of_lt hb hba
    have hpos : 0 < a - b := sub_pos.mpr hba
    have htet_pos : 0 < realTet4 a - realTet4 b := lt_of_lt_of_le hpos h
    rw [abs_of_pos hpos, abs_of_pos htet_pos]
    exact h

/-- **Mean-Value Theorem for `Real.log` on `(0, ∞)` (`0 < x < y`):**
`Real.log y - Real.log x ≤ (y - x) / x`. -/
theorem log_sub_log_le_sub_div_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  have hcont : ContinuousOn Real.log (Set.Icc x y) := by
    refine ContinuousOn.mono Real.continuousOn_log ?_
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hz.1]
  have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt Real.log z⁻¹ z := by
    intro z hz
    exact Real.hasDerivAt_log (by linarith [hz.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log Inv.inv hxy hcont hderiv
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hcinv : c⁻¹ ≤ x⁻¹ := inv_anti₀ hx hc.1.le
  rw [hslope] at hcinv
  have hmul := mul_le_mul_of_nonneg_right hcinv hyx.le
  rwa [div_mul_cancel₀ _ hyx.ne', inv_mul_eq_div] at hmul

/-- **Symmetric `Real.log` Mean-Value Inequality on `(0, ∞)`:**
for any `x, y > 0`, `|Real.log x - Real.log y| ≤ |x - y| / min x y`. -/
theorem abs_log_sub_log_le_abs_sub_div_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := log_sub_log_le_sub_div_of_lt hx hxy
    have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx hxy
    rw [abs_sub_comm (Real.log x) (Real.log y), abs_sub_comm x y,
      abs_of_pos (sub_pos.mpr hlog_lt), abs_of_pos (sub_pos.mpr hxy),
      min_eq_left hxy.le]
    exact h
  · simp
  · have h := log_sub_log_le_sub_div_of_lt hy hyx
    have hlog_lt : Real.log y < Real.log x := Real.log_lt_log hy hyx
    rw [abs_of_pos (sub_pos.mpr hlog_lt), abs_of_pos (sub_pos.mpr hyx),
      min_eq_right hyx.le]
    exact h

/-- For `N : ℕ` with `2 ≤ N`, `(1 : ℝ) < (N : ℝ)`. -/
theorem one_lt_cast_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) < (N : ℝ) := by
  exact_mod_cast (show 1 < N by omega)

/-- For `N : ℕ` with `2 ≤ N`, `1 < PiTower.superRoot4 N` and
`PiTower.tetration (PiTower.superRoot4 N) 4 = (N : ℝ)`. -/
theorem superRoot4_nat_spec (N : ℕ) (hN : 2 ≤ N) :
    1 < PiTower.superRoot4 N ∧ PiTower.tetration (PiTower.superRoot4 N) 4 = (N : ℝ) :=
  superRoot4_spec (one_lt_cast_of_two_le hN)

/-- For `N : ℕ` with `2 ≤ N`, `0 < PiTower.superRoot4 N`. -/
theorem superRoot4_nat_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < PiTower.superRoot4 N :=
  lt_trans zero_lt_one (superRoot4_nat_spec N hN).1

/-- For `N : ℕ` with `2 ≤ N`, `0 < Real.log (PiTower.superRoot4 N)`. -/
theorem log_superRoot4_nat_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < Real.log (PiTower.superRoot4 N) :=
  Real.log_pos (superRoot4_nat_spec N hN).1

/-- At `s = Real.log (PiTower.superRoot4 N)` (`N ≥ 2`), `realTet4 s = (N : ℝ)`. -/
theorem realTet4_log_superRoot4 (N : ℕ) (hN : 2 ≤ N) :
    realTet4 (Real.log (PiTower.superRoot4 N)) = (N : ℝ) := by
  rw [realTet4_log (superRoot4_nat_pos N hN), (superRoot4_nat_spec N hN).2]

/-- At `s = Real.log (PiTower.superRoot4 N)` (`N ≥ 2`), `u3 s = Real.log (N : ℝ)`. -/
theorem u3_log_superRoot4 (N : ℕ) (hN : 2 ≤ N) :
    u3 (Real.log (PiTower.superRoot4 N)) = Real.log (N : ℝ) := by
  rw [← log_realTet4, realTet4_log_superRoot4 N hN]

/-- **Exact Logarithmic-Residue Separation Inequality (`u3` MVT form):**
for every `N : ℕ` with `2 ≤ N`,
`|Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤ |PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)|`. -/
theorem abs_log_pi_sub_log_superRoot4_le_abs_tet3_mul_log_pi_sub_log (N : ℕ) (hN : 2 ≤ N) :
    |Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤
      |PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)| := by
  have hpi_log_nonneg : 0 ≤ Real.log Real.pi := (Real.log_pos PiTower.one_lt_pi).le
  have hsr_log_nonneg : 0 ≤ Real.log (PiTower.superRoot4 N) := (log_superRoot4_nat_pos N hN).le
  have h := abs_sub_le_abs_u3_sub hpi_log_nonneg hsr_log_nonneg
  rwa [u3_log_pi, u3_log_superRoot4 N hN] at h

/-- **`Real.log` Mean-Value Bound on `u3`:**
for every `N : ℕ` with `2 ≤ N`,
`|PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)| ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ)`. -/
theorem abs_tet3_mul_log_pi_sub_log_le_abs_tet4_sub_div_min (N : ℕ) (hN : 2 ≤ N) :
    |PiTower.tetration Real.pi 3 * Real.log Real.pi - Real.log (N : ℝ)| ≤
      |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ) := by
  have htet4_pos : 0 < PiTower.tetration Real.pi 4 := PiTower.tetration_pi_pos 4
  have hN_pos : 0 < (N : ℝ) := lt_trans zero_lt_one (one_lt_cast_of_two_le hN)
  have hlog_tet4 : Real.log (PiTower.tetration Real.pi 4) =
      PiTower.tetration Real.pi 3 * Real.log Real.pi := by
    rw [PiTower.tetration_exp_log Real.pi_pos 3, Real.log_exp]
  rw [← hlog_tet4]
  exact abs_log_sub_log_le_abs_sub_div_min htet4_pos hN_pos

/-- **Sharper Log-Coordinate Root-Spacing Inequality (Divided by `min (^4 π) N`):**
for every `N : ℕ` with `2 ≤ N`,
`|Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ)`. -/
theorem abs_log_pi_sub_log_superRoot4_le_abs_tet4_sub_div_min (N : ℕ) (hN : 2 ≤ N) :
    |Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤
      |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ) :=
  le_trans (abs_log_pi_sub_log_superRoot4_le_abs_tet3_mul_log_pi_sub_log N hN)
    (abs_tet3_mul_log_pi_sub_log_le_abs_tet4_sub_div_min N hN)

/-- **Exact Log-Coordinate Separation Inequality (`^4 π` vs `superRoot4 N`):**
for every `N : ℕ` with `2 ≤ N`,
`|Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)|`. -/
theorem abs_log_pi_sub_log_superRoot4_le_abs_tet4_sub (N : ℕ) (hN : 2 ≤ N) :
    |Real.log Real.pi - Real.log (PiTower.superRoot4 N)| ≤
      |PiTower.tetration Real.pi 4 - (N : ℝ)| := by
  have h1 : 1 ≤ min (PiTower.tetration Real.pi 4) (N : ℝ) :=
    le_min (PiTower.one_lt_tetration_pi (by decide)).le (one_lt_cast_of_two_le hN).le
  calc |Real.log Real.pi - Real.log (PiTower.superRoot4 N)|
      ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)| / min (PiTower.tetration Real.pi 4) (N : ℝ) :=
        abs_log_pi_sub_log_superRoot4_le_abs_tet4_sub_div_min N hN
    _ ≤ |PiTower.tetration Real.pi 4 - (N : ℝ)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h1
    _ = |PiTower.tetration Real.pi 4 - (N : ℝ)| := div_one _

/-- Positive-equality form of the logarithmic-residue equivalence for `N ≥ 2`:
`PiTower.tetration Real.pi 4 = (N : ℝ) ↔ Real.log Real.pi = Real.log (PiTower.superRoot4 N)`. -/
theorem tetration_pi_four_eq_iff_log_pi_eq_log_superRoot4 (N : ℕ) (hN : 2 ≤ N) :
    PiTower.tetration Real.pi 4 = (N : ℝ) ↔
      Real.log Real.pi = Real.log (PiTower.superRoot4 N) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := one_lt_cast_of_two_le hN
  have hsr_pos : 0 < PiTower.superRoot4 N := superRoot4_nat_pos N hN
  constructor
  · intro h
    have hsr_eq : Real.pi = PiTower.superRoot4 N :=
      superRoot4_unique hN1 PiTower.one_lt_pi h
    rw [hsr_eq]
  · intro hlog
    have hpi_eq : Real.pi = PiTower.superRoot4 N :=
      Real.log_injOn_pos Real.pi_pos hsr_pos hlog
    rw [hpi_eq]
    exact (superRoot4_nat_spec N hN).2

/-- **Exact Logarithmic-Residue Equivalence (`^4 π ≠ N ↔ log π ≠ log (superRoot4 N)`):**
for every `N : ℕ` with `2 ≤ N`,
`PiTower.tetration Real.pi 4 ≠ (N : ℝ) ↔ Real.log Real.pi ≠ Real.log (PiTower.superRoot4 N)`. -/
theorem tetration_pi_four_ne_iff_log_pi_ne_log_superRoot4 (N : ℕ) (hN : 2 ≤ N) :
    PiTower.tetration Real.pi 4 ≠ (N : ℝ) ↔
      Real.log Real.pi ≠ Real.log (PiTower.superRoot4 N) :=
  (tetration_pi_four_eq_iff_log_pi_eq_log_superRoot4 N hN).not

/-! ## Section 3: Unconditional Degree-`d` Algebraic Obstruction for `^3 π` under `^4 π = N` -/

/-- Any polynomial `P : ℤ[X]` with `P.natDegree ≤ 1` decomposes as
`P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0)`. -/
theorem int_poly_eq_C_mul_X_add_C_of_natDegree_le_one {P : ℤ[X]} (hdeg : P.natDegree ≤ 1) :
    P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_C]
  rcases n with _ | _ | n
  · simp
  · simp
  · have hgt : P.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

/-- For any irrational real number `x` and any `P : ℤ[X]` of degree `1`,
`Polynomial.aeval x P ≠ 0`. -/
theorem aeval_ne_zero_of_irrational_of_natDegree_eq_one {x : ℝ} (hx : Irrational x)
    {P : ℤ[X]} (hdeg : P.natDegree = 1) :
    Polynomial.aeval x P ≠ 0 := by
  intro heval
  have hdecomp : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    int_poly_eq_C_mul_X_add_C_of_natDegree_le_one hdeg.le
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have hc1_ne : P.coeff 1 ≠ 0 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hc1_R : (P.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc1_ne
  have hlin : (P.coeff 1 : ℝ) * x + (P.coeff 0 : ℝ) = 0 := by
    have h := congrArg (Polynomial.aeval x) hdecomp
    rw [heval] at h
    simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast] using h.symm
  apply hx
  refine ⟨-(P.coeff 0 : ℚ) / (P.coeff 1 : ℚ), ?_⟩
  push_cast
  field_simp [hc1_R]
  linarith

/-- For any irrational real number `x` and any nonzero `P : ℤ[X]` with `P.natDegree ≤ 1`,
`Polynomial.aeval x P ≠ 0`. -/
theorem aeval_ne_zero_of_irrational_of_natDegree_le_one {x : ℝ} (hx : Irrational x)
    {P : ℤ[X]} (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ 1) :
    Polynomial.aeval x P ≠ 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · intro heval
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0_ne : P.coeff 0 ≠ 0 := by
      intro hc0
      apply hP0
      rw [hC, hc0, map_zero]
    have hval : Polynomial.aeval x P = (P.coeff 0 : ℝ) := by
      conv_lhs => rw [hC]
      simp
    rw [hval] at heval
    exact hc0_ne (Int.cast_eq_zero.mp heval)
  · exact aeval_ne_zero_of_irrational_of_natDegree_eq_one hx h1

/-- **Degree-1 Algebraic Obstruction for `^3 π` under `^4 π = N`:**
if `PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`), then for ANY `P : ℤ[X]` with
`P.natDegree = 1`, `Polynomial.aeval (PiTower.tetration Real.pi 3) P ≠ 0`. -/
theorem aeval_tet3_ne_zero_of_natDegree_eq_one {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    {P : ℤ[X]} (hdeg : P.natDegree = 1) :
    Polynomial.aeval (PiTower.tetration Real.pi 3) P ≠ 0 :=
  aeval_ne_zero_of_irrational_of_natDegree_eq_one
    (PiTower.tet4_int_implies_irrational_tet3 ⟨N, hN⟩) hdeg

/-- Under `^4 π = N` (`N : ℤ`), any nonzero `P : ℤ[X]` vanishing at `^3 π` has `2 ≤ P.natDegree`. -/
theorem two_le_natDegree_of_aeval_tet3_eq_zero {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    {P : ℤ[X]} (hP0 : P ≠ 0)
    (heval : Polynomial.aeval (PiTower.tetration Real.pi 3) P = 0) :
    2 ≤ P.natDegree := by
  by_contra hlt
  have hle : P.natDegree ≤ 1 := by omega
  exact aeval_ne_zero_of_irrational_of_natDegree_le_one
    (PiTower.tet4_int_implies_irrational_tet3 ⟨N, hN⟩) hP0 hle heval

/-- Any irreducible polynomial `P : ℤ[X]` with `2 ≤ P.natDegree` has no rational root:
`∀ q : ℚ, Polynomial.aeval q P ≠ 0`. -/
theorem aeval_rat_ne_zero_of_irreducible_of_two_le_natDegree
    {P : ℤ[X]} (hP : Irreducible P) (hdeg : 2 ≤ P.natDegree) (q : ℚ) :
    Polynomial.aeval q P ≠ 0 := by
  intro hq
  have hprim : P.IsPrimitive := hP.isPrimitive (by omega)
  have hirr_Q : Irreducible (Polynomial.map (Int.castRingHom ℚ) P) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hP
  have hroot : Polynomial.IsRoot (Polynomial.map (Int.castRingHom ℚ) P) q := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hq
  have hdvd : Polynomial.X - Polynomial.C q ∣ Polynomial.map (Int.castRingHom ℚ) P :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨R, hR⟩
  have hdeg_map : (Polynomial.map (Int.castRingHom ℚ) P).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hX_ne : (Polynomial.X - Polynomial.C q : ℚ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero q
  have hR_ne : R ≠ 0 := by
    intro hR0
    rw [hR0, mul_zero] at hR
    exact hirr_Q.ne_zero hR
  rcases hirr_Q.isUnit_or_isUnit hR with hu1 | hu2
  · have hdeg1 : (Polynomial.X - Polynomial.C q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu1
    rw [Polynomial.natDegree_X_sub_C] at hdeg1
    exact one_ne_zero hdeg1
  · have hdegR : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hdeg_prod : (Polynomial.map (Int.castRingHom ℚ) P).natDegree = 1 := by
      rw [hR, Polynomial.natDegree_mul hX_ne hR_ne, Polynomial.natDegree_X_sub_C, hdegR]
    omega

/-- **Unconditional Degree-`d` Algebraic Obstruction Package for `^3 π` under `^4 π = N`:**
if `PiTower.tetration Real.pi 4 = (N : ℝ)` (`N : ℤ`) and `P : ℤ[X]` is irreducible with
`Polynomial.aeval (PiTower.tetration Real.pi 3) P = 0`, then:
1. `2 ≤ P.natDegree`, and
2. `∀ q : ℚ, Polynomial.aeval q P ≠ 0`. -/
theorem irreducible_aeval_tet3_eq_zero_implies_two_le_natDegree_and_no_rat_root {N : ℤ}
    (hN : PiTower.tetration Real.pi 4 = (N : ℝ))
    {P : ℤ[X]} (hP : Irreducible P)
    (heval : Polynomial.aeval (PiTower.tetration Real.pi 3) P = 0) :
    2 ≤ P.natDegree ∧ ∀ q : ℚ, Polynomial.aeval q P ≠ 0 := by
  have hdeg : 2 ≤ P.natDegree :=
    two_le_natDegree_of_aeval_tet3_eq_zero hN hP.ne_zero heval
  exact ⟨hdeg, aeval_rat_ne_zero_of_irreducible_of_two_le_natDegree hP hdeg⟩

/-! ## Section 4: O3 Negative Controls -/

/-- **O3 Control 1:** At `s = 0`, `realTet4 0 = 1`. -/
theorem o3_realTet4_zero : realTet4 0 = 1 := by
  simp [realTet4]

/-- **O3 Control 2:** At `s = Real.log 2`, `realTet4 (Real.log 2) = 65536`. -/
theorem o3_realTet4_log_two : realTet4 (Real.log 2) = 65536 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [realTet4_log h2]
  exact tetration_two_four_eq

/-- **O3 Control 3:** At `s = 0`, `towerLogDeriv 4 0 = 1`. -/
theorem o3_towerLogDeriv_four_zero : towerLogDeriv 4 0 = 1 :=
  towerLogDeriv_at_zero 4 (by decide)

/-- **O3 Control 4:** At `s = 0`, `realTowerLogDeriv 4 0 = 1` and `deriv realTet4 0 = 1`. -/
theorem o3_deriv_realTet4_zero :
    realTowerLogDeriv 4 0 = 1 ∧ deriv realTet4 0 = 1 := by
  have h1 : realTowerLogDeriv 4 0 = 1 := by
    simp [realTowerLogDeriv, realTowerGen]
  refine ⟨h1, ?_⟩
  rw [deriv_realTet4, h1, o3_realTet4_zero, mul_one]

/-- **O3 Control 5 (Decoy Base `b = 2`, `N = 65536`):**
at `N = 65536`, `PiTower.superRoot4 65536 = 2` and `PiTower.tetration 2 3 = 16` satisfies the
degree-1 integer polynomial `X - 16 = 0` (`aeval 16 (X - 16) = 0`), witnessing that base `π`
(via `Irrational (^3 π)` under `^4 π = N`) is strictly required for the degree-1 obstruction. -/
theorem o3_decoy_base_two_deg_one_vanishes :
    PiTower.superRoot4 65536 = 2 ∧
      Polynomial.aeval (PiTower.tetration (2 : ℝ) 3)
        (Polynomial.X - Polynomial.C (16 : ℤ) : ℤ[X]) = 0 := by
  refine ⟨o3_superRoot4_65536_eq_two.1, ?_⟩
  have htet3 : PiTower.tetration (2 : ℝ) 3 = 16 := by
    dsimp [PiTower.tetration]
    norm_num
  rw [htet3, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  norm_num

end PiTower.Staging.W4A3TowerOdeRootSpacing
