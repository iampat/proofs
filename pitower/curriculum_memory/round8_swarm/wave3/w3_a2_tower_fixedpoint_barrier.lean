import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import PiTower.Verified.Defs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.MoonshotZeroDefectAnalyticRigidity
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 3 (`w3_a2_tower_fixedpoint_barrier`): Complex Tower Fixed-Point Collapse at `I * π`, Exact Derivatives & Wronskian, Removable-Singularity Limits, and the Nearest Super-Root Lipschitz Barrier

This module formalizes the complex analytic structure of the entire iterated-exponential tower
generating function `towerGen k s` (`f_0(s) = 1`, `f_{k+1}(s) = exp(s * f_k(s))`) discovered in
Round 8 Wave 2 (`w2_a3_borel_coupling_probe.py`), together with the nearest super-root Lipschitz
barrier explaining why smooth analytic `E_α`-pinning defects vanish at rate `O(|t_{N_0} - π|)`:

1. **Imaginary Fixed-Point Collapse (`towerGen_I_mul_pi`, `towerGen_odd_pi_I`):**
   - For every `s : ℂ` with `Complex.exp s = -1` (in particular `s = I * π` and all odd multiples
     `s = (2 * m + 1) * π * I`), `towerGen k s = -1` holds for **every** height `k ≥ 1`.
2. **Exact Closed-Form Derivatives & Wronskian at `s = I * π`:**
   - Recursive `HasDerivAt` and `Differentiable ℂ` for `towerGen k` on all of `ℂ`.
   - Exact polynomial closed forms at `s = I * π`:
     - `deriv (towerGen 1) (I * π) = -1`
     - `deriv (towerGen 2) (I * π) = 1 + I * π`
     - `deriv (towerGen 3) (I * π) = 1 + π^2 - I * π`
     - `deriv (towerGen 4) (I * π) = 1 - π^2 - I * π * (1 + π^2)`
   - Exact height-`(3, 4)` Wronskian at `s = I * π` (resolving the Wave 2 Python factored-form sign):
     `W(f_3, f_4)(I * π) = 2 * π^2 + I * π^3 = -(I * π)^2 * (2 + I * π)`.
3. **Removable-Singularity L'Hôpital Limits at `s = I * π` (`k = 1, 2, 3, 4`):**
   - Along `nhdsWithin (I * π) {I * π}ᶜ`, the quotient `(towerGen k s + 1) / (Complex.exp s + 1)`
     converges to `-deriv (towerGen k) (I * π)` for every `k ≥ 1`, giving explicit closed-form
     limits at heights `k = 1, 2, 3, 4`.
4. **Nearest Super-Root Lipschitz Barrier (`E_α` Pinning Limitation):**
   - For every `N ≥ 2` with `t = superRoot4 N` and rescaling parameter `α = π / t`,
     `|α - 1| = |t - π| / t`, so `|t - π| ≤ ε` implies `|α - 1| ≤ ε / t` (and `≤ ε`), paired with
     the exact equivalences `^4 π = N ↔ t = π ↔ α = 1`.
5. **`O3` Calibration Lemmas (`towerGen_four_I_mul_two_ne_neg_one`, `towerGen_four_I_mul_three_ne_neg_one`):**
   - Non-collapse at integer negative controls `s = I * 2` and `s = I * 3`:
     `towerGen 4 (I * 2) ≠ -1` and `towerGen 4 (I * 3) ≠ -1`.
-/

namespace PiTower.Staging.W3A2TowerFixedPoint

open Complex Filter Topology
open PiTower.MoonshotZeroDefectAnalyticRigidity
open PiTower.MoonshotSuperRootDichotomyAndBounds
open PiTower.FrozenRound4

/-! ## 1. Tower Generating Function `towerGen` & Imaginary Fixed-Point Collapse at `I * π` -/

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

/-- `towerGen k s` agrees with `towerWith Complex.exp s k`. -/
theorem towerGen_eq_towerWith_exp (k : ℕ) (s : ℂ) :
    towerGen k s = towerWith Complex.exp s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [towerGen, towerWith, ih, mul_comm]

/-- At `s = Real.log t` (`t > 0`), `towerGen k (Real.log t)` evaluates to `PiTower.tetration t k`. -/
theorem towerGen_ofReal_log {t : ℝ} (ht : 0 < t) (k : ℕ) :
    towerGen k (Real.log t : ℂ) = (PiTower.FrozenRound4.tetration t k : ℂ) := by
  rw [towerGen_eq_towerWith_exp, towerWith_exp_log t ht k]

/-- Whenever `Complex.exp s = -1`, we also have `Complex.exp (-s) = -1`. -/
theorem exp_neg_eq_neg_one_of_exp_eq_neg_one {s : ℂ} (hs : Complex.exp s = -1) :
    Complex.exp (-s) = -1 := by
  rw [Complex.exp_neg, hs]
  norm_num

/-- **Master Imaginary Fixed-Point Collapse.**
For any `s : ℂ` satisfying `Complex.exp s = -1`, every rung `k ≥ 1` of the tower generating
function collapses to `-1`: `towerGen k s = -1`. -/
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

/-- **Simultaneous Fixed-Point Collapse at `s = I * π`.**
For every height `k ≥ 1`, `towerGen k (Complex.I * Real.pi) = -1`. -/
theorem towerGen_I_mul_pi (k : ℕ) (hk : 1 ≤ k) :
    towerGen k (Complex.I * (Real.pi : ℂ)) = -1 :=
  towerGen_eq_neg_one_of_exp_eq_neg_one exp_I_mul_pi k hk

/-- Commuted variant at `s = π * I`: for every `k ≥ 1`, `towerGen k (Real.pi * Complex.I) = -1`. -/
theorem towerGen_pi_mul_I (k : ℕ) (hk : 1 ≤ k) :
    towerGen k ((Real.pi : ℂ) * Complex.I) = -1 := by
  rw [mul_comm]
  exact towerGen_I_mul_pi k hk

/-- For every integer `m : ℤ`, `Complex.exp ((2 * m + 1 : ℤ) * Real.pi * Complex.I) = -1`. -/
theorem exp_odd_pi_I (m : ℤ) :
    Complex.exp (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) = -1 := by
  have hsplit : (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- **Simultaneous Fixed-Point Collapse at All Odd Multiples `(2m + 1) * π * I`.**
For every height `k ≥ 1` and every `m : ℤ`,
`towerGen k (((2 * m + 1 : ℤ) : ℂ) * Real.pi * Complex.I) = -1`. -/
theorem towerGen_odd_pi_I (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    towerGen k (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) = -1 :=
  towerGen_eq_neg_one_of_exp_eq_neg_one (exp_odd_pi_I m) k hk

/-- Commuted `I * ((2m + 1) * π)` variant of `towerGen_odd_pi_I`. -/
theorem towerGen_I_mul_odd_pi (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    towerGen k (Complex.I * (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ))) = -1 := by
  have hcomm : Complex.I * (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) =
      (((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I) := by ring
  rw [hcomm]
  exact towerGen_odd_pi_I k hk m

/-! ## 2. Exact `HasDerivAt`, Closed-Form Derivatives at `I * π`, and Height-`(3, 4)` Wronskian -/

/-- Recursive closed-form derivative expression for `towerGen k`:
`towerGenDeriv 0 s = 0` and
`towerGenDeriv (k + 1) s = (towerGen k s + s * towerGenDeriv k s) * towerGen (k + 1) s`. -/
noncomputable def towerGenDeriv : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, s => (towerGen k s + s * towerGenDeriv k s) * towerGen (k + 1) s

@[simp]
theorem towerGenDeriv_zero (s : ℂ) : towerGenDeriv 0 s = 0 := rfl

@[simp]
theorem towerGenDeriv_succ (k : ℕ) (s : ℂ) :
    towerGenDeriv (k + 1) s = (towerGen k s + s * towerGenDeriv k s) * towerGen (k + 1) s := rfl

/-- Exact complex derivative `HasDerivAt` for `towerGen k` at arbitrary `s : ℂ`. -/
theorem hasDerivAt_towerGen : ∀ (k : ℕ) (s : ℂ),
    HasDerivAt (towerGen k) (towerGenDeriv k s) s
  | 0, s => by
    simpa [towerGen, towerGenDeriv] using hasDerivAt_const s (1 : ℂ)
  | k + 1, s => by
    have ih := hasDerivAt_towerGen k s
    have hmul : HasDerivAt (fun w : ℂ => w * towerGen k w)
        (1 * towerGen k s + s * towerGenDeriv k s) s :=
      (hasDerivAt_id s).mul ih
    have hexp := hmul.cexp
    convert hexp using 1
    · rfl
    · rw [towerGenDeriv_succ, towerGen_succ]
      ring

/-- `towerGen k` is entire (`Differentiable ℂ`) for every `k : ℕ`. -/
theorem differentiable_towerGen (k : ℕ) : Differentiable ℂ (towerGen k) :=
  fun s => (hasDerivAt_towerGen k s).differentiableAt

/-- `deriv (towerGen k) s = towerGenDeriv k s` for all `k : ℕ` and `s : ℂ`. -/
theorem deriv_towerGen (k : ℕ) (s : ℂ) :
    deriv (towerGen k) s = towerGenDeriv k s :=
  (hasDerivAt_towerGen k s).deriv

/-- `HasDerivAt` for `towerGen (k + 1)` written directly in terms of `deriv (towerGen k) s`. -/
theorem hasDerivAt_towerGen_succ (k : ℕ) (s : ℂ) :
    HasDerivAt (towerGen (k + 1))
      ((towerGen k s + s * deriv (towerGen k) s) * towerGen (k + 1) s) s := by
  rw [deriv_towerGen]
  exact hasDerivAt_towerGen (k + 1) s

/-- Recursive formula for `deriv (towerGen (k + 1)) s`. -/
theorem deriv_towerGen_succ (k : ℕ) (s : ℂ) :
    deriv (towerGen (k + 1)) s =
      (towerGen k s + s * deriv (towerGen k) s) * towerGen (k + 1) s :=
  (hasDerivAt_towerGen_succ k s).deriv

/-- At `s = 0`, every tower rung `k ≥ 1` has unit derivative `deriv (towerGen k) 0 = 1`. -/
theorem deriv_towerGen_at_zero (k : ℕ) (hk : 1 ≤ k) :
    deriv (towerGen k) 0 = 1 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k =>
    rw [deriv_towerGen_succ, towerGen_at_zero, towerGen_at_zero]
    ring

/-- At any fixed point `s` with `Complex.exp s = -1` and any `k ≥ 1`,
`deriv (towerGen (k + 1)) s = 1 - s * deriv (towerGen k) s`. -/
theorem deriv_towerGen_succ_of_exp_eq_neg_one {s : ℂ} (hs : Complex.exp s = -1)
    {k : ℕ} (hk : 1 ≤ k) :
    deriv (towerGen (k + 1)) s = 1 - s * deriv (towerGen k) s := by
  rw [deriv_towerGen_succ, towerGen_eq_neg_one_of_exp_eq_neg_one hs k hk,
    towerGen_eq_neg_one_of_exp_eq_neg_one hs (k + 1) (by omega)]
  ring

/-- `deriv (towerGen 0) (Complex.I * Real.pi) = 0`. -/
@[simp]
theorem deriv_towerGen_zero_at_I_pi :
    deriv (towerGen 0) (Complex.I * (Real.pi : ℂ)) = 0 := by
  rw [deriv_towerGen, towerGenDeriv_zero]

/-- **Exact Closed-Form Derivative of `f_1` at `s = I * π`:**
`deriv (towerGen 1) (Complex.I * Real.pi) = -1`. -/
theorem deriv_towerGen_one_at_I_pi :
    deriv (towerGen 1) (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [deriv_towerGen_succ 0, towerGen_zero, deriv_towerGen_zero_at_I_pi,
    towerGen_I_mul_pi 1 le_rfl]
  ring

/-- **Exact Closed-Form Derivative of `f_2` at `s = I * π`:**
`deriv (towerGen 2) (Complex.I * Real.pi) = 1 + Complex.I * Real.pi`. -/
theorem deriv_towerGen_two_at_I_pi :
    deriv (towerGen 2) (Complex.I * (Real.pi : ℂ)) =
      1 + Complex.I * (Real.pi : ℂ) := by
  rw [deriv_towerGen_succ_of_exp_eq_neg_one exp_I_mul_pi (k := 1) le_rfl,
    deriv_towerGen_one_at_I_pi]
  ring

/-- **Exact Closed-Form Derivative of `f_3` at `s = I * π`:**
`deriv (towerGen 3) (Complex.I * Real.pi) = 1 + Real.pi ^ 2 - Complex.I * Real.pi`. -/
theorem deriv_towerGen_three_at_I_pi :
    deriv (towerGen 3) (Complex.I * (Real.pi : ℂ)) =
      1 + (Real.pi : ℂ) ^ 2 - Complex.I * (Real.pi : ℂ) := by
  rw [deriv_towerGen_succ_of_exp_eq_neg_one exp_I_mul_pi (k := 2) (by decide),
    deriv_towerGen_two_at_I_pi]
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  linear_combination -(Real.pi : ℂ) ^ 2 * hI2

/-- **Exact Closed-Form Derivative of `f_4` at `s = I * π`:**
`deriv (towerGen 4) (Complex.I * Real.pi) = 1 - Real.pi ^ 2 - Complex.I * Real.pi * (1 + Real.pi ^ 2)`. -/
theorem deriv_towerGen_four_at_I_pi :
    deriv (towerGen 4) (Complex.I * (Real.pi : ℂ)) =
      1 - (Real.pi : ℂ) ^ 2 - Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2) := by
  rw [deriv_towerGen_succ_of_exp_eq_neg_one exp_I_mul_pi (k := 3) (by decide),
    deriv_towerGen_three_at_I_pi]
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  linear_combination (Real.pi : ℂ) ^ 2 * hI2

/-- Wronskian of two complex functions `f, g : ℂ → ℂ` at `s : ℂ`:
`W(f, g)(s) = f(s) * g'(s) - f'(s) * g(s)`. -/
noncomputable def wronskian (f g : ℂ → ℂ) (s : ℂ) : ℂ :=
  f s * deriv g s - deriv f s * g s

/-- **Exact Height-`(3, 4)` Tower Wronskian at `s = I * π`:**
`W(f_3, f_4)(I * π) = 2 * π^2 + I * π^3`. -/
theorem wronskian_towerGen_three_four_at_I_pi :
    wronskian (towerGen 3) (towerGen 4) (Complex.I * (Real.pi : ℂ)) =
      2 * (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) ^ 3 := by
  unfold wronskian
  rw [towerGen_I_mul_pi 3 (by decide), towerGen_I_mul_pi 4 (by decide),
    deriv_towerGen_three_at_I_pi, deriv_towerGen_four_at_I_pi]
  ring

/-- Factored `s = I * π` polynomial form of the height-`(3, 4)` Wronskian:
`W(f_3, f_4)(I * π) = -(I * π)^2 * (2 + I * π)` (note `+ I * π` inside the parenthesis since
`-(I * π)^2 = +π^2`). -/
theorem wronskian_towerGen_three_four_at_I_pi_factored :
    wronskian (towerGen 3) (towerGen 4) (Complex.I * (Real.pi : ℂ)) =
      -(Complex.I * (Real.pi : ℂ)) ^ 2 * (2 + Complex.I * (Real.pi : ℂ)) := by
  rw [wronskian_towerGen_three_four_at_I_pi]
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  linear_combination (2 * (Real.pi : ℂ) ^ 2 + Complex.I * (Real.pi : ℂ) ^ 3) * hI2

/-- Explicit accounting of the `2 * I * π^3` sign difference between `-(I * π)^2 * (2 + I * π)`
(`= 2 * π^2 + I * π^3`) and `-(I * π)^2 * (2 - I * π)` (`= 2 * π^2 - I * π^3`). -/
theorem wronskian_towerGen_three_four_wave2_sign_diff :
    wronskian (towerGen 3) (towerGen 4) (Complex.I * (Real.pi : ℂ)) -
      (-(Complex.I * (Real.pi : ℂ)) ^ 2 * (2 - Complex.I * (Real.pi : ℂ))) =
      2 * Complex.I * (Real.pi : ℂ) ^ 3 := by
  rw [wronskian_towerGen_three_four_at_I_pi]
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  linear_combination (2 * (Real.pi : ℂ) ^ 2 - Complex.I * (Real.pi : ℂ) ^ 3) * hI2

/-! ## 3. Removable-Singularity L'Hôpital Limits of `(towerGen k s + 1) / (Complex.exp s + 1)` at `I * π` -/

/-- General complex L'Hôpital / removable-singularity rule at a simple zero of the denominator:
if `HasDerivAt f f' a` and `HasDerivAt g g' a` with `g' ≠ 0`, then `(f s - f a) / (g s - g a)`
tends to `f' / g'` along `nhdsWithin a {a}ᶜ`. -/
theorem tendsto_sub_div_sub_of_hasDerivAt {f g : ℂ → ℂ} {a f' g' : ℂ}
    (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) (hg' : g' ≠ 0) :
    Filter.Tendsto (fun s : ℂ => (f s - f a) / (g s - g a))
      (nhdsWithin a ({a}ᶜ)) (nhds (f' / g')) := by
  have hdiv : Filter.Tendsto (fun s : ℂ => slope f a s / slope g a s)
      (nhdsWithin a ({a}ᶜ)) (nhds (f' / g')) :=
    hf.tendsto_slope.div hg.tendsto_slope hg'
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsa : s - a ≠ 0 := sub_ne_zero.mpr hs
  simp only [slope_def_field]
  field_simp [hsa]

/-- **General Removable-Singularity Limit of `(towerGen k s + 1) / (Complex.exp s + 1)` at `s = I * π`.**
For every height `k ≥ 1`, as `s → I * π` within `{I * π}ᶜ`,
`(towerGen k s + 1) / (Complex.exp s + 1)` converges to `-deriv (towerGen k) (I * π)`. -/
theorem tendsto_towerGen_add_one_div_exp_add_one (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun s : ℂ => (towerGen k s + 1) / (Complex.exp s + 1))
      (nhdsWithin (Complex.I * (Real.pi : ℂ)) ({Complex.I * (Real.pi : ℂ)}ᶜ))
      (nhds (-deriv (towerGen k) (Complex.I * (Real.pi : ℂ)))) := by
  set s₀ : ℂ := Complex.I * (Real.pi : ℂ)
  have hf : HasDerivAt (towerGen k) (deriv (towerGen k) s₀) s₀ := by
    rw [deriv_towerGen]
    exact hasDerivAt_towerGen k s₀
  have hg : HasDerivAt Complex.exp (-1) s₀ := by
    have h1 := Complex.hasDerivAt_exp s₀
    rwa [exp_I_mul_pi] at h1
  have hlim := tendsto_sub_div_sub_of_hasDerivAt hf hg (by norm_num)
  have hfk : towerGen k s₀ = -1 := towerGen_I_mul_pi k hk
  have hexp : Complex.exp s₀ = -1 := exp_I_mul_pi
  have hval : deriv (towerGen k) s₀ / (-1 : ℂ) = -deriv (towerGen k) s₀ := by ring
  rw [hfk, hexp, hval] at hlim
  simpa [sub_neg_eq_add] using hlim

/-- **Removable-Singularity Limit at `s = I * π` for `k = 1`:**
`(towerGen 1 s + 1) / (Complex.exp s + 1) → 1`. -/
theorem tendsto_towerGen_one_add_one_div_exp_add_one :
    Filter.Tendsto
      (fun s : ℂ => (towerGen 1 s + 1) / (Complex.exp s + 1))
      (nhdsWithin (Complex.I * (Real.pi : ℂ)) ({Complex.I * (Real.pi : ℂ)}ᶜ))
      (nhds (1 : ℂ)) := by
  have h := tendsto_towerGen_add_one_div_exp_add_one 1 le_rfl
  rw [deriv_towerGen_one_at_I_pi, neg_neg] at h
  exact h

/-- **Removable-Singularity Limit at `s = I * π` for `k = 2`:**
`(towerGen 2 s + 1) / (Complex.exp s + 1) → -(1 + I * π)`. -/
theorem tendsto_towerGen_two_add_one_div_exp_add_one :
    Filter.Tendsto
      (fun s : ℂ => (towerGen 2 s + 1) / (Complex.exp s + 1))
      (nhdsWithin (Complex.I * (Real.pi : ℂ)) ({Complex.I * (Real.pi : ℂ)}ᶜ))
      (nhds (-(1 + Complex.I * (Real.pi : ℂ)))) := by
  have h := tendsto_towerGen_add_one_div_exp_add_one 2 (by decide)
  rwa [deriv_towerGen_two_at_I_pi] at h

/-- **Removable-Singularity Limit at `s = I * π` for `k = 3`:**
`(towerGen 3 s + 1) / (Complex.exp s + 1) → -(1 + π^2 - I * π)`. -/
theorem tendsto_towerGen_three_add_one_div_exp_add_one :
    Filter.Tendsto
      (fun s : ℂ => (towerGen 3 s + 1) / (Complex.exp s + 1))
      (nhdsWithin (Complex.I * (Real.pi : ℂ)) ({Complex.I * (Real.pi : ℂ)}ᶜ))
      (nhds (-(1 + (Real.pi : ℂ) ^ 2 - Complex.I * (Real.pi : ℂ)))) := by
  have h := tendsto_towerGen_add_one_div_exp_add_one 3 (by decide)
  rwa [deriv_towerGen_three_at_I_pi] at h

/-- **Removable-Singularity Limit at `s = I * π` for `k = 4`:**
`(towerGen 4 s + 1) / (Complex.exp s + 1) → -(1 - π^2 - I * π * (1 + π^2))`. -/
theorem tendsto_towerGen_four_add_one_div_exp_add_one :
    Filter.Tendsto
      (fun s : ℂ => (towerGen 4 s + 1) / (Complex.exp s + 1))
      (nhdsWithin (Complex.I * (Real.pi : ℂ)) ({Complex.I * (Real.pi : ℂ)}ᶜ))
      (nhds (-(1 - (Real.pi : ℂ) ^ 2 - Complex.I * (Real.pi : ℂ) * (1 + (Real.pi : ℂ) ^ 2)))) := by
  have h := tendsto_towerGen_add_one_div_exp_add_one 4 (by decide)
  rwa [deriv_towerGen_four_at_I_pi] at h

/-! ## 4. Nearest Super-Root Lipschitz Barrier (`E_α` Pinning Limitation) -/

/-- `PiTower.FrozenRound4.tetration` and `PiTower.tetration` are definitionally equal at every height. -/
theorem frozen_tetration_eq_tetration (x : ℝ) (n : ℕ) :
    PiTower.FrozenRound4.tetration x n = PiTower.tetration x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PiTower.FrozenRound4.tetration, PiTower.tetration, ih]

/-- For every `N : ℕ` with `2 ≤ N`, `1 < (N : ℝ)`. -/
theorem one_lt_cast_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) < (N : ℝ) := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- For every `N : ℕ` with `2 ≤ N`, `1 < superRoot4 (N : ℝ)`. -/
theorem one_lt_superRoot4_nat (N : ℕ) (hN : 2 ≤ N) :
    1 < superRoot4 (N : ℝ) :=
  (superRoot4_spec (one_lt_cast_of_two_le hN)).1

/-- For every `N : ℕ` with `2 ≤ N`, `0 < superRoot4 (N : ℝ)`. -/
theorem superRoot4_nat_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < superRoot4 (N : ℝ) :=
  zero_lt_one.trans (one_lt_superRoot4_nat N hN)

/-- For every `N : ℕ` with `2 ≤ N`, `PiTower.tetration (superRoot4 (N : ℝ)) 4 = (N : ℝ)`. -/
theorem tetration_superRoot4_nat (N : ℕ) (hN : 2 ≤ N) :
    PiTower.tetration (superRoot4 (N : ℝ)) 4 = (N : ℝ) :=
  (superRoot4_spec (one_lt_cast_of_two_le hN)).2

/-- Exact scaling identity for the rescaling defect `α - 1` where `α = π / t` (`t > 0`):
`|π / t - 1| = |t - π| / t`. -/
theorem abs_pi_div_sub_one_eq {t : ℝ} (ht : 0 < t) :
    |Real.pi / t - 1| = |t - Real.pi| / t := by
  have hsub : Real.pi / t - 1 = -(t - Real.pi) / t := by
    field_simp [ht.ne']
    ring
  rw [hsub, abs_div, abs_neg, abs_of_pos ht]

/-- If `|t - π| ≤ ε` for `t > 0`, then `|π / t - 1| ≤ ε / t`. -/
theorem abs_pi_div_sub_one_le_div {t ε : ℝ} (ht : 0 < t) (hε : |t - Real.pi| ≤ ε) :
    |Real.pi / t - 1| ≤ ε / t := by
  rw [abs_pi_div_sub_one_eq ht]
  exact div_le_div_of_nonneg_right hε ht.le

/-- Exact rescaling defect identity at the fourth super-root `t = superRoot4 N` (`N ≥ 2`):
`|π / superRoot4 N - 1| = |superRoot4 N - π| / superRoot4 N`. -/
theorem superRoot4_alpha_sub_one_eq (N : ℕ) (hN : 2 ≤ N) :
    |Real.pi / superRoot4 (N : ℝ) - 1| =
      |superRoot4 (N : ℝ) - Real.pi| / superRoot4 (N : ℝ) :=
  abs_pi_div_sub_one_eq (superRoot4_nat_pos N hN)

/-- **Nearest Super-Root Lipschitz Barrier (`|α - 1| ≤ ε / t`).**
For every `N : ℕ` with `2 ≤ N`, let `t = superRoot4 (N : ℝ)` and `α = Real.pi / t`.
If `|t - Real.pi| ≤ ε`, then `|α - 1| ≤ ε / t`. -/
theorem nearest_superRoot4_lipschitz_barrier (N : ℕ) (hN : 2 ≤ N) {ε : ℝ}
    (hε : |superRoot4 (N : ℝ) - Real.pi| ≤ ε) :
    |Real.pi / superRoot4 (N : ℝ) - 1| ≤ ε / superRoot4 (N : ℝ) :=
  abs_pi_div_sub_one_le_div (superRoot4_nat_pos N hN) hε

/-- Since `1 < superRoot4 N`, `|t - Real.pi| ≤ ε` also implies `|α - 1| ≤ ε`. -/
theorem nearest_superRoot4_lipschitz_le (N : ℕ) (hN : 2 ≤ N) {ε : ℝ}
    (hε : |superRoot4 (N : ℝ) - Real.pi| ≤ ε) :
    |Real.pi / superRoot4 (N : ℝ) - 1| ≤ ε := by
  have ht1 : 1 < superRoot4 (N : ℝ) := one_lt_superRoot4_nat N hN
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  calc |Real.pi / superRoot4 (N : ℝ) - 1|
      ≤ ε / superRoot4 (N : ℝ) := nearest_superRoot4_lipschitz_barrier N hN hε
    _ ≤ ε / 1 := div_le_div_of_nonneg_left hε0 zero_lt_one ht1.le
    _ = ε := div_one ε

/-- Equivalence `^4 π = N ↔ superRoot4 N = π` for every `N ≥ 2`. -/
theorem tetration_pi_four_eq_iff_superRoot4_eq_pi (N : ℕ) (hN : 2 ≤ N) :
    PiTower.tetration Real.pi 4 = (N : ℝ) ↔ superRoot4 (N : ℝ) = Real.pi := by
  have hN1 : (1 : ℝ) < (N : ℝ) := one_lt_cast_of_two_le hN
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · intro h
    exact (superRoot4_unique hN1 hpi1 h).symm
  · intro h
    rw [← h]
    exact (superRoot4_spec hN1).2

/-- Equivalence `superRoot4 N = π ↔ π / superRoot4 N = 1` for every `N ≥ 2`. -/
theorem superRoot4_eq_pi_iff_alpha_eq_one (N : ℕ) (hN : 2 ≤ N) :
    superRoot4 (N : ℝ) = Real.pi ↔ Real.pi / superRoot4 (N : ℝ) = 1 := by
  have ht0 : superRoot4 (N : ℝ) ≠ 0 := (superRoot4_nat_pos N hN).ne'
  rw [div_eq_one_iff_eq ht0, eq_comm]

/-- Combined equivalence `^4 π = N ↔ π / superRoot4 N = 1` for every `N ≥ 2`. -/
theorem tetration_pi_four_eq_iff_alpha_eq_one (N : ℕ) (hN : 2 ≤ N) :
    PiTower.tetration Real.pi 4 = (N : ℝ) ↔ Real.pi / superRoot4 (N : ℝ) = 1 :=
  (tetration_pi_four_eq_iff_superRoot4_eq_pi N hN).trans (superRoot4_eq_pi_iff_alpha_eq_one N hN)

/-- **Unified Nearest Super-Root Lipschitz Barrier & Pinning Limitation Package.**
For every `N : ℕ` with `2 ≤ N`, setting `t = superRoot4 (N : ℝ)` and `α = Real.pi / t`:
1. `1 < t` and `PiTower.tetration t 4 = (N : ℝ)`;
2. `(PiTower.tetration Real.pi 4 = (N : ℝ) ↔ t = Real.pi) ∧ (t = Real.pi ↔ α = 1)`;
3. `|α - 1| = |t - Real.pi| / t`, and `|t - Real.pi| ≤ ε → |α - 1| ≤ ε / t`;
4. Any `L`-Lipschitz analytic pinning defect `D : ℝ → ℝ` vanishing at `α = 1` (`|D α| ≤ L * |α - 1|`,
   `0 ≤ L`) satisfies `|D α| ≤ L * (ε / t)` whenever `|t - Real.pi| ≤ ε`, and cannot certify
   `D α ≠ 0` without a positive lower bound on `|t - Real.pi|` (i.e. `t ≠ Real.pi`). -/
theorem nearest_superRoot4_lipschitz_barrier_package (N : ℕ) (hN : 2 ≤ N) :
    let t : ℝ := superRoot4 (N : ℝ)
    let α : ℝ := Real.pi / t
    1 < t ∧
    PiTower.tetration t 4 = (N : ℝ) ∧
    (PiTower.tetration Real.pi 4 = (N : ℝ) ↔ t = Real.pi) ∧
    (t = Real.pi ↔ α = 1) ∧
    |α - 1| = |t - Real.pi| / t ∧
    (∀ ε : ℝ, |t - Real.pi| ≤ ε → |α - 1| ≤ ε / t) ∧
    (∀ (D : ℝ → ℝ) (L ε : ℝ), 0 ≤ L → (∀ x : ℝ, |D x| ≤ L * |x - 1|) →
      |t - Real.pi| ≤ ε → |D α| ≤ L * (ε / t)) := by
  intro t α
  refine ⟨one_lt_superRoot4_nat N hN, tetration_superRoot4_nat N hN,
    tetration_pi_four_eq_iff_superRoot4_eq_pi N hN,
    superRoot4_eq_pi_iff_alpha_eq_one N hN,
    superRoot4_alpha_sub_one_eq N hN,
    fun ε hε => nearest_superRoot4_lipschitz_barrier N hN hε, ?_⟩
  intro D L ε hL hD hε
  calc |D α| ≤ L * |α - 1| := hD α
    _ ≤ L * (ε / t) := mul_le_mul_of_nonneg_left (nearest_superRoot4_lipschitz_barrier N hN hε) hL

/-! ## 5. `O3` Calibration Lemmas: Non-Collapse at `s = I * 2` and `s = I * 3` -/

/-- Real part of `Complex.I * (b : ℂ) * z` is `-b * z.im`. -/
theorem I_mul_ofReal_mul_re (b : ℝ) (z : ℂ) :
    (Complex.I * (b : ℂ) * z).re = -b * z.im := by
  simp [Complex.mul_re, Complex.mul_im]

/-- Imaginary part of `Complex.I * (b : ℂ) * z` is `b * z.re`. -/
theorem I_mul_ofReal_mul_im (b : ℝ) (z : ℂ) :
    (Complex.I * (b : ℂ) * z).im = b * z.re := by
  simp [Complex.mul_re, Complex.mul_im]

/-- Real part of `towerGen 1 (Complex.I * b)` is `Real.cos b`. -/
theorem towerGen_one_I_mul_re (b : ℝ) :
    (towerGen 1 (Complex.I * (b : ℂ))).re = Real.cos b := by
  rw [towerGen_one, Complex.exp_re]
  have hre : (Complex.I * (b : ℂ)).re = 0 := by simp
  have him : (Complex.I * (b : ℂ)).im = b := by simp
  rw [hre, him, Real.exp_zero, one_mul]

/-- Imaginary part of `towerGen 1 (Complex.I * b)` is `Real.sin b`. -/
theorem towerGen_one_I_mul_im (b : ℝ) :
    (towerGen 1 (Complex.I * (b : ℂ))).im = Real.sin b := by
  rw [towerGen_one, Complex.exp_im]
  have hre : (Complex.I * (b : ℂ)).re = 0 := by simp
  have him : (Complex.I * (b : ℂ)).im = b := by simp
  rw [hre, him, Real.exp_zero, one_mul]

/-- Real part of `towerGen 2 (Complex.I * b)` is `exp(-b * sin b) * cos(b * cos b)`. -/
theorem towerGen_two_I_mul_re (b : ℝ) :
    (towerGen 2 (Complex.I * (b : ℂ))).re =
      Real.exp (-b * Real.sin b) * Real.cos (b * Real.cos b) := by
  rw [towerGen_succ 1, Complex.exp_re, I_mul_ofReal_mul_re, I_mul_ofReal_mul_im,
    towerGen_one_I_mul_re, towerGen_one_I_mul_im]

/-- Imaginary part of `towerGen 3 (Complex.I * b)`. -/
theorem towerGen_three_I_mul_im (b : ℝ) :
    (towerGen 3 (Complex.I * (b : ℂ))).im =
      Real.exp (-b * (towerGen 2 (Complex.I * (b : ℂ))).im) *
        Real.sin (b * (towerGen 2 (Complex.I * (b : ℂ))).re) := by
  rw [towerGen_succ 2, Complex.exp_im, I_mul_ofReal_mul_re, I_mul_ofReal_mul_im]

/-- Norm of `towerGen 4 (Complex.I * b)` is `exp(-b * (towerGen 3 (Complex.I * b)).im)`. -/
theorem norm_towerGen_four_I_mul (b : ℝ) :
    ‖towerGen 4 (Complex.I * (b : ℂ))‖ =
      Real.exp (-b * (towerGen 3 (Complex.I * (b : ℂ))).im) := by
  rw [towerGen_succ 3, Complex.norm_exp, I_mul_ofReal_mul_re]

/-- If `x ≠ 0` and `|x| < π`, then `Real.sin x ≠ 0`. -/
theorem sin_ne_zero_of_ne_zero_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hxπ : |x| < Real.pi) :
    Real.sin x ≠ 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h1 : 0 < -x := neg_pos.mpr hlt
    have h2 : -x < Real.pi := by rwa [abs_of_neg hlt] at hxπ
    have hsin : 0 < Real.sin (-x) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Real.sin_neg] at hsin
    linarith
  · exact absurd rfl hx0
  · have h2 : x < Real.pi := by rwa [abs_of_pos hgt] at hxπ
    exact (Real.sin_pos_of_pos_of_lt_pi hgt h2).ne'

/-- **General Non-Collapse Criterion on `(0, π)`:**
For any `b ∈ (0, π)` with `Real.cos (b * Real.cos b) ≠ 0`, `‖towerGen 4 (Complex.I * b)‖ ≠ 1`,
and in particular `towerGen 4 (Complex.I * b) ≠ -1`. -/
theorem towerGen_four_I_mul_ne_neg_one_of_mem_Ioo_pi {b : ℝ}
    (hb0 : 0 < b) (hbπ : b < Real.pi) (hcos : Real.cos (b * Real.cos b) ≠ 0) :
    towerGen 4 (Complex.I * (b : ℂ)) ≠ -1 := by
  intro h4
  have hnorm1 : ‖towerGen 4 (Complex.I * (b : ℂ))‖ = 1 := by
    rw [h4, norm_neg, norm_one]
  rw [norm_towerGen_four_I_mul, Real.exp_eq_one_iff] at hnorm1
  have him3 : (towerGen 3 (Complex.I * (b : ℂ))).im = 0 := by
    have hmul : (-b) * (towerGen 3 (Complex.I * (b : ℂ))).im = 0 := hnorm1
    rcases mul_eq_zero.mp hmul with hnb | him
    · linarith
    · exact him
  rw [towerGen_three_I_mul_im] at him3
  have hsin2 : Real.sin (b * (towerGen 2 (Complex.I * (b : ℂ))).re) = 0 := by
    rcases mul_eq_zero.mp him3 with hexp | hsin
    · exact absurd hexp (Real.exp_ne_zero _)
    · exact hsin
  set θ : ℝ := b * (towerGen 2 (Complex.I * (b : ℂ))).re
  have hθ_def : θ = b * (Real.exp (-b * Real.sin b) * Real.cos (b * Real.cos b)) :=
    congrArg (b * ·) (towerGen_two_I_mul_re b)
  have hθ_ne : θ ≠ 0 := by
    rw [hθ_def]
    exact mul_ne_zero hb0.ne' (mul_ne_zero (Real.exp_ne_zero _) hcos)
  have hsin_b_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hbπ
  have hexp_lt_one : Real.exp (-b * Real.sin b) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hθ_abs : |θ| < Real.pi := by
    have habs : |θ| = b * Real.exp (-b * Real.sin b) * |Real.cos (b * Real.cos b)| := by
      rw [hθ_def, ← mul_assoc, abs_mul, abs_mul, abs_of_pos hb0,
        abs_of_pos (Real.exp_pos _)]
    have hcos_le : |Real.cos (b * Real.cos b)| ≤ 1 := Real.abs_cos_le_one _
    have hprod_pos : 0 < b * Real.exp (-b * Real.sin b) :=
      mul_pos hb0 (Real.exp_pos _)
    calc |θ| = b * Real.exp (-b * Real.sin b) * |Real.cos (b * Real.cos b)| := habs
      _ ≤ b * Real.exp (-b * Real.sin b) * 1 :=
        mul_le_mul_of_nonneg_left hcos_le hprod_pos.le
      _ = b * Real.exp (-b * Real.sin b) := mul_one _
      _ < b * 1 := mul_lt_mul_of_pos_left hexp_lt_one hb0
      _ = b := mul_one b
      _ < Real.pi := hbπ
  exact sin_ne_zero_of_ne_zero_of_abs_lt_pi hθ_ne hθ_abs hsin2

/-- `Real.cos (2 * Real.cos 2) > 0` (hence `≠ 0`), proved via `π / 2 < 2 < π - π / 3`. -/
theorem cos_two_mul_cos_two_pos : 0 < Real.cos (2 * Real.cos 2) := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hcos2_lt_zero : Real.cos 2 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have h2_lt : (2 : ℝ) < Real.pi - Real.pi / 3 := by linarith
  have hcos_gt : Real.cos (Real.pi - Real.pi / 3) < Real.cos 2 := by
    refine Real.strictAntiOn_cos ?_ ?_ h2_lt
    · exact ⟨by norm_num, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hcos_gt
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith
  · linarith

/-- **`O3` Calibration Lemma 1:** `towerGen 4 (Complex.I * 2) ≠ -1`. -/
theorem towerGen_four_I_mul_two_ne_neg_one :
    towerGen 4 (Complex.I * (2 : ℂ)) ≠ -1 := by
  have h := towerGen_four_I_mul_ne_neg_one_of_mem_Ioo_pi (b := (2 : ℝ))
    (by norm_num) (by linarith [Real.pi_gt_three]) cos_two_mul_cos_two_pos.ne'
  simpa using h

/-- `Real.cos (3 * Real.cos 3) < 0` (hence `≠ 0`), proved via `π - π / 4 < 3 < π`. -/
theorem cos_three_mul_cos_three_neg : Real.cos (3 * Real.cos 3) < 0 := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h3_gt : Real.pi - Real.pi / 4 < (3 : ℝ) := by linarith
  have hcos3_lt : Real.cos 3 < Real.cos (Real.pi - Real.pi / 4) := by
    refine Real.strictAntiOn_cos ?_ ?_ h3_gt
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by linarith⟩
  rw [Real.cos_pi_sub, Real.cos_pi_div_four] at hcos3_lt
  have hsqrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3cos3_gt : (2 : ℝ) < -3 * Real.cos 3 := by linarith
  have h3cos3_le : -3 * Real.cos 3 ≤ 3 := by
    linarith [Real.neg_one_le_cos 3]
  have hneg : Real.cos (-3 * Real.cos 3) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have heven : Real.cos (3 * Real.cos 3) = Real.cos (-3 * Real.cos 3) := by
    rw [← Real.cos_neg (3 * Real.cos 3)]
    ring_nf
  linarith

/-- **`O3` Calibration Lemma 2:** `towerGen 4 (Complex.I * 3) ≠ -1`. -/
theorem towerGen_four_I_mul_three_ne_neg_one :
    towerGen 4 (Complex.I * (3 : ℂ)) ≠ -1 := by
  have h := towerGen_four_I_mul_ne_neg_one_of_mem_Ioo_pi (b := (3 : ℝ))
    (by norm_num) Real.pi_gt_three cos_three_mul_cos_three_neg.ne
  simpa using h

end PiTower.Staging.W3A2TowerFixedPoint
