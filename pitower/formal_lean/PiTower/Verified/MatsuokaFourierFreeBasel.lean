import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.BeukersZetaTwoIrrationality
import PiTower.Verified.EffectivePiAndLogTwoMeasures

/-!
# Matsuoka's (1961) Elementary Fourier-Free Proof of Basel `∑ 1/(n+1)² = π²/6`, `hasSum_zeta_two`-Free `Irrational (π²)` & O2 Family `Irrational (π * √q)`
(`PiTower.Verified.MatsuokaFourierFreeBasel`)

Clean-room Lean 4 formalization of Yoshio Matsuoka's 1961 elementary 1D calculus proof of Euler's
Basel identity `∑_{n=0}^∞ 1 / (n + 1)^2 = π² / 6` (*Amer. Math. Monthly* **68** (1961), 485–487),
completely eliminating Mathlib's Fourier-series / Bernoulli-polynomial `hasSum_zeta_two` from the
Beukers `ζ(2) → π² → π` irrationality and effective irrationality-measure chain:

1. **Cosine-Moment Integrals `cosInt` (`I_n`) and `xSqCosInt` (`J_n`) on `[0, π/2]`:**
   - `cosInt n := ∫ x in 0..(π/2), cos x ^ (2 * n)` and
     `xSqCosInt n := ∫ x in 0..(π/2), x ^ 2 * cos x ^ (2 * n)`.
   - Exact base evaluations `cosInt 0 = π / 2` and `xSqCosInt 0 = π ^ 3 / 24`, so
     `2 * (xSqCosInt 0 / cosInt 0) = π ^ 2 / 6`.
   - Strict positivity `0 < cosInt n` and `0 < xSqCosInt n` for every `n : ℕ`.
2. **Direct 1D Antiderivative Identities (Zero Integration-by-Parts Boilerplate):**
   - **Wallis Recurrence (`two_mul_cosInt_succ`):** Differentiating
     `wallisAntideriv n x := cos x ^ (2 * n + 1) * sin x` (which vanishes at `0` and `π / 2`) yields
     `(2 * n + 2) * cosInt (n + 1) = (2 * n + 1) * cosInt n` and
     `cosInt n - cosInt (n + 1) = cosInt n / (2 * n + 2)`.
   - **Matsuoka's Combined Double-IBP Identity (`matsuoka_combined_integral_identity` &
     `matsuoka_step_identity`):** Differentiating the combined antiderivative
     `matsuokaAntideriv n x := x * cos x ^ (2 * n + 2) + (n + 1) * x ^ 2 * wallisAntideriv n x`
     (which also vanishes at `0` and `π / 2`) directly cancels the intermediate `x cos^{2n+1} x sin x`
     term and yields
     `cosInt (n + 1) - (n + 1) * (2 * n + 1) * xSqCosInt n + 2 * (n + 1) ^ 2 * xSqCosInt (n + 1) = 0`,
     hence the telescoping step identity
     `1 / (n + 1) ^ 2 = 2 * (xSqCosInt n / cosInt n - xSqCosInt (n + 1) / cosInt (n + 1))`
     and exact finite-truncation formula
     `∑ k ∈ Finset.range N, 1 / (k + 1) ^ 2 = π ^ 2 / 6 - 2 * (xSqCosInt N / cosInt N)`.
3. **Jordan Squeeze & Effective Truncation Bounds on `ζ(2)`:**
   - Applying Jordan's inequality `x ≤ (π / 2) * sin x` on `[0, π / 2]` gives
     `xSqCosInt N ≤ (π ^ 2 / 4) * (cosInt N - cosInt (N + 1)) = (π ^ 2 / 4) * cosInt N / (2 * N + 2)`.
   - Concludes for every `N : ℕ`:
     `0 < π ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / (k + 1) ^ 2 ≤ π ^ 2 / (4 * (N + 1))`,
     proving `hasSum_zeta_two_matsuoka : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6)`
     and `zetaTwo_eq_pi_sq_div_six_matsuoka : zetaTwo = Real.pi ^ 2 / 6` with **zero** dependency on
     `hasSum_zeta_two`, `irrational_pi`, `Lindemann`, or `WeakPNT`.
4. **100% `C1`+`C2`+`C3`-Clean `π²`, `π`, Effective Measure & O2 Infinite-Family Corollaries:**
   - `matsuoka_beukers_irrational_pi_sq : Irrational (Real.pi ^ 2)` and
     `matsuoka_beukers_irrational_pi : Irrational Real.pi`.
   - `matsuoka_not_liouvilleWith_22_pi_sq : ¬ LiouvilleWith 22 (Real.pi ^ 2)` and
     `matsuoka_not_liouvilleWith_434_div_10_pi : ¬ LiouvilleWith (434 / 10) Real.pi`.
   - **O2 Uniform Infinite Family (`irrational_pi_mul_sqrt_pos_rat`):**
     `∀ q : ℚ, 0 < q → Irrational (Real.pi * Real.sqrt (q : ℝ))`, together with the O2 unboundedness
     witness `pi_mul_sqrt_pos_rat_unbounded` and O3 hypothesis-necessity witnesses at `q = 0` and
     `q ≤ 0`.
-/

namespace PiTower.MatsuokaFourierFreeBasel

open Finset Filter MeasureTheory
open PiTower.BeukersZetaTwoIrrationality
open PiTower.EffectivePiAndLogTwoMeasures

/-! ## Section 1: Cosine-Moment Integrals `cosInt` and `xSqCosInt` on `[0, π / 2]` -/

/-- The `n`-th even cosine-power integral `I_n = ∫_0^{π/2} cos^{2n}(x) dx`. -/
noncomputable def cosInt (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ (2 * n)

/-- The `n`-th quadratically weighted even cosine-power integral
`J_n = ∫_0^{π/2} x^2 cos^{2n}(x) dx`. -/
noncomputable def xSqCosInt (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.cos x ^ (2 * n)

theorem continuous_cos_pow (k : ℕ) : Continuous (fun x : ℝ => Real.cos x ^ k) :=
  Real.continuous_cos.pow k

theorem continuous_x_sq_mul_cos_pow (k : ℕ) :
    Continuous (fun x : ℝ => x ^ 2 * Real.cos x ^ k) :=
  (continuous_pow 2).mul (Real.continuous_cos.pow k)

theorem intervalIntegrable_cos_pow (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => Real.cos x ^ k) volume 0 (Real.pi / 2) :=
  (continuous_cos_pow k).intervalIntegrable 0 (Real.pi / 2)

theorem intervalIntegrable_x_sq_mul_cos_pow (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ 2 * Real.cos x ^ k) volume 0 (Real.pi / 2) :=
  (continuous_x_sq_mul_cos_pow k).intervalIntegrable 0 (Real.pi / 2)

/-- Even powers of `Real.cos x` are nonnegative for every `x : ℝ`. -/
theorem cos_pow_two_mul_nonneg (n : ℕ) (x : ℝ) : 0 ≤ Real.cos x ^ (2 * n) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg (Real.cos x)) n

/-- Base evaluation `cosInt 0 = π / 2`. -/
theorem cosInt_zero : cosInt 0 = Real.pi / 2 := by
  unfold cosInt
  simp

/-- Base evaluation `xSqCosInt 0 = π ^ 3 / 24` via 1D FTC on `x ↦ x ^ 3 / 3`. -/
theorem xSqCosInt_zero : xSqCosInt 0 = Real.pi ^ 3 / 24 := by
  unfold xSqCosInt
  simp only [mul_zero, pow_zero, mul_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    intro x _
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (((3 : ℕ) : ℝ) * x ^ 2) x :=
      hasDerivAt_pow 3 x
    convert hpow.div_const (3 : ℝ) using 1
    push_cast
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 (Real.pi / 2) :=
    (continuous_pow 2).intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Base ratio identity `2 * (xSqCosInt 0 / cosInt 0) = π ^ 2 / 6`. -/
theorem two_mul_xSqCosInt_zero_div_cosInt_zero :
    2 * (xSqCosInt 0 / cosInt 0) = Real.pi ^ 2 / 6 := by
  rw [xSqCosInt_zero, cosInt_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Strict positivity `0 < cosInt n` for every `n : ℕ`. -/
theorem cosInt_pos (n : ℕ) : 0 < cosInt n := by
  unfold cosInt
  refine intervalIntegral.integral_pos Real.pi_div_two_pos
    (continuous_cos_pow (2 * n)).continuousOn
    (fun x _ => cos_pow_two_mul_nonneg n x) ?_
  refine ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, ?_⟩
  simp

/-- Strict positivity `0 < xSqCosInt n` for every `n : ℕ` (witnessed at `c = π / 4 ∈ [0, π / 2]`). -/
theorem xSqCosInt_pos (n : ℕ) : 0 < xSqCosInt n := by
  unfold xSqCosInt
  refine intervalIntegral.integral_pos Real.pi_div_two_pos
    (continuous_x_sq_mul_cos_pow (2 * n)).continuousOn
    (fun x _ => mul_nonneg (sq_nonneg x) (cos_pow_two_mul_nonneg n x)) ?_
  refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  have hpi4 : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  exact mul_pos (sq_pos_of_pos hpi4) (pow_pos hcos (2 * n))

theorem cosInt_ne_zero (n : ℕ) : cosInt n ≠ 0 :=
  (cosInt_pos n).ne'

/-! ## Section 2: Direct 1D Antiderivatives for the Wallis Recurrence & Matsuoka Telescoping -/

/-- The Wallis antiderivative `F₁(x) = cos^{2n+1}(x) sin(x)` on `[0, π / 2]`. -/
noncomputable def wallisAntideriv (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos x ^ (2 * n + 1) * Real.sin x

theorem wallisAntideriv_zero (n : ℕ) : wallisAntideriv n 0 = 0 := by
  simp [wallisAntideriv]

theorem wallisAntideriv_pi_div_two (n : ℕ) : wallisAntideriv n (Real.pi / 2) = 0 := by
  unfold wallisAntideriv
  rw [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero (2 * n)), zero_mul]

/-- Exact derivative of `wallisAntideriv n`:
`F₁'(x) = -(2n + 1) cos^{2n}(x) + (2n + 2) cos^{2(n+1)}(x)`. -/
theorem hasDerivAt_wallisAntideriv (n : ℕ) (x : ℝ) :
    HasDerivAt (wallisAntideriv n)
      (-(2 * (n : ℝ) + 1) * Real.cos x ^ (2 * n) +
        (2 * (n : ℝ) + 2) * Real.cos x ^ (2 * (n + 1))) x := by
  unfold wallisAntideriv
  have hcos_pow : HasDerivAt (fun t : ℝ => Real.cos t ^ (2 * n + 1))
      (((2 * n + 1 : ℕ) : ℝ) * Real.cos x ^ (2 * n) * (-Real.sin x)) x := by
    have hsub : 2 * n + 1 - 1 = 2 * n := by omega
    have hp := (Real.hasDerivAt_cos x).pow (2 * n + 1)
    rwa [hsub] at hp
  have hmul := hcos_pow.mul (Real.hasDerivAt_sin x)
  convert hmul using 1
  have hsin_sq : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  have hpow1 : Real.cos x ^ (2 * n + 1) * Real.cos x = Real.cos x ^ (2 * n) * Real.cos x ^ 2 := by
    rw [pow_succ, mul_assoc, ← sq]
  have hpow2 : Real.cos x ^ (2 * (n + 1)) = Real.cos x ^ (2 * n) * Real.cos x ^ 2 := by
    rw [Nat.mul_add, pow_add, mul_one]
  push_cast
  have hsin_mul : (((2 * (n : ℝ) + 1) * Real.cos x ^ (2 * n) * -Real.sin x) * Real.sin x) =
      -(2 * (n : ℝ) + 1) * Real.cos x ^ (2 * n) * Real.sin x ^ 2 := by
    ring
  rw [hsin_mul, hsin_sq, hpow1, hpow2]
  ring

/-- **Wallis Cosine-Power Recurrence (`(2n + 2) I_{n+1} = (2n + 1) I_n`):**
Proved directly from 1D FTC applied to `wallisAntideriv n`. -/
theorem two_mul_cosInt_succ (n : ℕ) :
    (2 * (n : ℝ) + 2) * cosInt (n + 1) = (2 * (n : ℝ) + 1) * cosInt n := by
  have hint1 : IntervalIntegrable
      (fun x : ℝ => -(2 * (n : ℝ) + 1) * Real.cos x ^ (2 * n)) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_cos_pow (2 * n)).const_mul _
  have hint2 : IntervalIntegrable
      (fun x : ℝ => (2 * (n : ℝ) + 2) * Real.cos x ^ (2 * (n + 1))) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_cos_pow (2 * (n + 1))).const_mul _
  have hftc :
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        (-(2 * (n : ℝ) + 1) * Real.cos x ^ (2 * n) +
          (2 * (n : ℝ) + 2) * Real.cos x ^ (2 * (n + 1))) =
      wallisAntideriv n (Real.pi / 2) - wallisAntideriv n 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_wallisAntideriv n x) (hint1.add hint2)
  rw [wallisAntideriv_pi_div_two, wallisAntideriv_zero, sub_zero,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  unfold cosInt
  linarith

/-- Consecutive cosine-moment difference `I_n - I_{n+1} = I_n / (2n + 2)`. -/
theorem cosInt_sub_cosInt_succ (n : ℕ) :
    cosInt n - cosInt (n + 1) = cosInt n / (2 * (n : ℝ) + 2) := by
  have hden : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hwallis := two_mul_cosInt_succ n
  rw [eq_div_iff hden]
  linarith

/-- Matsuoka's combined 1D antiderivative
`H_n(x) = x cos^{2n+2}(x) + (n + 1) x^2 cos^{2n+1}(x) sin(x)` on `[0, π / 2]`. -/
noncomputable def matsuokaAntideriv (n : ℕ) (x : ℝ) : ℝ :=
  x * Real.cos x ^ (2 * (n + 1)) + ((n : ℝ) + 1) * x ^ 2 * wallisAntideriv n x

theorem matsuokaAntideriv_zero (n : ℕ) : matsuokaAntideriv n 0 = 0 := by
  simp [matsuokaAntideriv, wallisAntideriv_zero]

theorem matsuokaAntideriv_pi_div_two (n : ℕ) : matsuokaAntideriv n (Real.pi / 2) = 0 := by
  unfold matsuokaAntideriv
  have hne : 2 * (n + 1) ≠ 0 := by omega
  rw [Real.cos_pi_div_two, zero_pow hne, mul_zero, wallisAntideriv_pi_div_two, mul_zero, add_zero]

/-- Exact derivative of Matsuoka's combined antiderivative `matsuokaAntideriv n`:
`H_n'(x) = cos^{2(n+1)}(x) - (n + 1)(2n + 1) x^2 cos^{2n}(x) + 2(n + 1)^2 x^2 cos^{2(n+1)}(x)`.
Note that the intermediate `x cos^{2n+1}(x) sin(x)` terms cancel identically. -/
theorem hasDerivAt_matsuokaAntideriv (n : ℕ) (x : ℝ) :
    HasDerivAt (matsuokaAntideriv n)
      (Real.cos x ^ (2 * (n + 1)) -
        ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (x ^ 2 * Real.cos x ^ (2 * n)) +
        2 * ((n : ℝ) + 1) ^ 2 * (x ^ 2 * Real.cos x ^ (2 * (n + 1)))) x := by
  unfold matsuokaAntideriv
  have h1 : HasDerivAt (fun t : ℝ => t * Real.cos t ^ (2 * (n + 1)))
      (1 * Real.cos x ^ (2 * (n + 1)) +
        x * (((2 * (n + 1) : ℕ) : ℝ) * Real.cos x ^ (2 * n + 1) * (-Real.sin x))) x := by
    have hpow : HasDerivAt (fun t : ℝ => Real.cos t ^ (2 * (n + 1)))
        (((2 * (n + 1) : ℕ) : ℝ) * Real.cos x ^ (2 * n + 1) * (-Real.sin x)) x := by
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have hp := (Real.hasDerivAt_cos x).pow (2 * (n + 1))
      rwa [hsub] at hp
    exact (hasDerivAt_id x).mul hpow
  have h2_left : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1) * t ^ 2)
      (((n : ℝ) + 1) * (((2 : ℕ) : ℝ) * x ^ 1)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul ((n : ℝ) + 1)
  have h2 := h2_left.mul (hasDerivAt_wallisAntideriv n x)
  have hsum := h1.add h2
  convert hsum using 1
  unfold wallisAntideriv
  push_cast
  ring

/-- **Matsuoka's Combined Integral Relation (`I_{n+1} - (n+1)(2n+1) J_n + 2(n+1)^2 J_{n+1} = 0`):**
Obtained in a single 1D FTC step from `matsuokaAntideriv n`. -/
theorem matsuoka_combined_integral_identity (n : ℕ) :
    cosInt (n + 1) -
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * xSqCosInt n +
      2 * ((n : ℝ) + 1) ^ 2 * xSqCosInt (n + 1) = 0 := by
  have hint1 : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ (2 * (n + 1))) volume 0 (Real.pi / 2) :=
    intervalIntegrable_cos_pow (2 * (n + 1))
  have hint2 : IntervalIntegrable
      (fun x : ℝ => ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (x ^ 2 * Real.cos x ^ (2 * n)))
      volume 0 (Real.pi / 2) :=
    (intervalIntegrable_x_sq_mul_cos_pow (2 * n)).const_mul _
  have hint3 : IntervalIntegrable
      (fun x : ℝ => 2 * ((n : ℝ) + 1) ^ 2 * (x ^ 2 * Real.cos x ^ (2 * (n + 1))))
      volume 0 (Real.pi / 2) :=
    (intervalIntegrable_x_sq_mul_cos_pow (2 * (n + 1))).const_mul _
  have hftc :
      ∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.cos x ^ (2 * (n + 1)) -
          ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (x ^ 2 * Real.cos x ^ (2 * n)) +
          2 * ((n : ℝ) + 1) ^ 2 * (x ^ 2 * Real.cos x ^ (2 * (n + 1)))) =
      matsuokaAntideriv n (Real.pi / 2) - matsuokaAntideriv n 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_matsuokaAntideriv n x) ((hint1.sub hint2).add hint3)
  rw [matsuokaAntideriv_pi_div_two, matsuokaAntideriv_zero, sub_zero,
    intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  unfold cosInt xSqCosInt
  linarith

/-- **Matsuoka's Telescoping Step Identity:**
For every `n : ℕ`,
`1 / (n + 1) ^ 2 = 2 * (xSqCosInt n / cosInt n - xSqCosInt (n + 1) / cosInt (n + 1))`. -/
theorem matsuoka_step_identity (n : ℕ) :
    1 / ((n : ℝ) + 1) ^ 2 =
      2 * (xSqCosInt n / cosInt n - xSqCosInt (n + 1) / cosInt (n + 1)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hIn : cosInt n ≠ 0 := cosInt_ne_zero n
  have hIn1 : cosInt (n + 1) ≠ 0 := cosInt_ne_zero (n + 1)
  have hwallis := two_mul_cosInt_succ n
  have hcomb := matsuoka_combined_integral_identity n
  have hkey :
      cosInt n * cosInt (n + 1) -
        ((n : ℝ) + 1) ^ 2 *
          (2 * (xSqCosInt n * cosInt (n + 1) - xSqCosInt (n + 1) * cosInt n)) =
      cosInt n *
          (cosInt (n + 1) -
            ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * xSqCosInt n +
            2 * ((n : ℝ) + 1) ^ 2 * xSqCosInt (n + 1)) -
        ((n : ℝ) + 1) * xSqCosInt n *
          ((2 * (n : ℝ) + 2) * cosInt (n + 1) - (2 * (n : ℝ) + 1) * cosInt n) := by
    ring
  have hw0 : (2 * (n : ℝ) + 2) * cosInt (n + 1) - (2 * (n : ℝ) + 1) * cosInt n = 0 :=
    sub_eq_zero.mpr hwallis
  have hzero :
      cosInt n * cosInt (n + 1) -
        ((n : ℝ) + 1) ^ 2 *
          (2 * (xSqCosInt n * cosInt (n + 1) - xSqCosInt (n + 1) * cosInt n)) = 0 := by
    rw [hkey, hcomb, hw0]
    ring
  field_simp [hn1, hIn, hIn1]
  linarith

/-- **Matsuoka's Exact Finite-Truncation Formula for Basel Partial Sums:**
For every `N : ℕ`,
`∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 - 2 * (xSqCosInt N / cosInt N)`. -/
theorem matsuoka_partial_sum_identity (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 =
      Real.pi ^ 2 / 6 - 2 * (xSqCosInt N / cosInt N) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, two_mul_xSqCosInt_zero_div_cosInt_zero, sub_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, matsuoka_step_identity N]
    ring

/-- Remainder form of Matsuoka's finite-truncation identity:
`Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 = 2 * (xSqCosInt N / cosInt N)`. -/
theorem matsuoka_remainder_eq (N : ℕ) :
    Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 =
      2 * (xSqCosInt N / cosInt N) := by
  linarith [matsuoka_partial_sum_identity N]

/-! ## Section 3: Jordan Squeeze, Effective Basel Truncation Bounds & `hasSum_zeta_two_matsuoka` -/

/-- Jordan's inequality on `[0, π / 2]` in multiplicative form:
`x ≤ (Real.pi / 2) * Real.sin x`. -/
theorem jordan_ineq_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x ≤ (Real.pi / 2) * Real.sin x := by
  have hmul := Real.mul_le_sin hx0 hx1
  have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hle := mul_le_mul_of_nonneg_left hmul hpi.le
  have hcancel : (Real.pi / 2) * (2 / Real.pi * x) = x := by
    field_simp [hpi_ne]
  rwa [hcancel] at hle

/-- Pointwise Jordan bound on the Matsuoka integrand on `[0, π / 2]`:
`x ^ 2 * cos^{2N}(x) ≤ (π^2 / 4) * (cos^{2N}(x) - cos^{2(N+1)}(x))`. -/
theorem x_sq_mul_cos_pow_le_jordan (N : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x ^ 2 * Real.cos x ^ (2 * N) ≤
      (Real.pi ^ 2 / 4) * (Real.cos x ^ (2 * N) - Real.cos x ^ (2 * (N + 1))) := by
  have hj := jordan_ineq_on_Icc hx0 hx1
  have hsq : x ^ 2 ≤ ((Real.pi / 2) * Real.sin x) ^ 2 :=
    pow_le_pow_left₀ hx0 hj 2
  have hsin_sq : ((Real.pi / 2) * Real.sin x) ^ 2 =
      (Real.pi ^ 2 / 4) * (1 - Real.cos x ^ 2) := by
    rw [mul_pow, Real.sin_sq]
    ring
  rw [hsin_sq] at hsq
  have hcos_nn : 0 ≤ Real.cos x ^ (2 * N) := cos_pow_two_mul_nonneg N x
  have hmul := mul_le_mul_of_nonneg_right hsq hcos_nn
  have hrhs : (Real.pi ^ 2 / 4) * (1 - Real.cos x ^ 2) * Real.cos x ^ (2 * N) =
      (Real.pi ^ 2 / 4) * (Real.cos x ^ (2 * N) - Real.cos x ^ (2 * (N + 1))) := by
    have hpow : Real.cos x ^ (2 * (N + 1)) = Real.cos x ^ (2 * N) * Real.cos x ^ 2 := by
      rw [Nat.mul_add, pow_add, mul_one]
    rw [hpow]
    ring
  rwa [hrhs] at hmul

/-- **Jordan Upper Bound on `xSqCosInt N`:**
`xSqCosInt N ≤ (Real.pi ^ 2 / 4) * (cosInt N - cosInt (N + 1))`. -/
theorem xSqCosInt_le_pi_sq_div_four_mul_sub (N : ℕ) :
    xSqCosInt N ≤ (Real.pi ^ 2 / 4) * (cosInt N - cosInt (N + 1)) := by
  have hint_lhs := intervalIntegrable_x_sq_mul_cos_pow (2 * N)
  have hint_sub : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ (2 * N) - Real.cos x ^ (2 * (N + 1)))
      volume 0 (Real.pi / 2) :=
    (intervalIntegrable_cos_pow (2 * N)).sub (intervalIntegrable_cos_pow (2 * (N + 1)))
  have hint_rhs := hint_sub.const_mul (Real.pi ^ 2 / 4)
  have hmono := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hint_lhs hint_rhs
    (fun x hx => x_sq_mul_cos_pow_le_jordan N hx.1 hx.2)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_cos_pow (2 * N))
      (intervalIntegrable_cos_pow (2 * (N + 1)))] at hmono
  exact hmono

/-- Closed-form Jordan upper bound `xSqCosInt N ≤ (Real.pi ^ 2 / 4) * cosInt N / (2 * N + 2)`. -/
theorem xSqCosInt_le_cosInt_div (N : ℕ) :
    xSqCosInt N ≤ (Real.pi ^ 2 / 4) * cosInt N / (2 * (N : ℝ) + 2) := by
  have h1 := xSqCosInt_le_pi_sq_div_four_mul_sub N
  rw [cosInt_sub_cosInt_succ, mul_div_assoc'] at h1
  exact h1

/-- Ratio upper bound `2 * (xSqCosInt N / cosInt N) ≤ Real.pi ^ 2 / (4 * (N + 1))`. -/
theorem two_mul_xSqCosInt_div_cosInt_le (N : ℕ) :
    2 * (xSqCosInt N / cosInt N) ≤ Real.pi ^ 2 / (4 * ((N : ℝ) + 1)) := by
  have hIn : 0 < cosInt N := cosInt_pos N
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle := div_le_div_of_nonneg_right (xSqCosInt_le_cosInt_div N) hIn.le
  have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
  have hrhs : 2 * ((Real.pi ^ 2 / 4) * cosInt N / (2 * (N : ℝ) + 2) / cosInt N) =
      Real.pi ^ 2 / (4 * ((N : ℝ) + 1)) := by
    have hIn_ne : cosInt N ≠ 0 := hIn.ne'
    have h2N : (2 * (N : ℝ) + 2) = 2 * ((N : ℝ) + 1) := by ring
    rw [h2N]
    field_simp [hIn_ne, hN1.ne']
  rwa [hrhs] at hmul

/-- **Effective Matsuoka Remainder Enclosure for `ζ(2)`:**
For every `N : ℕ`,
`0 < Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2` and
`Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / (4 * ((N : ℝ) + 1))`. -/
theorem matsuoka_partial_sum_enclosure (N : ℕ) :
    0 < Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ∧
      Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ≤
        Real.pi ^ 2 / (4 * ((N : ℝ) + 1)) := by
  rw [matsuoka_remainder_eq N]
  refine ⟨?_, two_mul_xSqCosInt_div_cosInt_le N⟩
  have hJ : 0 < xSqCosInt N := xSqCosInt_pos N
  have hI : 0 < cosInt N := cosInt_pos N
  positivity

/-- The Basel partial sums converge to `Real.pi ^ 2 / 6` as `N → ∞`. -/
theorem tendsto_sum_range_zeta_two_matsuoka :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) := by
  have hrem_tend :
      Tendsto (fun N : ℕ => Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2)
        atTop (nhds 0) := by
    have hupper : Tendsto (fun N : ℕ => Real.pi ^ 2 / (4 * ((N : ℝ) + 1))) atTop (nhds 0) := by
      have hlin : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv := tendsto_inv_atTop_zero.comp hlin
      have hmul := hinv.const_mul (Real.pi ^ 2 / 4)
      rw [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      simp only [Function.comp_apply]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hN1]
    exact squeeze_zero
      (fun N => (matsuoka_partial_sum_enclosure N).1.le)
      (fun N => (matsuoka_partial_sum_enclosure N).2)
      hupper
  have hsub := tendsto_const_nhds (x := Real.pi ^ 2 / 6).sub hrem_tend
  rw [sub_zero] at hsub
  refine hsub.congr fun N => ?_
  ring

/-- **Matsuoka's (1961) Elementary Fourier-Free Proof of Euler's Basel Formula:**
`HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6)` proved with **zero** dependency on
Mathlib's `hasSum_zeta_two`, Bernoulli polynomials, or Fourier analysis. -/
theorem hasSum_zeta_two_matsuoka :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  exact tendsto_sum_range_zeta_two_matsuoka

/-- **Fourier-Free Identification `zetaTwo = Real.pi ^ 2 / 6`:**
Replaces `BeukersZetaTwoIrrationality.zetaTwo_eq_pi_sq_div_six` with a 100% `C2`-clean proof via
`hasSum_zeta_two_matsuoka`. -/
theorem zetaTwo_eq_pi_sq_div_six_matsuoka :
    zetaTwo = Real.pi ^ 2 / 6 :=
  hasSum_zeta_two_matsuoka.tsum_eq

/-! ## Section 4: `C1`+`C2`+`C3`-Clean `π²`, `π`, Effective Measures & O2 Infinite-Family Corollaries -/

/-- **100% `C1`+`C2`+`C3`-Clean Proof of `Irrational (Real.pi ^ 2)`:**
Combines Beukers's shifted-Legendre double-integral proof `beukers_irrational_zeta_two` with
Matsuoka's elementary 1D calculus identity `zetaTwo_eq_pi_sq_div_six_matsuoka`, using **zero**
`irrational_pi`, **zero** `Lindemann`, **zero** `hasSum_zeta_two`, and **zero** `WeakPNT`. -/
theorem matsuoka_beukers_irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  have h : Irrational (Real.pi ^ 2 / 6) := by
    rw [← zetaTwo_eq_pi_sq_div_six_matsuoka]
    exact beukers_irrational_zeta_two
  have hmul : Irrational ((6 : ℚ) * (Real.pi ^ 2 / 6)) := h.ratCast_mul (by norm_num)
  have heq : ((6 : ℚ) : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 := by
    push_cast
    ring
  rwa [heq] at hmul

/-- **100% `C1`+`C2`+`C3`-Clean Proof of `Irrational Real.pi`:**
Immediate corollary of `matsuoka_beukers_irrational_pi_sq` with zero dependency on
`irrational_pi`, `Lindemann`, `hasSum_zeta_two`, or `WeakPNT`. -/
theorem matsuoka_beukers_irrational_pi : Irrational Real.pi := by
  rintro ⟨q, hq⟩
  refine matsuoka_beukers_irrational_pi_sq ⟨q ^ 2, ?_⟩
  push_cast
  rw [hq]

/-- **`hasSum_zeta_two`-Free, PNT-Free Effective Irrationality Measure for `Real.pi ^ 2`:**
For every `ε > 0`, `μ(π²) ≤ 1 + beukersSigma / beukersTau + ε`. -/
theorem matsuoka_pi_sq_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε)) →
        (b : ℝ) ≤ B := by
  have hε2 : 0 < ε / 2 := by linarith
  have hμ : 0 < 1 + beukersSigma / beukersTau + ε / 2 := by
    have : 0 < beukersSigma / beukersTau := div_pos beukersSigma_pos beukersTau_pos
    linarith
  have hdiv : ∃ B₀ : ℝ, ∀ (A : ℤ) (Q : ℕ), 0 < Q →
      |Real.pi ^ 2 / (6 : ℝ) - (A : ℝ) / (Q : ℝ)| <
        (Q : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε / 2)) →
        (Q : ℝ) ≤ B₀ := by
    obtain ⟨B₀, hB₀⟩ := beukers_zeta_two_irrationality_measure_le (ε / 2) hε2
    refine ⟨B₀, fun A Q hQ hlt => hB₀ A Q hQ ?_⟩
    rwa [zetaTwo_eq_pi_sq_div_six_matsuoka]
  obtain ⟨B, hB⟩ := irrationality_measure_of_div_nat (Real.pi ^ 2)
    (1 + beukersSigma / beukersTau + ε / 2) 6 (by decide) hμ hdiv (ε / 2) hε2
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersSigma / beukersTau + ε / 2 + ε / 2) =
      -(1 + beukersSigma / beukersTau + ε) := by ring
  rwa [heq]

/-- **`hasSum_zeta_two`-Free Numerical Measure Bound `μ(π²) ≤ 217 / 10 = 21.7`.** -/
theorem matsuoka_pi_sq_irrationality_measure_lt_217_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((217 : ℝ) / 10)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (217 : ℝ) / 10 - (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_zeta_two_exponent_lt_217_div_10]
  obtain ⟨B, hB⟩ := matsuoka_pi_sq_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersSigma / beukersTau + ε) = -((217 : ℝ) / 10) := by
    simp only [ε]; ring
  rwa [heq]

/-- **`hasSum_zeta_two`-Free Numerical Measure Bound `μ(π²) ≤ 22`.** -/
theorem matsuoka_pi_sq_irrationality_measure_lt_22 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(22 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (22 : ℝ) - (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_zeta_two_exponent_lt_22]
  obtain ⟨B, hB⟩ := matsuoka_pi_sq_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersSigma / beukersTau + ε) = -(22 : ℝ) := by
    simp only [ε]; ring
  rwa [heq]

/-- **`hasSum_zeta_two`-Free, PNT-Free Effective Irrationality Measure for `Real.pi`:**
For every `ε > 0`, `μ(π) ≤ 2 * (1 + beukersSigma / beukersTau) + ε`. -/
theorem matsuoka_pi_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(2 * (1 + beukersSigma / beukersTau) + ε)) →
        (b : ℝ) ≤ B := by
  have hμ₀ : 0 < 1 + beukersSigma / beukersTau := by
    have : 0 < beukersSigma / beukersTau := div_pos beukersSigma_pos beukersTau_pos
    linarith
  exact irrationality_measure_of_sq_measure_le Real.pi (1 + beukersSigma / beukersTau)
    Real.pi_pos hμ₀ matsuoka_pi_sq_irrationality_measure_le ε hε

/-- **`hasSum_zeta_two`-Free Numerical Measure Bound `μ(π) ≤ 434 / 10 = 43.4`.** -/
theorem matsuoka_pi_irrationality_measure_lt_434_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((434 : ℝ) / 10)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (434 : ℝ) / 10 - 2 * (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_pi_exponent_lt_434_div_10]
  obtain ⟨B, hB⟩ := matsuoka_pi_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(2 * (1 + beukersSigma / beukersTau) + ε) = -((434 : ℝ) / 10) := by
    simp only [ε]; ring
  rwa [heq]

/-- **`hasSum_zeta_two`-Free Numerical Measure Bound `μ(π) ≤ 44`.** -/
theorem matsuoka_pi_irrationality_measure_lt_44 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(44 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (44 : ℝ) - 2 * (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_pi_exponent_lt_434_div_10]
  obtain ⟨B, hB⟩ := matsuoka_pi_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(2 * (1 + beukersSigma / beukersTau) + ε) = -(44 : ℝ) := by
    simp only [ε]; ring
  rwa [heq]

/-- **`¬ LiouvilleWith (217 / 10) (Real.pi ^ 2)` (`100%` `C1`+`C2`+`C3`-clean).** -/
theorem matsuoka_not_liouvilleWith_217_div_10_pi_sq :
    ¬ LiouvilleWith ((217 : ℝ) / 10) (Real.pi ^ 2) :=
  not_liouvilleWith_of_measure_le beukers_zeta_two_exponent_lt_217_div_10
    matsuoka_pi_sq_irrationality_measure_le

/-- **`¬ LiouvilleWith 22 (Real.pi ^ 2)` (`100%` `C1`+`C2`+`C3`-clean).** -/
theorem matsuoka_not_liouvilleWith_22_pi_sq :
    ¬ LiouvilleWith (22 : ℝ) (Real.pi ^ 2) :=
  not_liouvilleWith_of_measure_bound (q := (217 : ℝ) / 10) (by norm_num)
    matsuoka_pi_sq_irrationality_measure_lt_217_div_10

/-- **`¬ Liouville (Real.pi ^ 2)` (`100%` `C1`+`C2`+`C3`-clean).** -/
theorem matsuoka_not_liouville_pi_sq : ¬ Liouville (Real.pi ^ 2) :=
  not_liouville_of_not_liouvilleWith matsuoka_not_liouvilleWith_22_pi_sq

/-- **`¬ LiouvilleWith (434 / 10) Real.pi` (`100%` `C1`+`C2`+`C3`-clean).** -/
theorem matsuoka_not_liouvilleWith_434_div_10_pi :
    ¬ LiouvilleWith ((434 : ℝ) / 10) Real.pi :=
  not_liouvilleWith_of_measure_le beukers_pi_exponent_lt_434_div_10
    matsuoka_pi_irrationality_measure_le

/-- **`¬ LiouvilleWith 44 Real.pi` (`100%` `C1`+`C2`+`C3`-clean).** -/
theorem matsuoka_not_liouvilleWith_44_pi :
    ¬ LiouvilleWith (44 : ℝ) Real.pi :=
  not_liouvilleWith_of_measure_bound (q := (434 : ℝ) / 10) (by norm_num)
    matsuoka_pi_irrationality_measure_lt_434_div_10

/-- **`¬ Liouville Real.pi` (`100%` `C1`+`C2`+`C3`-clean).** -/
theorem matsuoka_not_liouville_pi : ¬ Liouville Real.pi :=
  not_liouville_of_not_liouvilleWith matsuoka_not_liouvilleWith_44_pi

/-! ## Section 5: O2 Uniform Infinite Family `Irrational (π * √q)` & O3 Necessity Witnesses -/

/-- **O2 Uniform Infinite Family (`∀ q : ℚ, 0 < q → Irrational (π * √q)`):**
For every positive rational `q : ℚ`, `Real.pi * Real.sqrt (q : ℝ)` is irrational, proved directly
from `matsuoka_beukers_irrational_pi_sq` without `irrational_pi`, `Lindemann`, `hasSum_zeta_two`,
or `WeakPNT`. Note that this is a genuinely quadratic consequence of `Irrational (π²)` that cannot
be deduced from `Irrational π` alone (e.g. at `q = 2`, `π * √2 ∉ ℚ` is equivalent to `π² ≠ r²/2`). -/
theorem irrational_pi_mul_sqrt_pos_rat (q : ℚ) (hq : 0 < q) :
    Irrational (Real.pi * Real.sqrt (q : ℝ)) := by
  rintro ⟨r, hr⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  refine matsuoka_beukers_irrational_pi_sq ⟨r ^ 2 / q, ?_⟩
  push_cast
  have hsq : (r : ℝ) ^ 2 = Real.pi ^ 2 * (q : ℝ) := by
    rw [hr, mul_pow, Real.sq_sqrt hqR.le]
  rw [hsq, mul_div_cancel_right₀ _ hqR.ne']

/-- Natural-parameter specialization of the O2 family:
`∀ n : ℕ, 0 < n → Irrational (Real.pi * Real.sqrt (n : ℝ))`. -/
theorem irrational_pi_mul_sqrt_pos_nat (n : ℕ) (hn : 0 < n) :
    Irrational (Real.pi * Real.sqrt (n : ℝ)) := by
  have h := irrational_pi_mul_sqrt_pos_rat (n : ℚ) (Nat.cast_pos.mpr hn)
  simpa using h

/-- **O2 Floor-Free Unboundedness Witness for the Family `q ↦ Real.pi * Real.sqrt q`:**
The irrational family `{Real.pi * Real.sqrt (q : ℝ) | q : ℚ, 0 < q}` takes arbitrarily large
real values (`∀ M : ℝ, ∃ q : ℚ, 0 < q ∧ M < Real.pi * Real.sqrt (q : ℝ)`). -/
theorem pi_mul_sqrt_pos_rat_unbounded (M : ℝ) :
    ∃ q : ℚ, 0 < q ∧ M < Real.pi * Real.sqrt (q : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 + 1)
  refine ⟨((N : ℚ) + 1) ^ 2, by positivity, ?_⟩
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hcast : ((((N : ℚ) + 1) ^ 2 : ℚ) : ℝ) = ((N : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  rw [hcast, Real.sqrt_sq hN1_nn]
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hM_le : M ≤ max M 0 := le_max_left M 0
  nlinarith

/-- **O3 Hypothesis-Necessity Witness at `q = 0` (`0 < q` Cannot Be Relaxed to `0 ≤ q`):**
At `q = 0`, `Real.pi * Real.sqrt (0 : ℝ) = 0 ∈ ℚ`, which is rational (not irrational). -/
theorem O3_pi_mul_sqrt_zero_not_irrational :
    ¬ Irrational (Real.pi * Real.sqrt ((0 : ℚ) : ℝ)) := by
  intro hirr
  refine hirr ⟨0, ?_⟩
  simp

/-- **O3 Nonpositive-Parameter Witness (`q ≤ 0` Fails):**
For every `q : ℚ` with `q ≤ 0`, `Real.pi * Real.sqrt (q : ℝ) = 0` is rational, confirming that
`0 < q` is necessary and sufficient among all `q : ℚ`. -/
theorem O3_pi_mul_sqrt_nonpos_rat_not_irrational (q : ℚ) (hq : q ≤ 0) :
    ¬ Irrational (Real.pi * Real.sqrt (q : ℝ)) := by
  intro hirr
  have hqR : (q : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hq
  refine hirr ⟨0, ?_⟩
  rw [Real.sqrt_eq_zero_of_nonpos hqR, mul_zero, Rat.cast_zero]

/-- **O3 Complete Characterization of `Irrational (Real.pi * Real.sqrt (q : ℝ))` for `q : ℚ`:**
`Irrational (Real.pi * Real.sqrt (q : ℝ)) ↔ 0 < q`. -/
theorem irrational_pi_mul_sqrt_rat_iff (q : ℚ) :
    Irrational (Real.pi * Real.sqrt (q : ℝ)) ↔ 0 < q := by
  constructor
  · intro hirr
    by_contra hle
    push Not at hle
    exact O3_pi_mul_sqrt_nonpos_rat_not_irrational q hle hirr
  · exact irrational_pi_mul_sqrt_pos_rat q

/-- **O3 Concrete Evaluation of `cosInt 1 = π / 4` and `xSqCosInt 1 = π^3 / 48 - π / 8`:**
Verifies Matsuoka's `N = 1` identity `1 = π^2 / 6 - 2 * (xSqCosInt 1 / cosInt 1)` explicitly. -/
theorem O3_cosInt_one_and_xSqCosInt_one :
    cosInt 1 = Real.pi / 4 ∧
      xSqCosInt 1 = Real.pi ^ 3 / 48 - Real.pi / 8 := by
  have hw := two_mul_cosInt_succ 0
  rw [cosInt_zero] at hw
  push_cast at hw
  have hI1 : cosInt 1 = Real.pi / 4 := by linarith
  have hm := matsuoka_combined_integral_identity 0
  rw [show (0 + 1 : ℕ) = 1 from rfl, hI1, xSqCosInt_zero] at hm
  norm_num at hm
  have hJ1 : xSqCosInt 1 = Real.pi ^ 3 / 48 - Real.pi / 8 := by linarith
  exact ⟨hI1, hJ1⟩

/-- **O3 Sharpness of Jordan's Inequality at Both Endpoints of `[0, π / 2]`:**
`x = (π / 2) * sin x` holds at `x = 0` and at `x = π / 2`, so no slope smaller than `π / 2` can
bound `x ≤ c * sin x` on `[0, π / 2]`. -/
theorem O3_jordan_sharp_at_endpoints :
    (0 : ℝ) = (Real.pi / 2) * Real.sin 0 ∧
      Real.pi / 2 = (Real.pi / 2) * Real.sin (Real.pi / 2) ∧
      ∀ c : ℝ, c < Real.pi / 2 →
        ¬ (∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → x ≤ c * Real.sin x) := by
  refine ⟨by simp, by simp, fun c hc hall => ?_⟩
  have hle := hall (Real.pi / 2) Real.pi_div_two_pos.le le_rfl
  rw [Real.sin_pi_div_two, mul_one] at hle
  linarith

end PiTower.MatsuokaFourierFreeBasel
