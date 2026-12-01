import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PiTower.Verified.EffectivePiAndLogTwoMeasures

/-!
# Exact Sharp Irrationality Exponent `μ(e) = 2` and Explicit `c / (q² log (q + 2))` Lower Bound

Round 8 Wave 13 (`W13-B2`, Approach 3) in `PiTower.Staging.W13B2SharpEMeasure`.

Proves:
1. `sharp_exp_one_rat_approx_log_explicit` and `sharp_exp_one_rat_approx_log`:
   for all `p : ℤ` and `q : ℕ` with `2 ≤ q`,
   `(1 / 240 : ℝ) / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |Real.exp 1 - (p : ℝ) / (q : ℝ)|`.
2. `not_liouvilleWith_exp_one_of_two_lt` and `not_liouville_exp_one`:
   for every `μ : ℝ` with `2 < μ`, `¬ LiouvilleWith μ (Real.exp 1)`, and `¬ Liouville (Real.exp 1)`.
3. O3 controls:
   - `o3_liouvilleWith_two_holds_for_exp_one` and `exp_one_sharp_irrationality_measure_two`:
     `LiouvilleWith 2 (Real.exp 1)` holds, pinning `μ(e) = 2` as exact from both sides.
   - `o3_bound_fails_for_rational`: the `c / (q² log (q + 2))` lower bound fails for `3 / 2`.
-/

namespace PiTower.Staging.W13B2SharpEMeasure

open Filter Real Set

/-! ## Section 1: Hermite-Padé 3-term recurrence and determinant identity -/

/-- Denominator coefficients `A n` of the Hermite-Padé linear form `L n = A n * exp 1 - B n`. -/
def A : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | n + 2 => -2 * (2 * (n : ℤ) + 3) * A (n + 1) + A n

/-- Numerator coefficients `B n` of the Hermite-Padé linear form `L n = A n * exp 1 - B n`. -/
def B : ℕ → ℤ
  | 0 => 1
  | 1 => -3
  | n + 2 => -2 * (2 * (n : ℤ) + 3) * B (n + 1) + B n

@[simp] lemma A_zero : A 0 = 1 := rfl
@[simp] lemma A_one : A 1 = -1 := rfl
lemma A_add_two (n : ℕ) : A (n + 2) = -2 * (2 * (n : ℤ) + 3) * A (n + 1) + A n := rfl

@[simp] lemma B_zero : B 0 = 1 := rfl
@[simp] lemma B_one : B 1 = -3 := rfl
lemma B_add_two (n : ℕ) : B (n + 2) = -2 * (2 * (n : ℤ) + 3) * B (n + 1) + B n := rfl

/-- Exact determinant identity `A n * B (n + 1) - A (n + 1) * B n = (-1) ^ (n + 1) * 2`. -/
theorem det_A_B (n : ℕ) : A n * B (n + 1) - A (n + 1) * B n = (-1 : ℤ) ^ (n + 1) * 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [A_add_two n, B_add_two n]
    calc
      A (n + 1) * (-2 * (2 * (n : ℤ) + 3) * B (n + 1) + B n) -
          (-2 * (2 * (n : ℤ) + 3) * A (n + 1) + A n) * B (n + 1)
          = -(A n * B (n + 1) - A (n + 1) * B n) := by ring
      _ = -((-1 : ℤ) ^ (n + 1) * 2) := by rw [ih]
      _ = (-1 : ℤ) ^ (n + 2) * 2 := by rw [pow_succ]; ring

/-- Sign-rectified positive denominator sequence `aAbs n = (-1) ^ n * A n`. -/
def aAbs (n : ℕ) : ℤ := (-1 : ℤ) ^ n * A n

@[simp] lemma aAbs_zero : aAbs 0 = 1 := by simp [aAbs]
@[simp] lemma aAbs_one : aAbs 1 = 1 := by simp [aAbs]

lemma A_eq_sign_mul_aAbs (n : ℕ) : A n = (-1 : ℤ) ^ n * aAbs n := by
  unfold aAbs
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma aAbs_add_two (n : ℕ) :
    aAbs (n + 2) = 2 * (2 * (n : ℤ) + 3) * aAbs (n + 1) + aAbs n := by
  unfold aAbs
  rw [A_add_two n]
  have h1 : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by rw [pow_add]; norm_num
  have h2 : (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) := by rw [pow_succ]; ring
  rw [mul_add,
    show (-1 : ℤ) ^ (n + 2) * (-2 * (2 * (n : ℤ) + 3) * A (n + 1)) =
        2 * (2 * (n : ℤ) + 3) * ((-1 : ℤ) ^ (n + 1) * A (n + 1)) by rw [h2]; ring,
    show (-1 : ℤ) ^ (n + 2) * A n = (-1 : ℤ) ^ n * A n by rw [h1]]

lemma aAbs_pos_and_mono (n : ℕ) : 1 ≤ aAbs n ∧ aAbs n ≤ aAbs (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hpos, hmono⟩ := ih
    refine ⟨hpos.trans hmono, ?_⟩
    rw [aAbs_add_two n]
    have h1 : 1 ≤ aAbs (n + 1) := hpos.trans hmono
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    nlinarith

lemma one_le_aAbs (n : ℕ) : 1 ≤ aAbs n := (aAbs_pos_and_mono n).1
lemma aAbs_mono_step (n : ℕ) : aAbs n ≤ aAbs (n + 1) := (aAbs_pos_and_mono n).2

lemma aAbs_pos (n : ℕ) : 0 < aAbs n := lt_of_lt_of_le (by norm_num) (one_le_aAbs n)

lemma abs_A_eq_aAbs (n : ℕ) : |A n| = aAbs n := by
  rw [A_eq_sign_mul_aAbs n, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (aAbs_pos n)]

lemma abs_A_cast (n : ℕ) : |(A n : ℝ)| = (aAbs n : ℝ) := by
  have h : ((|A n| : ℤ) : ℝ) = (aAbs n : ℝ) := by exact_mod_cast abs_A_eq_aAbs n
  simpa [Int.cast_abs] using h

lemma A_ne_zero (n : ℕ) : A n ≠ 0 := by
  intro h
  have ha := abs_A_eq_aAbs n
  rw [h, abs_zero] at ha
  have hpos := aAbs_pos n
  linarith

lemma natCast_le_aAbs (n : ℕ) : (n : ℤ) ≤ aAbs n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | k
    · simp
    · rw [aAbs_add_two k]
      have hk0 : 0 ≤ aAbs k := (aAbs_pos k).le
      have hk1 : 1 ≤ aAbs (k + 1) := one_le_aAbs (k + 1)
      have hk : (k + 1 : ℤ) ≤ aAbs (k + 1) := ih
      have hkn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      push_cast at hk ⊢
      nlinarith

lemma aAbs_succ_le (n : ℕ) : aAbs (n + 1) ≤ (4 * (n : ℤ) + 3) * aAbs n := by
  rcases n with _ | k
  · simp
  · rw [aAbs_add_two k]
    have hmono : aAbs k ≤ aAbs (k + 1) := aAbs_mono_step k
    push_cast
    linarith

lemma four_pow_le_aAbs_succ (n : ℕ) : (4 : ℤ) ^ n ≤ aAbs (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [aAbs_add_two n, pow_succ]
    have hpos : 0 < aAbs n := aAbs_pos n
    have hpow : (0 : ℤ) ≤ 4 ^ n := by positivity
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    nlinarith

/-! ## Section 2: Padé integral representation and exact FTC 3-term recurrence -/

/-- Symmetric polynomial kernel `(x * (1 - x)) ^ n` on `[0, 1]`. -/
def polyKernel (n : ℕ) (x : ℝ) : ℝ := (x * (1 - x)) ^ n

lemma polyKernel_zero (x : ℝ) : polyKernel 0 x = 1 := by simp [polyKernel]
lemma polyKernel_one (x : ℝ) : polyKernel 1 x = x * (1 - x) := by simp [polyKernel]

lemma polyKernel_succ (n : ℕ) (x : ℝ) : polyKernel (n + 1) x = x * (1 - x) * polyKernel n x := by
  simp [polyKernel, pow_succ']

lemma polyKernel_at_zero (n : ℕ) (hn : 1 ≤ n) : polyKernel n 0 = 0 := by
  simp [polyKernel, zero_pow (Nat.pos_iff_ne_zero.mp hn)]

lemma polyKernel_at_one (n : ℕ) (hn : 1 ≤ n) : polyKernel n 1 = 0 := by
  simp [polyKernel, zero_pow (Nat.pos_iff_ne_zero.mp hn)]

lemma hasDerivAt_polyKernel_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (polyKernel (m + 1)) (((m : ℝ) + 1) * (1 - 2 * x) * polyKernel m x) x := by
  have hbase : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - x) + x * (0 - 1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have hpow : HasDerivAt (fun t : ℝ => (t * (1 - t)) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (x * (1 - x)) ^ (m + 1 - 1) * (1 * (1 - x) + x * (0 - 1))) x :=
    hbase.pow (m + 1)
  refine hpow.congr_deriv ?_
  unfold polyKernel
  push_cast
  ring

private lemma continuous_polyKernel_mul_exp (k : ℕ) :
    Continuous (fun x : ℝ => polyKernel k x * Real.exp x) := by
  unfold polyKernel
  continuity

private lemma intervalIntegrable_polyKernel_mul_exp (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => polyKernel k x * Real.exp x) MeasureTheory.volume 0 1 :=
  (continuous_polyKernel_mul_exp k).intervalIntegrable 0 1

/-- The Padé integral `∫_0^1 (x * (1 - x)) ^ n * exp x dx`. -/
noncomputable def padIntegral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, polyKernel n x * Real.exp x

/-- Normalized Hermite-Padé linear form `L n = padIntegral n / n!`. -/
noncomputable def L (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * padIntegral n

lemma padIntegral_zero : padIntegral 0 = Real.exp 1 - 1 := by
  unfold padIntegral
  simp_rw [polyKernel_zero, one_mul]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt Real.exp (Real.exp x) x :=
    fun x _ => Real.hasDerivAt_exp x
  have hint : IntervalIntegrable Real.exp MeasureTheory.volume 0 1 :=
    Real.continuous_exp.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.exp_zero]

lemma padIntegral_one : padIntegral 1 = -Real.exp 1 + 3 := by
  unfold padIntegral
  simp_rw [polyKernel_one]
  let F : ℝ → ℝ := fun x => (-x ^ 2 + 3 * x - 3) * Real.exp x
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (x * (1 - x) * Real.exp x) x := by
    intro x _
    have hpoly : HasDerivAt (fun t : ℝ => -t ^ 2 + 3 * t - 3)
        (-(↑(2 : ℕ) * x ^ (2 - 1) * 1) + (0 * x + 3 * 1) - 0) x :=
      (((hasDerivAt_id x).pow 2).neg.add ((hasDerivAt_const x (3 : ℝ)).mul
        (hasDerivAt_id x))).sub (hasDerivAt_const x (3 : ℝ))
    refine (hpoly.mul (Real.hasDerivAt_exp x)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x => x * (1 - x) * Real.exp x) MeasureTheory.volume 0 1 :=
    (show Continuous (fun x : ℝ => x * (1 - x) * Real.exp x) by continuity).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [F, one_pow, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), Real.exp_zero] at hftc
  linarith

/-- Explicit antiderivative certifying the 3-term integration-by-parts recurrence for `padIntegral`. -/
noncomputable def ibpPrimitive (n : ℕ) (x : ℝ) : ℝ :=
  (polyKernel (n + 2) x - ((n : ℝ) + 2) * (1 - 2 * x) * polyKernel (n + 1) x) * Real.exp x

lemma ibpPrimitive_zero (n : ℕ) : ibpPrimitive n 0 = 0 := by
  unfold ibpPrimitive
  rw [polyKernel_at_zero (n + 2) (by omega), polyKernel_at_zero (n + 1) (by omega)]
  ring

lemma ibpPrimitive_one (n : ℕ) : ibpPrimitive n 1 = 0 := by
  unfold ibpPrimitive
  rw [polyKernel_at_one (n + 2) (by omega), polyKernel_at_one (n + 1) (by omega)]
  ring

lemma hasDerivAt_ibpPrimitive (n : ℕ) (x : ℝ) :
    HasDerivAt (ibpPrimitive n)
      ((polyKernel (n + 2) x + 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * polyKernel (n + 1) x -
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * polyKernel n x) * Real.exp x) x := by
  have hk2 := hasDerivAt_polyKernel_succ (n + 1) x
  have hk1 := hasDerivAt_polyKernel_succ n x
  have hlin : HasDerivAt (fun t : ℝ => ((n : ℝ) + 2) * (1 - 2 * t))
      (0 * (1 - 2 * x) + ((n : ℝ) + 2) * (0 - (0 * x + 2 * 1))) x :=
    (hasDerivAt_const x ((n : ℝ) + 2)).mul
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)))
  have hprod := hlin.mul hk1
  have hu := hk2.sub hprod
  refine (hu.mul (Real.hasDerivAt_exp x)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [polyKernel_succ n x]
  push_cast
  ring

theorem padIntegral_add_two (n : ℕ) :
    padIntegral (n + 2) =
      -2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * padIntegral (n + 1) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * padIntegral n := by
  have hint0 := intervalIntegrable_polyKernel_mul_exp n
  have hint1 := intervalIntegrable_polyKernel_mul_exp (n + 1)
  have hint2 := intervalIntegrable_polyKernel_mul_exp (n + 2)
  have hintSum :
      IntervalIntegrable
        (fun x => (polyKernel (n + 2) x +
            2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * polyKernel (n + 1) x -
            ((n : ℝ) + 2) * ((n : ℝ) + 1) * polyKernel n x) * Real.exp x)
        MeasureTheory.volume 0 1 :=
    (show Continuous
      (fun x : ℝ => (polyKernel (n + 2) x +
          2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * polyKernel (n + 1) x -
          ((n : ℝ) + 2) * ((n : ℝ) + 1) * polyKernel n x) * Real.exp x)
      by unfold polyKernel; continuity).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_ibpPrimitive n x) hintSum
  rw [ibpPrimitive_one, ibpPrimitive_zero, sub_zero] at hftc
  have hlin :
      (∫ x in (0 : ℝ)..1,
          (polyKernel (n + 2) x + 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * polyKernel (n + 1) x -
            ((n : ℝ) + 2) * ((n : ℝ) + 1) * polyKernel n x) * Real.exp x)
        = padIntegral (n + 2) +
            2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * padIntegral (n + 1) -
            ((n : ℝ) + 2) * ((n : ℝ) + 1) * padIntegral n := by
    have hcongr :
        (∫ x in (0 : ℝ)..1,
            (polyKernel (n + 2) x + 2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) * polyKernel (n + 1) x -
              ((n : ℝ) + 2) * ((n : ℝ) + 1) * polyKernel n x) * Real.exp x)
          = ∫ x in (0 : ℝ)..1,
              (polyKernel (n + 2) x * Real.exp x +
                (2 * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3)) * (polyKernel (n + 1) x * Real.exp x)) -
                (((n : ℝ) + 2) * ((n : ℝ) + 1)) * (polyKernel n x * Real.exp x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hcongr,
      intervalIntegral.integral_sub (hint2.add (hint1.const_mul _)) (hint0.const_mul _),
      intervalIntegral.integral_add hint2 (hint1.const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  rw [hlin] at hftc
  linarith

theorem L_zero : L 0 = Real.exp 1 - 1 := by
  simp [L, padIntegral_zero]

theorem L_one : L 1 = -Real.exp 1 + 3 := by
  simp [L, padIntegral_one]

theorem L_add_two (n : ℕ) : L (n + 2) = -2 * (2 * (n : ℝ) + 3) * L (n + 1) + L n := by
  unfold L
  rw [padIntegral_add_two n]
  have hfn : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hf1 : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : (((n + 2).factorial : ℕ) : ℝ) =
      ((n : ℝ) + 2) * (((n + 1).factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [hf2, hf1]
  field_simp

/-- Exact closed form `L n = A n * exp 1 - B n` for all `n : ℕ`. -/
theorem L_eq_linear_form (n : ℕ) : L n = (A n : ℝ) * Real.exp 1 - (B n : ℝ) := by
  suffices h : L n = (A n : ℝ) * Real.exp 1 - (B n : ℝ) ∧
      L (n + 1) = (A (n + 1) : ℝ) * Real.exp 1 - (B (n + 1) : ℝ) from h.1
  induction n with
  | zero =>
    constructor
    · rw [L_zero]; simp
    · rw [L_one]; simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [L_add_two n, A_add_two n, B_add_two n, ih.1, ih.2]
    push_cast
    ring

/-! ## Section 3: Exact two-sided Wronskian sandwich `1 ≤ aAbs (n + 1) * L n ≤ 2` -/

lemma x_mul_one_sub_x_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 := by
  refine ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2), ?_⟩
  nlinarith [hx.1, hx.2]

lemma L_nonneg (n : ℕ) : 0 ≤ L n := by
  unfold L padIntegral
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
  have hx' := (x_mul_one_sub_x_mem_Icc hx).1
  exact mul_nonneg (pow_nonneg hx' n) (Real.exp_pos x).le

lemma L_succ_le (n : ℕ) : L (n + 1) ≤ L n := by
  unfold L padIntegral
  have hfac : (1 / ((n + 1).factorial : ℝ)) ≤ (1 / (n.factorial : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hint_le :
      (∫ x in (0 : ℝ)..1, polyKernel (n + 1) x * Real.exp x) ≤
        ∫ x in (0 : ℝ)..1, polyKernel n x * Real.exp x := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_polyKernel_mul_exp (n + 1))
      (intervalIntegrable_polyKernel_mul_exp n) fun x hx => ?_
    obtain ⟨h0, h1⟩ := x_mul_one_sub_x_mem_Icc hx
    rw [polyKernel_succ n x, mul_assoc]
    have hkn : 0 ≤ polyKernel n x * Real.exp x :=
      mul_nonneg (pow_nonneg h0 n) (Real.exp_pos x).le
    calc
      x * (1 - x) * (polyKernel n x * Real.exp x) ≤ 1 * (polyKernel n x * Real.exp x) :=
        mul_le_mul_of_nonneg_right h1 hkn
      _ = polyKernel n x * Real.exp x := one_mul _
  have hint0_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, polyKernel (n + 1) x * Real.exp x := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
    exact mul_nonneg (pow_nonneg (x_mul_one_sub_x_mem_Icc hx).1 (n + 1)) (Real.exp_pos x).le
  exact mul_le_mul hfac hint_le hint0_nonneg (by positivity)

/-- Exact positive Wronskian identity: `aAbs (n + 1) * L n + aAbs n * L (n + 1) = 2`. -/
theorem aAbs_L_wronskian (n : ℕ) :
    (aAbs (n + 1) : ℝ) * L n + (aAbs n : ℝ) * L (n + 1) = 2 := by
  have hdet : ((A n * B (n + 1) - A (n + 1) * B n : ℤ) : ℝ) = ((-1 : ℤ) ^ (n + 1) * 2 : ℝ) := by
    exact_mod_cast det_A_B n
  have hlin : (A n : ℝ) * L (n + 1) - (A (n + 1) : ℝ) * L n = (-1 : ℝ) ^ n * 2 := by
    rw [L_eq_linear_form n, L_eq_linear_form (n + 1)]
    have hdet' : (A n : ℝ) * (B (n + 1) : ℝ) - (A (n + 1) : ℝ) * (B n : ℝ) =
        (-1 : ℝ) ^ (n + 1) * 2 := by
      push_cast at hdet ⊢
      exact hdet
    calc
      (A n : ℝ) * ((A (n + 1) : ℝ) * Real.exp 1 - (B (n + 1) : ℝ)) -
          (A (n + 1) : ℝ) * ((A n : ℝ) * Real.exp 1 - (B n : ℝ))
          = -((A n : ℝ) * (B (n + 1) : ℝ) - (A (n + 1) : ℝ) * (B n : ℝ)) := by ring
      _ = -((-1 : ℝ) ^ (n + 1) * 2) := by rw [hdet']
      _ = (-1 : ℝ) ^ n * 2 := by rw [pow_succ]; ring
  have hmul := congrArg (fun t : ℝ => (-1 : ℝ) ^ n * t) hlin
  have ha0 : (-1 : ℝ) ^ n * (A n : ℝ) = (aAbs n : ℝ) := by
    have : ((-1 : ℤ) ^ n * A n : ℤ) = aAbs n := rfl
    exact_mod_cast this
  have ha1 : -((-1 : ℝ) ^ n * (A (n + 1) : ℝ)) = (aAbs (n + 1) : ℝ) := by
    have h1 : ((-1 : ℤ) ^ (n + 1) * A (n + 1) : ℤ) = aAbs (n + 1) := rfl
    have h1R : (-1 : ℝ) ^ (n + 1) * (A (n + 1) : ℝ) = (aAbs (n + 1) : ℝ) := by exact_mod_cast h1
    rw [pow_succ] at h1R
    linarith
  have hs : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * 2) = 2 := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hs] at hmul
  calc
    (aAbs (n + 1) : ℝ) * L n + (aAbs n : ℝ) * L (n + 1)
        = (-((-1 : ℝ) ^ n * (A (n + 1) : ℝ))) * L n + ((-1 : ℝ) ^ n * (A n : ℝ)) * L (n + 1) := by
          rw [ha0, ha1]
    _ = (-1 : ℝ) ^ n * ((A n : ℝ) * L (n + 1) - (A (n + 1) : ℝ) * L n) := by ring
    _ = 2 := hmul

theorem aAbs_succ_mul_L_le_two (n : ℕ) : (aAbs (n + 1) : ℝ) * L n ≤ 2 := by
  have h2 : 0 ≤ (aAbs n : ℝ) * L (n + 1) :=
    mul_nonneg (by exact_mod_cast (aAbs_pos n).le) (L_nonneg (n + 1))
  linarith [aAbs_L_wronskian n]

theorem one_le_aAbs_succ_mul_L (n : ℕ) : 1 ≤ (aAbs (n + 1) : ℝ) * L n := by
  have ha : (aAbs n : ℝ) ≤ (aAbs (n + 1) : ℝ) := by exact_mod_cast aAbs_mono_step n
  have ha0 : 0 ≤ (aAbs n : ℝ) := by exact_mod_cast (aAbs_pos n).le
  have hL : L (n + 1) ≤ L n := L_succ_le n
  have hL0 : 0 ≤ L (n + 1) := L_nonneg (n + 1)
  have hcomp : (aAbs n : ℝ) * L (n + 1) ≤ (aAbs (n + 1) : ℝ) * L n :=
    mul_le_mul ha hL hL0 (ha0.trans ha)
  linarith [aAbs_L_wronskian n]

theorem L_pos (n : ℕ) : 0 < L n := by
  have h1 := one_le_aAbs_succ_mul_L n
  have ha : (0 : ℝ) < (aAbs (n + 1) : ℝ) := by exact_mod_cast aAbs_pos (n + 1)
  by_contra hle
  push Not at hle
  have hmul : (aAbs (n + 1) : ℝ) * L n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
  linarith

/-! ## Section 4: Explicit effective `c / (q² * Real.log (q + 2))` lower bound -/

lemma exists_aAbs_ge_four_mul (q : ℕ) : ∃ n : ℕ, 4 * (q : ℤ) ≤ aAbs (n + 1) := by
  refine ⟨4 * q, ?_⟩
  have hlt : 4 * q < 4 ^ (4 * q) := Nat.lt_pow_self (by norm_num : 1 < 4)
  have hltZ : (4 * (q : ℤ)) < (4 : ℤ) ^ (4 * q) := by exact_mod_cast hlt
  exact hltZ.le.trans (four_pow_le_aAbs_succ (4 * q))

private lemma linear_form_case_identity (p : ℤ) (q : ℕ) (n : ℕ) :
    ((p * A n - (q : ℤ) * B n : ℤ) : ℝ) =
      (q : ℝ) * L n - (A n : ℝ) * ((q : ℝ) * Real.exp 1 - (p : ℝ)) := by
  rw [L_eq_linear_form n]
  push_cast
  ring

/-- **Explicit Effective Lower Bound for `Real.exp 1`:**
For every `p : ℤ` and `q : ℕ` with `2 ≤ q`,
`(1 / 240 : ℝ) / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |Real.exp 1 - (p : ℝ) / (q : ℝ)|`. -/
theorem sharp_exp_one_rat_approx_log_explicit (p : ℤ) (q : ℕ) (hq : 2 ≤ q) :
    (1 / 240 : ℝ) / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤
      |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
  classical
  let hex : ∃ n : ℕ, 4 * (q : ℤ) ≤ aAbs (n + 1) := exists_aAbs_ge_four_mul q
  let n : ℕ := Nat.find hex
  have hn_spec : 4 * (q : ℤ) ≤ aAbs (n + 1) := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, zero_add, aAbs_one] at hn_spec
    omega
  have hn_pred : aAbs n < 4 * (q : ℤ) := by
    have hmin := Nat.find_min hex (show n - 1 < n by omega)
    rw [not_le] at hmin
    have hsucc : n - 1 + 1 = n := by omega
    rwa [hsucc] at hmin
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by linarith
  have hlog_gt_one : 1 < Real.log ((q : ℝ) + 2) := by
    rw [Real.lt_log_iff_exp_lt hq2_pos]
    linarith [Real.exp_one_lt_three]
  have hlog_pos : 0 < Real.log ((q : ℝ) + 2) := zero_lt_one.trans hlog_gt_one
  have hn_log : 4 * (n : ℝ) + 3 < 15 * Real.log ((q : ℝ) + 2) := by
    have hpow4 : (4 : ℝ) ^ (n - 1) ≤ (aAbs n : ℝ) := by
      have h := four_pow_le_aAbs_succ (n - 1)
      have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc] at h
      exact_mod_cast h
    have ha_lt : (aAbs n : ℝ) < 4 * (q : ℝ) := by exact_mod_cast hn_pred
    have hexp_lt : Real.exp ((n - 1 : ℕ) : ℝ) < ((q : ℝ) + 2) ^ 2 := by
      have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_three.le (by norm_num)
      calc
        Real.exp ((n - 1 : ℕ) : ℝ) = (Real.exp 1) ^ (n - 1) := by
          rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (4 : ℝ) ^ (n - 1) := pow_le_pow_left₀ (Real.exp_pos 1).le he4 _
        _ ≤ (aAbs n : ℝ) := hpow4
        _ < 4 * (q : ℝ) := ha_lt
        _ ≤ ((q : ℝ) + 2) ^ 2 := by nlinarith
    have hpred_log : ((n - 1 : ℕ) : ℝ) < 2 * Real.log ((q : ℝ) + 2) := by
      have h1 : ((n - 1 : ℕ) : ℝ) < Real.log (((q : ℝ) + 2) ^ 2) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hn_cast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have h1 : n = n - 1 + 1 := by omega
      nth_rewrite 1 [h1]
      push_cast
      ring
    linarith
  have ha_posR : (0 : ℝ) < (aAbs n : ℝ) := by exact_mod_cast aAbs_pos n
  have ha_le4q : (aAbs n : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hn_pred.le
  by_cases hzero : p * A n - (q : ℤ) * B n = 0
  · have hEq : (p : ℝ) * (A n : ℝ) = (q : ℝ) * (B n : ℝ) := by
      have hZ : p * A n = (q : ℤ) * B n := sub_eq_zero.mp hzero
      exact_mod_cast hZ
    have hAR_ne : (A n : ℝ) ≠ 0 := by exact_mod_cast A_ne_zero n
    have hrat : (p : ℝ) / (q : ℝ) = (B n : ℝ) / (A n : ℝ) := by
      rw [div_eq_div_iff hqR.ne' hAR_ne]
      linarith
    have hdiff : Real.exp 1 - (p : ℝ) / (q : ℝ) = L n / (A n : ℝ) := by
      rw [hrat, L_eq_linear_form n]
      field_simp
    have habs : |Real.exp 1 - (p : ℝ) / (q : ℝ)| = L n / (aAbs n : ℝ) := by
      rw [hdiff, abs_div, abs_of_pos (L_pos n), abs_A_cast n]
    have hw := one_le_aAbs_succ_mul_L n
    have ha1_le : (aAbs (n + 1) : ℝ) ≤ (4 * (n : ℝ) + 3) * (aAbs n : ℝ) := by
      exact_mod_cast aAbs_succ_le n
    have h4n3_pos : (0 : ℝ) < 4 * (n : ℝ) + 3 := by positivity
    have h1 : 1 ≤ (4 * (n : ℝ) + 3) * (aAbs n : ℝ) * L n :=
      hw.trans (mul_le_mul_of_nonneg_right ha1_le (L_nonneg n))
    have h2 : (4 * (n : ℝ) + 3) * (aAbs n : ℝ) * L n =
        (4 * (n : ℝ) + 3) * (aAbs n : ℝ) ^ 2 * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
      rw [habs]
      field_simp
    have hprod_le : (4 * (n : ℝ) + 3) * (aAbs n : ℝ) ^ 2 ≤
        240 * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) := by
      have ha_sq : (aAbs n : ℝ) ^ 2 ≤ (4 * (q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ha_posR.le ha_le4q 2
      calc
        (4 * (n : ℝ) + 3) * (aAbs n : ℝ) ^ 2
            ≤ (15 * Real.log ((q : ℝ) + 2)) * (4 * (q : ℝ)) ^ 2 :=
              mul_le_mul hn_log.le ha_sq (by positivity) (by positivity)
        _ = 240 * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) := by ring
    have h3 : 1 ≤ 240 * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) * |Real.exp 1 - (p : ℝ) / (q : ℝ)| :=
      (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hZ1 : (1 : ℤ) ≤ |p * A n - (q : ℤ) * B n| := Int.one_le_abs hzero
    have hR1 : (1 : ℝ) ≤ |((p * A n - (q : ℤ) * B n : ℤ) : ℝ)| := by
      have h' : ((1 : ℤ) : ℝ) ≤ ((|p * A n - (q : ℤ) * B n| : ℤ) : ℝ) := Int.cast_le.mpr hZ1
      simpa [Int.cast_abs] using h'
    rw [linear_form_case_identity p q n] at hR1
    have htri : |(q : ℝ) * L n - (A n : ℝ) * ((q : ℝ) * Real.exp 1 - (p : ℝ))| ≤
        (q : ℝ) * L n + (aAbs n : ℝ) * (q : ℝ) * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
      have hsub := abs_sub ((q : ℝ) * L n) ((A n : ℝ) * ((q : ℝ) * Real.exp 1 - (p : ℝ)))
      rw [abs_of_nonneg (mul_nonneg hqR.le (L_nonneg n)), abs_mul, abs_A_cast n] at hsub
      have hqp : |(q : ℝ) * Real.exp 1 - (p : ℝ)| =
          (q : ℝ) * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
        have e : (q : ℝ) * Real.exp 1 - (p : ℝ) = (q : ℝ) * (Real.exp 1 - (p : ℝ) / (q : ℝ)) := by
          field_simp
        rw [e, abs_mul, abs_of_pos hqR]
      rw [hqp] at hsub
      linarith
    have hqL : (q : ℝ) * L n ≤ 1 / 2 := by
      have h4q : 4 * (q : ℝ) ≤ (aAbs (n + 1) : ℝ) := by exact_mod_cast hn_spec
      have hw : (aAbs (n + 1) : ℝ) * L n ≤ 2 := aAbs_succ_mul_L_le_two n
      have h4qL : 4 * ((q : ℝ) * L n) ≤ (aAbs (n + 1) : ℝ) * L n := by
        nlinarith [L_nonneg n]
      linarith
    have hdiff_ge : 1 / 2 ≤ 4 * (q : ℝ) ^ 2 * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
      have h4 : (aAbs n : ℝ) * (q : ℝ) * |Real.exp 1 - (p : ℝ) / (q : ℝ)| ≤
          4 * (q : ℝ) ^ 2 * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
        have hmul : (aAbs n : ℝ) * (q : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      linarith
    have hdenom : 8 * (q : ℝ) ^ 2 ≤ 240 * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) := by
      nlinarith
    have hfinal : 1 ≤ 240 * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by
      have h8 : 1 ≤ 8 * (q : ℝ) ^ 2 * |Real.exp 1 - (p : ℝ) / (q : ℝ)| := by linarith
      exact h8.trans (mul_le_mul_of_nonneg_right hdenom (abs_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Headline Effective Bound:** Explicit `c / (q² * log (q + 2))` rational approximation
lower bound for `Real.exp 1`. -/
theorem sharp_exp_one_rat_approx_log :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
        c / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |Real.exp 1 - (p : ℝ) / (q : ℝ)| :=
  ⟨1 / 240, by norm_num, sharp_exp_one_rat_approx_log_explicit⟩

/-! ## Section 5: Exact sharp irrationality exponent `μ(e) = 2` and O3 controls -/

lemma log_add_two_le_div_mul_rpow {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    Real.log ((q : ℝ) + 2) ≤ (4 / ε) * (q : ℝ) ^ (ε / 2) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sq : (q : ℝ) + 2 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hlog_sq : Real.log ((q : ℝ) + 2) ≤ 2 * Real.log (q : ℝ) := by
    calc
      Real.log ((q : ℝ) + 2) ≤ Real.log ((q : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hq_sq
      _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
  have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hqR _
  have hlog_rpow : (ε / 2) * Real.log (q : ℝ) ≤ (q : ℝ) ^ (ε / 2) := by
    calc
      (ε / 2) * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ (ε / 2)) := by
        rw [Real.log_rpow hqR]
      _ ≤ (q : ℝ) ^ (ε / 2) - 1 := Real.log_le_sub_one_of_pos hrpow_pos
      _ ≤ (q : ℝ) ^ (ε / 2) := by linarith
  have hlog_q : Real.log (q : ℝ) ≤ (2 / ε) * (q : ℝ) ^ (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_rpow (by positivity : 0 ≤ 2 / ε)
    have hcancel : (2 / ε) * ((ε / 2) * Real.log (q : ℝ)) = Real.log (q : ℝ) := by
      field_simp
    linarith
  calc
    Real.log ((q : ℝ) + 2) ≤ 2 * Real.log (q : ℝ) := hlog_sq
    _ ≤ 2 * ((2 / ε) * (q : ℝ) ^ (ε / 2)) := by linarith
    _ = (4 / ε) * (q : ℝ) ^ (ε / 2) := by ring

theorem exp_one_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.exp 1 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(2 + ε)) → (b : ℝ) ≤ B := by
  refine ⟨max 2 ((960 / ε) ^ (2 / ε)), ?_⟩
  intro a b hb happrox
  rcases Nat.lt_or_ge b 2 with hb1 | hb2
  · have hb_eq : b = 1 := by omega
    subst hb_eq
    exact le_max_of_le_left (by norm_num)
  · have hbR : (0 : ℝ) < (b : ℝ) := by positivity
    have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have hlow := sharp_exp_one_rat_approx_log_explicit a b hb2
    have hlt := lt_of_le_of_lt hlow happrox
    have hlog := log_add_two_le_div_mul_rpow hb2 hε
    have hlog_pos : 0 < Real.log ((b : ℝ) + 2) := Real.log_pos (by linarith)
    have hrpow2 : (b : ℝ) ^ (ε / 2) * (b : ℝ) ^ (ε / 2) = (b : ℝ) ^ ε := by
      rw [← Real.rpow_add hbR]
      congr 1
      ring
    have hsplit : (b : ℝ) ^ (-(2 + ε)) =
        1 / ((b : ℝ) ^ 2 * ((b : ℝ) ^ (ε / 2) * (b : ℝ) ^ (ε / 2))) := by
      rw [hrpow2, Real.rpow_neg hbR.le, Real.rpow_add hbR, Real.rpow_two, one_div]
    rw [hsplit] at hlt
    have hden_pos : (0 : ℝ) < (b : ℝ) ^ 2 * Real.log ((b : ℝ) + 2) := by positivity
    have hden2_pos : (0 : ℝ) < (b : ℝ) ^ 2 * ((b : ℝ) ^ (ε / 2) * (b : ℝ) ^ (ε / 2)) := by
      positivity
    have hcross : 1 / 240 * ((b : ℝ) ^ 2 * ((b : ℝ) ^ (ε / 2) * (b : ℝ) ^ (ε / 2))) <
        (b : ℝ) ^ 2 * Real.log ((b : ℝ) + 2) := by
      have h1 := (div_lt_div_iff₀ hden_pos hden2_pos).mp hlt
      linarith
    have hlog_step : (b : ℝ) ^ 2 * ((b : ℝ) ^ (ε / 2) * (b : ℝ) ^ (ε / 2)) <
        240 * (b : ℝ) ^ 2 * ((4 / ε) * (b : ℝ) ^ (ε / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (b : ℝ) ^ 2)
      linarith
    have hb_sq_eps_pos : (0 : ℝ) < (b : ℝ) ^ 2 * (b : ℝ) ^ (ε / 2) := by positivity
    have heps : (b : ℝ) ^ (ε / 2) < 960 / ε := by
      have hre : (b : ℝ) ^ 2 * (b : ℝ) ^ (ε / 2) * (b : ℝ) ^ (ε / 2) <
          (b : ℝ) ^ 2 * (b : ℝ) ^ (ε / 2) * (960 / ε) := by
        have h960 : 240 * (b : ℝ) ^ 2 * ((4 / ε) * (b : ℝ) ^ (ε / 2)) =
            (b : ℝ) ^ 2 * (b : ℝ) ^ (ε / 2) * (960 / ε) := by
          field_simp
          ring
        linarith
      exact lt_of_mul_lt_mul_left hre hb_sq_eps_pos.le
    have hpow_back : (b : ℝ) = ((b : ℝ) ^ (ε / 2)) ^ (2 / ε) := by
      rw [← Real.rpow_mul hbR.le]
      have hmul : (ε / 2) * (2 / ε) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    have hlt_B : (b : ℝ) < (960 / ε) ^ (2 / ε) := by
      rw [hpow_back]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hbR.le _) heps (by positivity)
    exact le_max_of_le_right hlt_B.le

/-- **Exact Sharp Upper Bound on `μ(e)`:** `¬ LiouvilleWith μ (Real.exp 1)` for all `μ > 2`. -/
theorem not_liouvilleWith_exp_one_of_two_lt {μ : ℝ} (hμ : 2 < μ) :
    ¬ LiouvilleWith μ (Real.exp 1) :=
  PiTower.EffectivePiAndLogTwoMeasures.not_liouvilleWith_of_measure_le hμ
    exp_one_irrationality_measure_le

/-- **Non-Liouville Corollary:** `Real.exp 1` is not a Liouville number. -/
theorem not_liouville_exp_one : ¬ Liouville (Real.exp 1) :=
  PiTower.EffectivePiAndLogTwoMeasures.not_liouville_of_not_liouvilleWith
    (not_liouvilleWith_exp_one_of_two_lt (by norm_num : (2 : ℝ) < 3))

/-- **O3 Control 1 (Sharpness Lower Side):** `LiouvilleWith 2 (Real.exp 1)` holds directly from
the Padé convergents, showing `2 < μ` is best possible. -/
theorem o3_liouvilleWith_two_holds_for_exp_one : LiouvilleWith 2 (Real.exp 1) := by
  refine ⟨3, Filter.frequently_atTop.mpr fun N => ?_⟩
  have h1 : (1 : ℤ) ≤ aAbs N := one_le_aAbs N
  have hN_le : (N : ℤ) ≤ aAbs N := natCast_le_aAbs N
  have hq_cast : ((aAbs N).toNat : ℤ) = aAbs N := Int.toNat_of_nonneg (by omega)
  have hq_ge : N ≤ (aAbs N).toNat := by omega
  have hqR : ((aAbs N).toNat : ℝ) = (aAbs N : ℝ) := by exact_mod_cast hq_cast
  have hq_pos : (0 : ℝ) < (aAbs N : ℝ) := by exact_mod_cast aAbs_pos N
  let m : ℤ := (-1 : ℤ) ^ N * B N
  have hlin : (aAbs N : ℝ) * Real.exp 1 - (m : ℝ) = (-1 : ℝ) ^ N * L N := by
    rw [L_eq_linear_form N]
    have ha : (aAbs N : ℝ) = (-1 : ℝ) ^ N * (A N : ℝ) := by
      have : aAbs N = (-1 : ℤ) ^ N * A N := rfl
      exact_mod_cast this
    have hm : (m : ℝ) = (-1 : ℝ) ^ N * (B N : ℝ) := by
      have : m = (-1 : ℤ) ^ N * B N := rfl
      exact_mod_cast this
    rw [ha, hm]
    ring
  have hne : Real.exp 1 ≠ (m : ℝ) / ((aAbs N).toNat : ℝ) := by
    rw [hqR]
    intro heq
    have hmul : (aAbs N : ℝ) * Real.exp 1 - (m : ℝ) = 0 := by
      rw [heq, mul_div_cancel₀ _ hq_pos.ne', sub_self]
    rw [hlin, mul_eq_zero] at hmul
    rcases hmul with hpow | hL0
    · exact (pow_ne_zero N (by norm_num : (-1 : ℝ) ≠ 0)) hpow
    · exact (L_pos N).ne' hL0
  refine ⟨(aAbs N).toNat, hq_ge, m, hne, ?_⟩
  have hsub : Real.exp 1 - (m : ℝ) / ((aAbs N).toNat : ℝ) =
      (-1 : ℝ) ^ N * L N / (aAbs N : ℝ) := by
    rw [hqR, ← hlin]
    field_simp
  rw [hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (L_pos N), abs_of_pos hq_pos, Real.rpow_two, hqR]
  rw [div_lt_div_iff₀ hq_pos (by positivity)]
  have hle : (aAbs N : ℝ) * L N ≤ 2 := by
    have hmono : (aAbs N : ℝ) ≤ (aAbs (N + 1) : ℝ) := by exact_mod_cast aAbs_mono_step N
    calc
      (aAbs N : ℝ) * L N ≤ (aAbs (N + 1) : ℝ) * L N :=
        mul_le_mul_of_nonneg_right hmono (L_nonneg N)
      _ ≤ 2 := aAbs_succ_mul_L_le_two N
  have hsq : L N * (aAbs N : ℝ) ^ 2 = (aAbs N : ℝ) * ((aAbs N : ℝ) * L N) := by ring
  rw [hsq]
  nlinarith

/-- **Combined Sharp Irrationality Exponent `μ(e) = 2`:**
`LiouvilleWith 2 (Real.exp 1) ∧ ∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ (Real.exp 1)`. -/
theorem exp_one_sharp_irrationality_measure_two :
    LiouvilleWith 2 (Real.exp 1) ∧ ∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ (Real.exp 1) :=
  ⟨o3_liouvilleWith_two_holds_for_exp_one, fun _ hμ => not_liouvilleWith_exp_one_of_two_lt hμ⟩

/-- **O3 Control 2 (True Negative):** The `c / (q² log (q + 2))` lower bound fails for the
rational number `3 / 2`, witnessed at `p = 3, q = 2`. -/
theorem o3_bound_fails_for_rational :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
        c / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |(3 / 2 : ℝ) - (p : ℝ) / (q : ℝ)|) := by
  rintro ⟨c, hc, hbound⟩
  have h2 := hbound 3 2 (by decide)
  have hzero : |(3 / 2 : ℝ) - ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)| = 0 := by norm_num
  rw [hzero] at h2
  have hlog : (0 : ℝ) < Real.log (((2 : ℕ) : ℝ) + 2) := Real.log_pos (by norm_num)
  have hpos : 0 < c / (((2 : ℕ) : ℝ) ^ 2 * Real.log (((2 : ℕ) : ℝ) + 2)) := by positivity
  linarith

end PiTower.Staging.W13B2SharpEMeasure
