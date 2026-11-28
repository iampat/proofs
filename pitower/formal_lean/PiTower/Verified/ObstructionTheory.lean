import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.Defs
import PiTower.Verified.PiTranscendental
import PiTower.Verified.SchanuelImpliesTet4
import PiTower.Verified.ConditionalReductions
import PiTower.Verified.MinimalHypotheses

/-!
# Rung 6: Formal Impossibility & Sharpness Meta-Theorems (`PiTower.Verified.ObstructionTheory`)

Machine-checked structural obstruction and sharpness theorems explaining why naive
analytic or low-rank transcendence attacks on `tetration Real.pi 4 ∉ ℤ` fail:

1. **Ultra-Close Fourth Super-Root Decoy Barrier (Unconditional):**
   `exists_ultra_close_fourth_super_root_decoy` proves unconditionally that there exist
   `t : ℝ` and `N : ℤ` with `Real.pi < t`, `t - Real.pi < 1 / 3 ^ (3 ^ 27)`,
   `tetration t 4 = N`, and `Complex.exp (Complex.I * t) ≠ -1`.
   Hence no finite-precision numerical enclosure of `π` alone (without a defining analytic
   identity of `π`) can ever exclude `tetration Real.pi 4 ∈ ℤ`.

2. **Odd-Multiple Period Decoy Theorem & Branch-Pinning Uniqueness (Unconditional):**
   Every odd multiple `α = (2 * k + 1) * Real.pi` (`k : ℤ`) satisfies `exp (I * α) + 1 = 0`,
   yet for `k ≥ 1`, `tetration Real.pi 4 < tetration α 4`. Conversely, pairing
   `exp (I * x) + 1 = 0` with the branch pin `3 < x ∧ x < 4` uniquely forces `x = Real.pi`.

3. **Schanuel Dimension-5 Rank-Gap Sharpness Theorem:**
   For every `k ≥ 1` (in particular `k ∈ {1, 2, 3}`), the Schanuel field of `piTowerExponents k`
   has transcendence degree `≤ k + 1` (zero rank excess above the Schanuel lower bound `k + 1`).
   Under `tetration Real.pi 4 = N` (`N : ℤ`), the `k = 4` Schanuel field (5 exponents) collapses
   into `ℚ(I, π, log π, ^2 π, ^3 π)` and has transcendence degree `≤ 4 < 5`.

4. **Exponential-Matrix Vacuum Theorem (Unconditional):**
   Faithfully defines `FourExponentialsConjecture` and `SixExponentialsTheorem` and proves
   unconditionally that any `2×2` or `2×3` exponential matrix containing `exp (log π) = π`
   already satisfies `∃ i j, Transcendental ℚ (Complex.exp (x i * y j))` via
   `PiTower.transcendental_pi`, regardless of whether `tetration Real.pi 4 ∈ ℤ`.
-/

namespace PiTower

open scoped Cardinal

/-! ## Section 1: Strict Monotonicity in Base & Ultra-Close Fourth Super-Root Decoy Barrier -/

/-- Strict monotonicity of `x ↦ tetration x n` in the base on `[1, ∞)` for every `n ≥ 1`. -/
theorem tetration_strictMono_base {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    ∀ {n : ℕ}, 1 ≤ n → tetration x n < tetration y n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simpa using hxy
  | n + 2, _ => by
    have ih : tetration x (n + 1) < tetration y (n + 1) :=
      tetration_strictMono_base hx hxy (Nat.succ_pos n)
    have hxpos : 0 < x := by linarith
    have hy1 : 1 < y := lt_of_le_of_lt hx hxy
    have htetx_pos : 0 < tetration x (n + 1) := tetration_pos hxpos (n + 1)
    rw [tetration_succ, tetration_succ]
    calc x ^ (tetration x (n + 1))
        < y ^ (tetration x (n + 1)) := Real.rpow_lt_rpow hxpos.le hxy htetx_pos
      _ < y ^ (tetration y (n + 1)) := Real.rpow_lt_rpow_of_exponent_lt hy1 ih

/-- Monotonicity of `x ↦ tetration x n` in the base on `[1, ∞)` for every `n ≥ 1`. -/
theorem tetration_mono_base {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    tetration x n ≤ tetration y n := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (tetration_strictMono_base hx hlt hn).le

/-- Unconditional floor-precision fourth super-root decoy barrier:
there exist `t > π` within `1 / ⌊tetration Real.pi 4⌋₊` of `π` and an integer `N`
with `tetration t 4 = N` and `Complex.exp (Complex.I * t) ≠ -1`. -/
theorem exists_fourth_super_root_decoy_within_inv_floor :
    ∃ (t : ℝ) (N : ℤ),
      Real.pi < t ∧
      t - Real.pi < (1 : ℝ) / (Nat.floor (tetration Real.pi 4) : ℝ) ∧
      tetration t 4 = (N : ℝ) ∧
      Complex.exp (Complex.I * (t : ℂ)) ≠ -1 := by
  let N0 : ℕ := Nat.floor (tetration Real.pi 4)
  let N : ℤ := (N0 : ℤ) + 1
  have htet4_pos : 0 < tetration Real.pi 4 := tetration_pi_pos 4
  have htet4_gt3 : (3 : ℝ) < tetration Real.pi 4 := tetration_pi_gt_three (by decide)
  have hN0_ge3 : 3 ≤ N0 := Nat.le_floor (by rw [Nat.cast_ofNat]; exact htet4_gt3.le)
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by
    have : (3 : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hN0_ge3
    linarith
  have hN0_le_tet4 : (N0 : ℝ) ≤ tetration Real.pi 4 := Nat.floor_le htet4_pos.le
  have htet4_lt_N : tetration Real.pi 4 < (N : ℝ) := by
    have h1 : tetration Real.pi 4 < (N0 : ℝ) + 1 := Nat.lt_floor_add_one (tetration Real.pi 4)
    simpa [N] using h1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℝ) < tetration Real.pi 4 := one_lt_tetration_pi (by decide)
    linarith
  -- Extract the fourth super-root `t ≥ 1` with `tetration t 4 = N`.
  obtain ⟨t, ht1, ht_eq⟩ := exists_super_root_tetration (n := 4) (by decide) hN_ge1
  -- Strict monotonicity forces `π < t`.
  have hpi_lt_t : Real.pi < t := by
    by_contra hle
    push Not at hle
    have hmon := tetration_mono_base ht1 hle (n := 4) (by decide)
    linarith
  -- Show `tetration Real.pi 4 + 1 < tetration 4 4`, which forces `t < 4`.
  have htet3_gt4 : (4 : ℝ) < tetration Real.pi 3 := by
    have h1 : (((3 : ℕ) ^ 27 : ℕ) : ℝ) < tetration Real.pi 3 := three_pow_27_lt_tet3_pi
    have h2 : (4 : ℝ) < (((3 : ℕ) ^ 27 : ℕ) : ℝ) := by norm_num
    linarith
  have htet4_lt_tet4_4 : (N : ℝ) < tetration (4 : ℝ) 4 := by
    have hpi_lt_315 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have h54_lt : (5 / 4 : ℝ) < 4 / Real.pi := by
      rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
      linarith
    have h2_lt_ratio : (2 : ℝ) < (4 / Real.pi) ^ (tetration Real.pi 3) := by
      have h1 : (2 : ℝ) < (5 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
      have h2 : (5 / 4 : ℝ) ^ ((4 : ℕ) : ℝ) < (4 / Real.pi) ^ ((4 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) h54_lt (by norm_num)
      have h3 : (4 / Real.pi) ^ ((4 : ℕ) : ℝ) < (4 / Real.pi) ^ (tetration Real.pi 3) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by simpa using htet3_gt4)
      rw [Real.rpow_natCast] at h2
      linarith
    have hdiv_rpow : (4 / Real.pi) ^ (tetration Real.pi 3) =
        (4 : ℝ) ^ (tetration Real.pi 3) / tetration Real.pi 4 := by
      rw [Real.div_rpow (by norm_num) Real.pi_pos.le, tetration_succ Real.pi 3]
    rw [hdiv_rpow, lt_div_iff₀ htet4_pos] at h2_lt_ratio
    have htet3_lt : tetration Real.pi 3 < tetration (4 : ℝ) 3 :=
      tetration_strictMono_base one_lt_pi.le Real.pi_lt_four (by decide)
    have h4_tet3 : (4 : ℝ) ^ (tetration Real.pi 3) < tetration (4 : ℝ) 4 := by
      rw [tetration_succ]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htet3_lt
    have hN_le : (N : ℝ) ≤ tetration Real.pi 4 + 1 := by
      have : (N : ℝ) = (N0 : ℝ) + 1 := by simp [N]
      linarith
    have htet4_gt1 : (1 : ℝ) < tetration Real.pi 4 := one_lt_tetration_pi (by decide)
    linarith
  have ht_lt4 : t < 4 := by
    by_contra hge
    push Not at hge
    have hmon := tetration_mono_base (x := (4 : ℝ)) (y := t) (by norm_num) hge (n := 4) (by decide)
    linarith
  -- Quantitative upper bound `t - π < 1 / N0` via `log (tet4 t) - log (tet4 π)`.
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have ht_gt1 : 1 < t := lt_trans one_lt_pi hpi_lt_t
  have hlog_t_pos : 0 < Real.log t := Real.log_pos ht_gt1
  have htet3_lt_t : tetration Real.pi 3 < tetration t 3 :=
    tetration_strictMono_base one_lt_pi.le hpi_lt_t (by decide)
  have hlog_diff_low : (t - Real.pi) / 4 < Real.log t - Real.log Real.pi := by
    have hdiv : Real.log t - Real.log Real.pi = Real.log (t / Real.pi) :=
      (Real.log_div ht_pos.ne' Real.pi_pos.ne').symm
    have h1 : 1 - (t / Real.pi)⁻¹ ≤ Real.log (t / Real.pi) :=
      Real.one_sub_inv_le_log_of_pos (div_pos ht_pos Real.pi_pos)
    have h2 : 1 - (t / Real.pi)⁻¹ = (t - Real.pi) / t := by
      field_simp [ht_pos.ne', Real.pi_pos.ne']
    have h3 : (t - Real.pi) / 4 < (t - Real.pi) / t :=
      div_lt_div_of_pos_left (by linarith) ht_pos ht_lt4
    linarith
  have hlog_diff_tet :
      tetration Real.pi 3 * (Real.log t - Real.log Real.pi) <
        tetration t 3 * Real.log t - tetration Real.pi 3 * Real.log Real.pi := by
    nlinarith
  have hlog_tet4_t : Real.log (tetration t 4) = tetration t 3 * Real.log t := by
    rw [tetration_exp_log ht_pos 3, Real.log_exp]
  have hlog_tet4_pi : Real.log (tetration Real.pi 4) = tetration Real.pi 3 * Real.log Real.pi := by
    rw [tetration_exp_log Real.pi_pos 3, Real.log_exp]
  have hlog_upper :
      Real.log (tetration t 4) - Real.log (tetration Real.pi 4) ≤ 1 / (N0 : ℝ) := by
    have hN_cast : (N : ℝ) = (N0 : ℝ) + 1 := by simp [N]
    have hlog_mono : Real.log (N0 : ℝ) ≤ Real.log (tetration Real.pi 4) :=
      Real.log_le_log hN0_pos hN0_le_tet4
    have hsub_le : Real.log (tetration t 4) - Real.log (tetration Real.pi 4) ≤
        Real.log ((N0 : ℝ) + 1) - Real.log (N0 : ℝ) := by
      rw [ht_eq, hN_cast]
      linarith
    have hdiv : Real.log ((N0 : ℝ) + 1) - Real.log (N0 : ℝ) =
        Real.log (((N0 : ℝ) + 1) / (N0 : ℝ)) :=
      (Real.log_div (by linarith) hN0_pos.ne').symm
    have hlog_le : Real.log (((N0 : ℝ) + 1) / (N0 : ℝ)) ≤
        ((N0 : ℝ) + 1) / (N0 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hN0_pos)
    have hsimp : ((N0 : ℝ) + 1) / (N0 : ℝ) - 1 = 1 / (N0 : ℝ) := by
      field_simp [hN0_pos.ne']
      ring
    linarith
  have ht_sub_lt : t - Real.pi < (1 : ℝ) / (N0 : ℝ) := by
    have hstep1 : t - Real.pi < tetration Real.pi 3 * ((t - Real.pi) / 4) := by
      have hpos : 0 < (t - Real.pi) / 4 := by linarith
      nlinarith
    have hstep2 : tetration Real.pi 3 * ((t - Real.pi) / 4) <
        tetration Real.pi 3 * (Real.log t - Real.log Real.pi) :=
      mul_lt_mul_of_pos_left hlog_diff_low (tetration_pi_pos 3)
    linarith
  -- Show `Complex.exp (Complex.I * t) ≠ -1` because `0 < t - π < 1 < 2 * π`.
  have hexp_ne : Complex.exp (Complex.I * (t : ℂ)) ≠ -1 := by
    intro hEq
    have hexp_diff : Complex.exp (Complex.I * ((t - Real.pi : ℝ) : ℂ)) = 1 := by
      have hrew : Complex.I * ((t - Real.pi : ℝ) : ℂ) =
          Complex.I * (t : ℂ) - Complex.I * (Real.pi : ℂ) := by
        push_cast
        ring
      rw [hrew, Complex.exp_sub, hEq, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_diff
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero, mul_zero, one_mul, mul_one, sub_zero] at him
    have hdiff_eq : t - Real.pi = (k : ℝ) * (2 * Real.pi) := by linarith
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk_pos_R
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hdiff_ge : 2 * Real.pi ≤ t - Real.pi := by nlinarith [Real.pi_pos]
    linarith [Real.pi_gt_three]
  exact ⟨t, N, hpi_lt_t, ht_sub_lt, ht_eq, hexp_ne⟩

/-- Unconditional ultra-close fourth super-root decoy barrier:
there exists a real number `t > π` within `1 / 3 ^ (3 ^ 27)` of `π` whose fourth tetration
is an exact integer `N`, yet `exp (I * t) ≠ -1`. -/
theorem exists_ultra_close_fourth_super_root_decoy :
    ∃ (t : ℝ) (N : ℤ),
      Real.pi < t ∧
      t - Real.pi < (1 : ℝ) / ((3 : ℝ) ^ ((3 : ℕ) ^ 27)) ∧
      tetration t 4 = (N : ℝ) ∧
      Complex.exp (Complex.I * (t : ℂ)) ≠ -1 := by
  have h1' : (((3 : ℕ) ^ 27 : ℕ) : ℝ) < tetration Real.pi 3 := three_pow_27_lt_tet3_pi
  have h0' : 0 < (3 : ℕ) ^ 27 := pow_pos (by decide) 27
  generalize ((3 : ℕ) ^ 27) = e at h1' h0' ⊢
  obtain ⟨t, N, hpi_lt_t, ht_sub_lt, ht_eq, hexp_ne⟩ :=
    exists_fourth_super_root_decoy_within_inv_floor
  refine ⟨t, N, hpi_lt_t, ?_, ht_eq, hexp_ne⟩
  refine lt_of_lt_of_le ht_sub_lt ?_
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hbound : (3 : ℝ) ^ e < tetration Real.pi 4 := by
    calc (3 : ℝ) ^ e = (3 : ℝ) ^ (e : ℝ) := (Real.rpow_natCast 3 e).symm
      _ < Real.pi ^ (e : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) Real.pi_gt_three (Nat.cast_pos.mpr h0')
      _ < Real.pi ^ (tetration Real.pi 3) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_pi h1'
      _ = tetration Real.pi 4 := rfl
  have hpow_nat : (((3 : ℕ) ^ e : ℕ) : ℝ) = (3 : ℝ) ^ e := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hfloor_ge_nat : (3 : ℕ) ^ e ≤ Nat.floor (tetration Real.pi 4) := by
    apply Nat.le_floor
    rw [hpow_nat]
    exact hbound.le
  rw [← hpow_nat]
  exact Nat.cast_le.mpr hfloor_ge_nat

/-! ## Section 2: Odd-Multiple Period Decoy Theorem & Branch Pinning -/

/-- Every odd multiple `(2 * k + 1) * π` (`k : ℤ`) satisfies Euler's equation
`exp (I * α) + 1 = 0`. -/
theorem odd_multiple_pi_euler_eq_zero (k : ℤ) :
    Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) + 1 = 0 := by
  have harg : Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  norm_num

/-- For every integer `k ≥ 1`, the odd-multiple period decoy `(2 * k + 1) * π`
strictly exceeds `π` and has strictly larger fourth tetration than `π`. -/
theorem odd_multiple_pi_tet4_gt (k : ℤ) (hk : 1 ≤ k) :
    tetration Real.pi 4 < tetration ((2 * (k : ℝ) + 1) * Real.pi) 4 := by
  have hk_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgt : Real.pi < (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
  exact tetration_strictMono_base one_lt_pi.le hgt (by decide)

/-- Combined Odd-Multiple Period Decoy Theorem: for every `k ≥ 1`, `α = (2 * k + 1) * π`
satisfies `exp (I * α) + 1 = 0` while `tetration α 4 > tetration π 4`, formally proving why
Euler's identity without branch pinning (`3 < x < 4`) does not isolate `π`. -/
theorem odd_multiple_period_decoy (k : ℤ) (hk : 1 ≤ k) :
    let α : ℝ := (2 * (k : ℝ) + 1) * Real.pi
    Complex.exp (Complex.I * (α : ℂ)) + 1 = 0 ∧ tetration Real.pi 4 < tetration α 4 :=
  ⟨odd_multiple_pi_euler_eq_zero k, odd_multiple_pi_tet4_gt k hk⟩

/-- Branch-Pinning Uniqueness: Euler's equation `exp (I * x) + 1 = 0` together with
the branch pin `3 < x ∧ x < 4` uniquely determines `x = Real.pi`. -/
theorem euler_eq_zero_and_branch_pin_eq_pi {x : ℝ} (hlo : 3 < x) (hhi : x < 4)
    (heuler : Complex.exp (Complex.I * (x : ℂ)) + 1 = 0) : x = Real.pi := by
  have hexp_x : Complex.exp (Complex.I * (x : ℂ)) = -1 := eq_neg_of_add_eq_zero_left heuler
  have hexp_diff : Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) = 1 := by
    have hrew : Complex.I * ((x - Real.pi : ℝ) : ℂ) =
        Complex.I * (x : ℂ) - Complex.I * (Real.pi : ℂ) := by
      push_cast
      ring
    rw [hrew, Complex.exp_sub, hexp_x, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_diff
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, add_zero, mul_zero, one_mul, mul_one, sub_zero] at him
  have hdiff_eq : x - Real.pi = (k : ℝ) * (2 * Real.pi) := by linarith
  have hk_zero : k = 0 := by
    by_contra hk_ne
    have habs_ge1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have habs_ge1_R : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast habs_ge1
    have habs_diff : |x - Real.pi| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have habs_eq : |x - Real.pi| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hdiff_eq, abs_mul, abs_of_pos h2pi_pos]
    nlinarith [Real.pi_gt_three]
  rw [hk_zero, Int.cast_zero, zero_mul] at hdiff_eq
  linarith

/-! ## Section 3: Schanuel Dimension-5 Rank-Gap Sharpness Theorem -/

/-- The Schanuel intermediate field generated by `piTowerExponents k` and their exponentials. -/
noncomputable def schanuelField (k : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (Set.range (piTowerExponents k) ∪ Set.range (Complex.exp ∘ piTowerExponents k))

/-- Upper bound on transcendence degree: `IntermediateField.adjoin ℚ (Set.range f)` for
`f : Fin m → ℂ` has transcendence degree at most `m`. -/
theorem trdeg_adjoin_range_le {m : ℕ} (f : Fin m → ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range f)) ≤ (m : Cardinal) := by
  let K := IntermediateField.adjoin ℚ (Set.range f)
  let fK : Fin m → K := fun i => ⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin ℚ (Set.range fK) : IntermediateField ℚ K) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : K ≤ (IntermediateField.adjoin ℚ (Set.range fK)).map K.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fK i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : K) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) K := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin ℚ (Set.range fK) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range fK)) (A := K) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin ℚ (Set.range fK)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin ℚ (Set.range fK)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle : Algebra.trdeg ℚ K ≤ #(Set.range fK) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range fK)
  exact hle.trans (by simpa using Cardinal.mk_range_le (f := fK))

/-- Zero-rank-excess upper bound: for every `k ≥ 1` (in particular `k ∈ {1, 2, 3}`),
`schanuelField k` has transcendence degree at most `k + 1`, matching the Schanuel
lower bound `k + 1` with zero rank excess. -/
theorem trdeg_schanuelField_le (k : ℕ) (hk : 1 ≤ k) :
    Algebra.trdeg ℚ (schanuelField k) ≤ ((k + 1 : ℕ) : Cardinal) := by
  have hmono : Algebra.trdeg ℚ (schanuelField k) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert Complex.I (Set.range (piTowerFamily k)))) :=
    trdeg_le_of_injective
      (IntermediateField.inclusion (schanuelField_le_adjoin_I_piTowerFamily k hk))
      (IntermediateField.inclusion_injective _)
  exact hmono.trans ((trdeg_adjoin_insert_I_le _).trans (trdeg_adjoin_range_le (piTowerFamily k)))

/-- For any `k ≥ 1` (in particular `k ∈ {1, 2, 3}`), `SchanuelAtPiTower k` on linearly independent
`piTowerExponents k` forces exact equality `Algebra.trdeg ℚ (schanuelField k) = k + 1`
(zero rank excess). -/
theorem trdeg_schanuelField_eq_of_schanuelAt {k : ℕ} (hk : 1 ≤ k)
    (hSk : SchanuelAtPiTower k) (hlin : LinearIndependent ℚ (piTowerExponents k)) :
    Algebra.trdeg ℚ (schanuelField k) = ((k + 1 : ℕ) : Cardinal) :=
  le_antisymm (trdeg_schanuelField_le k hk) (hSk hlin)

/-- Under `tetration Real.pi 4 = N` (`N : ℤ`), the 5-exponent Schanuel field `schanuelField 4`
collapses inside `ℚ(I, π, log π, ^2 π, ^3 π)`. -/
theorem schanuelField_four_le_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) :
    schanuelField 4 ≤
      IntermediateField.adjoin ℚ
        ({Complex.I, (Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
          ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)} : Set ℂ) := by
  let S : Set ℂ :=
    {Complex.I, (Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
      ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)}
  let L := IntermediateField.adjoin ℚ S
  have hI : Complex.I ∈ L := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hpi : (Real.pi : ℂ) ∈ L := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hlog : ((Real.log Real.pi : ℝ) : ℂ) ∈ L := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have htet2 : ((tetration Real.pi 2 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (by simp [S])
  have htet3 : ((tetration Real.pi 3 : ℝ) : ℂ) ∈ L :=
    IntermediateField.subset_adjoin ℚ S (by simp [S])
  rw [schanuelField, IntermediateField.adjoin_le_iff]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · fin_cases i
    · exact L.mul_mem hI hpi
    · change ((tetration Real.pi 0 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) ∈ L
      rw [tetration_zero, Complex.ofReal_one, one_mul]
      exact hlog
    · change ((tetration Real.pi 1 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) ∈ L
      rw [tetration_one]
      exact L.mul_mem hpi hlog
    · change ((tetration Real.pi 2 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) ∈ L
      exact L.mul_mem htet2 hlog
    · change ((tetration Real.pi 3 : ℝ) : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) ∈ L
      exact L.mul_mem htet3 hlog
  · simp only [Function.comp_apply]
    fin_cases i
    · change Complex.exp (piSchanuelExponents 4 ⟨0, by decide⟩) ∈ L
      rw [exp_piSchanuelExponents_zero]
      exact L.neg_mem L.one_mem
    · change Complex.exp (piSchanuelExponents 4 ⟨1, by decide⟩) ∈ L
      rw [exp_piSchanuelExponents_succ 4 0 (by decide), tetration_one]
      exact hpi
    · change Complex.exp (piSchanuelExponents 4 ⟨2, by decide⟩) ∈ L
      rw [exp_piSchanuelExponents_succ 4 1 (by decide)]
      exact htet2
    · change Complex.exp (piSchanuelExponents 4 ⟨3, by decide⟩) ∈ L
      rw [exp_piSchanuelExponents_succ 4 2 (by decide)]
      exact htet3
    · change Complex.exp (piSchanuelExponents 4 ⟨4, by decide⟩) ∈ L
      rw [exp_piSchanuelExponents_succ 4 3 (by decide), hN]
      have hN_cast : ((N : ℝ) : ℂ) = algebraMap ℚ ℂ (N : ℚ) := by simp
      rw [hN_cast]
      exact L.algebraMap_mem (N : ℚ)

/-- Schanuel Dimension-5 Rank-Gap Sharpness Theorem:
under `tetration Real.pi 4 = N` (`N : ℤ`), the 5-exponent Schanuel field `schanuelField 4`
satisfies `Algebra.trdeg ℚ (schanuelField 4) ≤ 4` and strictly `< 5` (rank deficit `-1`),
whereas for `k ∈ {1, 2, 3}`, `trdeg ≤ k + 1` matches the Schanuel lower bound `k + 1`. -/
theorem schanuel_dim5_rank_gap_of_tet4_int {N : ℤ} (hN : tetration Real.pi 4 = (N : ℝ)) :
    Algebra.trdeg ℚ (schanuelField 4) ≤ ((4 : ℕ) : Cardinal) ∧
      Algebra.trdeg ℚ (schanuelField 4) < ((5 : ℕ) : Cardinal) := by
  let S : Set ℂ :=
    {Complex.I, (Real.pi : ℂ), ((Real.log Real.pi : ℝ) : ℂ),
      ((tetration Real.pi 2 : ℝ) : ℂ), ((tetration Real.pi 3 : ℝ) : ℂ)}
  have hS_eq : S = insert Complex.I (Set.range (piTowerFamily 3)) := by
    ext z
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · left; rfl
      · right; exact ⟨⟨1, by decide⟩, by simp [piTowerFamily]⟩
      · right; exact ⟨⟨0, by decide⟩, rfl⟩
      · right; exact ⟨⟨2, by decide⟩, rfl⟩
      · right; exact ⟨⟨3, by decide⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · left; rfl
      · fin_cases i
        · right; right; left; rfl
        · right; left; simp [piTowerFamily]
        · right; right; right; left; rfl
        · right; right; right; right; rfl
  have hsub : schanuelField 4 ≤
      IntermediateField.adjoin ℚ (insert Complex.I (Set.range (piTowerFamily 3))) := by
    rw [← hS_eq]
    exact schanuelField_four_le_of_tet4_int hN
  have hmono : Algebra.trdeg ℚ (schanuelField 4) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert Complex.I (Set.range (piTowerFamily 3)))) :=
    trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective _)
  have hle4 : Algebra.trdeg ℚ (schanuelField 4) ≤ ((4 : ℕ) : Cardinal) :=
    hmono.trans ((trdeg_adjoin_insert_I_le _).trans (trdeg_adjoin_range_le (piTowerFamily 3)))
  have hlt5 : Algebra.trdeg ℚ (schanuelField 4) < ((5 : ℕ) : Cardinal) :=
    lt_of_le_of_lt hle4 (by exact_mod_cast (show 4 < 5 by decide))
  exact ⟨hle4, hlt5⟩

/-! ## Section 4: Exponential-Matrix Vacuum Theorem -/

/-- The Four Exponentials Conjecture: for any two `ℚ`-linearly independent pairs
`x : Fin 2 → ℂ` and `y : Fin 2 → ℂ`, at least one of the four exponentials
`Complex.exp (x i * y j)` is transcendental over `ℚ`. -/
def FourExponentialsConjecture : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ x →
    LinearIndependent ℚ y →
    ∃ (i : Fin 2) (j : Fin 2), Transcendental ℚ (Complex.exp (x i * y j))

/-- The Six Exponentials Theorem: for any `ℚ`-linearly independent `x : Fin 2 → ℂ`
and `y : Fin 3 → ℂ`, at least one of the six exponentials `Complex.exp (x i * y j)`
is transcendental over `ℚ`. -/
def SixExponentialsTheorem : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ),
    LinearIndependent ℚ x →
    LinearIndependent ℚ y →
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j))

/-- The Four Exponentials Conjecture implies the Six Exponentials Theorem. -/
theorem fourExponentials_implies_sixExponentials (h4 : FourExponentialsConjecture) :
    SixExponentialsTheorem := by
  intro x y hx hy
  let ι : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hι_inj : Function.Injective ι := fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
  have hy2 : LinearIndependent ℚ (y ∘ ι) := hy.comp ι hι_inj
  obtain ⟨i, j, htrans⟩ := h4 x (y ∘ ι) hx hy2
  exact ⟨i, ι j, htrans⟩

/-- Unconditional transcendence of `(Real.pi : ℂ)` over `ℚ`. -/
theorem transcendental_pi_C : Transcendental ℚ (Real.pi : ℂ) := by
  intro halg
  apply transcendental_pi
  rcases halg with ⟨p, hp, hpeval⟩
  refine ⟨p, hp, ?_⟩
  have hcomp : Polynomial.aeval (Real.pi : ℂ) p = ((Polynomial.aeval Real.pi p : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) Real.pi p)
  rw [hcomp] at hpeval
  exact Complex.ofReal_eq_zero.mp hpeval

/-- Unconditional transcendence of `Complex.exp (Real.log Real.pi) = π` over `ℚ`. -/
theorem transcendental_exp_log_pi_C :
    Transcendental ℚ (Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos]
  exact transcendental_pi_C

/-- General Exponential-Matrix Vacuum Theorem (Unconditional):
for ANY exponential matrix `(Complex.exp (x i * y j))` containing an entry equal to
`Complex.exp (Real.log Real.pi)`, the existential conclusion
`∃ i j, Transcendental ℚ (Complex.exp (x i * y j))` holds unconditionally via
`PiTower.transcendental_pi`, without constraining `tetration Real.pi 4`. -/
theorem exp_matrix_vacuum_of_entry_eq_exp_log_pi {ι κ : Type*} (x : ι → ℂ) (y : κ → ℂ)
    (hmem : ∃ (i : ι) (j : κ), Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) :
    ∃ (i : ι) (j : κ), Transcendental ℚ (Complex.exp (x i * y j)) := by
  rcases hmem with ⟨i, j, hij⟩
  refine ⟨i, j, ?_⟩
  rw [hij]
  exact transcendental_exp_log_pi_C

/-- `2×2` (Four Exponentials) Vacuum Theorem (Unconditional):
any `2×2` exponential matrix containing `Complex.exp (Real.log Real.pi)` satisfies the
Four Exponentials existential conclusion unconditionally. -/
theorem four_exponentials_vacuum_of_exp_log_pi (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (hmem : ∃ (i : Fin 2) (j : Fin 2),
      Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) :
    ∃ (i : Fin 2) (j : Fin 2), Transcendental ℚ (Complex.exp (x i * y j)) :=
  exp_matrix_vacuum_of_entry_eq_exp_log_pi x y hmem

/-- `2×3` (Six Exponentials) Vacuum Theorem (Unconditional):
any `2×3` exponential matrix containing `Complex.exp (Real.log Real.pi)` satisfies the
Six Exponentials existential conclusion unconditionally. -/
theorem six_exponentials_vacuum_of_exp_log_pi (x : Fin 2 → ℂ) (y : Fin 3 → ℂ)
    (hmem : ∃ (i : Fin 2) (j : Fin 3),
      Complex.exp (x i * y j) = Complex.exp ((Real.log Real.pi : ℝ) : ℂ)) :
    ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j)) :=
  exp_matrix_vacuum_of_entry_eq_exp_log_pi x y hmem

end PiTower
