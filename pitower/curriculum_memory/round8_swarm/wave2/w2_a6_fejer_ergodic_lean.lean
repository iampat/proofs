import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import PiTower.Verified.Defs
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 2: Weyl / Fejér Exponential Sums & Chebyshev Reductions (`w2_a6_fejer_ergodic_lean`)

Track A (`tet4_pi`), Niche `N6_recombination` of W1-A2 (Fourier / Jordan) and W1-A6 (Flash Equivalences).

This module formalizes clean, reusable Weyl ergodic average sums and Chebyshev cosine-power
backward reductions for `¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ)` in Lean 4:

1. **Weyl Average Definition:**
   `weylAvg (x : ℝ) (K : ℕ) : ℂ := ((K : ℂ)⁻¹) * ∑ k ∈ Finset.range K, Complex.exp (2 * Real.pi * Complex.I * (k * x))`
2. **Integer Vanishing / Norm-1 Rigidity:**
   For any `N : ℤ` and `K ≥ 1`, `weylAvg (N : ℝ) K = 1` and `‖weylAvg (N : ℝ) K‖ = 1`.
3. **Backward Reduction:**
   `(∃ K ≥ 1, ‖weylAvg (^4 π) K‖ < 1) → ¬ ∃ N : ℤ, ^4 π = N`.
4. **Exact Equivalence at `K = 2`:**
   `‖weylAvg x 2‖ = |cos(π x)|`, hence `‖weylAvg x 2‖ < 1 ↔ ¬ ∃ N : ℤ, x = N`.
   This yields the bidirectional equivalence:
   `(∃ K ≥ 1, ‖weylAvg (^4 π) K‖ < 1) ↔ ¬ ∃ N : ℤ, ^4 π = N`.
5. **O3 Negative Controls:**
   `weylAvg (^4 2) K = 1` and `weylAvg (^4 (superRoot4 N)) K = 1` for any `N ≥ 2`.
6. **Cosine-Power / Fejér Kernel Reduction:**
   `∀ m ≥ 1, |cos(π * ^4 π)|^m < 1 → ¬ ∃ N : ℤ, ^4 π = N`.
-/

namespace PiTower.Staging.W2A6FejerErgodic

open scoped BigOperators Real

/-- The Weyl / ergodic average exponential sum:
`weylAvg x K = (1 / K) * ∑ k ∈ [0, K), exp(2πi k x)`. -/
noncomputable def weylAvg (x : ℝ) (K : ℕ) : ℂ :=
  ((K : ℂ)⁻¹) * ∑ k ∈ Finset.range K,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (x : ℂ)))

/-! ## Section 1: Integer Evaluation and Rigidity -/

/-- For any integer `N` and `K ≥ 1`, the Weyl average `weylAvg (N : ℝ) K` evaluates to `1`. -/
theorem weylAvg_int (N : ℤ) {K : ℕ} (hK : 1 ≤ K) :
    weylAvg (N : ℝ) K = 1 := by
  have hK_ne : (K : ℂ) ≠ 0 := by
    have : K ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr this
  unfold weylAvg
  have hsum : (∑ k ∈ Finset.range K,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * ((N : ℝ) : ℂ)))) = (K : ℂ) := by
    have hterm : ∀ k ∈ Finset.range K,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * ((N : ℝ) : ℂ))) = 1 := by
      intro k _
      rw [Complex.exp_eq_one_iff]
      refine ⟨(k : ℤ) * N, ?_⟩
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ hK_ne]

/-- The norm of `weylAvg (N : ℝ) K` is exactly `1` for any integer `N` and `K ≥ 1`. -/
theorem norm_weylAvg_int (N : ℤ) {K : ℕ} (hK : 1 ≤ K) :
    ‖weylAvg (N : ℝ) K‖ = 1 := by
  rw [weylAvg_int N hK, norm_one]

/-- If `x = (N : ℝ)` for some integer `N`, then `weylAvg x K = 1`. -/
theorem weylAvg_of_eq_int {x : ℝ} {N : ℤ} (h : x = (N : ℝ)) {K : ℕ} (hK : 1 ≤ K) :
    weylAvg x K = 1 := by
  rw [h, weylAvg_int N hK]

/-- If `x = (N : ℝ)` for some integer `N`, then `‖weylAvg x K‖ = 1`. -/
theorem norm_weylAvg_of_eq_int {x : ℝ} {N : ℤ} (h : x = (N : ℝ)) {K : ℕ} (hK : 1 ≤ K) :
    ‖weylAvg x K‖ = 1 := by
  rw [h, norm_weylAvg_int N hK]

/-! ## Section 2: General and tet4_pi Backward Reductions -/

/-- Backward reduction: if `‖weylAvg x K‖ < 1` for some `K ≥ 1`, then `x` cannot be an integer. -/
theorem not_exists_int_of_weylAvg_norm_lt_one {x : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (h : ‖weylAvg x K‖ < 1) :
    ¬ ∃ N : ℤ, x = (N : ℝ) := by
  rintro ⟨N, hN⟩
  have h1 : ‖weylAvg x K‖ = 1 := norm_weylAvg_of_eq_int hN hK
  rw [h1] at h
  exact lt_irrefl 1 h

/-- Primary backward reduction: if there exists `K ≥ 1` with `‖weylAvg (^4 π) K‖ < 1`,
then `PiTower.tetration Real.pi 4` is non-integer. -/
theorem not_exists_int_tet4_of_weylAvg_norm_lt_one :
    (∃ K : ℕ, 1 ≤ K ∧ ‖weylAvg (PiTower.tetration Real.pi 4) K‖ < 1) →
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  rintro ⟨K, hK, hlt⟩
  exact not_exists_int_of_weylAvg_norm_lt_one hK hlt

/-- Specialized backward reduction for a specific `K ≥ 1`. -/
theorem not_exists_int_tet4_of_weylAvg_norm_lt_one' {K : ℕ} (hK : 1 ≤ K)
    (h : ‖weylAvg (PiTower.tetration Real.pi 4) K‖ < 1) :
    ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  not_exists_int_of_weylAvg_norm_lt_one hK h

/-! ## Section 3: Exact Converse and Characterization at K = 2 -/

/-- Explicit formula for `weylAvg x 2`: `weylAvg x 2 = (1 + exp(2πi x)) / 2`. -/
theorem weylAvg_two (x : ℝ) :
    weylAvg x 2 = ((1 : ℂ) + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) / 2 := by
  unfold weylAvg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : 2 * (Real.pi : ℂ) * Complex.I * (((0 : ℕ) : ℂ) * (x : ℂ)) = 0 := by
    push_cast; ring
  have h1 : ((1 : ℕ) : ℂ) * (x : ℂ) = (x : ℂ) := by
    push_cast; ring
  rw [h0, Complex.exp_zero, h1]
  ring

/-- Exact trigonometric identity for the norm at `K = 2`:
`‖weylAvg x 2‖ = |Real.cos (Real.pi * x)|`. -/
theorem norm_weylAvg_two (x : ℝ) :
    ‖weylAvg x 2‖ = |Real.cos (Real.pi * x)| := by
  rw [weylAvg_two]
  set θ : ℝ := Real.pi * x
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = 2 * ((θ : ℂ) * Complex.I) := by
    simp only [θ, Complex.ofReal_mul]
    ring
  have hsum : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      (2 : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by
    have hp := Complex.exp_mul_I (θ : ℂ)
    have hm : Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
      have hneg : -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I := by ring
      rw [hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hp, hm, ← Complex.ofReal_cos]
    ring
  have hfac : (1 : ℂ) + Complex.exp (2 * ((θ : ℂ) * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) * ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) := by
    have h1 : (1 : ℂ) + Complex.exp (2 * ((θ : ℂ) * Complex.I)) =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp (-((θ : ℂ) * Complex.I)) + Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, two_mul]
    rw [h1, add_comm (Complex.exp (-((θ : ℂ) * Complex.I))), hsum]
  have hdiv : ((1 : ℂ) + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) / 2 =
      Complex.exp ((θ : ℂ) * Complex.I) * ((Real.cos θ : ℝ) : ℂ) := by
    rw [harg, hfac]
    ring
  rw [hdiv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Characterization of strict cosine sub-unitarity:
`|Real.cos (Real.pi * x)| < 1` if and only if `x` is not an integer. -/
theorem abs_cos_pi_mul_lt_one_iff (x : ℝ) :
    |Real.cos (Real.pi * x)| < 1 ↔ ¬ ∃ N : ℤ, x = (N : ℝ) := by
  have hle := Real.abs_cos_le_one (Real.pi * x)
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, Real.abs_cos_eq_one_iff]
  constructor
  · rintro hne ⟨N, hN⟩
    apply hne
    refine ⟨N, ?_⟩
    rw [hN, mul_comm]
  · rintro hnot ⟨k, hk⟩
    apply hnot
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : Real.pi * x = Real.pi * (k : ℝ) := by rw [← hk, mul_comm]
    have hx : x = (k : ℝ) := (mul_right_inj' hpi).mp hmul
    exact ⟨k, hx⟩

/-- Strict sub-unitarity of `weylAvg x 2` is equivalent to non-integrality of `x`. -/
theorem norm_weylAvg_two_lt_one_iff (x : ℝ) :
    ‖weylAvg x 2‖ < 1 ↔ ¬ ∃ N : ℤ, x = (N : ℝ) := by
  rw [norm_weylAvg_two, abs_cos_pi_mul_lt_one_iff]

/-- Exact converse / bidirectional equivalence: `PiTower.tetration Real.pi 4` is non-integer
if and only if some Weyl average has norm strictly less than 1 (and `K = 2` always witnesses this). -/
theorem not_exists_int_tet4_iff_exists_weylAvg_norm_lt_one :
    (∃ K : ℕ, 1 ≤ K ∧ ‖weylAvg (PiTower.tetration Real.pi 4) K‖ < 1) ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  constructor
  · exact not_exists_int_tet4_of_weylAvg_norm_lt_one
  · intro hnot
    refine ⟨2, by decide, ?_⟩
    rwa [norm_weylAvg_two_lt_one_iff]

/-- Exact bidirectional equivalence at `K = 2`. -/
theorem not_exists_int_tet4_iff_weylAvg_two_norm_lt_one :
    ‖weylAvg (PiTower.tetration Real.pi 4) 2‖ < 1 ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  norm_weylAvg_two_lt_one_iff (PiTower.tetration Real.pi 4)

/-! ## Section 4: O3 Negative Controls -/

/-- Exact evaluation: `PiTower.tetration 2 4 = 65536`. -/
theorem tetration_two_four : PiTower.tetration 2 4 = (65536 : ℝ) := by
  have h1 : PiTower.tetration 2 1 = 2 := PiTower.tetration_one 2
  have h2 : PiTower.tetration 2 2 = 4 := by
    rw [PiTower.tetration_succ, h1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h3 : PiTower.tetration 2 3 = 16 := by
    rw [PiTower.tetration_succ, h2, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [PiTower.tetration_succ, h3, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- O3 negative control 1: for any integer target `N` with `PiTower.tetration x 4 = N`,
the Weyl average `weylAvg (PiTower.tetration x 4) K` evaluates to `1`. -/
theorem weylAvg_of_tetration_eq_int {x : ℝ} {N : ℤ} (h : PiTower.tetration x 4 = (N : ℝ))
    {K : ℕ} (hK : 1 ≤ K) :
    weylAvg (PiTower.tetration x 4) K = 1 :=
  weylAvg_of_eq_int h hK

/-- Norm counterpart of `weylAvg_of_tetration_eq_int`. -/
theorem norm_weylAvg_of_tetration_eq_int {x : ℝ} {N : ℤ} (h : PiTower.tetration x 4 = (N : ℝ))
    {K : ℕ} (hK : 1 ≤ K) :
    ‖weylAvg (PiTower.tetration x 4) K‖ = 1 :=
  norm_weylAvg_of_eq_int h hK

/-- O3 negative control 2: `PiTower.tetration 2 4 = 65536` is an integer, so its Weyl average
identically equals `1`. -/
theorem weylAvg_tetration_two_four {K : ℕ} (hK : 1 ≤ K) :
    weylAvg (PiTower.tetration 2 4) K = 1 := by
  have h : PiTower.tetration 2 4 = ((65536 : ℤ) : ℝ) := by
    rw [tetration_two_four]
    push_cast
    rfl
  exact weylAvg_of_eq_int h hK

/-- Norm of the Weyl average for `PiTower.tetration 2 4` is `1`. -/
theorem norm_weylAvg_tetration_two_four {K : ℕ} (hK : 1 ≤ K) :
    ‖weylAvg (PiTower.tetration 2 4) K‖ = 1 := by
  rw [weylAvg_tetration_two_four hK, norm_one]

/-- O3 negative control 3: for any natural number `N ≥ 2`, the real super-root
`superRoot4 N` produces an integer tower `^4 (superRoot4 N) = N`, hence its Weyl average is `1`. -/
theorem weylAvg_tetration_superRoot4 {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : 1 ≤ K) :
    weylAvg (PiTower.tetration (PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 (N : ℝ)) 4) K = 1 := by
  have h1N : (1 : ℝ) < (N : ℝ) := by
    have : (1 : ℕ) < N := by omega
    exact_mod_cast this
  have hspec := (PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4_spec h1N).2
  have hN_int : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
  rw [hN_int] at hspec
  exact weylAvg_of_tetration_eq_int hspec hK

/-- Norm counterpart of `weylAvg_tetration_superRoot4`. -/
theorem norm_weylAvg_tetration_superRoot4 {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : 1 ≤ K) :
    ‖weylAvg (PiTower.tetration (PiTower.MoonshotSuperRootDichotomyAndBounds.superRoot4 (N : ℝ)) 4) K‖ = 1 := by
  rw [weylAvg_tetration_superRoot4 hN hK, norm_one]

/-! ## Section 5: Cosine-Power / Fejér Kernel Reductions -/

/-- Power reduction for cosine: for `m ≥ 1`, `|cos(π x)|^m < 1` if and only if `x ∉ ℤ`. -/
theorem abs_cos_pi_mul_pow_lt_one_iff (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |Real.cos (Real.pi * x)| ^ m < 1 ↔ ¬ ∃ N : ℤ, x = (N : ℝ) := by
  have hnonneg : 0 ≤ |Real.cos (Real.pi * x)| := abs_nonneg _
  have hm_ne : m ≠ 0 := by omega
  rw [pow_lt_one_iff_of_nonneg hnonneg hm_ne, abs_cos_pi_mul_lt_one_iff]

/-- General backward reduction from cosine power: if `|cos(π x)|^m < 1` for `m ≥ 1`,
then `x` is non-integer. -/
theorem not_exists_int_of_abs_cos_pi_pow_lt_one {x : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : |Real.cos (Real.pi * x)| ^ m < 1) :
    ¬ ∃ N : ℤ, x = (N : ℝ) :=
  (abs_cos_pi_mul_pow_lt_one_iff x hm).mp h

/-- Primary cosine-power backward reduction for `^4 π`:
`∀ m ≥ 1, |cos(π * ^4 π)|^m < 1 → ¬ ∃ N : ℤ, ^4 π = N`. -/
theorem not_exists_int_tet4_of_cos_power_lt_one :
    ∀ m : ℕ, 1 ≤ m → |Real.cos (Real.pi * PiTower.tetration Real.pi 4)| ^ m < 1 →
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) := by
  intro m hm h
  exact not_exists_int_of_abs_cos_pi_pow_lt_one hm h

/-- Exact bidirectional equivalence for cosine power:
`|cos(π * ^4 π)|^m < 1 ↔ ¬ ∃ N : ℤ, ^4 π = N`. -/
theorem not_exists_int_tet4_iff_cos_power_lt_one (m : ℕ) (hm : 1 ≤ m) :
    |Real.cos (Real.pi * PiTower.tetration Real.pi 4)| ^ m < 1 ↔
      ¬ ∃ N : ℤ, PiTower.tetration Real.pi 4 = (N : ℝ) :=
  abs_cos_pi_mul_pow_lt_one_iff (PiTower.tetration Real.pi 4) hm

end PiTower.Staging.W2A6FejerErgodic
