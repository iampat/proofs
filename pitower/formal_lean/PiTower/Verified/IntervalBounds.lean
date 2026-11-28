import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kernel-Checked High-Precision Interval Bounds (`PiTower.Verified.IntervalBounds`)

Machine-checked rational enclosures (pure Lean 4 kernel proofs) for:
1. Alternating Taylor bounds for `Real.arctan` (`sum_range_even_le_arctan`,
   `arctan_le_sum_range_odd`) and a 28-decimal-digit enclosure of `Real.pi` via
   John Machin's identity `4 * arctan (1/5) - arctan (1/239) = π / 4`.
2. Logarithm ratio enclosures via `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add`,
   yielding 27-decimal-digit enclosures of `Real.log Real.pi` and `Real.log 10`.
3. Exponential Taylor and binary-squaring enclosure helpers built on `Real.exp_bound`.
-/

namespace PiTower

open Finset

/-! ## Section 1: Alternating Taylor Bounds for `Real.arctan` -/

/-- Derivative of the remainder `arctan x - ∑_{i < n} (-1)^i x^(2i+1) / (2i+1)` is
`(-x^2)^n / (1 + x^2)`. -/
lemma hasDerivAt_arctan_sub_sum_range (n : ℕ) (y : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        Real.arctan x - ∑ i ∈ range n, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1))
      ((-y ^ 2) ^ n / (1 + y ^ 2)) y := by
  have hterm : ∀ i ∈ range n,
      HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1))
        ((-y ^ 2) ^ i) y := by
    intro i _
    have hd : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1))
        ((-1 : ℝ) ^ i * ((2 * i + 1 : ℕ) * y ^ (2 * i)) / (2 * i + 1)) y :=
      ((hasDerivAt_pow (2 * i + 1) y).const_mul ((-1 : ℝ) ^ i)).div_const _
    refine hd.congr_deriv ?_
    have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_div_assoc, mul_comm ((2 * (i : ℝ) + 1)) (y ^ (2 * i)),
      mul_div_assoc, div_self hne, mul_one, pow_mul, ← mul_pow]
    ring
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ i ∈ range n, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1))
      (∑ i ∈ range n, (-y ^ 2) ^ i) y :=
    HasDerivAt.fun_sum hterm
  refine ((Real.hasDerivAt_arctan y).sub hsum).congr_deriv ?_
  have hne1 : (-y ^ 2 : ℝ) ≠ 1 := by nlinarith [sq_nonneg y]
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  rw [geom_sum_eq hne1]
  field_simp [hpos.ne']
  ring

/-- For `0 ≤ x`, even-length Maclaurin partial sums lower-bound `Real.arctan x`. -/
theorem sum_range_even_le_arctan {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1) ≤ Real.arctan x := by
  let F : ℝ → ℝ := fun t =>
    Real.arctan t - ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (2 * i + 1)
  have hmono : MonotoneOn F (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun y _ => (hasDerivAt_arctan_sub_sum_range (2 * k) y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_arctan_sub_sum_range (2 * k) y).hasDerivWithinAt) ?_
    intro y _
    have hnum : 0 ≤ (-y ^ 2) ^ (2 * k) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) k
    exact div_nonneg hnum (by positivity)
  have h0x : F 0 ≤ F x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at h0x
  exact sub_nonneg.mp h0x

/-- For `0 ≤ x`, odd-length Maclaurin partial sums upper-bound `Real.arctan x`. -/
theorem arctan_le_sum_range_odd {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.arctan x ≤ ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1) := by
  let F : ℝ → ℝ := fun t =>
    Real.arctan t - ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (2 * i + 1)
  have hanti : AntitoneOn F (Set.Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x)
      (fun y _ => (hasDerivAt_arctan_sub_sum_range (2 * k + 1) y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_arctan_sub_sum_range (2 * k + 1) y).hasDerivWithinAt) ?_
    intro y _
    have hnum : (-y ^ 2) ^ (2 * k + 1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      have h1 : 0 ≤ ((-y ^ 2) ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
      have h2 : -y ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg y)
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have h0x : F x ≤ F 0 := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at h0x
  exact sub_nonpos.mp h0x

/-! ## Section 2: 28-Digit Enclosure of `Real.pi` via Machin's Formula -/

/-- Exact Machin identity in the form `π = 16 * arctan (1/5) - 4 * arctan (1/239)`. -/
theorem pi_eq_machin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [one_div]
  linarith

/-- Kernel-checked 28-decimal-digit enclosure of `Real.pi`. -/
theorem pi_bounds_d28 :
    (31415926535897932384626433832 / 10 ^ 28 : ℝ) < Real.pi ∧
      Real.pi < (31415926535897932384626433833 / 10 ^ 28 : ℝ) := by
  have h5_lo := sum_range_even_le_arctan (x := (1 / 5 : ℝ)) (by norm_num) 10
  have h5_hi := arctan_le_sum_range_odd (x := (1 / 5 : ℝ)) (by norm_num) 10
  have h239_lo := sum_range_even_le_arctan (x := (1 / 239 : ℝ)) (by norm_num) 3
  have h239_hi := arctan_le_sum_range_odd (x := (1 / 239 : ℝ)) (by norm_num) 3
  rw [pi_eq_machin]
  constructor
  · have hstep :
        (31415926535897932384626433832 / 10 ^ 28 : ℝ) <
          16 * (∑ i ∈ range (2 * 10), (-1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
            4 * (∑ i ∈ range (2 * 3 + 1), (-1 : ℝ) ^ i * (1 / 239 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith
  · have hstep :
        16 * (∑ i ∈ range (2 * 10 + 1), (-1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
          4 * (∑ i ∈ range (2 * 3), (-1 : ℝ) ^ i * (1 / 239 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) <
          (31415926535897932384626433833 / 10 ^ 28 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

/-! ## Section 3: Kernel-Checked Logarithm Enclosures -/

/-- Two-sided rational series enclosure for `Real.log ((1 + u) / (1 - u))` (`0 ≤ u < 1`). -/
theorem log_one_add_div_one_sub_bounds {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u < 1) (n : ℕ) :
    2 * (∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤
        2 * ((∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) +
          u ^ (2 * n + 1) / (1 - u ^ 2)) := by
  have hlo := Real.sum_range_le_log_div h₀ h₁ n
  have hhi := Real.log_div_le_sum_range_add h₀ h₁ n
  constructor <;> linarith

/-- Two-sided rational series enclosure for `Real.log (a / b)` (`0 < b ≤ a`). -/
theorem log_ratio_bounds {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    let u := (a - b) / (a + b)
    2 * (∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log (a / b) ∧
      Real.log (a / b) ≤
        2 * ((∑ i ∈ range n, u ^ (2 * i + 1) / (2 * i + 1)) +
          u ^ (2 * n + 1) / (1 - u ^ 2)) := by
  intro u
  have hapb : 0 < a + b := by linarith
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hba) hapb.le
  have hu1 : u < 1 := (div_lt_one hapb).mpr (by linarith)
  have hratio : (1 + u) / (1 - u) = a / b := by
    dsimp only [u]
    field_simp [hapb.ne', hb.ne']
    ring
  rw [← hratio]
  exact log_one_add_div_one_sub_bounds hu0 hu1 n

/-- 29-digit enclosure of `Real.log (4 / 3)`. -/
theorem log_four_div_three_bounds :
    (28768207245178092743921900599 / 10 ^ 29 : ℝ) ≤ Real.log (4 / 3) ∧
      Real.log (4 / 3) ≤ (28768207245178092743921900600 / 10 ^ 29 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (u := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 18
  have heq : ((1 + (1 / 7 : ℝ)) / (1 - 1 / 7)) = 4 / 3 := by norm_num
  rw [heq] at h
  constructor
  · exact le_trans (by norm_num [Finset.sum_range_succ]) h.1
  · exact le_trans h.2 (by norm_num [Finset.sum_range_succ])

/-- 29-digit enclosure of `Real.log (9 / 8)`. -/
theorem log_nine_div_eight_bounds :
    (11778303565638345453879410947 / 10 ^ 29 : ℝ) ≤ Real.log (9 / 8) ∧
      Real.log (9 / 8) ≤ (11778303565638345453879410948 / 10 ^ 29 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (u := (1 / 17 : ℝ)) (by norm_num) (by norm_num) 13
  have heq : ((1 + (1 / 17 : ℝ)) / (1 - 1 / 17)) = 9 / 8 := by norm_num
  rw [heq] at h
  constructor
  · exact le_trans (by norm_num [Finset.sum_range_succ]) h.1
  · exact le_trans h.2 (by norm_num [Finset.sum_range_succ])

/-- 29-digit enclosure of `Real.log (5 / 4)`. -/
theorem log_five_div_four_bounds :
    (22314355131420975576629509030 / 10 ^ 29 : ℝ) ≤ Real.log (5 / 4) ∧
      Real.log (5 / 4) ≤ (22314355131420975576629509031 / 10 ^ 29 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (u := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 16
  have heq : ((1 + (1 / 9 : ℝ)) / (1 - 1 / 9)) = 5 / 4 := by norm_num
  rw [heq] at h
  constructor
  · exact le_trans (by norm_num [Finset.sum_range_succ]) h.1
  · exact le_trans h.2 (by norm_num [Finset.sum_range_succ])

/-- 27-digit enclosure of `Real.log 10` via `10 = (4/3)^6 * (9/8)^3 * (5/4)`. -/
theorem log_ten_bounds_d27 :
    (2302585092994045684017991454 / 10 ^ 27 : ℝ) < Real.log 10 ∧
      Real.log 10 < (2302585092994045684017991455 / 10 ^ 27 : ℝ) := by
  have h10 : (10 : ℝ) = (4 / 3 : ℝ) ^ 6 * (9 / 8 : ℝ) ^ 3 * (5 / 4 : ℝ) := by norm_num
  have hlog : Real.log 10 =
      6 * Real.log (4 / 3) + 3 * Real.log (9 / 8) + Real.log (5 / 4) := by
    rw [h10, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have h43 := log_four_div_three_bounds
  have h98 := log_nine_div_eight_bounds
  have h54 := log_five_div_four_bounds
  rw [hlog]
  constructor <;> linarith

/-- 29-digit enclosure of `Real.log ((256 / 81) / (355 / 113))`. -/
private theorem log_mid_ratio_bounds :
    (599831904404848240879365185 / 10 ^ 29 : ℝ) ≤ Real.log ((256 / 81 : ℝ) / (355 / 113)) ∧
      Real.log ((256 / 81 : ℝ) / (355 / 113)) ≤ (599831904404848240879365186 / 10 ^ 29 : ℝ) := by
  have h := log_one_add_div_one_sub_bounds (u := (173 / 57683 : ℝ)) (by norm_num) (by norm_num) 6
  have heq : ((1 + (173 / 57683 : ℝ)) / (1 - 173 / 57683)) = (256 / 81 : ℝ) / (355 / 113) := by
    norm_num
  rw [heq] at h
  constructor
  · exact le_trans (by norm_num [Finset.sum_range_succ]) h.1
  · exact le_trans h.2 (by norm_num [Finset.sum_range_succ])

/-- 27-digit enclosure of `Real.log Real.pi`. -/
theorem log_pi_bounds_d27 :
    (1144729885849400174143427351 / 10 ^ 27 : ℝ) < Real.log Real.pi ∧
      Real.log Real.pi < (1144729885849400174143427352 / 10 ^ 27 : ℝ) := by
  set p_lo : ℝ := 31415926535897932384626433832 / 10 ^ 28
  set p_hi : ℝ := 31415926535897932384626433833 / 10 ^ 28
  have hpi := pi_bounds_d28
  have hp_lo_pos : 0 < p_lo := by norm_num [p_lo]
  have hp_hi_pos : 0 < p_hi := by norm_num [p_hi]
  have hlog_lo_lt : Real.log p_lo < Real.log Real.pi := Real.log_lt_log hp_lo_pos hpi.1
  have hlog_lt_hi : Real.log Real.pi < Real.log p_hi := Real.log_lt_log Real.pi_pos hpi.2
  have hrem := log_ratio_bounds (a := (355 / 113 : ℝ)) (b := p_lo) hp_lo_pos (by norm_num [p_lo]) 2
  have hrem_lo : (8491367505320465502079 / 10 ^ 29 : ℝ) ≤ Real.log ((355 / 113 : ℝ) / p_lo) :=
    le_trans (by norm_num [p_lo, Finset.sum_range_succ]) hrem.1
  have hrem_hi : Real.log ((355 / 113 : ℝ) / p_lo) ≤ (8491367505320465502080 / 10 ^ 29 : ℝ) :=
    le_trans hrem.2 (by norm_num [p_lo, Finset.sum_range_succ])
  have h256 : Real.log (256 / 81 : ℝ) = 4 * Real.log (4 / 3 : ℝ) := by
    have hpow : (256 / 81 : ℝ) = (4 / 3 : ℝ) ^ 4 := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have hdecomp : Real.log p_lo =
      4 * Real.log (4 / 3 : ℝ) - Real.log ((256 / 81 : ℝ) / (355 / 113)) -
        Real.log ((355 / 113 : ℝ) / p_lo) := by
    have hd1 : Real.log ((256 / 81 : ℝ) / (355 / 113)) =
        Real.log (256 / 81 : ℝ) - Real.log (355 / 113 : ℝ) :=
      Real.log_div (by positivity) (by positivity)
    have hd2 : Real.log ((355 / 113 : ℝ) / p_lo) =
        Real.log (355 / 113 : ℝ) - Real.log p_lo :=
      Real.log_div (by positivity) hp_lo_pos.ne'
    linarith
  have hdiff : Real.log p_hi - Real.log p_lo ≤ (p_hi - p_lo) / p_lo := by
    rw [← Real.log_div hp_hi_pos.ne' hp_lo_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hp_hi_pos hp_lo_pos)
    have heq : p_hi / p_lo - 1 = (p_hi - p_lo) / p_lo := by
      field_simp [hp_lo_pos.ne']
    linarith
  have hdiff_num : (p_hi - p_lo) / p_lo ≤ (1 / 3 / 10 ^ 28 : ℝ) := by
    norm_num [p_lo, p_hi]
  have h43 := log_four_div_three_bounds
  have hmid := log_mid_ratio_bounds
  constructor
  · have hstep :
        4 * (28768207245178092743921900599 / 10 ^ 29 : ℝ) -
          (599831904404848240879365186 / 10 ^ 29 : ℝ) -
          (8491367505320465502080 / 10 ^ 29 : ℝ) ≤ Real.log p_lo := by
      rw [hdecomp]
      linarith only [h43.1, hmid.2, hrem_hi]
    have hnum : (1144729885849400174143427351 / 10 ^ 27 : ℝ) ≤
        4 * (28768207245178092743921900599 / 10 ^ 29 : ℝ) -
          (599831904404848240879365186 / 10 ^ 29 : ℝ) -
          (8491367505320465502080 / 10 ^ 29 : ℝ) := by norm_num
    exact lt_of_le_of_lt (hnum.trans hstep) hlog_lo_lt
  · have hstep : Real.log p_lo ≤
        4 * (28768207245178092743921900600 / 10 ^ 29 : ℝ) -
          (599831904404848240879365185 / 10 ^ 29 : ℝ) -
          (8491367505320465502079 / 10 ^ 29 : ℝ) := by
      rw [hdecomp]
      linarith only [h43.2, hmid.1, hrem_lo]
    have hnum :
        4 * (28768207245178092743921900600 / 10 ^ 29 : ℝ) -
          (599831904404848240879365185 / 10 ^ 29 : ℝ) -
          (8491367505320465502079 / 10 ^ 29 : ℝ) +
          (1 / 3 / 10 ^ 28 : ℝ) ≤
        (1144729885849400174143427352 / 10 ^ 27 : ℝ) := by norm_num
    have hhi : Real.log p_hi ≤ (1144729885849400174143427352 / 10 ^ 27 : ℝ) := by
      linarith only [hstep, hdiff, hdiff_num, hnum]
    exact lt_of_lt_of_le hlog_lt_hi hhi

/-! ## Section 4: Exponential Taylor & Binary-Squaring Enclosure Helpers -/

/-- Two-sided Taylor enclosure for `Real.exp x` when `|x| ≤ 1` and `0 < n`. -/
theorem exp_taylor_bounds {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ range n, x ^ m / m.factorial) - |x| ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧
      Real.exp x ≤
        (∑ m ∈ range n, x ^ m / m.factorial) + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have h := abs_sub_le_iff.mp (Real.exp_bound hx hn)
  constructor <;> linarith

/-- One binary-squaring propagation step for an interval enclosure of `Real.exp x`. -/
theorem exp_sq_step {x lo hi lo' hi' : ℝ}
    (hlo : 0 ≤ lo) (h : lo ≤ Real.exp x ∧ Real.exp x ≤ hi)
    (hlo' : lo' ≤ lo * lo) (hhi' : hi * hi ≤ hi') :
    lo' ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ hi' := by
  rw [two_mul, Real.exp_add]
  have hexp : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have hhi_nonneg : 0 ≤ hi := hlo.trans (h.1.trans h.2)
  exact ⟨hlo'.trans (mul_le_mul h.1 h.1 hlo hexp),
    (mul_le_mul h.2 h.2 hexp hhi_nonneg).trans hhi'⟩

/-- Product propagation step for `Real.exp (a + b) = Real.exp a * Real.exp b`. -/
theorem exp_add_mul_bounds {a b lo1 hi1 lo2 hi2 lo hi : ℝ}
    (hlo1 : 0 ≤ lo1) (hlo2 : 0 ≤ lo2)
    (h1 : lo1 ≤ Real.exp a ∧ Real.exp a ≤ hi1)
    (h2 : lo2 ≤ Real.exp b ∧ Real.exp b ≤ hi2)
    (hlo : lo ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ hi) :
    lo ≤ Real.exp (a + b) ∧ Real.exp (a + b) ≤ hi := by
  rw [Real.exp_add]
  have ha : 0 ≤ Real.exp a := (Real.exp_pos a).le
  have hb : 0 ≤ Real.exp b := (Real.exp_pos b).le
  have hhi1 : 0 ≤ hi1 := hlo1.trans (h1.1.trans h1.2)
  exact ⟨hlo.trans (mul_le_mul h1.1 h2.1 hlo2 ha),
    (mul_le_mul h1.2 h2.2 hb hhi1).trans hhi⟩

end PiTower
