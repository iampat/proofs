import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PiTower.Verified.Round8ExpRatIrrationalityExponent
import PiTower.Verified.Round8RothTheorem

/-
# Transcendence of Champernowne Constants `C_b` (`b ≥ 3`)
(`PiTower.Staging.W19B3ChampernowneTranscendence`)

Formalizes the unconditional transcendence of base-`b` Champernowne constants
`champernowne b` for every integer base `b ≥ 3` (including `b = 10`) by combining:
1. Exact `LiouvilleWith (b : ℝ) (champernowne b)` approximation for all `b ≥ 2`,
   via finite arithmetic-geometric telescoping on `(k + 1)`-digit blocks and the
   exact exponent recurrence `prefixDigits b (k + 1) = b * prefixDigits b k + (b ^ (k + 1) - 1)`.
2. Roth's theorem (`PiTower.Round8RothTheorem.roth_not_liouvilleWith`), ruling out
   algebraic degree `≥ 2` at exponent `b ≥ 3`, together with irrationality from
   `LiouvilleWith.irrational`.
3. O3 specification controls for `champernowne 10` decimal digits and the sharpness
   of `b ≥ 3` against Dirichlet's universal `LiouvilleWith 2` bound.
-/

namespace PiTower.Staging.W19B3ChampernowneTranscendence

noncomputable section

open Filter

/-- Base-`b` Champernowne constant defined as the convergent digit-concatenation series. -/
noncomputable def champernowne (b : ℕ) : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (∑ j ∈ Finset.range (m + 1), (Nat.log b (j + 1) + 1))

/- Section 1: Cumulative Digit Exponent, Term Bounds, and Summability -/

/-- Cumulative base-`b` digit length of the integers `1, 2, ..., m`. -/
def champExp (b m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (Nat.log b (j + 1) + 1)

/-- The `m`-th summand of the Champernowne series in base `b`. -/
noncomputable def champTerm (b m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (champExp b (m + 1))

lemma champernowne_eq_tsum (b : ℕ) :
    champernowne b = ∑' m : ℕ, champTerm b m :=
  rfl

lemma champExp_zero (b : ℕ) : champExp b 0 = 0 := by
  simp [champExp]

lemma champExp_succ (b m : ℕ) :
    champExp b (m + 1) = champExp b m + (Nat.log b (m + 1) + 1) := by
  simp [champExp, Finset.sum_range_succ]

lemma champExp_add_ge (b m j : ℕ) :
    champExp b m + j ≤ champExp b (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, show m + (j + 1) = (m + j) + 1 by omega, champExp_succ]
    omega

lemma self_le_champExp (b m : ℕ) : m ≤ champExp b m := by
  simpa [champExp_zero] using champExp_add_ge b 0 m

lemma champExp_mono (b : ℕ) : Monotone (champExp b) := by
  intro m n hmn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact le_trans (Nat.le_add_right _ j) (champExp_add_ge b m j)

lemma champTerm_pos {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : 0 < champTerm b m := by
  unfold champTerm
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  positivity

lemma champTerm_le_one_div_pow_champExp {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    champTerm b m ≤ 1 / (b : ℝ) ^ (champExp b m) := by
  unfold champTerm
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlt : m + 1 < b ^ (Nat.log b (m + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < b) (m + 1)
  have hleR : ((m + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ (Nat.log b (m + 1) + 1) := by
    exact_mod_cast hlt.le
  rw [champExp_succ, pow_add]
  have hpow1 : (0 : ℝ) < (b : ℝ) ^ (champExp b m) := pow_pos hb_pos _
  have hpow2 : (0 : ℝ) < (b : ℝ) ^ (Nat.log b (m + 1) + 1) := pow_pos hb_pos _
  rw [div_le_div_iff₀ (mul_pos hpow1 hpow2) hpow1, one_mul]
  nlinarith

lemma summable_champTerm {b : ℕ} (hb : 2 ≤ b) : Summable (champTerm b) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h_inv_nonneg : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have h_inv_lt_one : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hb_pos]
    exact_mod_cast (by omega : 1 < b)
  have hgeom : Summable (fun m : ℕ => (1 / (b : ℝ)) ^ m) :=
    summable_geometric_of_lt_one h_inv_nonneg h_inv_lt_one
  refine Summable.of_nonneg_of_le (fun m => (champTerm_pos hb m).le) (fun m => ?_) hgeom
  have h1 := champTerm_le_one_div_pow_champExp hb m
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hpow : (b : ℝ) ^ m ≤ (b : ℝ) ^ (champExp b m) :=
    pow_le_pow_right₀ hb1 (self_le_champExp b m)
  have h2 : 1 / (b : ℝ) ^ (champExp b m) ≤ (1 / (b : ℝ)) ^ m := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (pow_pos hb_pos m) hpow
  exact h1.trans h2

lemma tsum_champTerm_add_le {b : ℕ} (hb : 2 ≤ b) (M : ℕ) :
    (∑' j : ℕ, champTerm b (j + M)) ≤
      (1 / (b : ℝ) ^ (champExp b M)) / (1 - 1 / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have h_inv_nonneg : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have h_inv_lt_one : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hb_pos]
    exact_mod_cast (by omega : 1 < b)
  have htail : Summable (fun j : ℕ => champTerm b (j + M)) :=
    (summable_nat_add_iff M).mpr (summable_champTerm hb)
  have hdom : Summable (fun j : ℕ => (1 / (b : ℝ)) ^ j * (1 / (b : ℝ) ^ (champExp b M))) :=
    (summable_geometric_of_lt_one h_inv_nonneg h_inv_lt_one).mul_right _
  have hle : ∀ j : ℕ,
      champTerm b (j + M) ≤ (1 / (b : ℝ)) ^ j * (1 / (b : ℝ) ^ (champExp b M)) := by
    intro j
    have h1 := champTerm_le_one_div_pow_champExp hb (j + M)
    have hexp : champExp b M + j ≤ champExp b (j + M) := by
      rw [Nat.add_comm j M]
      exact champExp_add_ge b M j
    have hpow : (b : ℝ) ^ (champExp b M) * (b : ℝ) ^ j ≤ (b : ℝ) ^ (champExp b (j + M)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hb1 hexp
    have h2 :
        1 / (b : ℝ) ^ (champExp b (j + M)) ≤
          (1 / (b : ℝ)) ^ j * (1 / (b : ℝ) ^ (champExp b M)) := by
      rw [one_div_pow, div_mul_div_comm, one_mul, mul_comm ((b : ℝ) ^ j) ((b : ℝ) ^ (champExp b M))]
      exact one_div_le_one_div_of_le (mul_pos (pow_pos hb_pos _) (pow_pos hb_pos _)) hpow
    exact h1.trans h2
  calc
    (∑' j : ℕ, champTerm b (j + M))
        ≤ ∑' j : ℕ, (1 / (b : ℝ)) ^ j * (1 / (b : ℝ) ^ (champExp b M)) :=
          htail.tsum_le_tsum hle hdom
    _ = (∑' j : ℕ, (1 / (b : ℝ)) ^ j) * (1 / (b : ℝ) ^ (champExp b M)) := tsum_mul_right
    _ = (1 - 1 / (b : ℝ))⁻¹ * (1 / (b : ℝ) ^ (champExp b M)) := by
          rw [tsum_geometric_of_lt_one h_inv_nonneg h_inv_lt_one]
    _ = (1 / (b : ℝ) ^ (champExp b M)) / (1 - 1 / (b : ℝ)) := by ring

/- Section 2: Digit-Length Blocks and the Exact Exponent Recurrence -/

/-- Starting index `b ^ k - 1` of the `(k + 1)`-digit block in the Champernowne sum. -/
def blockStart (b k : ℕ) : ℕ := b ^ k - 1

/-- Total number of digits in all integers with at most `k` digits in base `b`. -/
def prefixDigits (b k : ℕ) : ℕ := champExp b (blockStart b k)

lemma prefixDigits_zero (b : ℕ) : prefixDigits b 0 = 0 := by
  simp [prefixDigits, blockStart, champExp_zero]

lemma blockStart_add_eq {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    blockStart b k + (b ^ (k + 1) - b ^ k) = blockStart b (k + 1) := by
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have h2 : b ^ k ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ k)
  dsimp [blockStart]
  omega

lemma log_block_digit {b : ℕ} (hb : 2 ≤ b) (k t : ℕ) (ht : t < b ^ (k + 1) - b ^ k) :
    Nat.log b (blockStart b k + t + 1) = k := by
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have heq : blockStart b k + t + 1 = b ^ k + t := by
    dsimp [blockStart]
    omega
  rw [heq]
  have hge : k ≤ Nat.log b (b ^ k + t) :=
    Nat.le_log_of_pow_le (by omega : 1 < b) (Nat.le_add_right _ t)
  have hlt_pow : b ^ k + t < b ^ (k + 1) := by omega
  have hne : b ^ k + t ≠ 0 := by omega
  have hlt : Nat.log b (b ^ k + t) < k + 1 := Nat.log_lt_of_lt_pow hne hlt_pow
  omega

lemma champExp_blockStart_add {b : ℕ} (hb : 2 ≤ b) (k t : ℕ) (ht : t ≤ b ^ (k + 1) - b ^ k) :
    champExp b (blockStart b k + t) = prefixDigits b k + (k + 1) * t := by
  induction t with
  | zero => simp [prefixDigits]
  | succ t ih =>
    have hlog := log_block_digit hb k t (by omega)
    rw [← Nat.add_assoc, champExp_succ, ih (by omega), hlog]
    ring

lemma prefixDigits_succ {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    prefixDigits b (k + 1) = prefixDigits b k + (k + 1) * (b ^ (k + 1) - b ^ k) := by
  unfold prefixDigits
  rw [← blockStart_add_eq hb k, champExp_blockStart_add hb k _ le_rfl]
  rfl

lemma champExp_blockStart_succ_add_ge {b : ℕ} (hb : 2 ≤ b) (k t : ℕ) :
    prefixDigits b (k + 1) + (k + 2) * t ≤ champExp b (blockStart b (k + 1) + t) := by
  induction t with
  | zero => simp [prefixDigits]
  | succ t ih =>
    have h1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
    have hge_pow : b ^ (k + 1) ≤ blockStart b (k + 1) + t + 1 := by
      dsimp [blockStart]
      omega
    have hlog : k + 1 ≤ Nat.log b (blockStart b (k + 1) + t + 1) :=
      Nat.le_log_of_pow_le (by omega : 1 < b) hge_pow
    rw [← Nat.add_assoc, champExp_succ]
    have hmul : (k + 2) * (t + 1) = (k + 2) * t + (k + 2) := by ring
    omega

lemma prefixDigits_recurrence {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    prefixDigits b (k + 1) = b * prefixDigits b k + (b ^ (k + 1) - 1) := by
  induction k with
  | zero =>
    rw [prefixDigits_succ hb 0, prefixDigits_zero]
    simp
  | succ k ih =>
    have hmul_sub : b * (b ^ (k + 1) - b ^ k) = b ^ (k + 2) - b ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ']
    have h1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
    have h2 : b ^ (k + 1) ≤ b ^ (k + 2) := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ (k + 1))
    rw [prefixDigits_succ hb (k + 1)]
    nth_rw 1 [ih]
    rw [prefixDigits_succ hb k]
    change b * prefixDigits b k + (b ^ (k + 1) - 1) + (k + 2) * (b ^ (k + 2) - b ^ (k + 1)) =
      b * (prefixDigits b k + (k + 1) * (b ^ (k + 1) - b ^ k)) + (b ^ (k + 2) - 1)
    set D : ℕ := b ^ (k + 2) - b ^ (k + 1)
    have hmul_k : b * ((k + 1) * (b ^ (k + 1) - b ^ k)) = (k + 1) * D := by
      rw [← mul_assoc, mul_comm b (k + 1), mul_assoc, hmul_sub]
    have hD_add : (k + 2) * D = (k + 1) * D + D := by ring
    rw [Nat.mul_add, hmul_k, hD_add]
    have hD_eq : (b ^ (k + 1) - 1) + D = b ^ (k + 2) - 1 := by
      dsimp [D]
      omega
    omega

/- Section 3: Finite Arithmetic-Geometric Telescoping and Rational Approximants -/

/-- Exact telescoping antiderivative for the `(k + 1)`-digit arithmetic-geometric step. -/
noncomputable def blockFold (b k : ℕ) (x : ℝ) : ℝ :=
  (x * ((b : ℝ) ^ (k + 1) - 1) + 1) / ((b : ℝ) ^ (k + 1) - 1) ^ 2

lemma blockFold_pos {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < blockFold b k x := by
  unfold blockFold
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow : (2 : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (b : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hb2 1
      _ ≤ (b : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 1 k)
  have hsub : (0 : ℝ) < (b : ℝ) ^ (k + 1) - 1 := by linarith
  positivity

lemma blockFold_le_three {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    blockFold b k ((b : ℝ) ^ (k + 1)) ≤ 3 := by
  unfold blockFold
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow : (2 : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (b : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hb2 1
      _ ≤ (b : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 1 k)
  set y : ℝ := (b : ℝ) ^ (k + 1)
  have hy1 : 1 ≤ y - 1 := by linarith
  have hden : 0 < (y - 1) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

private lemma blockFold_step_alg {y P a t : ℝ} (hy : y ≠ 0) (hy1 : y - 1 ≠ 0) (hP : P ≠ 0) :
    ((a + t) * (y - 1) + 1) / (y - 1) ^ 2 / P -
      ((a + (t + 1)) * (y - 1) + 1) / (y - 1) ^ 2 / (P * y) =
      (a + t) / (P * y) := by
  field_simp [hy, hy1, hP]
  ring

lemma blockFold_step {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) (a : ℝ) (t : ℕ) :
    blockFold b k (a + (t : ℝ)) / (b : ℝ) ^ (n + (k + 1) * t) -
      blockFold b k (a + ((t + 1 : ℕ) : ℝ)) / (b : ℝ) ^ (n + (k + 1) * (t + 1)) =
      (a + (t : ℝ)) / (b : ℝ) ^ (n + (k + 1) * (t + 1)) := by
  unfold blockFold
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow : (2 : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (b : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hb2 1
      _ ≤ (b : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 1 k)
  have hsub_ne : (b : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith
  have hexp : n + (k + 1) * (t + 1) = (n + (k + 1) * t) + (k + 1) := by ring
  have hP_mul :
      (b : ℝ) ^ (n + (k + 1) * (t + 1)) =
        (b : ℝ) ^ (n + (k + 1) * t) * (b : ℝ) ^ (k + 1) := by
    rw [hexp, pow_add]
  rw [hP_mul, Nat.cast_add, Nat.cast_one]
  have hy_ne : (b : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hP_ne : (b : ℝ) ^ (n + (k + 1) * t) ≠ 0 := by positivity
  exact @blockFold_step_alg ((b : ℝ) ^ (k + 1)) ((b : ℝ) ^ (n + (k + 1) * t)) a (t : ℝ)
    hy_ne hsub_ne hP_ne

lemma sum_range_arith_geom {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) (a : ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N, (a + (t : ℝ)) / (b : ℝ) ^ (n + (k + 1) * (t + 1))) =
      blockFold b k a / (b : ℝ) ^ n -
        blockFold b k (a + (N : ℝ)) / (b : ℝ) ^ (n + (k + 1) * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← blockFold_step hb k n a N]
    ring

lemma sum_block_champTerm {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (∑ t ∈ Finset.range (b ^ (k + 1) - b ^ k), champTerm b (blockStart b k + t)) =
      blockFold b k ((b : ℝ) ^ k) / (b : ℝ) ^ (prefixDigits b k) -
        blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1)) := by
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have h2 : b ^ k ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ k)
  have hcongr :
      (∑ t ∈ Finset.range (b ^ (k + 1) - b ^ k), champTerm b (blockStart b k + t)) =
        ∑ t ∈ Finset.range (b ^ (k + 1) - b ^ k),
          ((b : ℝ) ^ k + (t : ℝ)) / (b : ℝ) ^ (prefixDigits b k + (k + 1) * (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_lt : t < b ^ (k + 1) - b ^ k := Finset.mem_range.mp ht
    unfold champTerm
    have hnum : blockStart b k + t + 1 = b ^ k + t := by
      dsimp [blockStart]
      omega
    have hexp :
        champExp b (blockStart b k + t + 1) = prefixDigits b k + (k + 1) * (t + 1) := by
      rw [show blockStart b k + t + 1 = blockStart b k + (t + 1) by omega]
      exact champExp_blockStart_add hb k (t + 1) (by omega)
    rw [hexp, hnum]
    push_cast
    rfl
  rw [hcongr, sum_range_arith_geom hb k (prefixDigits b k) ((b : ℝ) ^ k) (b ^ (k + 1) - b ^ k)]
  have hsubR : ((b ^ (k + 1) - b ^ k : ℕ) : ℝ) = (b : ℝ) ^ (k + 1) - (b : ℝ) ^ k := by
    rw [Nat.cast_sub h2]
    push_cast
    rfl
  have hadd_real :
      (b : ℝ) ^ k + ((b ^ (k + 1) - b ^ k : ℕ) : ℝ) = (b : ℝ) ^ (k + 1) := by
    rw [hsubR]
    ring
  rw [hadd_real, ← prefixDigits_succ hb k]

/-- Integer numerator of the finite prefix up to `blockStart b k`. -/
def headNum (b k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (blockStart b k), (m + 1) * b ^ (prefixDigits b k - champExp b (m + 1))

/-- Exact denominator `b ^ (prefixDigits b k) * (b ^ (k + 1) - 1) ^ 2` of the `k`-th rational approximant. -/
def champDen (b k : ℕ) : ℕ :=
  b ^ (prefixDigits b k) * (b ^ (k + 1) - 1) ^ 2

/-- Exact integer numerator of the `k`-th rational approximant. -/
def champNum (b k : ℕ) : ℤ :=
  (headNum b k * (b ^ (k + 1) - 1) ^ 2 + b ^ k * (b ^ (k + 1) - 1) + 1 : ℕ)

lemma headNum_div_eq_sum {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (headNum b k : ℝ) / (b : ℝ) ^ (prefixDigits b k) =
      ∑ m ∈ Finset.range (blockStart b k), champTerm b m := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  unfold headNum
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_lt : m < blockStart b k := Finset.mem_range.mp hm
  have hexp_le : champExp b (m + 1) ≤ prefixDigits b k :=
    champExp_mono b (Nat.succ_le_of_lt hm_lt)
  have hpow :
      (b : ℝ) ^ (prefixDigits b k) =
        (b : ℝ) ^ (prefixDigits b k - champExp b (m + 1)) * (b : ℝ) ^ (champExp b (m + 1)) := by
    rw [← pow_add, Nat.sub_add_cancel hexp_le]
  unfold champTerm
  rw [hpow]
  push_cast
  have hpow_ne : (b : ℝ) ^ (prefixDigits b k - champExp b (m + 1)) ≠ 0 := by positivity
  have hpow2_ne : (b : ℝ) ^ (champExp b (m + 1)) ≠ 0 := by positivity
  field_simp [hpow_ne, hpow2_ne]

lemma champApprox_eq {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (champNum b k : ℝ) / (champDen b k : ℝ) =
      (∑ m ∈ Finset.range (blockStart b k), champTerm b m) +
        blockFold b k ((b : ℝ) ^ k) / (b : ℝ) ^ (prefixDigits b k) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow : (2 : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (b : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hb2 1
      _ ≤ (b : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 1 k)
  have hsub_ne : (b : ℝ) ^ (k + 1) - 1 ≠ 0 := by linarith
  have hpow_ne : (b : ℝ) ^ (prefixDigits b k) ≠ 0 := by positivity
  rw [← headNum_div_eq_sum hb k]
  unfold champNum champDen blockFold
  push_cast
  rw [Nat.cast_sub h1]
  push_cast
  field_simp [hpow_ne, hsub_ne]
  ring

lemma champApprox_sub_champernowne {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (champNum b k : ℝ) / (champDen b k : ℝ) - champernowne b =
      blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1)) -
        ∑' j : ℕ, champTerm b (j + blockStart b (k + 1)) := by
  have hsplit := (summable_champTerm hb).sum_add_tsum_nat_add (blockStart b (k + 1))
  rw [← champernowne_eq_tsum b] at hsplit
  nth_rw 1 [← blockStart_add_eq hb k] at hsplit
  rw [Finset.sum_range_add, sum_block_champTerm hb k] at hsplit
  rw [champApprox_eq hb k]
  linarith

/- Section 4: Tail Estimates and Exact `LiouvilleWith b` Proof -/

lemma tail_champTerm_pos {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    0 < ∑' j : ℕ, champTerm b (j + blockStart b (k + 1)) := by
  have htail : Summable (fun j : ℕ => champTerm b (j + blockStart b (k + 1))) :=
    (summable_nat_add_iff (blockStart b (k + 1))).mpr (summable_champTerm hb)
  have h0 : champTerm b (0 + blockStart b (k + 1)) ≤
      ∑' j : ℕ, champTerm b (j + blockStart b (k + 1)) :=
    htail.le_tsum 0 (fun j _ => (champTerm_pos hb _).le)
  exact lt_of_lt_of_le (champTerm_pos hb _) h0

lemma tail_champTerm_le {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (∑' j : ℕ, champTerm b (j + blockStart b (k + 1))) ≤
      (1 / (b : ℝ)) *
        (blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have h1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
  have hrange : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, champTerm b (j + blockStart b (k + 1))) ≤
        (1 / (b : ℝ)) *
          (blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1))) := by
    intro N
    have hterm : ∀ j : ℕ,
        champTerm b (j + blockStart b (k + 1)) ≤
          (1 / (b : ℝ)) *
            (((b : ℝ) ^ (k + 1) + (j : ℝ)) /
              (b : ℝ) ^ (prefixDigits b (k + 1) + (k + 1) * (j + 1))) := by
      intro j
      unfold champTerm
      have hnum : j + blockStart b (k + 1) + 1 = b ^ (k + 1) + j := by
        dsimp [blockStart]
        omega
      have hexp_ge :
          prefixDigits b (k + 1) + (k + 2) * (j + 1) ≤
            champExp b (j + blockStart b (k + 1) + 1) := by
        rw [show j + blockStart b (k + 1) + 1 = blockStart b (k + 1) + (j + 1) by omega]
        exact champExp_blockStart_succ_add_ge hb k (j + 1)
      have hexp_ge' :
          prefixDigits b (k + 1) + (k + 1) * (j + 1) + 1 ≤
            champExp b (j + blockStart b (k + 1) + 1) := by
        have hstep : (k + 1) * (j + 1) + 1 ≤ (k + 2) * (j + 1) := by
          nlinarith
        omega
      have hpow_le :
          (b : ℝ) ^ (prefixDigits b (k + 1) + (k + 1) * (j + 1)) * (b : ℝ) ≤
            (b : ℝ) ^ (champExp b (j + blockStart b (k + 1) + 1)) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hb1 hexp_ge'
      have hnumR : ((j + blockStart b (k + 1) + 1 : ℕ) : ℝ) = (b : ℝ) ^ (k + 1) + (j : ℝ) := by
        exact_mod_cast hnum
      rw [hnumR, one_div_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    calc
      (∑ j ∈ Finset.range N, champTerm b (j + blockStart b (k + 1)))
          ≤ ∑ j ∈ Finset.range N,
              (1 / (b : ℝ)) *
                (((b : ℝ) ^ (k + 1) + (j : ℝ)) /
                  (b : ℝ) ^ (prefixDigits b (k + 1) + (k + 1) * (j + 1))) :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = (1 / (b : ℝ)) *
            ∑ j ∈ Finset.range N,
              ((b : ℝ) ^ (k + 1) + (j : ℝ)) /
                (b : ℝ) ^ (prefixDigits b (k + 1) + (k + 1) * (j + 1)) := by
            rw [← Finset.mul_sum]
      _ = (1 / (b : ℝ)) *
            (blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1)) -
              blockFold b k ((b : ℝ) ^ (k + 1) + (N : ℝ)) /
                (b : ℝ) ^ (prefixDigits b (k + 1) + (k + 1) * N)) := by
            rw [sum_range_arith_geom hb k (prefixDigits b (k + 1)) ((b : ℝ) ^ (k + 1)) N]
      _ ≤ (1 / (b : ℝ)) *
            (blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1))) := by
            have hrem_nn :
                0 ≤ blockFold b k ((b : ℝ) ^ (k + 1) + (N : ℝ)) /
                  (b : ℝ) ^ (prefixDigits b (k + 1) + (k + 1) * N) :=
              div_nonneg (blockFold_pos hb k (by positivity)).le (by positivity)
            have hinv_nn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left (sub_le_self _ hrem_nn) hinv_nn
  exact Real.tsum_le_of_sum_range_le (fun j => (champTerm_pos hb _).le) hrange

lemma champApprox_error_bounds {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    0 < (champNum b k : ℝ) / (champDen b k : ℝ) - champernowne b ∧
      (champNum b k : ℝ) / (champDen b k : ℝ) - champernowne b <
        3 / (b : ℝ) ^ (prefixDigits b (k + 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hinv_lt : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hb_pos]
    exact_mod_cast (by omega : 1 < b)
  have hfold_pos :
      0 < blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1)) :=
    div_pos (blockFold_pos hb k (by positivity)) (pow_pos hb_pos _)
  have htail_pos := tail_champTerm_pos hb k
  have htail_le := tail_champTerm_le hb k
  have htail_lt :
      (∑' j : ℕ, champTerm b (j + blockStart b (k + 1))) <
        blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1)) :=
    lt_of_le_of_lt htail_le (mul_lt_of_lt_one_left hfold_pos hinv_lt)
  rw [champApprox_sub_champernowne hb k]
  refine ⟨sub_pos.mpr htail_lt, ?_⟩
  have hle3 :
      blockFold b k ((b : ℝ) ^ (k + 1)) / (b : ℝ) ^ (prefixDigits b (k + 1)) ≤
        3 / (b : ℝ) ^ (prefixDigits b (k + 1)) :=
    div_le_div_of_nonneg_right (blockFold_le_three hb k) (by positivity)
  linarith

private lemma two_mul_add_three_le_two_pow (N : ℕ) :
    2 * (N + 4) + 3 ≤ 2 ^ (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hpow : 2 ≤ 2 ^ (N + 4) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ N + 4)
      simpa using this
    rw [show N + 1 + 4 = (N + 4) + 1 by omega, pow_succ']
    omega

lemma champDen_pow_le_b_pow_next {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    (champDen b (N + 4) : ℝ) ^ (b : ℝ) ≤ (b : ℝ) ^ (prefixDigits b (N + 5)) := by
  set k : ℕ := N + 4
  have hb_pos : 0 < b := by omega
  have h1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b hb_pos
  have hden_le : champDen b k ≤ b ^ (prefixDigits b k + 2 * (k + 1)) := by
    unfold champDen
    have hsub_le : (b ^ (k + 1) - 1) ^ 2 ≤ (b ^ (k + 1)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.sub_le _ 1) 2
    have hpow2 : (b ^ (k + 1)) ^ 2 = b ^ (2 * (k + 1)) := by
      rw [← pow_mul, Nat.mul_comm]
    calc
      b ^ (prefixDigits b k) * (b ^ (k + 1) - 1) ^ 2
          ≤ b ^ (prefixDigits b k) * b ^ (2 * (k + 1)) :=
            Nat.mul_le_mul_left _ (hsub_le.trans_eq hpow2)
      _ = b ^ (prefixDigits b k + 2 * (k + 1)) := (pow_add _ _ _).symm
  have hpow_two : 2 * k + 3 ≤ b ^ k :=
    (two_mul_add_three_le_two_pow N).trans (Nat.pow_le_pow_left hb k)
  have hmul_b : 2 * b * (k + 1) + 1 ≤ b ^ (k + 1) := by
    have hlin : 2 * b * (k + 1) + 1 ≤ b * (2 * k + 3) := by nlinarith
    calc
      2 * b * (k + 1) + 1 ≤ b * (2 * k + 3) := hlin
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b hpow_two
      _ = b ^ (k + 1) := (pow_succ' b k).symm
  have hexp_le : b * (prefixDigits b k + 2 * (k + 1)) ≤ prefixDigits b (k + 1) := by
    rw [prefixDigits_recurrence hb k, Nat.mul_add]
    have h2b : b * (2 * (k + 1)) = 2 * b * (k + 1) := by ring
    rw [h2b]
    omega
  have hnat_pow : champDen b k ^ b ≤ b ^ (prefixDigits b (k + 1)) := by
    calc
      champDen b k ^ b
          ≤ (b ^ (prefixDigits b k + 2 * (k + 1))) ^ b := Nat.pow_le_pow_left hden_le b
      _ = b ^ (b * (prefixDigits b k + 2 * (k + 1))) := by
            rw [← pow_mul, Nat.mul_comm]
      _ ≤ b ^ (prefixDigits b (k + 1)) := Nat.pow_le_pow_right hb_pos hexp_le
  have hcast :
      (champDen b k : ℝ) ^ (b : ℝ) = ((champDen b k ^ b : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    rfl
  rw [hcast, show N + 5 = k + 1 by omega]
  exact_mod_cast hnat_pow

lemma le_champDen_add_four {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    N ≤ champDen b (N + 4) := by
  have hb_pos : 0 < b := by omega
  have hpow_pref : 1 ≤ b ^ (prefixDigits b (N + 4)) := Nat.one_le_pow _ b hb_pos
  have hpow_k : N + 4 ≤ b ^ (N + 5) - 1 := by
    have h2 : N + 5 ≤ 2 ^ (N + 5) := by
      have := Nat.lt_pow_self (a := 2) (n := N + 5) (by omega)
      omega
    have hb5 : 2 ^ (N + 5) ≤ b ^ (N + 5) := Nat.pow_le_pow_left hb (N + 5)
    omega
  have hsq : N + 4 ≤ (b ^ (N + 5) - 1) ^ 2 :=
    hpow_k.trans (Nat.le_self_pow (by omega : 2 ≠ 0) _)
  unfold champDen
  calc
    N ≤ N + 4 := by omega
    _ ≤ (b ^ (N + 5) - 1) ^ 2 := hsq
    _ = 1 * (b ^ (N + 5) - 1) ^ 2 := (one_mul _).symm
    _ ≤ b ^ (prefixDigits b (N + 4)) * (b ^ (N + 5) - 1) ^ 2 :=
          Nat.mul_le_mul_right _ hpow_pref

/-- Base-`b` Champernowne constant satisfies `LiouvilleWith (b : ℝ)` for every `b ≥ 2`. -/
theorem champernowne_liouvilleWith (b : ℕ) (hb : 2 ≤ b) :
    LiouvilleWith (b : ℝ) (champernowne b) := by
  refine ⟨3, Filter.frequently_atTop.mpr fun N => ?_⟩
  let k : ℕ := N + 4
  have hden_ge : N ≤ champDen b k := le_champDen_add_four hb N
  have hden_pos : 0 < champDen b k := by
    have := le_champDen_add_four hb N
    unfold champDen
    have h1 : 1 ≤ b ^ (prefixDigits b k) := Nat.one_le_pow _ b (by omega)
    have h2 : 1 ≤ (b ^ (k + 1) - 1) ^ 2 := by
      have : 2 ≤ b ^ (k + 1) := by
        have := Nat.pow_le_pow_left hb (k + 1)
        have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
        omega
      exact Nat.one_le_pow 2 _ (by omega)
    exact Nat.mul_pos h1 h2
  obtain ⟨herr_pos, herr_lt⟩ := champApprox_error_bounds hb k
  have hne : champernowne b ≠ (champNum b k : ℝ) / (champDen b k : ℝ) :=
    ne_of_lt (sub_pos.mp herr_pos)
  have habs_eq :
      |champernowne b - (champNum b k : ℝ) / (champDen b k : ℝ)| =
        (champNum b k : ℝ) / (champDen b k : ℝ) - champernowne b := by
    rw [abs_sub_comm, abs_of_pos herr_pos]
  have hden_pow : (champDen b k : ℝ) ^ (b : ℝ) ≤ (b : ℝ) ^ (prefixDigits b (k + 1)) :=
    champDen_pow_le_b_pow_next hb N
  have hden_pow_pos : (0 : ℝ) < (champDen b k : ℝ) ^ (b : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hden_pos) _
  have hcomp :
      (3 : ℝ) / (b : ℝ) ^ (prefixDigits b (k + 1)) ≤
        3 / (champDen b k : ℝ) ^ (b : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hden_pow_pos hden_pow
  refine ⟨champDen b k, hden_ge, champNum b k, hne, ?_⟩
  rw [habs_eq]
  exact herr_lt.trans_le hcomp

/- Section 5: Unconditional Transcendence Headlines and O3 Controls -/

/-- Every Champernowne constant `champernowne b` in base `b ≥ 3` is transcendental over `ℚ`. -/
theorem transcendental_champernowne (b : ℕ) (hb : 3 ≤ b) :
    Transcendental ℚ (champernowne b) := by
  have hL : LiouvilleWith (b : ℝ) (champernowne b) :=
    champernowne_liouvilleWith b (by omega)
  have hirr : Irrational (champernowne b) :=
    hL.irrational (by exact_mod_cast (by omega : 1 < b))
  intro hAlg
  have hnot_rat : champernowne b ∉ (algebraMap ℚ ℝ).range := by
    rintro ⟨q, hq⟩
    exact hirr ⟨q, by simpa using hq⟩
  have hdeg : 2 ≤ (minpoly ℚ (champernowne b)).natDegree :=
    (minpoly.two_le_natDegree_iff hAlg.isIntegral).mpr hnot_rat
  exact PiTower.Round8RothTheorem.roth_not_liouvilleWith
    (champernowne b) hAlg hdeg (b : ℝ) (by exact_mod_cast (by omega : 2 < b)) hL

/-- Unconditional transcendence of the base-10 Champernowne constant `C_10 = 0.1234567891011...`. -/
theorem transcendental_champernowne_ten :
    Transcendental ℚ (champernowne 10) :=
  transcendental_champernowne 10 (by omega)

/-- O3 numerical control: `champernowne 10` matches `0.12345678910...` on its first 10 decimal digits. -/
theorem o3_champernowne_ten_digits :
    (1234567891 : ℝ) / 10 ^ 10 < champernowne 10 ∧
      champernowne 10 < (1234567892 : ℝ) / 10 ^ 10 := by
  have hb : 2 ≤ 10 := by omega
  have hsplit := (summable_champTerm hb).sum_add_tsum_nat_add 10
  rw [← champernowne_eq_tsum 10] at hsplit
  have h0 : champExp 10 1 = 1 := by decide
  have h1 : champExp 10 2 = 2 := by decide
  have h2 : champExp 10 3 = 3 := by decide
  have h3 : champExp 10 4 = 4 := by decide
  have h4 : champExp 10 5 = 5 := by decide
  have h5 : champExp 10 6 = 6 := by decide
  have h6 : champExp 10 7 = 7 := by decide
  have h7 : champExp 10 8 = 8 := by decide
  have h8 : champExp 10 9 = 9 := by decide
  have h9 : champExp 10 10 = 11 := by decide
  have hsum_pref :
      (∑ m ∈ Finset.range 10, champTerm 10 m) = (1234567891 : ℝ) / 10 ^ 10 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    unfold champTerm
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    norm_num
  have htail_summ : Summable (fun j : ℕ => champTerm 10 (j + 10)) :=
    (summable_nat_add_iff 10).mpr (summable_champTerm hb)
  have htail_pos : 0 < ∑' j : ℕ, champTerm 10 (j + 10) := by
    have hle := htail_summ.le_tsum 0 (fun j _ => (champTerm_pos hb _).le)
    exact lt_of_lt_of_le (champTerm_pos hb _) hle
  have htail_upper : ∑' j : ℕ, champTerm 10 (j + 10) ≤ 1 / (9 * 10 ^ 10) := by
    have hle := tsum_champTerm_add_le hb 10
    rw [h9] at hle
    norm_num at hle ⊢
    exact hle
  rw [← hsplit, hsum_pref]
  constructor <;> linarith

/-- O3 necessity control: every irrational real already satisfies `LiouvilleWith 2 x`, explaining why `b = 2` is not excluded by Roth's theorem and `3 ≤ b` is required. -/
theorem o3_base_two_liouvilleWith_non_excluding :
    ∀ x : ℝ, Irrational x → LiouvilleWith 2 x :=
  fun _ hx => PiTower.Round8ExpRatIrrationalityExponent.liouvilleWith_two_of_irrational hx

end

end PiTower.Staging.W19B3ChampernowneTranscendence
