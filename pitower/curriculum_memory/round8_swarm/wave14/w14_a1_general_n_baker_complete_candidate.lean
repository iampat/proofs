import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.House
import PiTower.Verified.AbstractExpImplications
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.SiegelAndSubharmonicBounds
import PiTower.Verified.TijdemanZeroEstimate

/- General `ν`-logarithm Baker extrapolation (Stage 1): parameter schedule, `bakerPhiN`,
diagonal chain rule, number-field Siegel construction, Schwarz step, and O3 control. -/

namespace PiTower.Staging.W14A1GeneralNBakerStage1

open scoped Polynomial NumberField Function
open Complex Finset Metric NumberField

/- Section 1: General `ν`-Logarithm Parameter Schedule -/

def bakerL0N (ν N : ℕ) : ℕ := N ^ (2 * ν + 3)
def bakerL1N (ν N : ℕ) : ℕ := N ^ (2 * ν)
def bakerT0N (ν N : ℕ) : ℕ := 2 ^ (2 * ν ^ 2) * N ^ (2 * ν + 2)
def bakerS0N (N : ℕ) : ℕ := N ^ 2
def bakerSN (N k : ℕ) : ℕ := N ^ (2 + k)
def bakerTN (ν N k : ℕ) : ℕ := 2 ^ (2 * ν ^ 2 - k) * N ^ (2 * ν + 2)

theorem bakerS_zero_n (N : ℕ) : bakerSN N 0 = bakerS0N N := by simp [bakerSN, bakerS0N]
theorem bakerT_zero_n (ν N : ℕ) : bakerTN ν N 0 = bakerT0N ν N := by simp [bakerTN, bakerT0N]
theorem bakerS_succ_n (N k : ℕ) : bakerSN N (k + 1) = N * bakerSN N k := by
  simp only [bakerSN, show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
theorem bakerT_eq_two_mul_succ_n {ν N k : ℕ} (hk : k < 2 * ν ^ 2) :
    bakerTN ν N k = 2 * bakerTN ν N (k + 1) := by
  dsimp only [bakerTN]; rw [show 2 * ν ^ 2 - k = (2 * ν ^ 2 - (k + 1)) + 1 by omega, pow_succ']; ring
theorem bakerT_le_half_top_n {ν N k : ℕ} (hk : k < 2 * ν ^ 2) :
    bakerTN ν N (k + 1) ≤ 2 ^ (2 * ν ^ 2 - 1) * N ^ (2 * ν + 2) :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem bakerT_ge_base_n (ν N k : ℕ) : N ^ (2 * ν + 2) ≤ bakerTN ν N k :=
  Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
theorem bakerT_final_n (ν N : ℕ) : bakerTN ν N (2 * ν ^ 2) = N ^ (2 * ν + 2) := by simp [bakerTN]
theorem bakerS_final_n (ν N : ℕ) : bakerSN N (2 * ν ^ 2) = N ^ (2 * ν ^ 2 + 2) := by
  simp [bakerSN, add_comm]

/-- Positive control: at `ν = 2`, the general parameter schedule matches Wave 13. -/
theorem baker_params_eq_wave13_at_two (N : ℕ) :
    bakerL0N 2 N = N ^ 7 ∧ bakerL1N 2 N = N ^ 4 ∧ bakerT0N 2 N = 256 * N ^ 6 ∧
    bakerSN N 8 = N ^ 10 ∧ bakerTN 2 N 8 = N ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [bakerL0N, bakerL1N, bakerT0N, bakerSN, bakerTN]

/- Section 2: General Auxiliary Function and Multinomial Diagonal Chain Rule -/

/-- Exact derivative polynomial factor for `z ^ l₀ * exp (l_last * β₀ * z)`. -/
def polyDerivFactor (l₀ l_last m₀ : ℕ) (β₀ z : ℂ) : ℂ :=
  ∑ j ∈ range (m₀ + 1),
    (Nat.choose m₀ j : ℂ) * (Nat.descFactorial l₀ j : ℂ) * z ^ (l₀ - j) * ((l_last : ℂ) * β₀) ^ (m₀ - j)

/-- General `ν = r + 1`-logarithm Baker auxiliary function on the diagonal
`z ↦ (z, lam 0 * z, ..., lam (r - 1) * z)`. -/
noncomputable def bakerPhiN {r : ℕ} (L₀ L₁ : ℕ) (lam : Fin (r + 1) → ℂ) (β₀ : ℂ)
    (β : Fin r → ℂ) (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ)
    (m : Fin (r + 1) → ℕ) (z : ℂ) : ℂ :=
  ∑ l₀ : Fin (L₀ + 1), ∑ l : Fin (r + 1) → Fin (L₁ + 1),
    c l₀ l * polyDerivFactor l₀.1 (l (Fin.last r)).1 (m 0) β₀ z *
      (∏ i : Fin r, (((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i) ^ m i.succ) *
      Complex.exp ((∑ j : Fin (r + 1), ((l j).1 : ℂ) * lam j) * z)

/-- Algebraic expression equal to `bakerPhiN` at integer evaluation points `z = s`. -/
def bakerDerivValN {r : ℕ} (L₀ L₁ : ℕ) (α : Fin (r + 1) → ℂ) (β₀ : ℂ)
    (β : Fin r → ℂ) (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℤ)
    (m : Fin (r + 1) → ℕ) (s : ℕ) : ℂ :=
  ∑ l₀ : Fin (L₀ + 1), ∑ l : Fin (r + 1) → Fin (L₁ + 1),
    (c l₀ l : ℂ) * polyDerivFactor l₀.1 (l (Fin.last r)).1 (m 0) β₀ (s : ℂ) *
      (∏ i : Fin r, (((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i) ^ m i.succ) *
      (∏ j : Fin (r + 1), (α j) ^ ((l j).1 * s))

/-- Evaluates `bakerPhiN` at an integer point `s` as `bakerDerivValN`. -/
theorem bakerPhiN_nat_eq_bakerDerivValN {r L₀ L₁ : ℕ} {lam α : Fin (r + 1) → ℂ} {β₀ : ℂ}
    {β : Fin r → ℂ} (hα : ∀ j, Complex.exp (lam j) = α j)
    (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℤ)
    (m : Fin (r + 1) → ℕ) (s : ℕ) :
    bakerPhiN L₀ L₁ lam β₀ β (fun l₀ l => (c l₀ l : ℂ)) m (s : ℂ) =
      bakerDerivValN L₀ L₁ α β₀ β c m s := by
  simp only [bakerPhiN, bakerDerivValN]
  refine Finset.sum_congr rfl fun l₀ _ => Finset.sum_congr rfl fun l _ => ?_
  have hexp : Complex.exp ((∑ j : Fin (r + 1), ((l j).1 : ℂ) * lam j) * (s : ℂ)) =
      ∏ j : Fin (r + 1), (α j) ^ ((l j).1 * s) := by
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show ((l j).1 : ℂ) * lam j * (s : ℂ) = (((l j).1 * s : ℕ) : ℂ) * lam j by
      push_cast; ring, Complex.exp_nat_mul, hα j]
  rw [hexp]

theorem differentiable_bakerPhiN {r : ℕ} (L₀ L₁ : ℕ) (lam : Fin (r + 1) → ℂ) (β₀ : ℂ)
    (β : Fin r → ℂ) (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ)
    (m : Fin (r + 1) → ℕ) : Differentiable ℂ (bakerPhiN L₀ L₁ lam β₀ β c m) := by
  unfold bakerPhiN polyDerivFactor; fun_prop

private theorem contDiff_bakerPhiN {r : ℕ} (L₀ L₁ : ℕ) (lam : Fin (r + 1) → ℂ) (β₀ : ℂ)
    (β : Fin r → ℂ) (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ)
    (m : Fin (r + 1) → ℕ) (t : ℕ) : ContDiff ℂ t (bakerPhiN L₀ L₁ lam β₀ β c m) := by
  unfold bakerPhiN polyDerivFactor; fun_prop

private theorem pascal_sum_shift (t : ℕ) (G : ℕ → ℂ) :
    (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * G (r + 1)) +
      (∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℂ) * G r) =
      ∑ r ∈ Finset.range (t + 2), (Nat.choose (t + 1) r : ℂ) * G r := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsum : (∑ r ∈ Finset.range t, (Nat.choose t r : ℂ) * G (r + 1)) +
      (∑ r ∈ Finset.range t, (Nat.choose t (r + 1) : ℂ) * G (r + 1)) =
      ∑ r ∈ Finset.range t, (Nat.choose (t + 1) (r + 1) : ℂ) * G (r + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Nat.choose_succ_succ]; push_cast; ring
  linear_combination hsum

private theorem hasDerivAt_descFactorial_pow (l₀ j : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (Nat.descFactorial l₀ j : ℂ) * w ^ (l₀ - j))
      ((Nat.descFactorial l₀ (j + 1) : ℂ) * z ^ (l₀ - (j + 1))) z := by
  by_cases hj : j < l₀
  · refine ((by simpa using hasDerivAt_pow (l₀ - j) z : HasDerivAt (fun w : ℂ => w ^ (l₀ - j)) _ z).const_mul
      (Nat.descFactorial l₀ j : ℂ)).congr_deriv ?_
    rw [show l₀ - j - 1 = l₀ - (j + 1) by omega, Nat.descFactorial_succ, Nat.cast_mul]; ring
  · simp only [show l₀ - j = 0 by omega, pow_zero, mul_one,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l₀ < j + 1), Nat.cast_zero, zero_mul]
    exact hasDerivAt_const z _

private theorem hasDerivAt_polyDerivFactor (l₀ l_last m₀ : ℕ) (β₀ z : ℂ) :
    HasDerivAt (fun w : ℂ => polyDerivFactor l₀ l_last m₀ β₀ w)
      (∑ j ∈ Finset.range (m₀ + 1), (Nat.choose m₀ j : ℂ) * (Nat.descFactorial l₀ (j + 1) : ℂ) *
        z ^ (l₀ - (j + 1)) * ((l_last : ℂ) * β₀) ^ (m₀ - j)) z := by
  unfold polyDerivFactor
  exact (HasDerivAt.fun_sum fun j _ => by
    simpa only [mul_assoc] using
      ((hasDerivAt_descFactorial_pow l₀ j z).const_mul (Nat.choose m₀ j : ℂ)).mul_const (((l_last : ℂ) * β₀) ^ (m₀ - j))).congr_deriv
    (Finset.sum_congr rfl fun j _ => by ring)

private theorem polyDerivFactor_succ_eq (l₀ l_last m₀ : ℕ) (β₀ z : ℂ) :
    (∑ j ∈ range (m₀ + 1), (Nat.choose m₀ j : ℂ) * (Nat.descFactorial l₀ (j + 1) : ℂ) *
        z ^ (l₀ - (j + 1)) * ((l_last : ℂ) * β₀) ^ (m₀ - j)) +
      ((l_last : ℂ) * β₀) * polyDerivFactor l₀ l_last m₀ β₀ z = polyDerivFactor l₀ l_last (m₀ + 1) β₀ z := by
  let G : ℕ → ℂ := fun j => (Nat.descFactorial l₀ j : ℂ) * z ^ (l₀ - j) * ((l_last : ℂ) * β₀) ^ (m₀ + 1 - j)
  have hA : ∑ j ∈ range (m₀ + 1), (Nat.choose m₀ j : ℂ) * (Nat.descFactorial l₀ (j + 1) : ℂ) *
      z ^ (l₀ - (j + 1)) * ((l_last : ℂ) * β₀) ^ (m₀ - j) = ∑ j ∈ range (m₀ + 1), (Nat.choose m₀ j : ℂ) * G (j + 1) :=
    sum_congr rfl fun j _ => by simp only [G, show m₀ + 1 - (j + 1) = m₀ - j by omega]; ring
  have hB : ((l_last : ℂ) * β₀) * polyDerivFactor l₀ l_last m₀ β₀ z = ∑ j ∈ range (m₀ + 1), (Nat.choose m₀ j : ℂ) * G j := by
    simp only [polyDerivFactor, mul_sum]; exact sum_congr rfl fun j hj => by
      have hj_le : j ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hj); simp only [G, show m₀ + 1 - j = (m₀ - j) + 1 by omega, pow_succ']; ring
  rw [hA, hB, show polyDerivFactor l₀ l_last (m₀ + 1) β₀ z = ∑ j ∈ range (m₀ + 2), (Nat.choose (m₀ + 1) j : ℂ) * G j from
    sum_congr rfl fun j _ => by simp only [G]; ring]; exact pascal_sum_shift m₀ G

private theorem freq_decomp {r : ℕ} {lam : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hrel : lam (Fin.last r) = β₀ + ∑ i, β i * lam i.castSucc) (l : Fin (r + 1) → ℕ) :
    (∑ j, (l j : ℂ) * lam j) = (l (Fin.last r) : ℂ) * β₀ + ∑ i, lam i.castSucc * ((l i.castSucc : ℂ) + (l (Fin.last r) : ℂ) * β i) := by
  rw [Fin.sum_univ_castSucc, hrel, mul_add, mul_sum, ← add_assoc,
    add_comm (∑ i : Fin r, (l i.castSucc : ℂ) * lam i.castSucc) ((l (Fin.last r) : ℂ) * β₀), add_assoc, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun i _ => by ring

private def shiftIdx {r : ℕ} (m : Fin (r + 1) → ℕ) (k : Fin (r + 1)) : Fin (r + 1) → ℕ := m + Pi.single k 1

private def diagVec {r : ℕ} (lam : Fin (r + 1) → ℂ) : Fin (r + 1) → ℂ := @Fin.cons r (fun _ => ℂ) (1 : ℂ) (fun i => lam i.castSucc)

private theorem prod_pow_mul_single {r : ℕ} (A : Fin r → ℂ) (m : Fin (r + 1) → ℕ) (i₀ : Fin r) :
    A i₀ * (∏ i, A i ^ m i.succ) = ∏ i, A i ^ shiftIdx m i₀.succ i.succ := by
  rw [← mul_prod_erase univ (fun i => A i ^ m i.succ) (mem_univ i₀),
    ← mul_prod_erase univ (fun i => A i ^ shiftIdx m i₀.succ i.succ) (mem_univ i₀), ← mul_assoc]
  congr 1
  · simp only [shiftIdx, Pi.add_apply, Pi.single_eq_same, pow_succ']
  · exact prod_congr rfl fun i hi => by
      simp only [shiftIdx, Pi.add_apply, Pi.single_eq_of_ne fun h => (mem_erase.mp hi).1 (Fin.succ_inj.mp h), add_zero]

private theorem hasDerivAt_bakerPhiN_term {r : ℕ} {lam : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hrel : lam (Fin.last r) = β₀ + ∑ i, β i * lam i.castSucc) (c_val : ℂ) (l₀ : ℕ) (l m : Fin (r + 1) → ℕ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => c_val * polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ w *
        (∏ i, ((l i.castSucc : ℂ) + (l (Fin.last r) : ℂ) * β i) ^ m i.succ) * Complex.exp ((∑ j, (l j : ℂ) * lam j) * w))
      (∑ k, diagVec lam k * (c_val * polyDerivFactor l₀ (l (Fin.last r)) (shiftIdx m k 0) β₀ z *
        (∏ i, ((l i.castSucc : ℂ) + (l (Fin.last r) : ℂ) * β i) ^ shiftIdx m k i.succ) * Complex.exp ((∑ j, (l j : ℂ) * lam j) * z))) z := by
  let A : Fin r → ℂ := fun i => (l i.castSucc : ℂ) + (l (Fin.last r) : ℂ) * β i
  let P0 : ℂ := ∏ i, A i ^ m i.succ; let freq : ℂ := ∑ j, (l j : ℂ) * lam j
  have hcmul := (((hasDerivAt_polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ z).mul
    ((Complex.hasDerivAt_exp _).comp z (by simpa using (hasDerivAt_id z).const_mul freq))).const_mul (c_val * P0))
  rw [show (fun w : ℂ => c_val * polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ w * P0 * Complex.exp (freq * w)) =
      (fun w : ℂ => c_val * P0 * (polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ w * Complex.exp (freq * w))) by funext w; ring]
  refine hcmul.congr_deriv ?_; dsimp only [Function.comp_def, diagVec]; rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
  have hsum_terms : (∑ i₀ : Fin r, lam i₀.castSucc * (c_val * polyDerivFactor l₀ (l (Fin.last r)) (shiftIdx m i₀.succ 0) β₀ z *
      (∏ i : Fin r, A i ^ shiftIdx m i₀.succ i.succ) * Complex.exp (freq * z))) =
      c_val * polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ z * P0 * Complex.exp (freq * z) * (∑ i₀ : Fin r, lam i₀.castSucc * A i₀) := by
    rw [mul_sum]; exact sum_congr rfl fun i₀ _ => by
      rw [show shiftIdx m i₀.succ 0 = m 0 by simp [shiftIdx, (Fin.succ_ne_zero i₀).symm], ← prod_pow_mul_single A m i₀]; ring
  rw [show shiftIdx m 0 0 = m 0 + 1 by simp [shiftIdx],
    show (∏ i : Fin r, A i ^ shiftIdx m 0 i.succ) = P0 from prod_congr rfl fun i _ => by simp [shiftIdx, Fin.succ_ne_zero], one_mul, hsum_terms]
  linear_combination c_val * P0 * Complex.exp (freq * z) *
    (polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ z * freq_decomp hrel l + polyDerivFactor_succ_eq l₀ (l (Fin.last r)) (m 0) β₀ z)

/-- Diagonal first derivative formula for `bakerPhiN`. -/
theorem hasDerivAt_bakerPhiN {r L₀ L₁ : ℕ} {lam : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hrel : lam (Fin.last r) = β₀ + ∑ i : Fin r, β i * lam i.castSucc)
    (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ) (m : Fin (r + 1) → ℕ) (z : ℂ) :
    HasDerivAt (bakerPhiN L₀ L₁ lam β₀ β c m)
      (∑ k : Fin (r + 1), @Fin.cons r (fun _ => ℂ) (1 : ℂ) (fun i : Fin r => lam i.castSucc) k *
        bakerPhiN L₀ L₁ lam β₀ β c (shiftIdx m k) z) z := by
  unfold bakerPhiN
  refine (HasDerivAt.fun_sum fun l₀ _ => HasDerivAt.fun_sum fun l _ =>
    hasDerivAt_bakerPhiN_term hrel (c l₀ l) l₀.1 (fun j => (l j).1) m z).congr_deriv ?_
  conv_lhs => arg 2; ext l₀; rw [sum_comm]
  rw [sum_comm]; exact sum_congr rfl fun k _ => by dsimp only [diagVec]; simp only [mul_sum]

private def bakerShiftOp {r : ℕ} (v : Fin (r + 1) → ℂ) (k : Fin (r + 1)) : Module.End ℂ ((Fin (r + 1) → ℕ) → ℂ) where
  toFun F m := v k * F (shiftIdx m k)
  map_add' F G := by ext m; simp [mul_add]
  map_smul' a F := by ext m; simp [smul_eq_mul]; ring

private theorem bakerShiftOp_comm {r : ℕ} (v : Fin (r + 1) → ℂ) (j k : Fin (r + 1)) : Commute (bakerShiftOp v j) (bakerShiftOp v k) := by
  ext F m; simp only [mul_apply_eq_comp, bakerShiftOp, LinearMap.coe_mk, AddHom.coe_mk, shiftIdx]
  rw [add_right_comm m (Pi.single k 1) (Pi.single j 1), mul_left_comm]

private theorem bakerShiftOp_pow_apply {r : ℕ} (v : Fin (r + 1) → ℂ) (k : Fin (r + 1)) (a : ℕ)
    (F : (Fin (r + 1) → ℕ) → ℂ) (m : Fin (r + 1) → ℕ) : ((bakerShiftOp v k ^ a) F) m = v k ^ a * F (m + Pi.single k a) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    have hstep : (bakerShiftOp v k) ((bakerShiftOp v k ^ a) F) m = v k * ((bakerShiftOp v k ^ a) F) (m + Pi.single k 1) := rfl
    rw [pow_succ', mul_apply_eq_comp, hstep, ih (m + Pi.single k 1), add_assoc, ← Pi.single_add, Nat.add_comm 1 a, ← mul_assoc, ← pow_succ']

private theorem bakerShiftOp_noncommProd_apply {r : ℕ} (v : Fin (r + 1) → ℂ) (s : Finset (Fin (r + 1))) (α : Fin (r + 1) → ℕ)
    (F : (Fin (r + 1) → ℕ) → ℂ) :
    ∀ (comm : (s : Set (Fin (r + 1))).Pairwise (Commute on fun k => bakerShiftOp v k ^ α k)) (m : Fin (r + 1) → ℕ),
      ((s.noncommProd (fun k => bakerShiftOp v k ^ α k) comm) F) m = (∏ k ∈ s, v k ^ α k) * F (m + ∑ k ∈ s, Pi.single k (α k)) := by
  induction s using cons_induction with
  | empty => intro _ m; simp
  | cons k₀ s hk₀ ih =>
    intro comm m
    have hsub : (s : Set (Fin (r + 1))).Pairwise (Commute on fun k => bakerShiftOp v k ^ α k) := comm.mono fun _ h => mem_cons_of_mem h
    calc ((cons k₀ s hk₀).noncommProd (fun k => bakerShiftOp v k ^ α k) comm F) m
        = v k₀ ^ α k₀ * ((s.noncommProd (fun k => bakerShiftOp v k ^ α k) hsub) F) (m + Pi.single k₀ (α k₀)) := by
          rw [noncommProd_cons, mul_apply_eq_comp, bakerShiftOp_pow_apply]
      _ = v k₀ ^ α k₀ * ((∏ k ∈ s, v k ^ α k) * F ((m + Pi.single k₀ (α k₀)) + ∑ k ∈ s, Pi.single k (α k))) :=
          congrArg (v k₀ ^ α k₀ * ·) (ih hsub (m + Pi.single k₀ (α k₀)))
      _ = (∏ k ∈ cons k₀ s hk₀, v k ^ α k) * F (m + ∑ k ∈ cons k₀ s hk₀, Pi.single k (α k)) := by rw [prod_cons, sum_cons, add_assoc, mul_assoc]

private theorem bakerPhiN_iteratedDeriv_op {r L₀ L₁ : ℕ} {lam : Fin (r + 1) → ℂ} {β₀ : ℂ}
    {β : Fin r → ℂ} (hrel : lam (Fin.last r) = β₀ + ∑ i, β i * lam i.castSucc) (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ) :
    ∀ (t : ℕ) (m : Fin (r + 1) → ℕ) (z : ℂ),
      iteratedDeriv t (bakerPhiN L₀ L₁ lam β₀ β c m) z =
        (((∑ k, bakerShiftOp (diagVec lam) k) ^ t) (fun m' => bakerPhiN L₀ L₁ lam β₀ β c m' z)) m := by
  let D : Module.End ℂ ((Fin (r + 1) → ℕ) → ℂ) := ∑ k, bakerShiftOp (diagVec lam) k
  intro t; induction t with
  | zero => intro m z; simp [iteratedDeriv_zero]
  | succ t ih =>
    intro m z; rw [iteratedDeriv_succ']
    have hderiv_fn : deriv (bakerPhiN L₀ L₁ lam β₀ β c m) = fun w : ℂ => ∑ k, diagVec lam k * bakerPhiN L₀ L₁ lam β₀ β c (shiftIdx m k) w :=
      funext fun w => (hasDerivAt_bakerPhiN hrel c m w).deriv
    rw [hderiv_fn, iteratedDeriv_fun_sum fun k _ => contDiffAt_const.mul (contDiff_bakerPhiN L₀ L₁ lam β₀ β c (shiftIdx m k) t).contDiffAt]
    simp_rw [iteratedDeriv_const_mul_field, fun k => ih (shiftIdx m k) z]; rw [pow_succ', mul_apply_eq_comp]
    change (∑ k, diagVec lam k * ((D ^ t) (fun m' => bakerPhiN L₀ L₁ lam β₀ β c m' z)) (shiftIdx m k)) =
      (D ((D ^ t) (fun m' => bakerPhiN L₀ L₁ lam β₀ β c m' z))) m
    simp only [D, LinearMap.sum_apply, Finset.sum_apply, bakerShiftOp, LinearMap.coe_mk, AddHom.coe_mk]

/-- Exact diagonal chain rule for `bakerPhiN` along `z ↦ (z, lam 0 * z, ..., lam (r - 1) * z)`. -/
theorem iteratedDeriv_bakerPhiN_diagonal {r L₀ L₁ : ℕ} {lam : Fin (r + 1) → ℂ}
    {β₀ : ℂ} {β : Fin r → ℂ} (hrel : lam (Fin.last r) = β₀ + ∑ i : Fin r, β i * lam i.castSucc)
    (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ) :
    ∀ (t : ℕ) (m : Fin (r + 1) → ℕ) (z : ℂ),
      iteratedDeriv t (bakerPhiN L₀ L₁ lam β₀ β c m) z =
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (r + 1))) t,
          (Nat.multinomial Finset.univ α : ℂ) * (∏ i : Fin r, lam i.castSucc ^ α i.succ) *
            bakerPhiN L₀ L₁ lam β₀ β c (m + α) z := by
  intro t m z
  rw [bakerPhiN_iteratedDeriv_op hrel c t m z,
    sum_pow_eq_sum_piAntidiag_of_commute univ (fun k => bakerShiftOp (diagVec lam) k) (fun j _ k _ _ => bakerShiftOp_comm (diagVec lam) j k) t]
  simp only [LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp]; refine sum_congr rfl fun α _ => ?_
  have hmul_nat : ∀ (n : ℕ) (G : (Fin (r + 1) → ℕ) → ℂ), ((n : Module.End ℂ ((Fin (r + 1) → ℕ) → ℂ)) G) m = (n : ℂ) * G m := fun n G => by
    induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, LinearMap.add_apply, Pi.add_apply, show ((1 : Module.End ℂ _) G) m = G m from rfl, ih, Nat.cast_succ, add_mul, one_mul]
  rw [hmul_nat, bakerShiftOp_noncommProd_apply (diagVec lam) univ α,
    show (∑ k, Pi.single k (α k)) = α by ext k; simp [Finset.sum_apply, Pi.single_apply],
    show (∏ k, diagVec lam k ^ α k) = ∏ i : Fin r, lam i.castSucc ^ α i.succ by rw [Fin.prod_univ_succ]; simp [diagVec], mul_assoc]

theorem iteratedDeriv_bakerPhiN_nat_diagonal {r L₀ L₁ : ℕ} {lam α : Fin (r + 1) → ℂ} {β₀ : ℂ}
    {β : Fin r → ℂ} (hα : ∀ j, Complex.exp (lam j) = α j)
    (hrel : lam (Fin.last r) = β₀ + ∑ i : Fin r, β i * lam i.castSucc)
    (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℤ)
    (t : ℕ) (m : Fin (r + 1) → ℕ) (s : ℕ) :
    iteratedDeriv t (bakerPhiN L₀ L₁ lam β₀ β (fun l₀ l => (c l₀ l : ℂ)) m) (s : ℂ) =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (r + 1))) t,
        (Nat.multinomial Finset.univ γ : ℂ) * (∏ i : Fin r, lam i.castSucc ^ γ i.succ) *
          bakerDerivValN L₀ L₁ α β₀ β c (m + γ) s := by
  rw [iteratedDeriv_bakerPhiN_diagonal hrel]; exact sum_congr rfl fun γ _ => by rw [bakerPhiN_nat_eq_bakerDerivValN hα]

theorem iteratedDeriv_bakerPhiN_eq_zero_of_vanish {r L₀ L₁ : ℕ} {lam : Fin (r + 1) → ℂ}
    {β₀ : ℂ} {β : Fin r → ℂ} (hrel : lam (Fin.last r) = β₀ + ∑ i : Fin r, β i * lam i.castSucc)
    (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ) {T : ℕ} {z : ℂ}
    (hvan : ∀ m' : Fin (r + 1) → ℕ, (∑ k : Fin (r + 1), m' k) < T → bakerPhiN L₀ L₁ lam β₀ β c m' z = 0)
    {m : Fin (r + 1) → ℕ} {t : ℕ} (ht : (∑ k : Fin (r + 1), m k) + t < T) :
    iteratedDeriv t (bakerPhiN L₀ L₁ lam β₀ β c m) z = 0 := by
  rw [iteratedDeriv_bakerPhiN_diagonal hrel c t m z]; refine sum_eq_zero fun α hα => ?_
  rw [hvan (m + α) (by rw [show (∑ k, (m + α) k) = (∑ k, m k) + ∑ k, α k by rw [← sum_add_distrib]; rfl, (mem_piAntidiag.mp hα).1]; exact ht), mul_zero]

theorem bakerPhiN_zero_eq_expPoly {r : ℕ} (L₀ L₁ : ℕ) (lam : Fin (r + 1) → ℂ) (β₀ : ℂ)
    (β : Fin r → ℂ) (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℂ) (z : ℂ) :
    bakerPhiN L₀ L₁ lam β₀ β c 0 z =
      ∑ l : Fin (r + 1) → Fin (L₁ + 1),
        (∑ l₀ : Fin (L₀ + 1), Polynomial.C (c l₀ l) * Polynomial.X ^ l₀.1).eval z *
          Complex.exp ((∑ j : Fin (r + 1), ((l j).1 : ℂ) * lam j) * z) := by
  simp only [bakerPhiN, Pi.zero_apply, show ∀ l₀ l_last : ℕ, polyDerivFactor l₀ l_last 0 β₀ z = z ^ l₀ from fun _ _ => by simp [polyDerivFactor],
    pow_zero, prod_const_one, mul_one]; rw [sum_comm]
  exact sum_congr rfl fun l _ => by rw [← Polynomial.coe_evalRingHom, map_sum]; simp [sum_mul]

/- Section 3: Number-Field Algebraic Setup and General Siegel Construction -/

private theorem exists_basis_repr_bound_numberField (K : Type*) [Field K] [NumberField K] [DecidableEq (K →+* ℂ)] :
    ∃ C_b : ℝ, 1 ≤ C_b ∧ ∀ (x : 𝓞 K) (r : K →+* ℂ),
      (|(((RingOfIntegers.basis K).reindex (equivReindex K).symm).repr x r : ℤ)| : ℝ) ≤ C_b * house (algebraMap (𝓞 K) K x) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ (x : 𝓞 K) (r : K →+* ℂ),
      ‖(((integralBasis K).reindex (equivReindex K).symm).repr (x : K) r : ℂ)‖ ≤ c₀ * house (algebraMap (𝓞 K) K x) :=
    ⟨_, fun x r => house.basis_repr_norm_le_const_mul_house K x r⟩
  refine ⟨max 1 c₀, le_max_left _ _, fun x r => ?_⟩
  have h1 := hc₀ x r
  simp only [Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (house_nonneg _))

private theorem exists_ne_zero_int_vec_of_matrix_ringOfIntegers
    {K : Type*} [Field K] [NumberField K] [DecidableEq (K →+* ℂ)] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Matrix ι κ (𝓞 K)) {p q : ℕ} (hp : Fintype.card ι = p) (hq : Fintype.card κ = q)
    (hp_pos : 0 < p) (hpq : 2 * (Module.finrank ℚ K * p) ≤ q) {C_b A : ℝ} (hCb : 1 ≤ C_b) (hA : 1 ≤ A)
    (hCb_bd : ∀ (x : 𝓞 K) (r : K →+* ℂ),
      (|(((RingOfIntegers.basis K).reindex (equivReindex K).symm).repr x r : ℤ)| : ℝ) ≤ C_b * house (algebraMap (𝓞 K) K x))
    (hhouse : ∀ i j, house (algebraMap (𝓞 K) K (a i j)) ≤ A) :
    ∃ c : κ → ℤ, (∃ j, c j ≠ 0) ∧ (∀ j, (|c j| : ℝ) ≤ (q : ℝ) * (2 * C_b * A)) ∧ (∀ i, ∑ j, a i j * (c j : 𝓞 K) = 0) := by
  classical
  let b := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  let M : ι × (K →+* ℂ) → κ → ℤ := fun ir j => b.repr (a ir.1 j) ir.2
  let B : ℕ := Nat.ceil (C_b * A)
  have hB_ge1 : 1 ≤ B := by exact_mod_cast (one_le_mul_of_one_le_of_one_le hCb hA).trans (Nat.le_ceil _)
  have hB_le : (B : ℝ) ≤ 2 * C_b * A := by have := Nat.ceil_lt_add_one (show 0 ≤ C_b * A by positivity); nlinarith
  have hM_bd : ∀ ir j, |M ir j| ≤ (B : ℤ) := fun ⟨i, r⟩ j => by
    exact_mod_cast ((hCb_bd (a i j) r).trans (mul_le_mul_of_nonneg_left (hhouse i j) (by linarith))).trans (Nat.le_ceil _)
  let m : ℕ := Fintype.card (ι × (K →+* ℂ))
  have hm_eq : m = Module.finrank ℚ K * p := by simp only [m, Fintype.card_prod, hp, Embeddings.card, mul_comm]
  have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.mul_pos Module.finrank_pos hp_pos
  have h2m_le_q : 2 * m ≤ q := hm_eq ▸ hpq
  let H : ℕ := q * B; have hqB_pos : 1 ≤ q * B := Nat.mul_pos (by omega) hB_ge1
  have hcard : (Fintype.card κ * B * H + 1) ^ Fintype.card (ι × (K →+* ℂ)) < (H + 1) ^ Fintype.card κ := by
    change (Fintype.card κ * B * H + 1) ^ m < (H + 1) ^ Fintype.card κ; rw [hq]
    apply PiTower.SiegelAndSubharmonicBounds.siegel_height_criterion hqB_pos (by omega)
    calc (q * B) ^ m ≤ (q * B) ^ (q - m) := Nat.pow_le_pow_right hqB_pos (by omega)
      _ < (q * B + 1) ^ (q - m) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
  obtain ⟨c, hc_ne, hc_H, hc_sum⟩ := PiTower.SiegelAndSubharmonicBounds.siegel_pigeonhole_int M B H hM_bd hcard
  refine ⟨c, hc_ne, fun j => ?_, fun i => ?_⟩
  · have h1 : (|c j| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hc_H j
    rw [show (H : ℝ) = (q : ℝ) * (B : ℝ) from by simp [H]] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg q))
  · apply b.repr.injective; ext r; simp only [map_zero, Finsupp.zero_apply]
    have hcoord : (b.coord r) (∑ j, a i j * (c j : 𝓞 K)) = 0 := by
      rw [map_sum]; trans (∑ j, M (i, r) j * c j)
      · exact sum_congr rfl fun j _ => by rw [show a i j * (c j : 𝓞 K) = c j • a i j by rw [zsmul_eq_mul, mul_comm], map_zsmul, smul_eq_mul, b.coord_apply, mul_comm]
      · exact hc_sum (i, r)
    simpa [b.coord_apply] using hcoord

/-- Integer-ring lift of `polyDerivFactor l₀ l_last m₀ β₀ s` multiplied by `qβ₀ ^ m₀`. -/
def polyDerivFactorInt {K : Type*} [Field K] [NumberField K]
    (qβ₀ : ℕ) (β₀_int : 𝓞 K) (l₀ l_last m₀ s : ℕ) : 𝓞 K :=
  ∑ j ∈ range (m₀ + 1), (Nat.choose m₀ j : 𝓞 K) * (Nat.descFactorial l₀ j : 𝓞 K) *
    (s : 𝓞 K) ^ (l₀ - j) * (qβ₀ : 𝓞 K) ^ j * ((l_last : 𝓞 K) * β₀_int) ^ (m₀ - j)

/-- Integer-ring lift of one `(l₀, l)` entry in `bakerDerivValN`. -/
def bakerEntryIntN {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (qα : Fin (r + 1) → ℕ) (qβ₀ : ℕ) (qβ : Fin r → ℕ)
    (α_int : Fin (r + 1) → 𝓞 K) (β₀_int : 𝓞 K) (β_int : Fin r → 𝓞 K)
    (L₁ S : ℕ) (m : Fin (r + 1) → ℕ) (s l₀ : ℕ) (l : Fin (r + 1) → ℕ) : 𝓞 K :=
  polyDerivFactorInt qβ₀ β₀_int l₀ (l (Fin.last r)) (m 0) s *
    (∏ i : Fin r, ((qβ i : 𝓞 K) * (l i.castSucc : 𝓞 K) + (l (Fin.last r) : 𝓞 K) * β_int i) ^ m i.succ) *
    (∏ j : Fin (r + 1), (qα j : 𝓞 K) ^ (L₁ * S - l j * s) * (α_int j) ^ (l j * s))

/-- Common natural denominator clearing `bakerDerivValN` into `𝓞 K`. -/
def bakerDenomN {r : ℕ} (qα : Fin (r + 1) → ℕ) (qβ₀ : ℕ) (qβ : Fin r → ℕ)
    (L₁ S : ℕ) (m : Fin (r + 1) → ℕ) : ℕ :=
  qβ₀ ^ m 0 * (∏ i : Fin r, qβ i ^ m i.succ) * (∏ j : Fin (r + 1), qα j ^ (L₁ * S))

private theorem bakerDenomN_pos {r : ℕ} {qα : Fin (r + 1) → ℕ} {qβ₀ : ℕ} {qβ : Fin r → ℕ}
    (hqα : ∀ j, 1 ≤ qα j) (hqβ₀ : 1 ≤ qβ₀) (hqβ : ∀ i, 1 ≤ qβ i) (L₁ S : ℕ) (m : Fin (r + 1) → ℕ) :
    0 < bakerDenomN qα qβ₀ qβ L₁ S m :=
  Nat.mul_pos (Nat.mul_pos (pow_pos hqβ₀ _) (prod_pos fun i _ => pow_pos (hqβ i) _))
    (prod_pos fun j _ => pow_pos (hqα j) _)

private theorem bakerEntryIntN_val {K : IntermediateField ℚ ℂ} [NumberField K] {r : ℕ}
    {α : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ} {qα : Fin (r + 1) → ℕ} {qβ₀ : ℕ} {qβ : Fin r → ℕ}
    {α_int : Fin (r + 1) → 𝓞 K} {β₀_int : 𝓞 K} {β_int : Fin r → 𝓞 K}
    (hα_v : ∀ j, ((algebraMap (𝓞 K) K (α_int j) : K) : ℂ) = (qα j : ℂ) * α j)
    (hβ₀_v : ((algebraMap (𝓞 K) K β₀_int : K) : ℂ) = (qβ₀ : ℂ) * β₀)
    (hβ_v : ∀ i, ((algebraMap (𝓞 K) K (β_int i) : K) : ℂ) = (qβ i : ℂ) * β i)
    {L₁ S l₀ s : ℕ} {m l : Fin (r + 1) → ℕ} (hl : ∀ j, l j ≤ L₁) (hs : s ≤ S) :
    ((algebraMap (𝓞 K) K (bakerEntryIntN qα qβ₀ qβ α_int β₀_int β_int L₁ S m s l₀ l) : K) : ℂ) =
      (bakerDenomN qα qβ₀ qβ L₁ S m : ℂ) * (polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ (s : ℂ) *
        (∏ i, ((l i.castSucc : ℂ) + (l (Fin.last r) : ℂ) * β i) ^ m i.succ) * (∏ j, α j ^ (l j * s))) := by
  let g : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have hpoly : g (polyDerivFactorInt qβ₀ β₀_int l₀ (l (Fin.last r)) (m 0) s) =
      (qβ₀ : ℂ) ^ m 0 * polyDerivFactor l₀ (l (Fin.last r)) (m 0) β₀ (s : ℂ) := by
    simp only [polyDerivFactorInt, polyDerivFactor, map_sum, map_mul, map_pow, map_natCast, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m 0 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show g β₀_int = (qβ₀ : ℂ) * β₀ from hβ₀_v, ← mul_assoc (l (Fin.last r) : ℂ),
      mul_comm (l (Fin.last r) : ℂ) (qβ₀ : ℂ), mul_assoc (qβ₀ : ℂ), mul_pow]
    linear_combination (Nat.choose (m 0) j : ℂ) * (Nat.descFactorial l₀ j : ℂ) * (s : ℂ) ^ (l₀ - j) *
      ((l (Fin.last r) : ℂ) * β₀) ^ (m 0 - j) * (by rw [← pow_add, Nat.add_sub_of_le hj_le] : (qβ₀ : ℂ) ^ j * (qβ₀ : ℂ) ^ (m 0 - j) = (qβ₀ : ℂ) ^ m 0)
  have hβ_prod : g (∏ i, ((qβ i : 𝓞 K) * (l i.castSucc : 𝓞 K) + (l (Fin.last r) : 𝓞 K) * β_int i) ^ m i.succ) =
      (∏ i, (qβ i : ℂ) ^ m i.succ) * (∏ i, ((l i.castSucc : ℂ) + (l (Fin.last r) : ℂ) * β i) ^ m i.succ) := by
    simp only [map_prod, map_pow, map_add, map_mul, map_natCast, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [show g (β_int i) = (qβ i : ℂ) * β i from hβ_v i, ← mul_pow]; congr 1; ring
  have hα_prod : g (∏ j, (qα j : 𝓞 K) ^ (L₁ * S - l j * s) * (α_int j) ^ (l j * s)) =
      (∏ j, (qα j : ℂ) ^ (L₁ * S)) * (∏ j, α j ^ (l j * s)) := by
    simp only [map_prod, map_mul, map_pow, map_natCast, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      rw [show g (α_int j) = (qα j : ℂ) * α j from hα_v j, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul (hl j) hs)]
  change g (bakerEntryIntN qα qβ₀ qβ α_int β₀_int β_int L₁ S m s l₀ l) = _
  simp only [bakerEntryIntN, map_mul]; rw [hpoly, hβ_prod, hα_prod]; push_cast [bakerDenomN]; ring

private theorem house_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  induction s using Finset.induction with
  | empty => simp only [prod_empty]; simpa using (house_intCast (K := K) 1).le
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha]; exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

private theorem house_bakerEntryIntN_le {K : Type*} [Field K] [NumberField K] {r : ℕ}
    {qα : Fin (r + 1) → ℕ} {qβ₀ : ℕ} {qβ : Fin r → ℕ}
    {α_int : Fin (r + 1) → 𝓞 K} {β₀_int : 𝓞 K} {β_int : Fin r → 𝓞 K} {H₀ : ℝ} (hH₀ : 1 ≤ H₀)
    (hqα : ∀ j, (qα j : ℝ) ≤ H₀) (hqβ₀ : (qβ₀ : ℝ) ≤ H₀) (hqβ : ∀ i, (qβ i : ℝ) ≤ H₀)
    (hhα : ∀ j, house (algebraMap (𝓞 K) K (α_int j)) ≤ H₀)
    (hhβ₀ : house (algebraMap (𝓞 K) K β₀_int) ≤ H₀)
    (hhβ : ∀ i, house (algebraMap (𝓞 K) K (β_int i)) ≤ H₀)
    {L₀ L₁ S T s l₀ : ℕ} {m l : Fin (r + 1) → ℕ} (hL₀ : 1 ≤ L₀) (hL₁ : L₁ ≤ L₀) (hS : 1 ≤ S)
    (hl₀ : l₀ ≤ L₀) (hl : ∀ j, l j ≤ L₁) (hs : s ≤ S) (hm : ∑ k, m k ≤ T) :
    house (algebraMap (𝓞 K) K (bakerEntryIntN qα qβ₀ qβ α_int β₀_int β_int L₁ S m s l₀ l)) ≤
      (2 * (L₀ : ℝ) * H₀) ^ T * (S : ℝ) ^ L₀ * H₀ ^ ((r + 1) * L₁ * S) := by
  let M : ℝ := 2 * (L₀ : ℝ) * H₀; let LH : ℝ := (L₀ : ℝ) * H₀
  have h2LH_ge1 : 1 ≤ M := by have : (1 : ℝ) ≤ L₀ := Nat.one_le_cast.mpr hL₀; dsimp only [M]; nlinarith only [this, hH₀]
  have hnn := house_nonneg (K := K)
  have hml : ∀ {x y : K} {a b : ℝ}, house x ≤ a → house y ≤ b → house (x * y) ≤ a * b :=
    fun hx hy => (house_mul_le _ _).trans (mul_le_mul hx hy (hnn _) ((hnn _).trans hx))
  have hnat : ∀ n : ℕ, house (n : K) = (n : ℝ) := fun n => by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using house_intCast (K := K) (n : ℤ)
  have hpoly : house (algebraMap (𝓞 K) K (polyDerivFactorInt qβ₀ β₀_int l₀ (l (Fin.last r)) (m 0) s)) ≤ M ^ m 0 * (S : ℝ) ^ L₀ := by
    simp only [polyDerivFactorInt, map_sum]; refine (house_sum_le_sum_house _ _).trans ?_
    have hterm : ∀ j ∈ range (m 0 + 1), house (algebraMap (𝓞 K) K ((Nat.choose (m 0) j : 𝓞 K) * (Nat.descFactorial l₀ j : 𝓞 K) *
        (s : 𝓞 K) ^ (l₀ - j) * (qβ₀ : 𝓞 K) ^ j * ((l (Fin.last r) : 𝓞 K) * β₀_int) ^ (m 0 - j))) ≤
        (Nat.choose (m 0) j : ℝ) * LH ^ m 0 * (S : ℝ) ^ L₀ := fun j hj => by
      have hj_le : j ≤ m 0 := Nat.lt_succ_iff.mp (mem_range.mp hj); simp only [map_mul, map_pow, map_natCast]
      have h12 : house ((Nat.choose (m 0) j : K) * (Nat.descFactorial l₀ j : K)) ≤ (Nat.choose (m 0) j : ℝ) * (L₀ : ℝ) ^ j :=
        (house_mul_le _ _).trans <| by
          rw [hnat, hnat]; exact mul_le_mul_of_nonneg_left ((show (Nat.descFactorial l₀ j : ℝ) ≤ (l₀ : ℝ) ^ j by
            exact_mod_cast Nat.descFactorial_le_pow l₀ j).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl₀) j)) (Nat.cast_nonneg _)
      have hs_pow : house ((s : K) ^ (l₀ - j)) ≤ (S : ℝ) ^ L₀ := by
        rw [house_pow, hnat]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _).trans
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr hS) (by omega))
      have hq_pow : house ((qβ₀ : K) ^ j) ≤ H₀ ^ j := by rw [house_pow, hnat]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hqβ₀ j
      have hβ₀_pow : house (((l (Fin.last r) : K) * (algebraMap (𝓞 K) K β₀_int)) ^ (m 0 - j)) ≤ LH ^ (m 0 - j) := by
        rw [house_pow]; exact pow_le_pow_left₀ (hnn _) (hml (by rw [hnat]; exact_mod_cast (hl (Fin.last r)).trans hL₁) hhβ₀) _
      have hm0_eq : (L₀ : ℝ) ^ j * H₀ ^ j * LH ^ (m 0 - j) = LH ^ m 0 := by dsimp only [LH]; rw [← mul_pow, ← pow_add, Nat.add_sub_of_le hj_le]
      exact (hml (hml (hml h12 hs_pow) hq_pow) hβ₀_pow).trans_eq <| by
        rw [show (Nat.choose (m 0) j : ℝ) * (L₀ : ℝ) ^ j * (S : ℝ) ^ L₀ * H₀ ^ j * LH ^ (m 0 - j) =
          (Nat.choose (m 0) j : ℝ) * ((L₀ : ℝ) ^ j * H₀ ^ j * LH ^ (m 0 - j)) * (S : ℝ) ^ L₀ by ring, hm0_eq]
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul, ← sum_mul, show (∑ j ∈ range (m 0 + 1), (Nat.choose (m 0) j : ℝ)) = (2 : ℝ) ^ m 0 by exact_mod_cast Nat.sum_range_choose (m 0),
      ← mul_pow, show 2 * LH = M by dsimp only [M, LH]; ring]
  have hβ_prod : house (algebraMap (𝓞 K) K (∏ i : Fin r, ((qβ i : 𝓞 K) * (l i.castSucc : 𝓞 K) + (l (Fin.last r) : 𝓞 K) * β_int i) ^ m i.succ)) ≤
      M ^ (∑ i : Fin r, m i.succ) := by
    simp only [map_prod, map_pow, map_add, map_mul, map_natCast]; refine (house_prod_le univ _).trans ?_
    have hfac : ∀ i : Fin r, house (((qβ i : K) * (l i.castSucc : K) + (l (Fin.last r) : K) * algebraMap (𝓞 K) K (β_int i)) ^ m i.succ) ≤ M ^ m i.succ := fun i => by
      rw [house_pow]; refine pow_le_pow_left₀ (hnn _) ((house_add_le _ _).trans ?_) _
      calc house ((qβ i : K) * (l i.castSucc : K)) + house ((l (Fin.last r) : K) * algebraMap (𝓞 K) K (β_int i))
          ≤ H₀ * (L₀ : ℝ) + (L₀ : ℝ) * H₀ := add_le_add (hml (by rw [hnat]; exact hqβ i) (by rw [hnat]; exact_mod_cast (hl i.castSucc).trans hL₁))
            (hml (by rw [hnat]; exact_mod_cast (hl (Fin.last r)).trans hL₁) (hhβ i))
        _ = M := by dsimp only [M]; ring
    exact (prod_le_prod₀ (fun _ _ => hnn _) (fun (i : Fin r) _ => hfac i)).trans_eq (prod_pow_eq_pow_sum univ (fun i : Fin r => m i.succ) M)
  have hα_prod : house (algebraMap (𝓞 K) K (∏ j, (qα j : 𝓞 K) ^ (L₁ * S - l j * s) * (α_int j) ^ (l j * s))) ≤ H₀ ^ ((r + 1) * L₁ * S) := by
    simp only [map_prod, map_mul, map_pow, map_natCast]; refine (house_prod_le univ _).trans ?_
    have hfac : ∀ j, house ((qα j : K) ^ (L₁ * S - l j * s) * (algebraMap (𝓞 K) K (α_int j)) ^ (l j * s)) ≤ H₀ ^ (L₁ * S) := fun j =>
      (hml (a := H₀ ^ (L₁ * S - l j * s)) (b := H₀ ^ (l j * s)) (by rw [house_pow, hnat]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hqα j) _)
        (by rw [house_pow]; exact pow_le_pow_left₀ (hnn _) (hhα j) _)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul (hl j) hs)])
    exact (prod_le_prod₀ (fun _ _ => hnn _) (fun j _ => hfac j)).trans_eq (by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]; congr 1; ring)
  have hm_pow : M ^ m 0 * M ^ (∑ i : Fin r, m i.succ) ≤ M ^ T := by rw [← pow_add, ← Fin.sum_univ_succ]; exact pow_le_pow_right₀ h2LH_ge1 hm
  simp only [bakerEntryIntN, map_mul]
  calc _ ≤ M ^ m 0 * (S : ℝ) ^ L₀ * M ^ (∑ i : Fin r, m i.succ) * H₀ ^ ((r + 1) * L₁ * S) := hml (hml hpoly hβ_prod) hα_prod
    _ = (M ^ m 0 * M ^ (∑ i : Fin r, m i.succ)) * (S : ℝ) ^ L₀ * H₀ ^ ((r + 1) * L₁ * S) := by ring
    _ ≤ M ^ T * (S : ℝ) ^ L₀ * H₀ ^ ((r + 1) * L₁ * S) := by gcongr

private theorem exists_baker_nf_setup_n {r : ℕ} {α : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hα : ∀ j, IsAlgebraic ℚ (α j)) (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i)) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (qα : Fin (r + 1) → ℕ) (qβ₀ : ℕ) (qβ : Fin r → ℕ)
      (α_int : Fin (r + 1) → 𝓞 K) (β₀_int : 𝓞 K) (β_int : Fin r → 𝓞 K) (H₀ : ℝ),
      (∀ j, 1 ≤ qα j) ∧ 1 ≤ qβ₀ ∧ (∀ i, 1 ≤ qβ i) ∧
      (∀ j, ((algebraMap (𝓞 K) K (α_int j) : K) : ℂ) = (qα j : ℂ) * α j) ∧
      ((algebraMap (𝓞 K) K β₀_int : K) : ℂ) = (qβ₀ : ℂ) * β₀ ∧
      (∀ i, ((algebraMap (𝓞 K) K (β_int i) : K) : ℂ) = (qβ i : ℂ) * β i) ∧
      1 ≤ H₀ ∧ (∀ j, (qα j : ℝ) ≤ H₀) ∧ (qβ₀ : ℝ) ≤ H₀ ∧ (∀ i, (qβ i : ℝ) ≤ H₀) ∧
      (∀ j, house (algebraMap (𝓞 K) K (α_int j)) ≤ H₀) ∧
      house (algebraMap (𝓞 K) K β₀_int) ≤ H₀ ∧
      (∀ i, house (algebraMap (𝓞 K) K (β_int i)) ≤ H₀) ∧ ‖β₀‖ ≤ H₀ ∧ (∀ i, ‖β i‖ ≤ H₀) := by
  let S : Set ℂ := insert β₀ (Set.range α ∪ Set.range β)
  have : Finite S := (Set.Finite.insert _ ((Set.finite_range α).union (Set.finite_range β))).to_subtype
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> [exact hβ₀.isIntegral; exact (hα j).isIntegral; exact (hβ i).isIntegral]
  have hNF : NumberField K := NumberField.mk
  obtain ⟨qβ₀, hqβ₀, hβ₀_int⟩ := PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral
    (⟨β₀, IntermediateField.subset_adjoin ℚ _ (by simp [S])⟩ : K) hβ₀
  have hα_ex : ∀ j : Fin (r + 1), ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : K) * ⟨α j,
      IntermediateField.subset_adjoin ℚ _ (by simp [S])⟩) :=
    fun j => PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral _ (hα j)
  have hβ_ex : ∀ i : Fin r, ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : K) * ⟨β i,
      IntermediateField.subset_adjoin ℚ _ (by simp [S])⟩) :=
    fun i => PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral _ (hβ i)
  let qα : Fin (r + 1) → ℕ := fun j => Classical.choose (hα_ex j)
  let qβ : Fin r → ℕ := fun i => Classical.choose (hβ_ex i)
  let α_int : Fin (r + 1) → 𝓞 K := fun j => ⟨_, (Classical.choose_spec (hα_ex j)).2⟩
  let β₀_int : 𝓞 K := ⟨_, hβ₀_int⟩
  let β_int : Fin r → 𝓞 K := fun i => ⟨_, (Classical.choose_spec (hβ_ex i)).2⟩
  let h : 𝓞 K → ℝ := fun x => NumberField.house (algebraMap (𝓞 K) K x)
  let fα : Fin (r + 1) → ℝ := fun j => (qα j : ℝ) + h (α_int j); let fβ : Fin r → ℝ := fun i => (qβ i : ℝ) + h (β_int i)
  let Sα : ℝ := ∑ j, fα j; let Sβ : ℝ := ∑ i, fβ i; let H₀ : ℝ := 1 + (qβ₀ : ℝ) + h β₀_int + Sα + Sβ
  have hnn := house_nonneg (K := K)
  have hSα_nn : 0 ≤ Sα := sum_nonneg fun j _ => add_nonneg (Nat.cast_nonneg _) (hnn _)
  have hSβ_nn : 0 ≤ Sβ := sum_nonneg fun i _ => add_nonneg (Nat.cast_nonneg _) (hnn _)
  have hqβ₀_nn : (0 : ℝ) ≤ qβ₀ := Nat.cast_nonneg _; have hhβ₀_nn : 0 ≤ h β₀_int := hnn _
  have hα_s : ∀ j, fα j ≤ Sα := fun j => single_le_sum (f := fα) (fun j _ => add_nonneg (Nat.cast_nonneg _) (hnn _)) (mem_univ j)
  have hβ_s : ∀ i, fβ i ≤ Sβ := fun i => single_le_sum (f := fβ) (fun i _ => add_nonneg (Nat.cast_nonneg _) (hnn _)) (mem_univ i)
  have hqα_ge1 : ∀ j, 1 ≤ qα j := fun j => (Classical.choose_spec (hα_ex j)).1
  have hqβ_ge1 : ∀ i, 1 ≤ qβ i := fun i => (Classical.choose_spec (hβ_ex i)).1
  have hhβ₀_le : house (algebraMap (𝓞 K) K β₀_int) ≤ H₀ := by change h β₀_int ≤ H₀; dsimp only [H₀]; linarith only [hqβ₀_nn, hSα_nn, hSβ_nn]
  have hhβ_le : ∀ i, house (algebraMap (𝓞 K) K (β_int i)) ≤ H₀ := fun i => by
    change h (β_int i) ≤ H₀; have hsi := hβ_s i; dsimp only [H₀, fβ] at hsi ⊢
    linarith only [hsi, (Nat.cast_nonneg (qβ i) : (0 : ℝ) ≤ qβ i), hqβ₀_nn, hhβ₀_nn, hSα_nn]
  have hα_eq : ∀ j, ((algebraMap (𝓞 K) K (α_int j) : K) : ℂ) = (qα j : ℂ) * α j := fun _ => rfl
  have hβ₀_eq : ((algebraMap (𝓞 K) K β₀_int : K) : ℂ) = (qβ₀ : ℂ) * β₀ := rfl
  have hβ_eq : ∀ i, ((algebraMap (𝓞 K) K (β_int i) : K) : ℂ) = (qβ i : ℂ) * β i := fun _ => rfl
  have hnorm_bd : ∀ {q : ℕ} {x : ℂ} {x_int : 𝓞 K}, 1 ≤ q →
      ((algebraMap (𝓞 K) K x_int : K) : ℂ) = (q : ℂ) * x → house (algebraMap (𝓞 K) K x_int) ≤ H₀ → ‖x‖ ≤ H₀ := by
    intro q x x_int hq hx_eq hhx
    have hemb : ‖((q : ℂ) * x)‖ ≤ house (algebraMap (𝓞 K) K x_int) := by
      simpa [hx_eq] using norm_embedding_le_house (algebraMap (𝓞 K) K x_int) K.val.toRingHom
    rw [norm_mul, Complex.norm_natCast] at hemb
    exact (le_mul_of_one_le_left (norm_nonneg x) (Nat.one_le_cast.mpr hq)).trans (hemb.trans hhx)
  exact ⟨K, hNF, qα, qβ₀, qβ, α_int, β₀_int, β_int, H₀, hqα_ge1, hqβ₀, hqβ_ge1, hα_eq, hβ₀_eq, hβ_eq,
    by dsimp only [H₀]; linarith only [hqβ₀_nn, hhβ₀_nn, hSα_nn, hSβ_nn],
    fun j => by have hsj := hα_s j; dsimp only [H₀, fα] at hsj ⊢; linarith only [hsj, hnn (algebraMap (𝓞 K) K (α_int j)), hqβ₀_nn, hhβ₀_nn, hSβ_nn],
    by dsimp only [H₀]; linarith only [hhβ₀_nn, hSα_nn, hSβ_nn],
    fun i => by have hsi := hβ_s i; dsimp only [H₀, fβ] at hsi ⊢; linarith only [hsi, hnn (algebraMap (𝓞 K) K (β_int i)), hqβ₀_nn, hhβ₀_nn, hSα_nn],
    fun j => by change h (α_int j) ≤ H₀; have hsj := hα_s j; dsimp only [H₀, fα] at hsj ⊢; linarith only [hsj, (Nat.cast_nonneg (qα j) : (0 : ℝ) ≤ qα j), hqβ₀_nn, hhβ₀_nn, hSβ_nn],
    hhβ₀_le, hhβ_le, hnorm_bd hqβ₀ hβ₀_eq hhβ₀_le, fun i => hnorm_bd (hqβ_ge1 i) (hβ_eq i) (hhβ_le i)⟩

private theorem one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have h3 : Real.exp 1 < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  simpa using (Real.log_lt_log (Real.exp_pos 1) h3).le

private theorem baker_Q_cnt_le_n {ν N : ℕ} (hN : 3 ≤ N) :
    ((bakerL0N ν N + 1) * (bakerL1N ν N + 1) ^ ν : ℕ) ≤ N ^ (2 * ν ^ 2 + 3 * ν + 4) := by
  have hN1 : 1 ≤ N := by omega
  have h1 : N ^ (2 * ν + 3) + 1 ≤ 2 * N ^ (2 * ν + 3) := by have := Nat.one_le_pow (2 * ν + 3) N hN1; omega
  have h2 : N ^ (2 * ν) + 1 ≤ 2 * N ^ (2 * ν) := by have := Nat.one_le_pow (2 * ν) N hN1; omega
  have hpow : 2 ^ (ν + 1) ≤ N ^ (ν + 1) := Nat.pow_le_pow_left (by omega) (ν + 1)
  calc (bakerL0N ν N + 1) * (bakerL1N ν N + 1) ^ ν
      ≤ (2 * N ^ (2 * ν + 3)) * (2 * N ^ (2 * ν)) ^ ν := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 ν)
    _ = 2 ^ (ν + 1) * (N ^ (2 * ν + 3) * N ^ (2 * ν * ν)) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ N ^ (ν + 1) * (N ^ (2 * ν + 3) * N ^ (2 * ν * ν)) := Nat.mul_le_mul_right _ hpow
    _ = N ^ (2 * ν ^ 2 + 3 * ν + 4) := by rw [← pow_add, ← pow_add]; congr 1; ring

private theorem baker_log_Q_le_n {ν Q N : ℕ} (hQ_pos : 0 < Q)
    (hQ_le : Q ≤ N ^ (2 * ν ^ 2 + 3 * ν + 4)) (hN3 : 3 ≤ N) (k : ℕ) :
    Real.log (Q : ℝ) ≤ ((2 * ν ^ 2 + 3 * ν + 4 : ℕ) : ℝ) * ((N : ℝ) ^ (2 * ν + 3 + k) * Real.log (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hl : Real.log (Q : ℝ) ≤ ((2 * ν ^ 2 + 3 * ν + 4 : ℕ) : ℝ) * Real.log (N : ℝ) :=
    (Real.log_le_log (Nat.cast_pos.mpr hQ_pos) (by exact_mod_cast hQ_le :
      (Q : ℝ) ≤ (N : ℝ) ^ (2 * ν ^ 2 + 3 * ν + 4))).trans_eq (by rw [Real.log_pow])
  have h1 := le_mul_of_one_le_left (Real.log_nonneg (Nat.one_le_cast.mpr hQ_pos)) (one_le_pow₀ (n := 2 * ν + 3 + k) hN1)
  have h2 := mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : 0 ≤ (N : ℝ)) (2 * ν + 3 + k))
  linarith only [h1, h2]

private theorem baker_mul_log_2L0H0_le_n {ν N k : ℕ} {T H₀ cT : ℝ}
    (hN3 : 3 ≤ N) (hH₀ : 1 ≤ H₀) (hT_nn : 0 ≤ T) (hT : T ≤ cT * (N : ℝ) ^ (2 * ν + 3 + k)) :
    T * Real.log (2 * (bakerL0N ν N : ℝ) * H₀) ≤
      cT * (Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ)) * ((N : ℝ) ^ (2 * ν + 3 + k) * Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
  have hlog2H₀ : 0 ≤ Real.log (2 * H₀) := Real.log_nonneg (by linarith)
  have hsplit : Real.log (2 * (bakerL0N ν N : ℝ) * H₀) = Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ) * Real.log (N : ℝ) := by
    rw [show 2 * (bakerL0N ν N : ℝ) * H₀ = (2 * H₀) * (N : ℝ) ^ (2 * ν + 3) by dsimp only [bakerL0N]; push_cast; ring,
      Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hbd : Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ) * Real.log (N : ℝ) ≤
      (Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ)) * Real.log (N : ℝ) := by nlinarith only [hlog2H₀, hlogN]
  have h1 := mul_le_mul_of_nonneg_left hbd hT_nn
  have h2 := mul_le_mul_of_nonneg_right hT (mul_nonneg (add_nonneg hlog2H₀ (Nat.cast_nonneg (2 * ν + 3))) (by linarith : 0 ≤ Real.log (N : ℝ)))
  rw [hsplit]; exact (h1.trans h2).trans_eq (by ring)

/-- Number-field Siegel construction over `𝒪 K` producing nonzero integer coefficients
bounded by `exp (C * N ^ (2 * ν + 3) * log N)` such that `bakerDerivValN` vanishes
for `∑ k, m k < bakerT0N ν N` and `s < bakerS0N N`. -/
theorem exists_baker_aux_coeffs_n {r : ℕ} {α : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hα : ∀ j : Fin (r + 1), IsAlgebraic ℚ (α j))
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i : Fin r, IsAlgebraic ℚ (β i)) :
    ∃ (N₀ : ℕ) (C : ℝ), 3 ≤ N₀ ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ c : Fin (bakerL0N (r + 1) N + 1) → (Fin (r + 1) → Fin (bakerL1N (r + 1) N + 1)) → ℤ,
        (∃ l₀ l, c l₀ l ≠ 0) ∧
        (∀ l₀ l, (|c l₀ l| : ℝ) ≤ Real.exp (C * (N : ℝ) ^ (2 * (r + 1) + 3) * Real.log (N : ℝ))) ∧
        (∀ (m : Fin (r + 1) → ℕ) (s : ℕ), (∑ k : Fin (r + 1), m k) < bakerT0N (r + 1) N → s < bakerS0N N →
          bakerDerivValN (bakerL0N (r + 1) N) (bakerL1N (r + 1) N) α β₀ β c m s = 0) := by
  classical
  let ν : ℕ := r + 1
  obtain ⟨K, hNF, qα, qβ₀, qβ, α_int, β₀_int, β_int, H₀,
    hqα_ge1, hqβ₀_ge1, hqβ_ge1, hα_v, hβ₀_v, hβ_v, hH₀_ge1,
    hqα_le, hqβ₀_le, hqβ_le, hhα_le, hhβ₀_le, hhβ_le, -, -⟩ := exists_baker_nf_setup_n hα hβ₀ hβ
  let d : ℕ := Module.finrank ℚ K
  obtain ⟨C_b, hCb_ge1, hCb_bd⟩ := exists_basis_repr_bound_numberField K
  let N₀ : ℕ := max 3 (2 ^ (2 * ν ^ 3 + 1) * d)
  let C : ℝ := ((2 * ν ^ 2 + 3 * ν + 4 : ℕ) : ℝ) + Real.log (2 * C_b) +
    ((2 ^ (2 * ν ^ 2) : ℕ) : ℝ) * (Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ)) + 2 + (ν : ℝ) * Real.log H₀
  have hC_pos : 0 < C := by
    have := Real.log_nonneg (show 1 ≤ 2 * C_b by linarith); have := Real.log_nonneg (show 1 ≤ 2 * H₀ by linarith)
    have := Real.log_nonneg hH₀_ge1; dsimp only [C]; positivity
  refine ⟨N₀, C, le_max_left _ _, hC_pos, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN; have hNd : 2 ^ (2 * ν ^ 3 + 1) * d ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := by omega
  let L₀ := bakerL0N ν N; let L₁ := bakerL1N ν N; let T₀ := bakerT0N ν N; let S₀ := bakerS0N N
  have hL₀_ge1 : 1 ≤ L₀ := Nat.one_le_pow _ N hN_pos; have hS₀_ge1 : 1 ≤ S₀ := Nat.one_le_pow 2 N hN_pos
  have hL₁_le_L₀ : L₁ ≤ L₀ := Nat.pow_le_pow_right hN_pos (by omega)
  let ι := Fin S₀ × (Fin ν → Fin T₀); let κ := Fin (L₀ + 1) × (Fin ν → Fin (L₁ + 1))
  let mat : Matrix ι κ (𝓞 K) := fun sm l =>
    if (∑ k : Fin ν, (sm.2 k).1) < T₀ then
      bakerEntryIntN qα qβ₀ qβ α_int β₀_int β_int L₁ S₀ (fun k => (sm.2 k).1) sm.1.1 l.1.1 (fun k => (l.2 k).1)
    else 0
  let A : ℝ := (2 * (L₀ : ℝ) * H₀) ^ T₀ * (S₀ : ℝ) ^ L₀ * H₀ ^ (ν * L₁ * S₀)
  have hA_ge1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [Nat.one_le_cast (α := ℝ).mpr hL₀_ge1]))
      (one_le_pow₀ (Nat.one_le_cast.mpr hS₀_ge1))) (one_le_pow₀ hH₀_ge1)
  have hhouse_mat : ∀ sm l, house (algebraMap (𝓞 K) K (mat sm l)) ≤ A := by
    rintro ⟨s, m⟩ ⟨l₀, l⟩; dsimp only [mat]; split_ifs with hm
    · exact house_bakerEntryIntN_le hH₀_ge1 hqα_le hqβ₀_le hqβ_le hhα_le hhβ₀_le hhβ_le
        hL₀_ge1 hL₁_le_L₀ hS₀_ge1 (Nat.le_of_lt_succ l₀.2) (fun j => Nat.le_of_lt_succ (l j).2) s.2.le hm.le
    · rw [map_zero, show (0 : K) = ((0 : ℤ) : K) by simp, house_intCast]; simp; linarith
  have hp_pos : 0 < S₀ * T₀ ^ ν := Nat.mul_pos hS₀_ge1 (pow_pos (by dsimp only [T₀, bakerT0N]; positivity) ν)
  have hpq : 2 * (Module.finrank ℚ K * (S₀ * T₀ ^ ν)) ≤ (L₀ + 1) * (L₁ + 1) ^ ν :=
    calc _ = (2 ^ (2 * ν ^ 3 + 1) * d) * N ^ (2 * ν ^ 2 + 2 * ν + 2) := by
          dsimp only [d, S₀, T₀, bakerS0N, bakerT0N]; rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * ν ^ 2 * ν = 2 * ν ^ 3 by ring,
            show (2 * ν + 2) * ν = 2 * ν ^ 2 + 2 * ν by ring, pow_succ', pow_add]; ring
      _ ≤ N * N ^ (2 * ν ^ 2 + 2 * ν + 2) := Nat.mul_le_mul_right _ hNd
      _ = N ^ (2 * ν + 3) * (N ^ (2 * ν)) ^ ν := by rw [← pow_succ', ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) ν)
  obtain ⟨c_flat, hc_ne, hc_bd, hc_sum⟩ := exists_ne_zero_int_vec_of_matrix_ringOfIntegers mat
    (by simp [ι, Fintype.card_prod]) (by simp [κ, Fintype.card_prod]) hp_pos hpq hCb_ge1 hA_ge1 hCb_bd hhouse_mat
  let c : Fin (L₀ + 1) → (Fin ν → Fin (L₁ + 1)) → ℤ := fun l₀ l => c_flat (l₀, l)
  refine ⟨c, by rcases hc_ne with ⟨⟨l₀, l⟩, hl⟩; exact ⟨l₀, l, hl⟩, ?_, ?_⟩
  · intro l₀ l
    have hlogN := one_le_log_of_three_le hN3; have hlogN0 : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlogN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    let Q_cnt : ℕ := (L₀ + 1) * (L₁ + 1) ^ ν; let Mpow : ℝ := (N : ℝ) ^ (2 * ν + 3) * Real.log (N : ℝ)
    have hQ_pos : 0 < Q_cnt := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) ν)
    have hlogQ : Real.log (Q_cnt : ℝ) ≤ ((2 * ν ^ 2 + 3 * ν + 4 : ℕ) : ℝ) * Mpow := by
      simpa only [Nat.add_zero] using baker_log_Q_le_n hQ_pos (baker_Q_cnt_le_n hN3) hN3 0
    have hlogCb : Real.log (2 * C_b) ≤ Real.log (2 * C_b) * Mpow := by
      have := Real.log_nonneg (show 1 ≤ 2 * C_b by linarith)
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2 * ν + 3) hN1) hlogN; dsimp only [Mpow]; nlinarith
    have hlogA : Real.log A = (T₀ : ℝ) * Real.log (2 * (L₀ : ℝ) * H₀) + (L₀ : ℝ) * Real.log (S₀ : ℝ) + ((ν * L₁ * S₀ : ℕ) : ℝ) * Real.log H₀ := by
      dsimp only [A]; rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have hT₀_le : (T₀ : ℝ) ≤ ((2 ^ (2 * ν ^ 2) : ℕ) : ℝ) * (N : ℝ) ^ (2 * ν + 3 + 0) :=
      (show (T₀ : ℝ) = ((2 ^ (2 * ν ^ 2) : ℕ) : ℝ) * (N : ℝ) ^ (2 * ν + 2) by dsimp only [T₀, bakerT0N]; push_cast; rfl).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) (Nat.cast_nonneg _))
    have hterm1 : (T₀ : ℝ) * Real.log (2 * (L₀ : ℝ) * H₀) ≤ ((2 ^ (2 * ν ^ 2) : ℕ) : ℝ) * (Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ)) * Mpow := by
      simpa only [Nat.add_zero] using baker_mul_log_2L0H0_le_n (k := 0) hN3 hH₀_ge1 (Nat.cast_nonneg T₀) hT₀_le
    have hterm2 : (L₀ : ℝ) * Real.log (S₀ : ℝ) = 2 * Mpow := by
      dsimp only [Mpow]; rw [show (S₀ : ℝ) = (N : ℝ) ^ 2 by dsimp only [S₀, bakerS0N]; push_cast; rfl,
        show (L₀ : ℝ) = (N : ℝ) ^ (2 * ν + 3) by dsimp only [L₀, bakerL0N]; push_cast; rfl, Real.log_pow]; push_cast; ring
    have hterm3 : ((ν * L₁ * S₀ : ℕ) : ℝ) * Real.log H₀ ≤ (ν : ℝ) * Real.log H₀ * Mpow := by
      have hnn := Real.log_nonneg hH₀_ge1; let p3 : ℝ := (N : ℝ) ^ (2 * ν + 3)
      rw [show ((ν * L₁ * S₀ : ℕ) : ℝ) = (ν : ℝ) * (N : ℝ) ^ (2 * ν + 2) by dsimp only [L₁, S₀, bakerL1N, bakerS0N]; push_cast; rw [mul_assoc (ν : ℝ), ← pow_add]]
      have h23 : (N : ℝ) ^ (2 * ν + 2) ≤ p3 := pow_le_pow_right₀ hN1 (by omega)
      calc (ν : ℝ) * (N : ℝ) ^ (2 * ν + 2) * Real.log H₀ ≤ (ν : ℝ) * p3 * Real.log H₀ := by gcongr
        _ ≤ (ν : ℝ) * p3 * (Real.log H₀ * Real.log (N : ℝ)) := by gcongr; exact le_mul_of_one_le_right hnn hlogN
        _ = (ν : ℝ) * Real.log H₀ * Mpow := by dsimp only [p3, Mpow]; ring
    have htot : Real.log ((Q_cnt : ℝ) * (2 * C_b * A)) ≤ C * Mpow := by
      rw [Real.log_mul (Nat.cast_pos.mpr hQ_pos).ne' (by positivity), Real.log_mul (by linarith) (by positivity), hlogA]; dsimp only [C]; linarith
    exact ((hc_bd (l₀, l)).trans (Real.exp_log (by positivity)).symm.le).trans (Real.exp_le_exp.mpr (htot.trans_eq (by dsimp only [Mpow]; ring)))
  · intro m s hm hs
    have hm_each : ∀ k : Fin (r + 1), m k < T₀ := fun k => (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans_lt hm
    have hC := congrArg (fun x : 𝓞 K => (K.val (algebraMap (𝓞 K) K x) : ℂ)) (hc_sum (⟨s, hs⟩, fun k : Fin (r + 1) => ⟨m k, hm_each k⟩))
    simp only [map_zero, map_sum, map_mul, map_intCast] at hC
    have hterm : ∀ (l₀ : Fin (L₀ + 1)) (l : Fin (r + 1) → Fin (L₁ + 1)),
        (K.val (algebraMap (𝓞 K) K (mat (⟨s, hs⟩, fun k : Fin (r + 1) => ⟨m k, hm_each k⟩) (l₀, l))) : ℂ) =
          (bakerDenomN qα qβ₀ qβ L₁ S₀ m : ℂ) * (polyDerivFactor l₀.1 (l (Fin.last r)).1 (m 0) β₀ (s : ℂ) *
            (∏ i, (((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i) ^ m i.succ) * (∏ j, α j ^ ((l j).1 * s))) := fun l₀ l => by
      dsimp only [mat]; split_ifs with hm'
      · exact bakerEntryIntN_val hα_v hβ₀_v hβ_v (m := m) (l := fun j => (l j).1) (fun j => Nat.le_of_lt_succ (l j).2) hs.le
      · exact absurd hm hm'
    rw [Fintype.sum_prod_type] at hC; simp_rw [hterm] at hC
    have hD_pos := bakerDenomN_pos hqα_ge1 hqβ₀_ge1 hqβ_ge1 L₁ S₀ m
    have hfact : (bakerDenomN qα qβ₀ qβ L₁ S₀ m : ℂ) * bakerDerivValN L₀ L₁ α β₀ β c m s = 0 := by
      rw [← hC, bakerDerivValN]; simp only [mul_sum]
      exact sum_congr rfl fun l₀ _ => sum_congr rfl fun l _ => by dsimp only [c]; ring
    exact (mul_eq_zero.mp hfact).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

/- Section 4: Stage-1 Schwarz Extrapolation Step -/

private theorem norm_polyDerivFactor_le {l₀ l_last m₀ L₀ L₁ : ℕ} {β₀ w : ℂ} {H₀ R : ℝ}
    (hL₁ : L₁ ≤ L₀) (hH₀ : 1 ≤ H₀) (hβ₀ : ‖β₀‖ ≤ H₀) (hR : 1 ≤ R) (hw : ‖w‖ ≤ R)
    (hl₀ : l₀ ≤ L₀) (hl_last : l_last ≤ L₁) :
    ‖polyDerivFactor l₀ l_last m₀ β₀ w‖ ≤ (2 * (L₀ : ℝ) * H₀) ^ m₀ * R ^ L₀ := by
  unfold polyDerivFactor; let LH : ℝ := (L₀ : ℝ) * H₀
  have hsum : ∑ j ∈ Finset.range (m₀ + 1),
      ‖(Nat.choose m₀ j : ℂ) * (Nat.descFactorial l₀ j : ℂ) * w ^ (l₀ - j) * ((l_last : ℂ) * β₀) ^ (m₀ - j)‖ ≤
      ∑ j ∈ Finset.range (m₀ + 1), (Nat.choose m₀ j : ℝ) * LH ^ m₀ * R ^ L₀ :=
    Finset.sum_le_sum fun j hj => by
      have hj_le : j ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      have hdf : (Nat.descFactorial l₀ j : ℝ) ≤ LH ^ j :=
        ((by exact_mod_cast Nat.descFactorial_le_pow l₀ j : (Nat.descFactorial l₀ j : ℝ) ≤ (l₀ : ℝ) ^ j).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl₀ : (l₀ : ℝ) ≤ (L₀ : ℝ)) j)).trans
          (by dsimp only [LH]; rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH₀))
      have hw_pow : ‖w‖ ^ (l₀ - j) ≤ R ^ L₀ :=
        (pow_le_pow_left₀ (norm_nonneg w) hw _).trans (pow_le_pow_right₀ hR (by omega))
      have hβ_pow : ((l_last : ℝ) * ‖β₀‖) ^ (m₀ - j) ≤ LH ^ (m₀ - j) := pow_le_pow_left₀ (by positivity)
        (mul_le_mul (by exact_mod_cast hl_last.trans hL₁) hβ₀ (norm_nonneg _) (Nat.cast_nonneg L₀)) _
      have hm₀ : LH ^ j * LH ^ (m₀ - j) = LH ^ m₀ := by rw [← pow_add, Nat.add_sub_of_le hj_le]
      calc _ ≤ (Nat.choose m₀ j : ℝ) * LH ^ j * R ^ L₀ * LH ^ (m₀ - j) := by gcongr
        _ = (Nat.choose m₀ j : ℝ) * LH ^ m₀ * R ^ L₀ := by rw [← hm₀]; ring
  refine (norm_sum_le _ _).trans (hsum.trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    show (∑ j ∈ Finset.range (m₀ + 1), (Nat.choose m₀ j : ℝ)) = (2 : ℝ) ^ m₀ by
      exact_mod_cast Nat.sum_range_choose m₀, ← mul_pow]
  dsimp only [LH]; ring

private theorem norm_bakerPhiN_le_on_circle {r L₀ L₁ T : ℕ} {lam : Fin (r + 1) → ℂ}
    {β₀ : ℂ} {β : Fin r → ℂ} {w : ℂ} {H₀ R B_c : ℝ}
    (c : Fin (L₀ + 1) → (Fin (r + 1) → Fin (L₁ + 1)) → ℤ) (m : Fin (r + 1) → ℕ)
    (hL₀ : 1 ≤ L₀) (hL₁ : L₁ ≤ L₀) (hH₀ : 1 ≤ H₀) (hβ₀ : ‖β₀‖ ≤ H₀) (hβ : ∀ i, ‖β i‖ ≤ H₀)
    (hR : 1 ≤ R) (hw : ‖w‖ = R) (hm : ∑ k : Fin (r + 1), m k ≤ T) (hBc : 0 ≤ B_c)
    (hc_bd : ∀ l₀ l, (|c l₀ l| : ℝ) ≤ B_c) :
    ‖bakerPhiN L₀ L₁ lam β₀ β (fun l₀ l => (c l₀ l : ℂ)) m w‖ ≤
      (((L₀ + 1) * (L₁ + 1) ^ (r + 1) : ℕ) : ℝ) * B_c * (2 * (L₀ : ℝ) * H₀) ^ T *
        R ^ L₀ * Real.exp ((L₁ : ℝ) * (∑ j : Fin (r + 1), ‖lam j‖) * R) := by
  let M : ℝ := 2 * (L₀ : ℝ) * H₀; let Λ : ℝ := ∑ j : Fin (r + 1), ‖lam j‖
  let M_bd : ℝ := B_c * M ^ T * R ^ L₀ * Real.exp ((L₁ : ℝ) * Λ * R)
  have hL₀1 : (1 : ℝ) ≤ (L₀ : ℝ) := Nat.one_le_cast.mpr hL₀
  have h2LH1 : 1 ≤ M := by dsimp only [M]; nlinarith only [hL₀1, hH₀]
  have hterm : ∀ (l₀ : Fin (L₀ + 1)) (l : Fin (r + 1) → Fin (L₁ + 1)),
      ‖(c l₀ l : ℂ) * polyDerivFactor l₀.1 (l (Fin.last r)).1 (m 0) β₀ w *
        (∏ i : Fin r, (((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i) ^ m i.succ) *
        Complex.exp ((∑ j : Fin (r + 1), ((l j).1 : ℂ) * lam j) * w)‖ ≤ M_bd := fun l₀ l => by
    simp only [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_exp, norm_prod]
    have hpf : ‖polyDerivFactor l₀.1 (l (Fin.last r)).1 (m 0) β₀ w‖ ≤ M ^ m 0 * R ^ L₀ :=
      norm_polyDerivFactor_le hL₁ hH₀ hβ₀ hR hw.le (Nat.le_of_lt_succ l₀.2) (Nat.le_of_lt_succ (l (Fin.last r)).2)
    have hlin_fac : ∀ i : Fin r, ‖((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i‖ ^ m i.succ ≤ M ^ m i.succ := fun i => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      calc ‖((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i‖
          ≤ ((l i.castSucc).1 : ℝ) + ((l (Fin.last r)).1 : ℝ) * ‖β i‖ :=
            (norm_add_le _ _).trans_eq <| by simp only [norm_mul, Complex.norm_natCast]
        _ ≤ (L₀ : ℝ) + (L₀ : ℝ) * H₀ := by
            have := hβ i; have hli : ((l i.castSucc).1 : ℝ) ≤ L₀ := by exact_mod_cast (Nat.le_of_lt_succ (l i.castSucc).2).trans hL₁
            have hll : ((l (Fin.last r)).1 : ℝ) ≤ L₀ := by exact_mod_cast (Nat.le_of_lt_succ (l (Fin.last r)).2).trans hL₁
            gcongr
        _ ≤ M := by dsimp only [M]; nlinarith [hL₀1, hH₀]
    have hprod_bd : (∏ i : Fin r, ‖((l i.castSucc).1 : ℂ) + ((l (Fin.last r)).1 : ℂ) * β i‖ ^ m i.succ) ≤ M ^ (∑ i : Fin r, m i.succ) :=
      (prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) (fun (i : Fin r) _ => hlin_fac i)).trans_eq
        (prod_pow_eq_pow_sum univ (fun i : Fin r => m i.succ) M)
    have hexp : Real.exp (((∑ j, ((l j).1 : ℂ) * lam j) * w).re) ≤ Real.exp ((L₁ : ℝ) * Λ * R) :=
      Real.exp_le_exp.mpr <| by
        have hlam_sum : (∑ j, ((l j).1 : ℝ) * ‖lam j‖) ≤ (L₁ : ℝ) * Λ := by
          rw [mul_sum]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (l j).2) (norm_nonneg _)
        calc _ ≤ ‖(∑ j, ((l j).1 : ℂ) * lam j) * w‖ := re_le_norm _
          _ = ‖∑ j, ((l j).1 : ℂ) * lam j‖ * R := by rw [norm_mul, hw]
          _ ≤ (∑ j, ((l j).1 : ℝ) * ‖lam j‖) * R := by
              gcongr; exact (norm_sum_le _ _).trans_eq <| sum_congr rfl fun j _ => by simp only [norm_mul, Complex.norm_natCast]
          _ ≤ (L₁ : ℝ) * Λ * R := mul_le_mul_of_nonneg_right hlam_sum (by linarith)
    have hcb := hc_bd l₀ l
    have hm_pow : M ^ m 0 * M ^ (∑ i : Fin r, m i.succ) ≤ M ^ T := by rw [← pow_add, ← Fin.sum_univ_succ]; exact pow_le_pow_right₀ h2LH1 hm
    calc _ ≤ B_c * (M ^ m 0 * R ^ L₀) * M ^ (∑ i : Fin r, m i.succ) * Real.exp ((L₁ : ℝ) * Λ * R) := by gcongr
      _ = B_c * (M ^ m 0 * M ^ (∑ i : Fin r, m i.succ)) * R ^ L₀ * Real.exp ((L₁ : ℝ) * Λ * R) := by ring
      _ ≤ M_bd := by dsimp only [M_bd]; gcongr
  unfold bakerPhiN
  refine ((norm_sum_le _ _).trans <| sum_le_sum fun l₀ _ => (norm_sum_le _ _).trans <| sum_le_sum fun l _ => hterm l₀ l).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, M_bd, M]; push_cast; ring

private theorem baker_log_lt_of_sqrt_bound {C : ℝ} {N : ℕ} (hC : 0 < C)
    (hN : Nat.ceil ((2 * C / Real.log 2) ^ 2) + 1 ≤ N) : C * Real.log (N : ℝ) < Real.log 2 * (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq_lt : (2 * C / Real.log 2) ^ 2 < (N : ℝ) := by
    have := Nat.le_ceil ((2 * C / Real.log 2) ^ 2); have : ((Nat.ceil ((2 * C / Real.log 2) ^ 2) : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsqrt_gt : 2 * C / Real.log 2 < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * C / Real.log 2 by positivity)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hsqrt_pos := Real.sqrt_pos.mpr hN_pos
  have hlog_sqrt := (Real.log_le_sub_one_of_pos hsqrt_pos).trans_lt (by linarith : Real.sqrt (N : ℝ) - 1 < Real.sqrt (N : ℝ))
  have hlogN : Real.log (N : ℝ) < 2 * Real.sqrt (N : ℝ) := by rw [Real.log_sqrt hN_pos.le] at hlog_sqrt; linarith
  have h2 : 2 * C < Real.log 2 * Real.sqrt (N : ℝ) := by linarith [(div_lt_iff₀ hlog2).mp hsqrt_gt]
  calc C * Real.log (N : ℝ) < 2 * C * Real.sqrt (N : ℝ) := by nlinarith
    _ < (Real.log 2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := mul_lt_mul_of_pos_right h2 hsqrt_pos
    _ = Real.log 2 * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]

private noncomputable def bakerKbd (ν : ℕ) (H₀ C_c : ℝ) : ℝ :=
  ((2 * ν ^ 2 + 3 * ν + 4 : ℕ) : ℝ) + C_c +
    ((2 ^ (2 * ν ^ 2 - 1) : ℕ) : ℝ) * (Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ)) +
    ((2 * ν ^ 2 + 4 : ℕ) : ℝ) + (ν : ℝ) * Real.log H₀

private noncomputable def bakerCStep (ν d : ℕ) (H₀ C_c Λ : ℝ) : ℝ :=
  ((2 ^ (2 * ν ^ 2 - 1) + ν : ℕ) : ℝ) * Real.log H₀ + (d : ℝ) * bakerKbd ν H₀ C_c + 5 * Λ

private theorem baker_step_log_contradiction_n {ν d N k D_nat Q_cnt L₀ L₁ S₀' S₁' T₁' : ℕ}
    {H₀ Λ C_c B_circ H_bd : ℝ} (hν : 1 ≤ ν) (hd_pos : 0 < d) (hN3 : 3 ≤ N) (hk : k < 2 * ν ^ 2)
    (hL₀_eq : L₀ = bakerL0N ν N) (hL₁_eq : L₁ = bakerL1N ν N) (hS₁_eq : S₁' = bakerSN N (k + 1))
    (hQ_le : Q_cnt ≤ N ^ (2 * ν ^ 2 + 3 * ν + 4)) (hT₁_le : T₁' ≤ 2 ^ (2 * ν ^ 2 - 1) * N ^ (2 * ν + 2))
    (hS₀T₁_ge : N ^ (2 * ν + 4 + k) ≤ S₀' * T₁') (hQ_pos : 0 < Q_cnt) (hD_pos : 0 < D_nat)
    (hH₀_ge1 : 1 ≤ H₀) (hCc : 0 ≤ C_c) (hΛ : 0 ≤ Λ)
    (hC_step_pos : 0 < bakerCStep ν d H₀ C_c Λ) (hN_sqrt : Nat.ceil ((2 * bakerCStep ν d H₀ C_c Λ / Real.log 2) ^ 2) + 1 ≤ N)
    (hD_le : (D_nat : ℝ) ≤ H₀ ^ (T₁' + ν * L₁ * S₁'))
    (hB_eq : B_circ = (Q_cnt : ℝ) * Real.exp (C_c * (N : ℝ) ^ (2 * ν + 3) * Real.log (N : ℝ)) *
      (2 * (L₀ : ℝ) * H₀) ^ T₁' * (5 * (S₁' : ℝ)) ^ L₀ * Real.exp ((L₁ : ℝ) * Λ * (5 * (S₁' : ℝ))))
    (hH_eq : H_bd = (Q_cnt : ℝ) * Real.exp (C_c * (N : ℝ) ^ (2 * ν + 3) * Real.log (N : ℝ)) *
      (2 * (L₀ : ℝ) * H₀) ^ T₁' * (S₁' : ℝ) ^ L₀ * H₀ ^ (ν * L₁ * S₁'))
    (hliouville : (1 : ℝ) ≤ (D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') * H_bd ^ (d - 1)) : False := by
  have hN_pos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN := one_le_log_of_three_le hN3; have hlogN0 : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlogN
  have hL₀1 : 1 ≤ L₀ := by rw [hL₀_eq]; exact Nat.one_le_pow _ N hN_pos
  have hS₁1 : 1 ≤ S₁' := by rw [hS₁_eq]; exact Nat.one_le_pow _ N hN_pos
  have hr_pos : (0 : ℝ) < S₁' := Nat.cast_pos.mpr hS₁1; have hr1 : (1 : ℝ) ≤ S₁' := Nat.one_le_cast.mpr hS₁1
  have hD_pos' : (0 : ℝ) < D_nat := Nat.cast_pos.mpr hD_pos; have hlogH₀_nn : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀_ge1
  let P : ℝ := (N : ℝ) ^ (2 * ν + 3 + k); let Mpow : ℝ := P * Real.log (N : ℝ)
  have hN_pow_le : (N : ℝ) ^ (2 * ν + 3) ≤ P := pow_le_pow_right₀ hN1 (by omega)
  have hN_pow2_le : (N : ℝ) ^ (2 * ν + 2) ≤ P := pow_le_pow_right₀ hN1 (by omega)
  have hT_le : (T₁' : ℝ) ≤ ((2 ^ (2 * ν ^ 2 - 1) : ℕ) : ℝ) * P :=
    (show (T₁' : ℝ) ≤ ((2 ^ (2 * ν ^ 2 - 1) : ℕ) : ℝ) * (N : ℝ) ^ (2 * ν + 2) by exact_mod_cast hT₁_le).trans
      (mul_le_mul_of_nonneg_left hN_pow2_le (Nat.cast_nonneg _))
  have hLS_eq : ((ν * L₁ * S₁' : ℕ) : ℝ) = (ν : ℝ) * P := by
    rw [hL₁_eq, hS₁_eq]; dsimp only [P, bakerL1N, bakerSN]; push_cast; rw [mul_assoc (ν : ℝ), ← pow_add, show 2 * ν + (2 + (k + 1)) = 2 * ν + 3 + k by omega]
  have hlogD : Real.log (D_nat : ℝ) ≤ ((2 ^ (2 * ν ^ 2 - 1) + ν : ℕ) : ℝ) * Real.log H₀ * Mpow := by
    have h1 := (Real.log_le_log hD_pos' hD_le).trans_eq (Real.log_pow H₀ _)
    have h2 : ((T₁' + ν * L₁ * S₁' : ℕ) : ℝ) ≤ ((2 ^ (2 * ν ^ 2 - 1) + ν : ℕ) : ℝ) * P := by rw [Nat.cast_add, hLS_eq, Nat.cast_add]; linarith only [hT_le]
    dsimp only [Mpow]; linarith only [h1, mul_le_mul_of_nonneg_right h2 hlogH₀_nn,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlogH₀_nn hlogN) (by positivity : 0 ≤ ((2 ^ (2 * ν ^ 2 - 1) + ν : ℕ) : ℝ) * P)]
  have hlogQ := baker_log_Q_le_n hQ_pos hQ_le hN3 k
  have hlogBc : C_c * (N : ℝ) ^ (2 * ν + 3) * Real.log (N : ℝ) ≤ C_c * Mpow := by dsimp only [Mpow]; rw [← mul_assoc]; gcongr
  have hlogT : (T₁' : ℝ) * Real.log (2 * (L₀ : ℝ) * H₀) ≤ ((2 ^ (2 * ν ^ 2 - 1) : ℕ) : ℝ) * (Real.log (2 * H₀) + ((2 * ν + 3 : ℕ) : ℝ)) * Mpow := by
    rw [hL₀_eq]; exact baker_mul_log_2L0H0_le_n hN3 hH₀_ge1 (Nat.cast_nonneg T₁') hT_le
  have hlogR : (L₀ : ℝ) * Real.log (5 * (S₁' : ℝ)) ≤ ((2 * ν ^ 2 + 4 : ℕ) : ℝ) * Mpow := by
    have h5 : (5 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (by norm_num : 5 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hN3 2)
    have hS_le : (S₁' : ℝ) ≤ (N : ℝ) ^ (2 * ν ^ 2 + 2) := by rw [hS₁_eq]; exact_mod_cast Nat.pow_le_pow_right hN_pos (by omega : 2 + (k + 1) ≤ 2 * ν ^ 2 + 2)
    have hR_le : 5 * (S₁' : ℝ) ≤ (N : ℝ) ^ (2 * ν ^ 2 + 4) := (mul_le_mul h5 hS_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by rw [← pow_add, show 2 + (2 * ν ^ 2 + 2) = 2 * ν ^ 2 + 4 by omega])
    have hl : Real.log (5 * (S₁' : ℝ)) ≤ ((2 * ν ^ 2 + 4 : ℕ) : ℝ) * Real.log (N : ℝ) := (Real.log_le_log (by linarith : 0 < 5 * (S₁' : ℝ)) hR_le).trans_eq (by rw [Real.log_pow])
    have hL₀_le : (L₀ : ℝ) ≤ P := by rw [hL₀_eq]; dsimp only [bakerL0N]; push_cast; exact hN_pow_le
    exact ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hL₀_le (by positivity))).trans_eq (by dsimp only [Mpow]; ring)
  have hlogS : (L₀ : ℝ) * Real.log (S₁' : ℝ) ≤ ((2 * ν ^ 2 + 4 : ℕ) : ℝ) * Mpow :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos (by linarith)) (Nat.cast_nonneg _)).trans hlogR
  have hlogH_bd : ((ν * L₁ * S₁' : ℕ) : ℝ) * Real.log H₀ ≤ (ν : ℝ) * Real.log H₀ * Mpow := by
    rw [hLS_eq]; dsimp only [Mpow]; linarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlogH₀_nn hlogN) (by positivity : 0 ≤ (ν : ℝ) * P)]
  have hlog_exp_R : (L₁ : ℝ) * Λ * (5 * (S₁' : ℝ)) ≤ 5 * Λ * Mpow := by
    have h1 : (L₁ : ℝ) * Λ * (5 * (S₁' : ℝ)) = 5 * Λ * P := by
      rw [hL₁_eq, hS₁_eq]; dsimp only [P, bakerL1N, bakerSN]; push_cast; rw [show 2 * ν + 3 + k = 2 * ν + (2 + (k + 1)) by omega, pow_add]; ring
    dsimp only [Mpow]; linarith only [h1, le_mul_of_one_le_right (by positivity : 0 ≤ 5 * Λ * P) hlogN]
  let K_bd : ℝ := bakerKbd ν H₀ C_c
  have h0 : 0 ≤ (ν : ℝ) * Real.log H₀ * Mpow := by dsimp only [Mpow]; positivity
  have hlm : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (a * b) = Real.log a + Real.log b := fun ha hb => Real.log_mul ha.ne' hb.ne'
  have hlog_Bcirc : Real.log B_circ ≤ (K_bd + 5 * Λ) * Mpow := by
    rw [hB_eq, hlm (by positivity) (by positivity), hlm (by positivity) (by positivity),
      hlm (by positivity) (by positivity), hlm (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
    dsimp only [K_bd, bakerKbd]; linarith only [hlogQ, hlogBc, hlogT, hlogR, hlog_exp_R, h0]
  have hlog_Hbd : Real.log H_bd ≤ K_bd * Mpow := by
    rw [hH_eq, hlm (by positivity) (by positivity), hlm (by positivity) (by positivity),
      hlm (by positivity) (by positivity), hlm (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    dsimp only [K_bd, bakerKbd]; linarith only [hlogQ, hlogBc, hlogT, hlogS, hlogH_bd]
  have hHbd_ge1 : 1 ≤ H_bd := by
    have hexp_ge1 : 1 ≤ Real.exp (C_c * (N : ℝ) ^ (2 * ν + 3) * Real.log (N : ℝ)) := Real.one_le_exp (by positivity)
    have h2LH_ge1 : 1 ≤ 2 * (L₀ : ℝ) * H₀ := by nlinarith only [Nat.one_le_cast (α := ℝ).mpr hL₀1, hH₀_ge1]
    rw [hH_eq]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hQ_pos) hexp_ge1) (one_le_pow₀ h2LH_ge1)) (one_le_pow₀ hr1)) (one_le_pow₀ hH₀_ge1)
  have hBcirc_pos : 0 < B_circ := by rw [hB_eq]; positivity
  have hd_sub : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd_pos
  have hlog_all : 0 ≤ Real.log (D_nat : ℝ) + Real.log B_circ - ((S₀' * T₁' : ℕ) : ℝ) * Real.log 2 + ((d - 1 : ℕ) : ℝ) * Real.log H_bd := by
    have h1 := Real.log_one ▸ Real.log_le_log zero_lt_one hliouville
    rw [hlm (by positivity) (pow_pos (zero_lt_one.trans_le hHbd_ge1) _), hlm (mul_pos hD_pos' hBcirc_pos) (by positivity),
      hlm hD_pos' hBcirc_pos, Real.log_pow, one_div, Real.log_inv, Real.log_pow] at h1; linarith only [h1]
  let cS := bakerCStep ν d H₀ C_c Λ
  have hsum : Real.log (D_nat : ℝ) + Real.log B_circ + ((d - 1 : ℕ) : ℝ) * Real.log H_bd ≤ cS * Mpow := by
    have h_d_comb : K_bd * Mpow + ((d - 1 : ℕ) : ℝ) * (K_bd * Mpow) = (d : ℝ) * K_bd * Mpow := by linear_combination (K_bd * Mpow) * hd_sub
    dsimp only [cS, bakerCStep]; change _ ≤ (((2 ^ (2 * ν ^ 2 - 1) + ν : ℕ) : ℝ) * Real.log H₀ + (d : ℝ) * K_bd + 5 * Λ) * Mpow
    linarith only [hlogD, hlog_Bcirc, mul_le_mul_of_nonneg_left hlog_Hbd (Nat.cast_nonneg (d - 1)), h_d_comb]
  have hlog2_neg := mul_le_mul_of_nonneg_right (by exact_mod_cast hS₀T₁_ge : (N : ℝ) ^ (2 * ν + 4 + k) ≤ ((S₀' * T₁' : ℕ) : ℝ)) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hpow_split : (N : ℝ) ^ (2 * ν + 4 + k) = (N : ℝ) * P := by dsimp only [P]; rw [show 2 * ν + 4 + k = 1 + (2 * ν + 3 + k) by omega, pow_add]; ring
  have hneg : cS * Mpow - ((N : ℝ) * P) * Real.log 2 < 0 := by
    have h0 := mul_neg_of_neg_of_pos (sub_neg.mpr (baker_log_lt_of_sqrt_bound hC_step_pos hN_sqrt)) (pow_pos (Nat.cast_pos.mpr hN_pos) (2 * ν + 3 + k))
    dsimp only [Mpow, P]; rwa [show (cS * Real.log (N : ℝ) - Real.log 2 * (N : ℝ)) * (N : ℝ) ^ (2 * ν + 3 + k) =
      cS * ((N : ℝ) ^ (2 * ν + 3 + k) * Real.log (N : ℝ)) - ((N : ℝ) * (N : ℝ) ^ (2 * ν + 3 + k)) * Real.log 2 by ring] at h0
  rw [hpow_split] at hlog2_neg; linarith only [hlog_all, hsum, hlog2_neg, hneg]

/-- Single-step Schwarz extrapolation propagating vanishing of `bakerDerivValN` from
`(bakerTN ν N k, bakerSN N k)` to `(bakerTN ν N (k + 1), bakerSN N (k + 1))`
uniformly for all `k < 2 * ν ^ 2` and `N ≥ N₀`. -/
theorem baker_extrapolation_step_n {r : ℕ} {lam : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hα : ∀ j : Fin (r + 1), IsAlgebraic ℚ (Complex.exp (lam j)))
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i : Fin r, IsAlgebraic ℚ (β i))
    (hrel : lam (Fin.last r) = β₀ + ∑ i : Fin r, β i * lam i.castSucc) {C_c : ℝ} (hCc : 0 ≤ C_c) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ (N k : ℕ), N₀ ≤ N → k < 2 * (r + 1) ^ 2 →
      ∀ (c : Fin (bakerL0N (r + 1) N + 1) → (Fin (r + 1) → Fin (bakerL1N (r + 1) N + 1)) → ℤ),
        (∀ l₀ l, (|c l₀ l| : ℝ) ≤ Real.exp (C_c * (N : ℝ) ^ (2 * (r + 1) + 3) * Real.log (N : ℝ))) →
        (∀ (m : Fin (r + 1) → ℕ) (s : ℕ), (∑ j : Fin (r + 1), m j) < bakerTN (r + 1) N k → s < bakerSN N k →
          bakerDerivValN (bakerL0N (r + 1) N) (bakerL1N (r + 1) N) (fun j => Complex.exp (lam j)) β₀ β c m s = 0) →
        (∀ (m : Fin (r + 1) → ℕ) (s : ℕ), (∑ j : Fin (r + 1), m j) < bakerTN (r + 1) N (k + 1) → s < bakerSN N (k + 1) →
          bakerDerivValN (bakerL0N (r + 1) N) (bakerL1N (r + 1) N) (fun j => Complex.exp (lam j)) β₀ β c m s = 0) := by
  classical
  let ν : ℕ := r + 1; have hν : 1 ≤ ν := Nat.succ_pos r
  obtain ⟨K, hNF, qα, qβ₀, qβ, α_int, β₀_int, β_int, H₀,
    hqα_ge1, hqβ₀_ge1, hqβ_ge1, hα_v, hβ₀_v, hβ_v, hH₀_ge1,
    hqα_le, hqβ₀_le, hqβ_le, hhα_le, hhβ₀_le, hhβ_le, hβ₀_norm, hβ_norm⟩ := exists_baker_nf_setup_n hα hβ₀ hβ
  let d : ℕ := Module.finrank ℚ K; have hd_pos : 0 < d := Module.finrank_pos
  let Λ : ℝ := ∑ j, ‖lam j‖; have hΛ_nn : 0 ≤ Λ := sum_nonneg fun j _ => norm_nonneg _
  let C_step : ℝ := bakerCStep ν d H₀ C_c Λ
  have hC_step_pos : 0 < C_step := by
    have := Real.log_nonneg hH₀_ge1; have := Real.log_nonneg (show 1 ≤ 2 * H₀ by linarith)
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos; dsimp only [C_step, bakerCStep, bakerKbd]; positivity
  let N₀ : ℕ := max 3 (Nat.ceil ((2 * C_step / Real.log 2) ^ 2) + 1)
  refine ⟨N₀, le_max_left _ _, fun N k hN hk c hc_bd hvan m s hm hs => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN; have hN_sqrt : Nat.ceil ((2 * C_step / Real.log 2) ^ 2) + 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := by omega
  by_contra hval_ne
  let L₀ := bakerL0N ν N; let L₁ := bakerL1N ν N; let S₀' := bakerSN N k; let S₁' := bakerSN N (k + 1); let T₀' := bakerTN ν N k; let T₁' := bakerTN ν N (k + 1)
  have hL₀1 : 1 ≤ L₀ := Nat.one_le_pow _ N hN_pos; have hL₁L₀ : L₁ ≤ L₀ := Nat.pow_le_pow_right hN_pos (by omega); have hS₁1 : 1 ≤ S₁' := Nat.one_le_pow _ N hN_pos
  have hS_succ : S₁' = N * S₀' := bakerS_succ_n N k; have hT_half : T₀' = 2 * T₁' := bakerT_eq_two_mul_succ_n hk
  have hT₁_le : T₁' ≤ 2 ^ (2 * ν ^ 2 - 1) * N ^ (2 * ν + 2) := bakerT_le_half_top_n hk; have hT₁_ge : N ^ (2 * ν + 2) ≤ T₁' := bakerT_ge_base_n ν N (k + 1)
  let f : ℂ → ℂ := bakerPhiN L₀ L₁ lam β₀ β (fun l₀ l => (c l₀ l : ℂ)) m
  let Z : Finset ℂ := (range S₀').image (Nat.cast : ℕ → ℂ); let mult : ℂ → ℕ := fun _ => T₁'; let r_rad : ℝ := S₁'; let R : ℝ := 5 * r_rad
  have hr_pos : 0 < r_rad := Nat.cast_pos.mpr hS₁1; have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.one_le_cast (α := ℝ).mpr hS₁1]
  have hZ_zero : ∀ w ∈ Z, ∀ t < mult w, iteratedDeriv t f w = 0 := fun w hw t ht => by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    have hm_t : (∑ p : Fin (r + 1), m p) + t < T₀' := by have hm_lt : (∑ p : Fin (r + 1), m p) < T₁' := hm; have ht_lt : t < T₁' := ht; rw [hT_half]; omega
    refine iteratedDeriv_bakerPhiN_eq_zero_of_vanish hrel _ (T := T₀') (fun m' hm' => ?_) hm_t
    rw [bakerPhiN_nat_eq_bakerDerivValN (fun _ => rfl)]; exact hvan m' j hm' (mem_range.mp hj)
  have hZ_norm : ∀ w ∈ Z, ‖w‖ ≤ r_rad := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw; dsimp only [r_rad]; rw [Complex.norm_natCast]
    exact_mod_cast (mem_range.mp hj).le.trans (by rw [hS_succ]; exact Nat.le_mul_of_pos_left _ hN_pos)
  have hs_norm : ‖(s : ℂ)‖ ≤ r_rad := by dsimp only [r_rad]; rw [Complex.norm_natCast]; exact_mod_cast hs.le
  let Q_cnt : ℕ := (L₀ + 1) * (L₁ + 1) ^ ν; let B_c : ℝ := Real.exp (C_c * (N : ℝ) ^ (2 * ν + 3) * Real.log (N : ℝ))
  let B_circ : ℝ := (Q_cnt : ℝ) * B_c * (2 * (L₀ : ℝ) * H₀) ^ T₁' * R ^ L₀ * Real.exp ((L₁ : ℝ) * Λ * R)
  have hQ_pos : 0 < Q_cnt := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) ν); have hBc_pos : 0 < B_c := Real.exp_pos _
  have hcircle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B_circ := fun w hw => norm_bakerPhiN_le_on_circle c m hL₀1 hL₁L₀ hH₀_ge1 hβ₀_norm hβ_norm hR1 hw hm.le hBc_pos.le hc_bd
  have hsch := PiTower.TijdemanZeroEstimate.schwarz_interpolation_bound_mult
    (differentiable_bakerPhiN L₀ L₁ lam β₀ β _ m) Z mult hZ_zero hr_pos.le (by dsimp only [R]; linarith) (by dsimp only [B_circ]; positivity) hZ_norm hs_norm hcircle
  have hZ_sum : ∑ z ∈ Z, mult z = S₀' * T₁' := by rw [sum_const, card_image_of_injective _ Nat.cast_injective, card_range, smul_eq_mul]
  have hratio : (2 * r_rad) / (R - r_rad) = 1 / 2 := by dsimp only [R]; field_simp [hr_pos.ne']; ring
  rw [hZ_sum, hratio, bakerPhiN_nat_eq_bakerDerivValN (fun _ => rfl)] at hsch
  let entry := bakerEntryIntN qα qβ₀ qβ α_int β₀_int β_int L₁ S₁' m s
  let η : 𝓞 K := ∑ l₀ : Fin (L₀ + 1), ∑ l : Fin (r + 1) → Fin (L₁ + 1), (c l₀ l : 𝓞 K) * entry l₀.1 (fun j => (l j).1)
  let D_nat : ℕ := bakerDenomN qα qβ₀ qβ L₁ S₁' m; have hD_pos := bakerDenomN_pos hqα_ge1 hqβ₀_ge1 hqβ_ge1 L₁ S₁' m
  have hη_val : K.val (algebraMap (𝓞 K) K η) = (D_nat : ℂ) * bakerDerivValN L₀ L₁ (fun j => Complex.exp (lam j)) β₀ β c m s := by
    simp only [η, entry, bakerDerivValN, map_sum, map_mul, map_intCast, mul_sum]; refine sum_congr rfl fun l₀ _ => sum_congr rfl fun l _ => ?_
    have hbev := bakerEntryIntN_val hα_v hβ₀_v hβ_v (l₀ := l₀.1) (m := m) (l := fun j => (l j).1) (fun j => Nat.le_of_lt_succ (l j).2) hs.le
    change (c l₀ l : ℂ) * ((algebraMap (𝓞 K) K _) : ℂ) = _; rw [hbev]; push_cast [D_nat]; ring
  have hη_ne : algebraMap (𝓞 K) K η ≠ 0 := fun h0 => by
    have h1 := congrArg K.val h0; rw [map_zero, hη_val] at h1; dsimp only [L₀, L₁] at h1
    exact hval_ne ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  have hnorm_η : ‖K.val (algebraMap (𝓞 K) K η)‖ ≤ (D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') := by
    rw [hη_val, norm_mul, Complex.norm_natCast]; exact (mul_le_mul_of_nonneg_left hsch (Nat.cast_nonneg _)).trans_eq (by ring)
  let H_bd : ℝ := (Q_cnt : ℝ) * B_c * (2 * (L₀ : ℝ) * H₀) ^ T₁' * (S₁' : ℝ) ^ L₀ * H₀ ^ (ν * L₁ * S₁')
  have hhouse_η : house (algebraMap (𝓞 K) K η) ≤ H_bd := by
    let term_bd : ℝ := B_c * ((2 * (L₀ : ℝ) * H₀) ^ T₁' * (S₁' : ℝ) ^ L₀ * H₀ ^ (ν * L₁ * S₁'))
    have hterm_h : ∀ l₀ l, house ((algebraMap (𝓞 K) K (c l₀ l : 𝓞 K)) * algebraMap (𝓞 K) K (entry l₀.1 (fun j => (l j).1))) ≤ term_bd :=
      fun l₀ l => (house_mul_le _ _).trans <| mul_le_mul
        (by rw [map_intCast, house_intCast]; simpa only [Int.cast_abs] using hc_bd l₀ l)
        (house_bakerEntryIntN_le hH₀_ge1 hqα_le hqβ₀_le hqβ_le hhα_le hhβ₀_le hhβ_le hL₀1 hL₁L₀ hS₁1 (Nat.le_of_lt_succ l₀.2) (fun j => Nat.le_of_lt_succ (l j).2) hs.le hm.le)
        (house_nonneg _) hBc_pos.le
    simp only [η, map_sum]
    refine (house_sum_le_sum_house _ _).trans <| (sum_le_sum fun l₀ _ => (house_sum_le_sum_house _ _).trans <| sum_le_sum fun l _ => hterm_h l₀ l).trans_eq ?_
    dsimp only [H_bd, term_bd, Q_cnt, ν]; simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hliouville : (1 : ℝ) ≤ (D_nat : ℝ) * B_circ * (1 / 2 : ℝ) ^ (S₀' * T₁') * H_bd ^ (d - 1) :=
    ((PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero η hη_ne).trans (norm_norm_le_norm_mul_house_pow (algebraMap (𝓞 K) K η) K.val.toRingHom)).trans
      (mul_le_mul hnorm_η (pow_le_pow_left₀ (house_nonneg _) hhouse_η _) (pow_nonneg (house_nonneg _) _) (by positivity))
  have hD_le : (D_nat : ℝ) ≤ H₀ ^ (T₁' + ν * L₁ * S₁') := by
    have hp_β : (∏ i : Fin r, (qβ i : ℝ) ^ m i.succ) ≤ H₀ ^ (∑ i : Fin r, m i.succ) :=
      (prod_le_prod₀ (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) (fun (i : Fin r) _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hqβ_le i) _)).trans_eq (prod_pow_eq_pow_sum univ (fun i : Fin r => m i.succ) H₀)
    have hp_α : (∏ j : Fin (r + 1), (qα j : ℝ) ^ (L₁ * S₁')) ≤ H₀ ^ (ν * L₁ * S₁') :=
      (prod_le_prod₀ (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) (fun j _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hqα_le j) _)).trans_eq
        (by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]; congr 1; dsimp [ν]; ring)
    calc (D_nat : ℝ) = (qβ₀ : ℝ) ^ m 0 * (∏ i : Fin r, (qβ i : ℝ) ^ m i.succ) * (∏ j : Fin (r + 1), (qα j : ℝ) ^ (L₁ * S₁')) := by dsimp only [D_nat, bakerDenomN]; push_cast; rfl
      _ ≤ H₀ ^ m 0 * H₀ ^ (∑ i : Fin r, m i.succ) * H₀ ^ (ν * L₁ * S₁') := by have := pow_le_pow_left₀ (Nat.cast_nonneg _) hqβ₀_le (m 0); gcongr
      _ = H₀ ^ (∑ k : Fin (r + 1), m k) * H₀ ^ (ν * L₁ * S₁') := by rw [← pow_add, ← Fin.sum_univ_succ]
      _ ≤ H₀ ^ (T₁' + ν * L₁ * S₁') := by rw [← pow_add]; exact pow_le_pow_right₀ hH₀_ge1 (Nat.add_le_add_right hm.le _)
  have hS₀T₁_ge : N ^ (2 * ν + 4 + k) ≤ S₀' * T₁' :=
    (show N ^ (2 * ν + 4 + k) = N ^ (2 + k) * N ^ (2 * ν + 2) by rw [← pow_add]; congr 1; omega).symm ▸ Nat.mul_le_mul_left _ hT₁_ge
  exact baker_step_log_contradiction_n hν hd_pos hN3 hk rfl rfl rfl (baker_Q_cnt_le_n hN3) hT₁_le hS₀T₁_ge
    hQ_pos hD_pos hH₀_ge1 hCc hΛ_nn hC_step_pos hN_sqrt hD_le rfl rfl hliouville

/- Section 5: O3 Necessity Control -/

/-- Negative O3 control: dropping `LinearIndependent ℚ lam` (`log 2, log 4`) fails. -/
theorem o3_general_baker_fails_for_dep_logs :
    let lam : Fin 2 → ℂ := ![((Real.log 2 : ℝ) : ℂ), ((Real.log 4 : ℝ) : ℂ)]
    (¬ LinearIndependent ℚ lam) ∧
    (∀ i : Fin 2, IsAlgebraic ℚ ((PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit (lam i) : ℂˣ) : ℂ)) ∧
    (¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam)) := by
  intro lam
  have hlog4 : ((Real.log 4 : ℝ) : ℂ) = 2 * ((Real.log 2 : ℝ) : ℂ) := by
    rw [show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]; push_cast; ring
  have hexp : ∀ n : ℕ, 0 < n → IsAlgebraic ℚ (Complex.exp ((Real.log n : ℝ) : ℂ)) := fun n hn => by
    rw [← ofReal_exp, Real.exp_log (Nat.cast_pos.mpr hn), ofReal_natCast]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) n
  refine ⟨fun hli => by have hp := (PiTower.AbstractExpImplications.pair_of_linInd hli 2 (-1) (by simp [lam, hlog4])).2; norm_num at hp,
    fun i => by fin_cases i <;> [exact hexp 2 (by norm_num); exact hexp 4 (by norm_num)], ?_⟩
  intro hli; let c : Fin 3 → ↥(algebraicClosure ℚ ℂ) := ![0, 2, -1]
  have hc_sum : ∑ i : Fin 3, c i • (@Fin.cons 2 (fun _ => ℂ) (1 : ℂ) lam i) = 0 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [Fin.sum_univ_two]
    change (0 : ℂ) * 1 + ((2 : ℂ) * ((Real.log 2 : ℝ) : ℂ) + (-1 : ℂ) * ((Real.log 4 : ℝ) : ℂ)) = 0; rw [hlog4]; ring
  have hc2 := (Fintype.linearIndependent_iff.mp hli c hc_sum) 2; simp [c] at hc2


/- Section 6: Stage 2 (council scratch candidate, not a wave deliverable): final count, Tijdeman
contradiction, and `SatisfiesBaker ℂ complexExpUnit` for every `n`. -/

theorem baker_freq_injective_n {r : ℕ} {lam : Fin (r + 1) → ℂ} (hli : LinearIndependent ℚ lam) (L₁ : ℕ) :
    Function.Injective (fun l : Fin (r + 1) → Fin (L₁ + 1) => ∑ j : Fin (r + 1), ((l j).1 : ℂ) * lam j) := by
  intro a b h
  dsimp only at h
  have hsum : ∑ j : Fin (r + 1), (((a j).1 : ℚ) - ((b j).1 : ℚ)) • lam j = 0 := by
    have : ∑ j : Fin (r + 1), (((a j).1 : ℚ) - ((b j).1 : ℚ)) • lam j =
        (∑ j : Fin (r + 1), ((a j).1 : ℂ) * lam j) - ∑ j : Fin (r + 1), ((b j).1 : ℂ) * lam j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]; push_cast; ring
    rw [this, h, sub_self]
  have hz := Fintype.linearIndependent_iff.mp hli _ hsum
  funext j; exact Fin.ext (Nat.cast_injective (R := ℚ) (sub_eq_zero.mp (hz j)))

theorem baker_tijdeman_count_lt_n (ν : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      (Real.log 5 / Real.log 2) * ((((bakerL1N ν N + 1) ^ ν * (bakerL0N ν N + 1) : ℕ)) : ℝ) +
        (6 / Real.log 2) * (N : ℝ) ^ (2 * ν ^ 2 + 2) * ((N : ℝ) ^ (2 * ν) * Λ) <
      ((bakerSN N (2 * ν ^ 2) * bakerTN ν N (2 * ν ^ 2) : ℕ) : ℝ) := by
  refine ⟨Nat.ceil (5 * (2 : ℝ) ^ ν + 9 * Λ) + 3, by omega, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set E : ℕ := 2 * ν ^ 2 + 2 * ν + 3 with hE
  have h1 : N ^ (2 * ν) + 1 ≤ 2 * N ^ (2 * ν) := by have := Nat.one_le_pow (2 * ν) N hN1; omega
  have h2 : N ^ (2 * ν + 3) + 1 ≤ 2 * N ^ (2 * ν + 3) := by have := Nat.one_le_pow (2 * ν + 3) N hN1; omega
  have hdeg_nat : (bakerL1N ν N + 1) ^ ν * (bakerL0N ν N + 1) ≤ 2 ^ (ν + 1) * N ^ E := by
    dsimp only [bakerL1N, bakerL0N]
    calc (N ^ (2 * ν) + 1) ^ ν * (N ^ (2 * ν + 3) + 1) ≤ (2 * N ^ (2 * ν)) ^ ν * (2 * N ^ (2 * ν + 3)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h1 ν) h2
      _ = 2 ^ (ν + 1) * N ^ E := by rw [mul_pow, ← pow_mul, hE]; ring
  have hdeg : ((((bakerL1N ν N + 1) ^ ν * (bakerL0N ν N + 1) : ℕ)) : ℝ) ≤ 2 * (2 : ℝ) ^ ν * (N : ℝ) ^ E := by
    have := (Nat.cast_le (α := ℝ)).mpr hdeg_nat; push_cast at this ⊢; rw [pow_succ] at this; linarith
  have hpowE_pos : (0 : ℝ) < (N : ℝ) ^ E := pow_pos (by positivity) E
  have hterm1 : (Real.log 5 / Real.log 2) * ((((bakerL1N ν N + 1) ^ ν * (bakerL0N ν N + 1) : ℕ)) : ℝ) ≤
      5 * (2 : ℝ) ^ ν * (N : ℝ) ^ E := by
    have hlog := PiTower.TijdemanZeroEstimate.log_five_div_log_two_le
    have hmul := mul_le_mul hlog hdeg (Nat.cast_nonneg _) (by norm_num)
    linarith
  have hterm2 : (6 / Real.log 2) * (N : ℝ) ^ (2 * ν ^ 2 + 2) * ((N : ℝ) ^ (2 * ν) * Λ) ≤ 9 * Λ * (N : ℝ) ^ E := by
    have h6 := PiTower.TijdemanZeroEstimate.six_div_log_two_le
    have hle : (N : ℝ) ^ (2 * ν ^ 2 + 2) * (N : ℝ) ^ (2 * ν) ≤ (N : ℝ) ^ E := by
      rw [← pow_add]; exact pow_le_pow_right₀ hN1_R (by omega)
    calc (6 / Real.log 2) * (N : ℝ) ^ (2 * ν ^ 2 + 2) * ((N : ℝ) ^ (2 * ν) * Λ)
        = (6 / Real.log 2) * (Λ * ((N : ℝ) ^ (2 * ν ^ 2 + 2) * (N : ℝ) ^ (2 * ν))) := by ring
      _ ≤ 9 * (Λ * (N : ℝ) ^ E) := mul_le_mul h6 (mul_le_mul_of_nonneg_left hle hΛ) (by positivity) (by norm_num)
      _ = 9 * Λ * (N : ℝ) ^ E := by ring
  have hN_gt : 5 * (2 : ℝ) ^ ν + 9 * Λ < (N : ℝ) := by
    have hceil := Nat.le_ceil (5 * (2 : ℝ) ^ ν + 9 * Λ)
    have hcast : ((Nat.ceil (5 * (2 : ℝ) ^ ν + 9 * Λ) + 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at hcast; linarith
  have hrhs : ((bakerSN N (2 * ν ^ 2) * bakerTN ν N (2 * ν ^ 2) : ℕ) : ℝ) = (N : ℝ) * (N : ℝ) ^ E := by
    rw [bakerS_final_n, bakerT_final_n]; push_cast; rw [← pow_add, ← pow_succ', hE]; congr 1; omega
  rw [hrhs]
  nlinarith [mul_lt_mul_of_pos_right hN_gt hpowE_pos]


theorem baker_vanish_final_n {r : ℕ} {lam : Fin (r + 1) → ℂ} {β₀ : ℂ} {β : Fin r → ℂ}
    (hα : ∀ j : Fin (r + 1), IsAlgebraic ℚ (Complex.exp (lam j)))
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i : Fin r, IsAlgebraic ℚ (β i))
    (hrel : lam (Fin.last r) = β₀ + ∑ i : Fin r, β i * lam i.castSucc) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ c : Fin (bakerL0N (r + 1) N + 1) → (Fin (r + 1) → Fin (bakerL1N (r + 1) N + 1)) → ℤ,
        (∃ l₀ l, c l₀ l ≠ 0) ∧
        (∀ (m : Fin (r + 1) → ℕ) (s : ℕ), (∑ j : Fin (r + 1), m j) < bakerTN (r + 1) N (2 * (r + 1) ^ 2) →
          s < bakerSN N (2 * (r + 1) ^ 2) →
          bakerDerivValN (bakerL0N (r + 1) N) (bakerL1N (r + 1) N) (fun j => Complex.exp (lam j)) β₀ β c m s = 0) := by
  obtain ⟨N₁, C, hN₁3, hC_pos, haux⟩ := exists_baker_aux_coeffs_n (α := fun j => Complex.exp (lam j)) hα hβ₀ hβ
  obtain ⟨N₂, _, hstep⟩ := baker_extrapolation_step_n hα hβ₀ hβ hrel hC_pos.le
  refine ⟨max N₁ N₂, hN₁3.trans (le_max_left _ _), fun N hN => ?_⟩
  obtain ⟨c, hc_ne, hc_bd, hvan0⟩ := haux N ((le_max_left _ _).trans hN)
  have hvan_k : ∀ k ≤ 2 * (r + 1) ^ 2, ∀ (m : Fin (r + 1) → ℕ) (s : ℕ),
      (∑ j : Fin (r + 1), m j) < bakerTN (r + 1) N k → s < bakerSN N k →
      bakerDerivValN (bakerL0N (r + 1) N) (bakerL1N (r + 1) N) (fun j => Complex.exp (lam j)) β₀ β c m s = 0 := by
    intro k
    induction k with
    | zero => intro _ m s hm hs; rw [bakerT_zero_n] at hm; rw [bakerS_zero_n] at hs; exact hvan0 m s hm hs
    | succ k ih => intro hk; exact hstep N k ((le_max_right _ _).trans hN) (by omega) c hc_bd (ih (by omega))
  exact ⟨c, hc_ne, hvan_k _ le_rfl⟩

/-- Stage 2 core: no algebraic inhomogeneous relation with last coefficient `-1`. -/
theorem baker_core_n {r : ℕ} (lam : Fin (r + 1) → ℂ) (β₀ : ℂ) (β : Fin r → ℂ)
    (hli : LinearIndependent ℚ lam) (hα : ∀ j, IsAlgebraic ℚ (Complex.exp (lam j)))
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i)) :
    lam (Fin.last r) ≠ β₀ + ∑ i : Fin r, β i * lam i.castSucc := by
  classical
  intro hrel
  obtain ⟨N₀, _, hvanN⟩ := baker_vanish_final_n hα hβ₀ hβ hrel
  let Λ : ℝ := ∑ j : Fin (r + 1), ‖lam j‖
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨N₁, _, hcntN⟩ := baker_tijdeman_count_lt_n (r + 1) hΛ
  let N : ℕ := max N₀ N₁
  obtain ⟨c, hc_ne, hvan⟩ := hvanN N (le_max_left _ _)
  have hcnt := hcntN N (le_max_right _ _)
  let L₀ : ℕ := bakerL0N (r + 1) N
  let L₁ : ℕ := bakerL1N (r + 1) N
  let ι := Fin (r + 1) → Fin (L₁ + 1)
  let k : ℕ := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let P_fun : ι → ℂ[X] := fun l => ∑ l₀ : Fin (L₀ + 1), Polynomial.C (c l₀ l : ℂ) * Polynomial.X ^ l₀.1
  let ω_fun : ι → ℂ := fun l => ∑ j : Fin (r + 1), ((l j).1 : ℂ) * lam j
  let P : Fin k → ℂ[X] := P_fun ∘ e.symm
  let ω : Fin k → ℂ := ω_fun ∘ e.symm
  let d : Fin k → ℕ := fun _ => L₀
  have hphi_eq : bakerPhiN L₀ L₁ lam β₀ β (fun l₀ l => (c l₀ l : ℂ)) 0 =
      PiTower.TijdemanZeroEstimate.expPoly P ω := by
    funext z
    rw [bakerPhiN_zero_eq_expPoly, PiTower.TijdemanZeroEstimate.expPoly]
    exact (Equiv.sum_comp e.symm (fun l => (P_fun l).eval z * Complex.exp (ω_fun l * z))).symm
  have hd : ∀ j : Fin k, (P j).natDegree ≤ d j := fun j =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      dsimp only [P, P_fun, d, Function.comp_apply] at hm ⊢
      rw [← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun l₀ _ => by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hω_inj : Function.Injective ω := (baker_freq_injective_n hli L₁).comp e.symm.injective
  have hP_ne : ∃ j : Fin k, P j ≠ 0 := by
    rcases hc_ne with ⟨l₀, l, hc_nz⟩
    refine ⟨e l, fun h0 => ?_⟩
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff l₀.1) h0
    dsimp only [P, P_fun, Function.comp_apply] at hcoeff
    rw [Equiv.symm_apply_apply, Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single l₀ (fun i _ hi => ite_eq_right (fun h => hi (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ l₀) h), ite_eq_left rfl] at hcoeff
    exact hc_nz (Int.cast_eq_zero.mp hcoeff)
  let rr : ℝ := (N : ℝ) ^ (2 * (r + 1) ^ 2 + 2)
  let Ω : ℝ := (N : ℝ) ^ (2 * (r + 1)) * Λ
  have hω_bd : ∀ j : Fin k, ‖ω j‖ ≤ Ω := fun j => by
    let l := e.symm j
    calc ‖ω j‖ = ‖∑ i : Fin (r + 1), ((l i).1 : ℂ) * lam i‖ := rfl
      _ ≤ ∑ i : Fin (r + 1), ‖((l i).1 : ℂ) * lam i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (r + 1), (N : ℝ) ^ (2 * (r + 1)) * ‖lam i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have : ((l i).1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (l i).2
          simpa [L₁, bakerL1N] using this
      _ = Ω := by dsimp only [Ω, Λ]; rw [Finset.mul_sum]
  let Z : Finset ℂ := (Finset.range (bakerSN N (2 * (r + 1) ^ 2))).image (Nat.cast : ℕ → ℂ)
  let mult : ℂ → ℕ := fun _ => bakerTN (r + 1) N (2 * (r + 1) ^ 2)
  have hZ : ∀ z ∈ Z, ‖z‖ ≤ rr := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [rr]; rw [Complex.norm_natCast]
    have := (Finset.mem_range.mp hs).le; rw [bakerS_final_n] at this; exact_mod_cast this
  have hzero : ∀ z ∈ Z, ∀ t < mult z,
      iteratedDeriv t (PiTower.TijdemanZeroEstimate.expPoly P ω) z = 0 := fun z hz t ht => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    rw [← hphi_eq]
    refine iteratedDeriv_bakerPhiN_eq_zero_of_vanish hrel _ (T := bakerTN (r + 1) N (2 * (r + 1) ^ 2))
      (fun m' hm' => ?_) (by simpa using ht)
    rw [bakerPhiN_nat_eq_bakerDerivValN (fun _ => rfl)]
    exact hvan m' s hm' (Finset.mem_range.mp hs)
  have htij := PiTower.TijdemanZeroEstimate.tijdeman_mult_zero_count_of_injective
    d hd hω_inj hP_ne (by dsimp only [rr]; positivity) hω_bd Z mult hZ hzero
  have hsum_Z : ∑ z ∈ Z, mult z = bakerSN N (2 * (r + 1) ^ 2) * bakerTN (r + 1) N (2 * (r + 1) ^ 2) := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range, smul_eq_mul]
  have hsum_d : ∑ j : Fin k, (d j + 1) = (bakerL1N (r + 1) N + 1) ^ (r + 1) * (bakerL0N (r + 1) N + 1) := by
    dsimp only [d]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp [k, ι, L₀, L₁]
  rw [hsum_Z, hsum_d] at htij
  linarith


theorem satisfiesBaker_complex :
    PiTower.FrozenRound4.SatisfiesBaker ℂ PiTower.BarrierSchanuelDefectAndEulerGs.complexExpUnit := by
  intro n lam hli halg
  have halg' : ∀ i : Fin n, IsAlgebraic ℚ (Complex.exp (lam i)) := halg
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrel0 : (c 0 : ℂ) + ∑ i : Fin n, (c i.succ : ℂ) * lam i = 0 := by
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hc
    simpa [Algebra.smul_def] using hc
  have hmem : ∀ x : ↥(algebraicClosure ℚ ℂ), IsAlgebraic ℚ (x : ℂ) := fun x => mem_algebraicClosure_iff.mp x.2
  by_cases hall : ∀ i : Fin n, c i.succ = 0
  · have hc0 : (c 0 : ℂ) = 0 := by simpa [hall] using hrel0
    intro i
    refine Fin.cases ?_ (fun j => hall j) i
    exact Subtype.ext hc0
  · exfalso
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by have := i₀.2; omega⟩
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap i₀ (Fin.last r)
    have hσlast : σ (Fin.last r) = i₀ := Equiv.swap_apply_right _ _
    let lam' : Fin (r + 1) → ℂ := lam ∘ σ
    have hli' : LinearIndependent ℚ lam' := hli.comp σ σ.injective
    have hα' : ∀ j, IsAlgebraic ℚ (Complex.exp (lam' j)) := fun j => halg' (σ j)
    have hcne : (c i₀.succ : ℂ) ≠ 0 := fun h => hi₀ (Subtype.ext h)
    let β₀ : ℂ := -(c 0 : ℂ) / (c i₀.succ : ℂ)
    let β : Fin r → ℂ := fun j => -(c (σ j.castSucc).succ : ℂ) / (c i₀.succ : ℂ)
    have hβ₀ : IsAlgebraic ℚ β₀ := by
      have := hmem (-(c 0) / c i₀.succ); simpa [β₀] using this
    have hβ : ∀ j, IsAlgebraic ℚ (β j) := fun j => by
      have := hmem (-(c (σ j.castSucc).succ) / c i₀.succ); simpa [β] using this
    have hsum : ∑ i : Fin (r + 1), (c i.succ : ℂ) * lam i = ∑ j : Fin (r + 1), (c (σ j).succ : ℂ) * lam' j :=
      (Equiv.sum_comp σ (fun i => (c i.succ : ℂ) * lam i)).symm
    rw [hsum, Fin.sum_univ_castSucc, hσlast] at hrel0
    refine baker_core_n lam' β₀ β hli' hα' hβ₀ hβ ?_
    have h2 : ∑ i : Fin r, β i * lam' i.castSucc =
        -(∑ j : Fin r, (c (σ j.castSucc).succ : ℂ) * lam' j.castSucc) / (c i₀.succ : ℂ) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [β]; ring
    rw [h2]; dsimp only [β₀]; field_simp; linear_combination hrel0

/-- The two-logarithm case in the `Complex.exp` form used by Wave 14 `BakerN2Prop`. -/
theorem baker_two_logarithms_complex_of_general (lam : Fin 2 → ℂ) (hli : LinearIndependent ℚ lam)
    (halg : ∀ i : Fin 2, IsAlgebraic ℚ (Complex.exp (lam i))) :
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (Fin.cons (1 : ℂ) lam) :=
  satisfiesBaker_complex lam hli halg

end PiTower.Staging.W14A1GeneralNBakerStage1
