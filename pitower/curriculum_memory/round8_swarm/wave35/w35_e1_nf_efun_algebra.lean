import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PiTower.Verified.Round8ShidlovskiiLemma
import PiTower.Verified.Round8EFunAlgebra

/-
# Number-Field E-Function Algebra and Complex Evaluation (Wave 35 Leaf W35-E1)

Formalizes `IsEFunK`, `evalK`, and `expMulPS` over a number field `K`, together with closure
under `1`, multiplication, addition, polynomial embedding, formal differentiation, finite products
of powers, and `Rform` linear forms, complex evaluation homomorphisms, the analytic remainder bound
`norm_evalK_le_of_coeff_le`, bridges from `IsEFunQ` / `evalC`, properties of `expMulPS`, and the
O3 boundary identity `o3_evalK_zero`.
-/

noncomputable section

namespace PiTower.Staging.W35E1NfEFunAlgebra

open scoped Polynomial PowerSeries NumberField
open NumberField
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8EFunAlgebra (evalC IsEFunQ)

/-- Strict `E`-function with coefficients in the number field `K`. -/
def IsEFunK {K : Type*} [Field K] [NumberField K] (f : K⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
    ∀ k ≤ n, IsIntegral ℤ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ∧
      NumberField.house ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ≤ (C : ℝ) ^ (n + 1)

/-- Value at `z : ℂ`, through the embedding `φ`, of a power series with coefficients in `K`. -/
def evalK {K : Type*} [Field K] (φ : K →+* ℂ) (f : K⟦X⟧) (z : ℂ) : ℂ :=
  ∑' k, φ (PowerSeries.coeff k f) * z ^ k

/-- The series `exp(b X) = ∑ b^n X^n / fact(n)`. -/
def expMulPS {K : Type*} [Field K] (b : K) : K⟦X⟧ :=
  PowerSeries.mk fun n => b ^ n / (n.factorial : K)

private lemma house_zero_K {K : Type*} [Field K] [NumberField K] :
    NumberField.house (0 : K) = 0 := by
  simpa using NumberField.house_intCast (K := K) 0

private lemma house_one_K {K : Type*} [Field K] [NumberField K] :
    NumberField.house (1 : K) = 1 := by
  simpa using NumberField.house_intCast (K := K) 1

private lemma house_natCast_K {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    NumberField.house (n : K) = n := by
  simpa using NumberField.house_intCast (K := K) (n : ℤ)

private lemma exists_pos_nat_mul_isIntegral_K {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : K) * x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have hm_ne : (m : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero m
  have hmx : IsIntegral ℤ (((m : ℤ) : K) * x) := by
    simpa [Submonoid.smul_def, zsmul_eq_mul] using hm
  refine ⟨(m : ℤ).natAbs, Int.natAbs_pos.mpr hm_ne, ?_⟩
  rcases Int.natAbs_eq (m : ℤ) with h | h
  · have hcast : (((m : ℤ).natAbs : ℕ) : K) = ((m : ℤ) : K) := by
      rw [← Int.cast_natCast, h.symm]
    rwa [hcast]
  · have h1 : (((m : ℤ).natAbs : ℕ) : ℤ) = -(m : ℤ) := by omega
    have hcast : (((m : ℤ).natAbs : ℕ) : K) = -((m : ℤ) : K) := by
      rw [← Int.cast_natCast, h1, Int.cast_neg]
    rw [hcast, neg_mul]
    exact hmx.neg

private lemma IsEFunK.exists_pos {K : Type*} [Field K] [NumberField K] {f : K⟦X⟧}
    (hf : IsEFunK f) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
      ∀ k ≤ n, IsIntegral ℤ ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ∧
        NumberField.house ((d : K) * ((k.factorial : K) * PowerSeries.coeff k f)) ≤
          (C : ℝ) ^ (n + 1) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨d, hdpos, hdle, _⟩ := hC 0
  simp only [zero_add, pow_one] at hdle
  exact ⟨C, hdpos.trans_le hdle, hC⟩

private lemma isEFunK_zero {K : Type*} [Field K] [NumberField K] : IsEFunK (0 : K⟦X⟧) :=
  ⟨1, fun _ => ⟨1, one_pos, by simp, fun _ _ =>
    ⟨by simpa using (isIntegral_zero : IsIntegral ℤ (0 : K)), by simp [house_zero_K]⟩⟩⟩

/-- The constant series `1` is a strict `E`-function over `K`. -/
theorem isEFunK_one {K : Type*} [Field K] [NumberField K] : IsEFunK (1 : K⟦X⟧) := by
  refine ⟨1, fun _ => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  by_cases hk : k = 0
  · subst hk
    simp [isIntegral_one, house_one_K]
  · simp [PowerSeries.coeff_one, hk, isIntegral_zero, house_zero_K]

/-- The product of two strict `E`-functions over `K` is a strict `E`-function over `K`. -/
theorem IsEFunK.mul {K : Type*} [Field K] [NumberField K] {f g : K⟦X⟧}
    (hf : IsEFunK f) (hg : IsEFunK g) : IsEFunK (f * g) := by
  obtain ⟨C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hg
  refine ⟨2 * C₁ * C₂, fun n => ?_⟩
  obtain ⟨d₁, hd₁pos, hd₁le, hz₁⟩ := hC₁ n
  obtain ⟨d₂, hd₂pos, hd₂le, hz₂⟩ := hC₂ n
  refine ⟨d₁ * d₂, Nat.mul_pos hd₁pos hd₂pos, ?_, ?_⟩
  · have hmul : d₁ * d₂ ≤ C₁ ^ (n + 1) * C₂ ^ (n + 1) := Nat.mul_le_mul hd₁le hd₂le
    have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : C₁ ^ (n + 1) * C₂ ^ (n + 1) ≤ (2 * C₁ * C₂) ^ (n + 1) := by
      rw [mul_assoc 2 C₁ C₂, mul_pow, mul_pow]
      exact le_mul_of_one_le_left (Nat.zero_le _) h2
    exact hmul.trans hpow
  · intro k hk
    let u₁ : ℕ → K := fun i => (d₁ : K) * ((i.factorial : K) * PowerSeries.coeff i f)
    let u₂ : ℕ → K := fun j => (d₂ : K) * ((j.factorial : K) * PowerSeries.coeff j g)
    have hcoeff : ((d₁ * d₂ : ℕ) : K) * ((k.factorial : K) * PowerSeries.coeff k (f * g)) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : K) * (u₁ i * u₂ (k - i)) := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hchoose :
          (k.choose i : K) * (i.factorial : K) * ((k - i).factorial : K) = (k.factorial : K) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      dsimp only [u₁, u₂]
      rw [← hchoose]
      ring
    rw [hcoeff]
    refine ⟨?_, ?_⟩
    · refine IsIntegral.sum _ fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (isIntegral_natCast _).mul
        ((hz₁ i (hik.trans hk)).1.mul (hz₂ (k - i) ((Nat.sub_le k i).trans hk)).1)
    · calc
        NumberField.house (∑ i ∈ Finset.range (k + 1), (k.choose i : K) * (u₁ i * u₂ (k - i)))
            ≤ ∑ i ∈ Finset.range (k + 1),
                NumberField.house ((k.choose i : K) * (u₁ i * u₂ (k - i))) :=
              NumberField.house_sum_le_sum_house _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ((C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [NumberField.house_nat_mul]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact (NumberField.house_mul_le _ _).trans
              (mul_le_mul (hz₁ i (hik.trans hk)).2 (hz₂ (k - i) ((Nat.sub_le k i).trans hk)).2
                (NumberField.house_nonneg _) (by positivity))
        _ = (2 : ℝ) ^ k * ((C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1)) := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose k
        _ ≤ (2 : ℝ) ^ (n + 1) * ((C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1)) := by
            have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = ((2 * C₁ * C₂ : ℕ) : ℝ) ^ (n + 1) := by
            push_cast
            rw [mul_assoc (2 : ℝ) (C₁ : ℝ) (C₂ : ℝ), mul_pow, mul_pow]

/-- The sum of two strict `E`-functions over `K` is a strict `E`-function over `K`. -/
theorem IsEFunK.add {K : Type*} [Field K] [NumberField K] {f g : K⟦X⟧}
    (hf : IsEFunK f) (hg : IsEFunK g) : IsEFunK (f + g) := by
  obtain ⟨C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hg
  refine ⟨2 * C₁ * C₂, fun n => ?_⟩
  obtain ⟨d₁, hd₁pos, hd₁le, hz₁⟩ := hC₁ n
  obtain ⟨d₂, hd₂pos, hd₂le, hz₂⟩ := hC₂ n
  refine ⟨d₁ * d₂, Nat.mul_pos hd₁pos hd₂pos, ?_, ?_⟩
  · have hmul : d₁ * d₂ ≤ C₁ ^ (n + 1) * C₂ ^ (n + 1) := Nat.mul_le_mul hd₁le hd₂le
    have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : C₁ ^ (n + 1) * C₂ ^ (n + 1) ≤ (2 * C₁ * C₂) ^ (n + 1) := by
      rw [mul_assoc 2 C₁ C₂, mul_pow, mul_pow]
      exact le_mul_of_one_le_left (Nat.zero_le _) h2
    exact hmul.trans hpow
  · intro k hk
    obtain ⟨hz₁int, hz₁house⟩ := hz₁ k hk
    obtain ⟨hz₂int, hz₂house⟩ := hz₂ k hk
    let u₁ : K := (d₁ : K) * ((k.factorial : K) * PowerSeries.coeff k f)
    let u₂ : K := (d₂ : K) * ((k.factorial : K) * PowerSeries.coeff k g)
    have hcoeff : ((d₁ * d₂ : ℕ) : K) * ((k.factorial : K) * PowerSeries.coeff k (f + g)) =
        (d₂ : K) * u₁ + (d₁ : K) * u₂ := by
      rw [map_add]
      push_cast
      dsimp only [u₁, u₂]
      ring
    rw [hcoeff]
    refine ⟨?_, ?_⟩
    · exact ((isIntegral_natCast d₂).mul hz₁int).add ((isIntegral_natCast d₁).mul hz₂int)
    · have hd₁leR : (d₁ : ℝ) ≤ (C₁ : ℝ) ^ (n + 1) := by exact_mod_cast hd₁le
      have hd₂leR : (d₂ : ℝ) ≤ (C₂ : ℝ) ^ (n + 1) := by exact_mod_cast hd₂le
      have h1 : NumberField.house ((d₂ : K) * u₁) ≤ (C₂ : ℝ) ^ (n + 1) * (C₁ : ℝ) ^ (n + 1) := by
        rw [NumberField.house_nat_mul]
        exact mul_le_mul hd₂leR hz₁house (NumberField.house_nonneg _) (by positivity)
      have h2 : NumberField.house ((d₁ : K) * u₂) ≤ (C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1) := by
        rw [NumberField.house_nat_mul]
        exact mul_le_mul hd₁leR hz₂house (NumberField.house_nonneg _) (by positivity)
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc
        NumberField.house ((d₂ : K) * u₁ + (d₁ : K) * u₂)
            ≤ NumberField.house ((d₂ : K) * u₁) + NumberField.house ((d₁ : K) * u₂) :=
              NumberField.house_add_le _ _
        _ ≤ (C₂ : ℝ) ^ (n + 1) * (C₁ : ℝ) ^ (n + 1) +
              (C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1) := add_le_add h1 h2
        _ = 2 * ((C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1)) := by ring
        _ ≤ (2 : ℝ) ^ (n + 1) * ((C₁ : ℝ) ^ (n + 1) * (C₂ : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
        _ = ((2 * C₁ * C₂ : ℕ) : ℝ) ^ (n + 1) := by
              push_cast
              rw [mul_assoc (2 : ℝ) (C₁ : ℝ) (C₂ : ℝ), mul_pow, mul_pow]

private lemma isEFunK_C {K : Type*} [Field K] [NumberField K] (a : K) :
    IsEFunK (PowerSeries.C a) := by
  obtain ⟨d, hdpos, hda⟩ := exists_pos_nat_mul_isIntegral_K a
  let C : ℕ := d + Nat.ceil (NumberField.house ((d : K) * a))
  have hd_le_C : d ≤ C := Nat.le_add_right _ _
  have hCpow : ∀ n : ℕ, C ≤ C ^ (n + 1) := fun n => Nat.le_self_pow (Nat.succ_ne_zero n) C
  refine ⟨C, fun n => ⟨d, hdpos, hd_le_C.trans (hCpow n), fun k _ => ?_⟩⟩
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_C]
    refine ⟨hda, ?_⟩
    have hhouse_le : NumberField.house ((d : K) * a) ≤ (C : ℝ) := by
      calc
        NumberField.house ((d : K) * a)
            ≤ (Nat.ceil (NumberField.house ((d : K) * a)) : ℝ) := Nat.le_ceil _
        _ ≤ (C : ℝ) := by exact_mod_cast Nat.le_add_left _ d
    exact hhouse_le.trans (by exact_mod_cast hCpow n)
  · simp [PowerSeries.coeff_C, hk, isIntegral_zero, house_zero_K]

private lemma isEFunK_X {K : Type*} [Field K] [NumberField K] :
    IsEFunK (PowerSeries.X : K⟦X⟧) := by
  refine ⟨1, fun _ => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  by_cases hk : k = 1
  · subst hk
    simp [isIntegral_one, house_one_K]
  · simp [PowerSeries.coeff_X, hk, isIntegral_zero, house_zero_K]

/-- Every polynomial over `K` viewed as a formal power series is a strict `E`-function over `K`. -/
theorem isEFunK_coe {K : Type*} [Field K] [NumberField K] (p : K[X]) :
    IsEFunK (p : K⟦X⟧) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.coe_C]
    exact isEFunK_C a
  | add p q hp hq =>
    rw [Polynomial.coe_add]
    exact hp.add hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X]
    exact h.mul isEFunK_X

/-- The formal derivative of a strict `E`-function over `K` is a strict `E`-function over `K`. -/
theorem IsEFunK.derivative {K : Type*} [Field K] [NumberField K] {f : K⟦X⟧}
    (hf : IsEFunK f) : IsEFunK (PowerSeries.derivative f) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hf.exists_pos
  refine ⟨C₁ ^ 2, fun n => ?_⟩
  obtain ⟨d, hdpos, hdle, hz⟩ := hC₁ (n + 1)
  have hpow_le : C₁ ^ (n + 1 + 1) ≤ (C₁ ^ 2) ^ (n + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hC₁pos (by omega)
  refine ⟨d, hdpos, hdle.trans hpow_le, fun k hk => ?_⟩
  obtain ⟨hzint, hzhouse⟩ := hz (k + 1) (by omega)
  have heq : (d : K) * ((k.factorial : K) * PowerSeries.coeff k (PowerSeries.derivative f)) =
      (d : K) * (((k + 1).factorial : K) * PowerSeries.coeff (k + 1) f) := by
    rw [PowerSeries.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring
  rw [heq]
  have hpow_leR : (C₁ : ℝ) ^ (n + 1 + 1) ≤ ((C₁ ^ 2 : ℕ) : ℝ) ^ (n + 1) := by
    exact_mod_cast hpow_le
  exact ⟨hzint, hzhouse.trans hpow_leR⟩

private lemma IsEFunK.pow {K : Type*} [Field K] [NumberField K] {f : K⟦X⟧}
    (hf : IsEFunK f) (k : ℕ) : IsEFunK (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isEFunK_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

private lemma IsEFunK.prod {K : Type*} [Field K] [NumberField K] {ι : Type*} (s : Finset ι)
    {f : ι → K⟦X⟧} (hf : ∀ i ∈ s, IsEFunK (f i)) : IsEFunK (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact isEFunK_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma IsEFunK.sum {K : Type*} [Field K] [NumberField K] {ι : Type*} (s : Finset ι)
    {f : ι → K⟦X⟧} (hf : ∀ i ∈ s, IsEFunK (f i)) : IsEFunK (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isEFunK_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any monomial product of powers of strict `E`-functions over `K` is a strict `E`-function. -/
theorem IsEFunK.prod_pow {K : Type*} [Field K] [NumberField K] {r : ℕ} {f : Fin r → K⟦X⟧}
    (hf : ∀ i, IsEFunK (f i)) (v : Fin r → ℕ) : IsEFunK (∏ i, f i ^ v i) :=
  IsEFunK.prod Finset.univ fun i _ => (hf i).pow (v i)

/-- A polynomial linear combination `Rform f P` of strict `E`-functions over `K` is a strict
`E`-function over `K`. -/
theorem IsEFunK.Rform {K : Type*} [Field K] [NumberField K] {m : ℕ} {f : Fin m → K⟦X⟧}
    (hf : ∀ j, IsEFunK (f j)) (P : Fin m → K[X]) : IsEFunK (Rform f P) := by
  dsimp only [PiTower.Round8ShidlovskiiLemma.Rform]
  exact IsEFunK.sum Finset.univ fun j _ => (isEFunK_coe (P j)).mul (hf j)

private lemma IsEFunK.house_coeff_le {K : Type*} [Field K] [NumberField K] {f : K⟦X⟧}
    (hf : IsEFunK f) :
    ∃ C : ℕ, ∀ k : ℕ,
      NumberField.house (PowerSeries.coeff k f) ≤ (C : ℝ) * (C : ℝ) ^ k / (k.factorial : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun k => ?_⟩
  obtain ⟨d, hdpos, _, hz⟩ := hC k
  obtain ⟨-, hz2⟩ := hz k le_rfl
  rw [NumberField.house_nat_mul, NumberField.house_nat_mul] at hz2
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hmul : (k.factorial : ℝ) * NumberField.house (PowerSeries.coeff k f) ≤
      (C : ℝ) * (C : ℝ) ^ k := by
    calc
      (k.factorial : ℝ) * NumberField.house (PowerSeries.coeff k f)
          ≤ (d : ℝ) * ((k.factorial : ℝ) * NumberField.house (PowerSeries.coeff k f)) :=
            le_mul_of_one_le_left (mul_nonneg hfact_pos.le (NumberField.house_nonneg _)) hd1
      _ ≤ (C : ℝ) ^ (k + 1) := hz2
      _ = (C : ℝ) * (C : ℝ) ^ k := by rw [pow_succ, mul_comm]
  exact (le_div_iff₀' hfact_pos).mpr hmul

private lemma IsEFunK.summable_norm {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {f : K⟦X⟧} (hf : IsEFunK f) (z : ℂ) :
    Summable fun k : ℕ => ‖φ (PowerSeries.coeff k f) * z ^ k‖ := by
  obtain ⟨C, hC⟩ := hf.house_coeff_le
  have hmaj : Summable fun k : ℕ => (C : ℝ) * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left (C : ℝ)
  refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul, norm_pow]
  calc
    ‖φ (PowerSeries.coeff k f)‖ * ‖z‖ ^ k
        ≤ NumberField.house (PowerSeries.coeff k f) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right (NumberField.norm_embedding_le_house _ φ) (by positivity)
    _ ≤ ((C : ℝ) * (C : ℝ) ^ k / (k.factorial : ℝ)) * ‖z‖ ^ k := by
          gcongr
          exact hC k
    _ = (C : ℝ) * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]; ring

/-- The power series of a strict `E`-function over `K` converges everywhere on `ℂ` through any
embedding `φ : K →+* ℂ`. -/
theorem IsEFunK.summable {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f : K⟦X⟧}
    (hf : IsEFunK f) (z : ℂ) :
    Summable fun k : ℕ => φ (PowerSeries.coeff k f) * z ^ k :=
  (hf.summable_norm φ z).of_norm

private lemma evalK_zero {K : Type*} [Field K] (φ : K →+* ℂ) (z : ℂ) :
    evalK φ (0 : K⟦X⟧) z = 0 := by
  unfold evalK
  simp

/-- Evaluating the constant series `1` at any `z : ℂ` gives `1`. -/
theorem evalK_one {K : Type*} [Field K] (φ : K →+* ℂ) (z : ℂ) :
    evalK φ (1 : K⟦X⟧) z = 1 := by
  unfold evalK
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [PowerSeries.coeff_one, hk]

/-- Evaluation of strict `E`-functions over `K` is multiplicative on `ℂ`. -/
theorem evalK_mul {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f g : K⟦X⟧}
    (hf : IsEFunK f) (hg : IsEFunK g) (z : ℂ) :
    evalK φ (f * g) z = evalK φ f z * evalK φ g z := by
  unfold evalK
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hf.summable_norm φ z) (hg.summable_norm φ z)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [map_mul, ← hsum, pow_add]
  ring

/-- Evaluation of strict `E`-functions over `K` is additive on `ℂ`. -/
theorem evalK_add {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f g : K⟦X⟧}
    (hf : IsEFunK f) (hg : IsEFunK g) (z : ℂ) :
    evalK φ (f + g) z = evalK φ f z + evalK φ g z := by
  unfold evalK
  rw [← ((hf.summable φ z).tsum_add (hg.summable φ z))]
  refine tsum_congr fun k => ?_
  rw [map_add, map_add, add_mul]

/-- Evaluating an embedded polynomial over `K` as a power series agrees with `Polynomial.eval`
after mapping coefficients by `φ`. -/
theorem evalK_coe {K : Type*} [Field K] (φ : K →+* ℂ) (p : K[X]) (z : ℂ) :
    evalK φ (p : K⟦X⟧) z = (p.map φ).eval z := by
  unfold evalK
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_coe, Polynomial.coeff_map]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk),
      map_zero, zero_mul]

private lemma evalK_pow {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f : K⟦X⟧}
    (hf : IsEFunK f) (k : ℕ) (z : ℂ) :
    evalK φ (f ^ k) z = evalK φ f z ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalK_one]
  | succ k ih => rw [pow_succ, pow_succ, evalK_mul φ (hf.pow k) hf z, ih]

/-- Evaluation of a polynomial linear form `Rform f P` equals the linear combination of
evaluations. -/
theorem evalK_Rform {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    {f : Fin m → K⟦X⟧} (hf : ∀ j, IsEFunK (f j)) (P : Fin m → K[X]) (z : ℂ) :
    evalK φ (Rform f P) z = ∑ j, ((P j).map φ).eval z * evalK φ (f j) z := by
  rw [Rform]
  have hterm : ∀ j : Fin m, IsEFunK ((P j : K⟦X⟧) * f j) :=
    fun j => (isEFunK_coe (P j)).mul (hf j)
  have hsum : ∀ s : Finset (Fin m),
      evalK φ (∑ j ∈ s, (P j : K⟦X⟧) * f j) z = ∑ j ∈ s, evalK φ ((P j : K⟦X⟧) * f j) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalK_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        evalK_add φ (hterm a) (IsEFunK.sum s fun j _ => hterm j) z, ih]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalK_mul φ (isEFunK_coe (P j)) (hf j) z, evalK_coe]

/-- Evaluation of a product of powers of strict `E`-functions equals the product of powers of
evaluations. -/
theorem evalK_prod_pow {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {r : ℕ}
    {f : Fin r → K⟦X⟧} (hf : ∀ i, IsEFunK (f i)) (v : Fin r → ℕ) (z : ℂ) :
    evalK φ (∏ i, f i ^ v i) z = ∏ i, evalK φ (f i) z ^ v i := by
  have hprod : ∀ s : Finset (Fin r),
      evalK φ (∏ i ∈ s, f i ^ v i) z = ∏ i ∈ s, evalK φ (f i ^ v i) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalK_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        evalK_mul φ ((hf a).pow (v a)) (IsEFunK.prod s fun i _ => (hf i).pow (v i)) z, ih]
  rw [hprod Finset.univ]
  refine Finset.prod_congr rfl fun i _ => evalK_pow φ (hf i) (v i) z

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    ∑' j : ℕ, x ^ j / (j.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

private lemma factorial_mul_factorial_le_add (ν₀ j : ℕ) :
    ν₀.factorial * j.factorial ≤ (j + ν₀).factorial := by
  have hchoose_pos : 0 < (j + ν₀).choose ν₀ := Nat.choose_pos (Nat.le_add_left ν₀ j)
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left ν₀ j)
  rw [Nat.add_sub_cancel] at hch
  calc
    ν₀.factorial * j.factorial
        = 1 * (ν₀.factorial * j.factorial) := (one_mul _).symm
    _ ≤ (j + ν₀).choose ν₀ * (ν₀.factorial * j.factorial) :=
        Nat.mul_le_mul_right _ hchoose_pos
    _ = (j + ν₀).factorial := by rw [← mul_assoc, hch]

private lemma norm_evalK_le_tsum_shift {K : Type*} [Field K] (φ : K →+* ℂ) (ψ : K⟦X⟧) (ν₀ : ℕ)
    (hvan : (PowerSeries.X : K⟦X⟧) ^ ν₀ ∣ ψ) (z : ℂ)
    (hsumm : Summable fun k => ‖φ (PowerSeries.coeff k ψ) * z ^ k‖) :
    ‖evalK φ ψ z‖ ≤ ∑' j, ‖φ (PowerSeries.coeff (j + ν₀) ψ) * z ^ (j + ν₀)‖ := by
  have hzero :
      ∑ k ∈ Finset.range ν₀, ‖φ (PowerSeries.coeff k ψ) * z ^ k‖ = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < ν₀ := Finset.mem_range.mp hk
    have hcoeff0 : PowerSeries.coeff k ψ = 0 := (PowerSeries.X_pow_dvd_iff.mp hvan) k hklt
    simp [hcoeff0]
  calc
    ‖evalK φ ψ z‖ = ‖∑' k, φ (PowerSeries.coeff k ψ) * z ^ k‖ := rfl
    _ ≤ ∑' k, ‖φ (PowerSeries.coeff k ψ) * z ^ k‖ := norm_tsum_le_tsum_norm hsumm
    _ = ∑ k ∈ Finset.range ν₀, ‖φ (PowerSeries.coeff k ψ) * z ^ k‖ +
          ∑' j, ‖φ (PowerSeries.coeff (j + ν₀) ψ) * z ^ (j + ν₀)‖ :=
        (hsumm.sum_add_tsum_nat_add ν₀).symm
    _ = ∑' j, ‖φ (PowerSeries.coeff (j + ν₀) ψ) * z ^ (j + ν₀)‖ := by
        rw [hzero, zero_add]

private lemma shift_term_le (B : ℝ) (hB : 0 ≤ B) (C ν₀ j : ℕ) (z : ℂ) :
    B * (((C : ℝ) * ‖z‖) ^ (j + ν₀) / ((j + ν₀).factorial : ℝ)) ≤
      (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
        (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) := by
  have hx : 0 ≤ (C : ℝ) * ‖z‖ := by positivity
  have hfac_prodR : (ν₀.factorial : ℝ) * (j.factorial : ℝ) ≤ ((j + ν₀).factorial : ℝ) := by
    exact_mod_cast factorial_mul_factorial_le_add ν₀ j
  have hfac_pos : (0 : ℝ) < (ν₀.factorial : ℝ) * (j.factorial : ℝ) := by positivity
  have hdiv_le : ((C : ℝ) * ‖z‖) ^ (j + ν₀) / ((j + ν₀).factorial : ℝ) ≤
      (((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
        (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) := by
    calc
      ((C : ℝ) * ‖z‖) ^ (j + ν₀) / ((j + ν₀).factorial : ℝ)
          ≤ ((C : ℝ) * ‖z‖) ^ (j + ν₀) / ((ν₀.factorial : ℝ) * (j.factorial : ℝ)) :=
            div_le_div_of_nonneg_left (pow_nonneg hx _) hfac_pos hfac_prodR
      _ = (((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
            (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) := by
            rw [pow_add]; ring
  calc
    B * (((C : ℝ) * ‖z‖) ^ (j + ν₀) / ((j + ν₀).factorial : ℝ))
        ≤ B * ((((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
            (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_le hB
    _ = (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
          (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) := by ring

/-- Remainder bound through one embedding (the small side of the method uses `φ` only). -/
theorem norm_evalK_le_of_coeff_le {K : Type*} [Field K] (φ : K →+* ℂ) (ψ : K⟦X⟧) (B : ℝ)
    (hB : 0 ≤ B) (C ν₀ : ℕ) (hvan : (PowerSeries.X : K⟦X⟧) ^ ν₀ ∣ ψ)
    (hψ : ∀ ν : ℕ, ‖φ (PowerSeries.coeff ν ψ)‖ ≤ B * (C : ℝ) ^ ν / (ν.factorial : ℝ)) (z : ℂ) :
    ‖evalK φ ψ z‖ ≤ B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ) * Real.exp ((C : ℝ) * ‖z‖) := by
  have hterm : ∀ k : ℕ,
      ‖φ (PowerSeries.coeff k ψ) * z ^ k‖ ≤
        B * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_pow]
    calc
      ‖φ (PowerSeries.coeff k ψ)‖ * ‖z‖ ^ k
          ≤ (B * (C : ℝ) ^ k / (k.factorial : ℝ)) * ‖z‖ ^ k := by
            gcongr
            exact hψ k
      _ = B * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow]; ring
  have hmaj : Summable fun k : ℕ => B * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left B
  have hsumm : Summable fun k => ‖φ (PowerSeries.coeff k ψ) * z ^ k‖ :=
    hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hnorm_le := norm_evalK_le_tsum_shift φ ψ ν₀ hvan z hsumm
  have hshift_le : ∀ j : ℕ,
      ‖φ (PowerSeries.coeff (j + ν₀) ψ) * z ^ (j + ν₀)‖ ≤
        (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
          (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) :=
    fun j => (hterm (j + ν₀)).trans (shift_term_le B hB C ν₀ j z)
  have hsumm_shift :
      Summable fun j => ‖φ (PowerSeries.coeff (j + ν₀) ψ) * z ^ (j + ν₀)‖ :=
    (summable_nat_add_iff ν₀).mpr hsumm
  have hsumm_rhs : Summable fun j : ℕ =>
      (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
        (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left _
  have htsum_le : ∑' j, ‖φ (PowerSeries.coeff (j + ν₀) ψ) * z ^ (j + ν₀)‖ ≤
      ∑' j, (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
        (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) :=
    hsumm_shift.tsum_le_tsum hshift_le hsumm_rhs
  refine hnorm_le.trans (htsum_le.trans_eq ?_)
  rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]

/-- Bridge: a rational strict `E`-function is a strict `E`-function over every number field. -/
theorem isEFunK_map_of_isEFunQ {K : Type*} [Field K] [NumberField K] (f : ℚ⟦X⟧)
    (hf : IsEFunQ f) : IsEFunK (PowerSeries.map (algebraMap ℚ K) f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun n => ?_⟩
  obtain ⟨d, hdpos, hdle, hz⟩ := hC n
  refine ⟨d, hdpos, hdle, fun k hk => ?_⟩
  obtain ⟨z, hzeq, hzle⟩ := hz k hk
  have heq :
      (d : K) * ((k.factorial : K) * PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ K) f)) =
        (z : K) := by
    have hmap := congr_arg (algebraMap ℚ K) hzeq
    simpa [PowerSeries.coeff_map, map_mul, map_natCast, map_intCast] using hmap
  rw [heq]
  refine ⟨isIntegral_intCast z, ?_⟩
  rw [NumberField.house_intCast]
  exact_mod_cast hzle

/-- Evaluating a rational power series mapped into `K` via `φ` agrees with `evalC`. -/
theorem evalK_map_rat {K : Type*} [Field K] [Algebra ℚ K] (φ : K →+* ℂ) (f : ℚ⟦X⟧) (z : ℂ) :
    evalK φ (PowerSeries.map (algebraMap ℚ K) f) z = evalC f z := by
  unfold evalK evalC
  refine tsum_congr fun k => ?_
  rw [PowerSeries.coeff_map]
  congr 1
  have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  exact RingHom.congr_fun hcomp (PowerSeries.coeff k f)

/-- The exponential series `expMulPS b` is a strict `E`-function over `K` for every `b : K`. -/
theorem isEFunK_expMulPS {K : Type*} [Field K] [NumberField K] (b : K) :
    IsEFunK (expMulPS b) := by
  obtain ⟨d₀, hd₀pos, hdb⟩ := exists_pos_nat_mul_isIntegral_K b
  let C : ℕ := d₀ + Nat.ceil (NumberField.house ((d₀ : K) * b))
  have hd₀_le_C : d₀ ≤ C := Nat.le_add_right _ _
  have hdb_le_C : NumberField.house ((d₀ : K) * b) ≤ (C : ℝ) := by
    calc
      NumberField.house ((d₀ : K) * b)
          ≤ (Nat.ceil (NumberField.house ((d₀ : K) * b)) : ℝ) := Nat.le_ceil _
      _ ≤ (C : ℝ) := by exact_mod_cast Nat.le_add_left _ d₀
  refine ⟨C, fun n =>
    ⟨d₀ ^ (n + 1), pow_pos hd₀pos _, Nat.pow_le_pow_left hd₀_le_C _, fun k hk => ?_⟩⟩
  have hk_le : k ≤ n + 1 := hk.trans (Nat.le_succ n)
  have hfact0 : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have heq : ((d₀ ^ (n + 1) : ℕ) : K) * ((k.factorial : K) * PowerSeries.coeff k (expMulPS b)) =
      (d₀ : K) ^ (n + 1 - k) * ((d₀ : K) * b) ^ k := by
    rw [expMulPS, PowerSeries.coeff_mk, mul_div_cancel₀ _ hfact0, Nat.cast_pow]
    have hsplit : (d₀ : K) ^ (n + 1) = (d₀ : K) ^ (n + 1 - k) * (d₀ : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [hsplit, mul_pow]
    ring
  rw [heq]
  refine ⟨((isIntegral_natCast d₀).pow _).mul (hdb.pow k), ?_⟩
  calc
    NumberField.house ((d₀ : K) ^ (n + 1 - k) * ((d₀ : K) * b) ^ k)
        ≤ NumberField.house ((d₀ : K) ^ (n + 1 - k)) * NumberField.house (((d₀ : K) * b) ^ k) :=
          NumberField.house_mul_le _ _
    _ = (d₀ : ℝ) ^ (n + 1 - k) * NumberField.house ((d₀ : K) * b) ^ k := by
          rw [NumberField.house_pow, NumberField.house_pow, house_natCast_K]
    _ ≤ (C : ℝ) ^ (n + 1 - k) * (C : ℝ) ^ k := by
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd₀_le_C) _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) hdb_le_C _)
            (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
    _ = (C : ℝ) ^ (n + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hk_le]

/-- Evaluating `expMulPS b` at `z : ℂ` through `φ` equals `Complex.exp (φ b * z)`. -/
theorem evalK_expMulPS {K : Type*} [Field K] (φ : K →+* ℂ) (b : K) (z : ℂ) :
    evalK φ (expMulPS b) z = Complex.exp (φ b * z) := by
  unfold evalK expMulPS
  have hterm : ∀ k : ℕ,
      φ (PowerSeries.coeff k (PowerSeries.mk fun n => b ^ n / (n.factorial : K))) * z ^ k =
        (φ b * z) ^ k / (k.factorial : ℂ) := by
    intro k
    rw [PowerSeries.coeff_mk, map_div₀, map_pow, map_natCast, mul_pow]
    ring
  simp_rw [hterm]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (φ b * z)).tsum_eq

/-- The formal derivative of `expMulPS b` equals `PowerSeries.C b * expMulPS b`. -/
theorem derivative_expMulPS {K : Type*} [Field K] [CharZero K] (b : K) :
    PowerSeries.derivative (expMulPS b) = PowerSeries.C b * expMulPS b := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [expMulPS, PowerSeries.coeff_mk, Nat.factorial_succ, pow_succ]
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  push_cast
  field_simp [hn, hf]

/-- The point `0` must be excluded: every value at `0` is the constant coefficient. -/
theorem o3_evalK_zero {K : Type*} [Field K] (φ : K →+* ℂ) (f : K⟦X⟧) :
    evalK φ f 0 = φ (PowerSeries.constantCoeff f) := by
  unfold evalK
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro k hk
    simp [hk]

end PiTower.Staging.W35E1NfEFunAlgebra

end
