import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-
# Rational E-Function Algebra and Complex Evaluation

Formalizes `Rform`, `evalC`, and `IsEFunQ`, together with closure under `1`, addition,
multiplication, polynomial embedding, formal differentiation, finite products of powers,
polynomial linear forms, the analytic remainder estimate `norm_evalC_le_of_coeff_le`,
and the O3 non-E-function control `o3_not_isEFunQ_factorial_series`.
-/

noncomputable section

namespace PiTower.Staging.W27S1AEFunAlgebra

open scoped Polynomial PowerSeries

/-- The linear form `R(P) = ∑ P_j f_j`, a power series at `0`. -/
def Rform {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (P : Fin m → K[X]) : K⟦X⟧ :=
  ∑ j, (P j : K⟦X⟧) * f j

/-- Value at `z : ℂ` of a power series with rational coefficients. -/
def evalC (f : ℚ⟦X⟧) (z : ℂ) : ℂ := ∑' k, ((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k

/-- `f = ∑ a_k X^k / (k.factorial)` is an `E`-function in the strict sense with rational
coefficients: `|a_k|` and a common denominator of `a_0, …, a_n` grow at most geometrically. -/
def IsEFunQ (f : ℚ⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
    ∀ k ≤ n, ∃ z : ℤ, (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k f) = z ∧
      |z| ≤ (C : ℤ) ^ (n + 1)

private lemma IsEFunQ.exists_pos {f : ℚ⟦X⟧} (hf : IsEFunQ f) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
      ∀ k ≤ n, ∃ z : ℤ, (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k f) = z ∧
        |z| ≤ (C : ℤ) ^ (n + 1) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨d, hdpos, hdle, _⟩ := hC 0
  simp only [zero_add, pow_one] at hdle
  exact ⟨C, hdpos.trans_le hdle, hC⟩

private lemma isEFunQ_zero : IsEFunQ 0 :=
  ⟨1, fun _ => ⟨1, one_pos, by simp, fun _ _ => ⟨0, by simp, by simp⟩⟩⟩

/-- The constant series `1` is an `E`-function over `ℚ`. -/
theorem isEFunQ_one : IsEFunQ 1 := by
  refine ⟨1, fun n => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  by_cases hk : k = 0
  · subst hk
    exact ⟨1, by simp, by simp⟩
  · exact ⟨0, by simp [PowerSeries.coeff_one, hk], by simp⟩

/-- The product of two `E`-functions over `ℚ` is an `E`-function over `ℚ`. -/
theorem IsEFunQ.mul {f g : ℚ⟦X⟧} (hf : IsEFunQ f) (hg : IsEFunQ g) : IsEFunQ (f * g) := by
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
    let z₁ : ℕ → ℤ := fun i => if h : i ≤ n then (hz₁ i h).choose else 0
    let z₂ : ℕ → ℤ := fun j => if h : j ≤ n then (hz₂ j h).choose else 0
    have hz₁_eq : ∀ i ≤ n, (d₁ : ℚ) * ((i.factorial : ℚ) * PowerSeries.coeff i f) = z₁ i := by
      intro i hi
      dsimp only [z₁]
      split_ifs
      exact (hz₁ i hi).choose_spec.1
    have hz₁_le : ∀ i ≤ n, |z₁ i| ≤ (C₁ : ℤ) ^ (n + 1) := by
      intro i hi
      dsimp only [z₁]
      split_ifs
      exact (hz₁ i hi).choose_spec.2
    have hz₂_eq : ∀ j ≤ n, (d₂ : ℚ) * ((j.factorial : ℚ) * PowerSeries.coeff j g) = z₂ j := by
      intro j hj
      dsimp only [z₂]
      split_ifs
      exact (hz₂ j hj).choose_spec.1
    have hz₂_le : ∀ j ≤ n, |z₂ j| ≤ (C₂ : ℤ) ^ (n + 1) := by
      intro j hj
      dsimp only [z₂]
      split_ifs
      exact (hz₂ j hj).choose_spec.2
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℤ) * z₁ i * z₂ (k - i), ?_, ?_⟩
    · rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hin : i ≤ n := hik.trans hk
      have hkn : k - i ≤ n := (Nat.sub_le k i).trans hk
      have hchoose :
          (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      calc
        (d₁ : ℚ) * (d₂ : ℚ) *
            ((k.factorial : ℚ) * (PowerSeries.coeff i f * PowerSeries.coeff (k - i) g))
            = (k.choose i : ℚ) * ((d₁ : ℚ) * ((i.factorial : ℚ) * PowerSeries.coeff i f)) *
                ((d₂ : ℚ) * (((k - i).factorial : ℚ) * PowerSeries.coeff (k - i) g)) := by
              rw [← hchoose]; ring
        _ = (k.choose i : ℚ) * (z₁ i : ℚ) * (z₂ (k - i) : ℚ) := by
              rw [hz₁_eq i hin, hz₂_eq (k - i) hkn]
    · have htri : |∑ i ∈ Finset.range (k + 1), (k.choose i : ℤ) * z₁ i * z₂ (k - i)| ≤
          ∑ i ∈ Finset.range (k + 1), |(k.choose i : ℤ) * z₁ i * z₂ (k - i)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm : ∑ i ∈ Finset.range (k + 1), |(k.choose i : ℤ) * z₁ i * z₂ (k - i)| ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℤ) * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hin : i ≤ n := hik.trans hk
        have hkn : k - i ≤ n := (Nat.sub_le k i).trans hk
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
        exact mul_le_mul (hz₁_le i hin) (hz₂_le (k - i) hkn) (abs_nonneg _) (by positivity)
      have hsum :
          (∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℤ) * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1))) =
          (2 : ℤ) ^ k * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
      have hpow2 : (2 : ℤ) ^ k * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1)) ≤
          ((2 * C₁ * C₂ : ℕ) : ℤ) ^ (n + 1) := by
        have h2k : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hCnonneg : (0 : ℤ) ≤ (C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1) := by positivity
        calc
          (2 : ℤ) ^ k * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1))
              ≤ (2 : ℤ) ^ (n + 1) * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right h2k hCnonneg
          _ = ((2 * C₁ * C₂ : ℕ) : ℤ) ^ (n + 1) := by
            push_cast
            rw [mul_assoc (2 : ℤ) (C₁ : ℤ) (C₂ : ℤ), mul_pow, mul_pow]
      exact htri.trans (hterm.trans (hsum.le.trans hpow2))

private lemma IsEFunQ.abs_coeff_le {f : ℚ⟦X⟧} (hf : IsEFunQ f) :
    ∃ C : ℕ, ∀ k : ℕ,
      |((PowerSeries.coeff k f : ℚ) : ℝ)| ≤ (C : ℝ) * (C : ℝ) ^ k / (k.factorial : ℝ) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun k => ?_⟩
  obtain ⟨d, hdpos, _, hz⟩ := hC k
  obtain ⟨z, hzeq, hzle⟩ := hz k le_rfl
  have hzeqR : (d : ℝ) * ((k.factorial : ℝ) * ((PowerSeries.coeff k f : ℚ) : ℝ)) = (z : ℝ) := by
    exact_mod_cast hzeq
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have habs : (d : ℝ) * (k.factorial : ℝ) * |((PowerSeries.coeff k f : ℚ) : ℝ)| = |(z : ℝ)| := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ)),
      ← abs_of_pos hfact_pos, ← abs_mul, ← abs_mul, mul_assoc, hzeqR]
  have hzleR : |(z : ℝ)| ≤ (C : ℝ) ^ (k + 1) := by exact_mod_cast hzle
  have hmul : (k.factorial : ℝ) * |((PowerSeries.coeff k f : ℚ) : ℝ)| ≤ (C : ℝ) * (C : ℝ) ^ k := by
    calc
      (k.factorial : ℝ) * |((PowerSeries.coeff k f : ℚ) : ℝ)|
          ≤ (d : ℝ) * ((k.factorial : ℝ) * |((PowerSeries.coeff k f : ℚ) : ℝ)|) :=
        le_mul_of_one_le_left (by positivity) hd1
      _ = |(z : ℝ)| := by rw [← mul_assoc, habs]
      _ ≤ (C : ℝ) ^ (k + 1) := hzleR
      _ = (C : ℝ) * (C : ℝ) ^ k := by rw [pow_succ, mul_comm]
  exact (le_div_iff₀' hfact_pos).mpr hmul

/-- The power series of a rational `E`-function converges absolutely everywhere on `ℂ`. -/
theorem IsEFunQ.summable {f : ℚ⟦X⟧} (hf : IsEFunQ f) (z : ℂ) :
    Summable fun k => ‖((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k‖ := by
  obtain ⟨C, hC⟩ := hf.abs_coeff_le
  have hmaj : Summable fun k : ℕ => (C : ℝ) * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left (C : ℝ)
  refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul, norm_pow, Complex.norm_ratCast]
  calc
    |((PowerSeries.coeff k f : ℚ) : ℝ)| * ‖z‖ ^ k
        ≤ ((C : ℝ) * (C : ℝ) ^ k / (k.factorial : ℝ)) * ‖z‖ ^ k := by
          gcongr
          exact hC k
    _ = (C : ℝ) * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow]; ring

/-- Evaluating the constant series `1` at any `z : ℂ` gives `1`. -/
theorem evalC_one (z : ℂ) : evalC 1 z = 1 := by
  unfold evalC
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [PowerSeries.coeff_one, hk]

/-- Evaluation of rational `E`-functions is multiplicative on `ℂ`. -/
theorem evalC_mul {f g : ℚ⟦X⟧} (hf : IsEFunQ f) (hg : IsEFunQ g) (z : ℂ) :
    evalC (f * g) z = evalC f z * evalC g z := by
  unfold evalC
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.summable z) (hg.summable z)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [← hsum, pow_add]
  ring

/-- Evaluation of rational `E`-functions is additive on `ℂ`. -/
theorem evalC_add {f g : ℚ⟦X⟧} (hf : IsEFunQ f) (hg : IsEFunQ g) (z : ℂ) :
    evalC (f + g) z = evalC f z + evalC g z := by
  unfold evalC
  rw [← ((hf.summable z).of_norm.tsum_add (hg.summable z).of_norm)]
  refine tsum_congr fun k => ?_
  rw [map_add]
  push_cast
  ring

/-- Evaluating an embedded rational polynomial as a power series agrees with `Polynomial.aeval`. -/
theorem evalC_coe (p : ℚ[X]) (z : ℂ) : evalC (p : ℚ⟦X⟧) z = Polynomial.aeval z p := by
  unfold evalC
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_coe, Algebra.smul_def, eq_ratCast]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk),
      Rat.cast_zero, zero_mul]

/-- The sum of two `E`-functions over `ℚ` is an `E`-function over `ℚ`. -/
theorem IsEFunQ.add {f g : ℚ⟦X⟧} (hf : IsEFunQ f) (hg : IsEFunQ g) : IsEFunQ (f + g) := by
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
    obtain ⟨z₁, hz₁eq, hz₁le⟩ := hz₁ k hk
    obtain ⟨z₂, hz₂eq, hz₂le⟩ := hz₂ k hk
    refine ⟨(d₂ : ℤ) * z₁ + (d₁ : ℤ) * z₂, ?_, ?_⟩
    · rw [map_add]
      push_cast
      calc
        (d₁ : ℚ) * (d₂ : ℚ) * ((k.factorial : ℚ) * (PowerSeries.coeff k f + PowerSeries.coeff k g))
            = (d₂ : ℚ) * ((d₁ : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k f)) +
                (d₁ : ℚ) * ((d₂ : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k g)) := by ring
        _ = (d₂ : ℚ) * (z₁ : ℚ) + (d₁ : ℚ) * (z₂ : ℚ) := by rw [hz₁eq, hz₂eq]
    · have htri : |(d₂ : ℤ) * z₁ + (d₁ : ℤ) * z₂| ≤ |(d₂ : ℤ) * z₁| + |(d₁ : ℤ) * z₂| :=
        abs_add_le _ _
      have hd₁leZ : (d₁ : ℤ) ≤ (C₁ : ℤ) ^ (n + 1) := by exact_mod_cast hd₁le
      have hd₂leZ : (d₂ : ℤ) ≤ (C₂ : ℤ) ^ (n + 1) := by exact_mod_cast hd₂le
      have h1 : |(d₂ : ℤ) * z₁| ≤ (C₂ : ℤ) ^ (n + 1) * (C₁ : ℤ) ^ (n + 1) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul hd₂leZ hz₁le (abs_nonneg _) (by positivity)
      have h2 : |(d₁ : ℤ) * z₂| ≤ (C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul hd₁leZ hz₂le (abs_nonneg _) (by positivity)
      have h2pow : (2 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := by
        calc
          (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℤ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hCnonneg : (0 : ℤ) ≤ (C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1) := by positivity
      calc
        |(d₂ : ℤ) * z₁ + (d₁ : ℤ) * z₂|
            ≤ (C₂ : ℤ) ^ (n + 1) * (C₁ : ℤ) ^ (n + 1) +
                (C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1) := htri.trans (add_le_add h1 h2)
        _ = 2 * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1)) := by ring
        _ ≤ (2 : ℤ) ^ (n + 1) * ((C₁ : ℤ) ^ (n + 1) * (C₂ : ℤ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right h2pow hCnonneg
        _ = ((2 * C₁ * C₂ : ℕ) : ℤ) ^ (n + 1) := by
          push_cast
          rw [mul_assoc (2 : ℤ) (C₁ : ℤ) (C₂ : ℤ), mul_pow, mul_pow]

private lemma isEFunQ_C (q : ℚ) : IsEFunQ (PowerSeries.C q) := by
  let C : ℕ := q.den + q.num.natAbs
  have hden_le : q.den ≤ C := Nat.le_add_right _ _
  have hnum_le : |q.num| ≤ (C : ℤ) := by
    have : |q.num| = (q.num.natAbs : ℤ) := Int.abs_eq_natAbs q.num
    rw [this]
    exact_mod_cast Nat.le_add_left q.num.natAbs q.den
  have hCpow : ∀ n : ℕ, C ≤ C ^ (n + 1) := fun n =>
    Nat.le_self_pow (Nat.succ_ne_zero n) C
  refine ⟨C, fun n => ⟨q.den, q.pos, hden_le.trans (hCpow n), fun k _ => ?_⟩⟩
  by_cases hk : k = 0
  · subst hk
    refine ⟨q.num, ?_, ?_⟩
    · simp only [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_C]
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      conv_lhs => rhs; rw [← q.num_div_den]
      exact mul_div_cancel₀ _ hden_ne
    · have hCpowZ : (C : ℤ) ≤ (C : ℤ) ^ (n + 1) := by exact_mod_cast hCpow n
      exact hnum_le.trans hCpowZ
  · refine ⟨0, ?_, by simp⟩
    simp [PowerSeries.coeff_C, hk]

private lemma isEFunQ_X : IsEFunQ PowerSeries.X := by
  refine ⟨1, fun _ => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  by_cases hk : k = 1
  · subst hk
    exact ⟨1, by simp, by simp⟩
  · exact ⟨0, by simp [PowerSeries.coeff_X, hk], by simp⟩

/-- Every rational polynomial viewed as a formal power series is an `E`-function over `ℚ`. -/
theorem isEFunQ_coe (p : ℚ[X]) : IsEFunQ (p : ℚ⟦X⟧) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.coe_C]
    exact isEFunQ_C a
  | add p q hp hq =>
    rw [Polynomial.coe_add]
    exact hp.add hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, Polynomial.coe_X]
    exact h.mul isEFunQ_X

/-- The formal derivative of an `E`-function over `ℚ` is an `E`-function over `ℚ`. -/
theorem IsEFunQ.derivative {f : ℚ⟦X⟧} (hf : IsEFunQ f) :
    IsEFunQ (PowerSeries.derivative f) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hf.exists_pos
  refine ⟨C₁ ^ 2, fun n => ?_⟩
  obtain ⟨d, hdpos, hdle, hz⟩ := hC₁ (n + 1)
  have hpow_le : C₁ ^ (n + 1 + 1) ≤ (C₁ ^ 2) ^ (n + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hC₁pos (by omega)
  refine ⟨d, hdpos, hdle.trans hpow_le, fun k hk => ?_⟩
  obtain ⟨z, hzeq, hzle⟩ := hz (k + 1) (by omega)
  refine ⟨z, ?_, ?_⟩
  · rw [PowerSeries.coeff_derivative]
    have hfac : (k.factorial : ℚ) * (PowerSeries.coeff (k + 1) f * ((k : ℚ) + 1)) =
        ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1) f := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, hzeq]
  · have hpow_leZ : (C₁ : ℤ) ^ (n + 1 + 1) ≤ ((C₁ ^ 2 : ℕ) : ℤ) ^ (n + 1) := by
      exact_mod_cast hpow_le
    exact hzle.trans hpow_leZ

private lemma IsEFunQ.pow {f : ℚ⟦X⟧} (hf : IsEFunQ f) (k : ℕ) : IsEFunQ (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isEFunQ_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

private lemma IsEFunQ.prod {ι : Type*} (s : Finset ι) {f : ι → ℚ⟦X⟧}
    (hf : ∀ i ∈ s, IsEFunQ (f i)) : IsEFunQ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact isEFunQ_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma IsEFunQ.sum {ι : Type*} (s : Finset ι) {f : ι → ℚ⟦X⟧}
    (hf : ∀ i ∈ s, IsEFunQ (f i)) : IsEFunQ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isEFunQ_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any monomial product of powers of rational `E`-functions is an `E`-function over `ℚ`. -/
theorem IsEFunQ.prod_pow {r : ℕ} {f : Fin r → ℚ⟦X⟧} (hf : ∀ i, IsEFunQ (f i))
    (v : Fin r → ℕ) : IsEFunQ (∏ i, f i ^ v i) :=
  IsEFunQ.prod Finset.univ fun i _ => (hf i).pow (v i)

/-- A polynomial linear combination `Rform f P` of rational `E`-functions is an `E`-function over `ℚ`. -/
theorem IsEFunQ.Rform {m : ℕ} {f : Fin m → ℚ⟦X⟧} (hf : ∀ j, IsEFunQ (f j))
    (P : Fin m → ℚ[X]) : IsEFunQ (Rform f P) := by
  dsimp only [PiTower.Staging.W27S1AEFunAlgebra.Rform]
  exact IsEFunQ.sum Finset.univ fun j _ => (isEFunQ_coe (P j)).mul (hf j)

private lemma evalC_zero (z : ℂ) : evalC 0 z = 0 := by
  unfold evalC
  simp

private lemma evalC_pow {f : ℚ⟦X⟧} (hf : IsEFunQ f) (k : ℕ) (z : ℂ) :
    evalC (f ^ k) z = evalC f z ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalC_one]
  | succ k ih => rw [pow_succ, pow_succ, evalC_mul (hf.pow k) hf z, ih]

/-- Evaluation of a polynomial linear form `Rform f P` equals the linear combination of evaluations. -/
theorem evalC_Rform {m : ℕ} {f : Fin m → ℚ⟦X⟧} (hf : ∀ j, IsEFunQ (f j))
    (P : Fin m → ℚ[X]) (z : ℂ) :
    evalC (Rform f P) z = ∑ j, Polynomial.aeval z (P j) * evalC (f j) z := by
  rw [Rform]
  have hterm : ∀ j : Fin m, IsEFunQ ((P j : ℚ⟦X⟧) * f j) :=
    fun j => (isEFunQ_coe (P j)).mul (hf j)
  have hsum : ∀ s : Finset (Fin m),
      evalC (∑ j ∈ s, (P j : ℚ⟦X⟧) * f j) z = ∑ j ∈ s, evalC ((P j : ℚ⟦X⟧) * f j) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalC_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        evalC_add (hterm a) (IsEFunQ.sum s fun j _ => hterm j) z, ih]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalC_mul (isEFunQ_coe (P j)) (hf j) z, evalC_coe]

/-- Evaluation of a product of powers of rational `E`-functions equals the product of powers of evaluations. -/
theorem evalC_prod_pow {r : ℕ} {f : Fin r → ℚ⟦X⟧} (hf : ∀ i, IsEFunQ (f i))
    (v : Fin r → ℕ) (z : ℂ) :
    evalC (∏ i, f i ^ v i) z = ∏ i, evalC (f i) z ^ v i := by
  have hprod : ∀ s : Finset (Fin r),
      evalC (∏ i ∈ s, f i ^ v i) z = ∏ i ∈ s, evalC (f i ^ v i) z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalC_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        evalC_mul ((hf a).pow (v a)) (IsEFunQ.prod s fun i _ => (hf i).pow (v i)) z, ih]
  rw [hprod Finset.univ]
  refine Finset.prod_congr rfl fun i _ => evalC_pow (hf i) (v i) z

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

private lemma norm_evalC_le_tsum_shift (φ : ℚ⟦X⟧) (ν₀ : ℕ)
    (hvan : (PowerSeries.X : ℚ⟦X⟧) ^ ν₀ ∣ φ) (z : ℂ)
    (hsumm : Summable fun k => ‖((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖) :
    ‖evalC φ z‖ ≤ ∑' j, ‖((PowerSeries.coeff (j + ν₀) φ : ℚ) : ℂ) * z ^ (j + ν₀)‖ := by
  have hzero :
      ∑ k ∈ Finset.range ν₀, ‖((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖ = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < ν₀ := Finset.mem_range.mp hk
    have hcoeff0 : PowerSeries.coeff k φ = 0 := (PowerSeries.X_pow_dvd_iff.mp hvan) k hklt
    simp [hcoeff0]
  calc
    ‖evalC φ z‖ = ‖∑' k, ((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖ := rfl
    _ ≤ ∑' k, ‖((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖ := norm_tsum_le_tsum_norm hsumm
    _ = ∑ k ∈ Finset.range ν₀, ‖((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖ +
          ∑' j, ‖((PowerSeries.coeff (j + ν₀) φ : ℚ) : ℂ) * z ^ (j + ν₀)‖ :=
        (hsumm.sum_add_tsum_nat_add ν₀).symm
    _ = ∑' j, ‖((PowerSeries.coeff (j + ν₀) φ : ℚ) : ℂ) * z ^ (j + ν₀)‖ := by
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

/-- Remainder bound for evaluating a power series vanishing to order at least `ν₀` at `0`
whose coefficients satisfy `|coeff ν φ| ≤ B * C ^ ν / (ν.factorial)`. -/
theorem norm_evalC_le_of_coeff_le (φ : ℚ⟦X⟧) (B : ℝ) (hB : 0 ≤ B) (C ν₀ : ℕ)
    (hvan : (PowerSeries.X : ℚ⟦X⟧) ^ ν₀ ∣ φ)
    (hφ : ∀ ν : ℕ, |((PowerSeries.coeff ν φ : ℚ) : ℝ)| ≤ B * (C : ℝ) ^ ν / (ν.factorial : ℝ))
    (z : ℂ) :
    ‖evalC φ z‖ ≤ B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ) * Real.exp ((C : ℝ) * ‖z‖) := by
  have hterm : ∀ k : ℕ,
      ‖((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖ ≤
        B * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_ratCast]
    calc
      |((PowerSeries.coeff k φ : ℚ) : ℝ)| * ‖z‖ ^ k
          ≤ (B * (C : ℝ) ^ k / (k.factorial : ℝ)) * ‖z‖ ^ k := by
            gcongr
            exact hφ k
      _ = B * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow]; ring
  have hmaj : Summable fun k : ℕ => B * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left B
  have hsumm : Summable fun k => ‖((PowerSeries.coeff k φ : ℚ) : ℂ) * z ^ k‖ :=
    hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hnorm_le := norm_evalC_le_tsum_shift φ ν₀ hvan z hsumm
  have hshift_le : ∀ j : ℕ,
      ‖((PowerSeries.coeff (j + ν₀) φ : ℚ) : ℂ) * z ^ (j + ν₀)‖ ≤
        (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
          (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) :=
    fun j => (hterm (j + ν₀)).trans (shift_term_le B hB C ν₀ j z)
  have hsumm_shift :
      Summable fun j => ‖((PowerSeries.coeff (j + ν₀) φ : ℚ) : ℂ) * z ^ (j + ν₀)‖ :=
    (summable_nat_add_iff ν₀).mpr hsumm
  have hsumm_rhs : Summable fun j : ℕ =>
      (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
        (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left _
  have htsum_le : ∑' j, ‖((PowerSeries.coeff (j + ν₀) φ : ℚ) : ℂ) * z ^ (j + ν₀)‖ ≤
      ∑' j, (B * ((C : ℝ) * ‖z‖) ^ ν₀ / (ν₀.factorial : ℝ)) *
        (((C : ℝ) * ‖z‖) ^ j / (j.factorial : ℝ)) :=
    hsumm_shift.tsum_le_tsum hshift_le hsumm_rhs
  refine hnorm_le.trans (htsum_le.trans_eq ?_)
  rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]

private lemma pow_le_factorial_add (m : ℕ) : ∀ n : ℕ, m ^ n ≤ (m + n).factorial
  | 0 => by simpa using Nat.succ_le_of_lt (Nat.factorial_pos m)
  | n + 1 => by
    rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (m ^ n) m]
    exact Nat.mul_le_mul (by omega) (pow_le_factorial_add m n)

/-- True-negative O3 control: `∑ k.factorial X^k` is not an `E`-function over `ℚ`. -/
theorem o3_not_isEFunQ_factorial_series :
    ¬ IsEFunQ (PowerSeries.mk fun k : ℕ => (k.factorial : ℚ)) := by
  rintro ⟨C, hC⟩
  let m : ℕ := C + 1
  let k : ℕ := m + (m + 1)
  have hm_le : m ^ (m + 1) ≤ k.factorial := pow_le_factorial_add m (m + 1)
  have hk1 : k + 1 = (m + 1) + (m + 1) := by dsimp [k]; omega
  have hpow_le : m ^ (k + 1) ≤ k.factorial * k.factorial := by
    rw [hk1, pow_add]
    exact Nat.mul_le_mul hm_le hm_le
  have hC_lt : C ^ (k + 1) < m ^ (k + 1) :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self C) (Nat.succ_ne_zero k)
  obtain ⟨d, hdpos, _, hz⟩ := hC k
  obtain ⟨z, hzeq, hzle⟩ := hz k le_rfl
  rw [PowerSeries.coeff_mk] at hzeq
  have hz_eq : z = ((d * (k.factorial * k.factorial) : ℕ) : ℤ) := by
    have hq : (z : ℚ) = ((d * (k.factorial * k.factorial) : ℕ) : ℚ) := by
      rw [← hzeq]
      push_cast
      ring
    exact_mod_cast hq
  have hle_z : (k.factorial * k.factorial : ℤ) ≤ z := by
    rw [hz_eq]
    exact_mod_cast Nat.le_mul_of_pos_left (k.factorial * k.factorial) hdpos
  have hz_le_nat : k.factorial * k.factorial ≤ C ^ (k + 1) := by
    have hz_abs : z ≤ (C : ℤ) ^ (k + 1) := (le_abs_self z).trans hzle
    exact_mod_cast hle_z.trans hz_abs
  omega

end PiTower.Staging.W27S1AEFunAlgebra

end
