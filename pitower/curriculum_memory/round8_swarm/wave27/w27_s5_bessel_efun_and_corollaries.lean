import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BesselFunctionAlgIndep
import PiTower.Verified.Round8BesselRatioIrrationalityExponent
import PiTower.Verified.Round8SiegelBesselKernelAndOrder

/-
# Bessel E-Function Package and Algebraic Independence Corollaries

Implements Nodes S5a, S5b, S5c, S5d, S5e, and S5f of Siegel (1929) Bessel algebraic
independence instantiation on top of Siegel-Shidlovskii, together with an O3 control.
-/

noncomputable section

namespace PiTower.Staging.W27S5BesselEFunAndCorollaries

open scoped Polynomial PowerSeries
open PiTower.Round8SiegelBesselKernelAndOrder (besselJ0PS besselJ0PS_ode)
open PiTower.Round8BesselFunctionAlgIndep (bessel_function_algIndep)
open PiTower.Round8BesselRatioIrrationalityExponent (besselJ_nat_real_eq)

/-- Value at `z : ℂ` of a power series with rational coefficients. -/
def evalC (f : ℚ⟦X⟧) (z : ℂ) : ℂ := ∑' k, ((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k

/-- `f = ∑ a_k X^k / k.factorial` is an `E`-function in the strict sense with rational
coefficients: `|a_k|` and a common denominator of `a_0, …, a_n` grow at most geometrically. -/
def IsEFunQ (f : ℚ⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
    ∀ k ≤ n, ∃ z : ℤ, (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k f) = z ∧
      |z| ≤ (C : ℤ) ^ (n + 1)

/-- The pair `(J_0, J_0')` of power series. -/
def bG : Fin 2 → ℚ⟦X⟧ :=
  fun i => if i = 0 then besselJ0PS else PowerSeries.derivative besselJ0PS

/-- The matrix of `X y' = A y` for `(J_0, J_0')`. -/
def bA2 : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then Polynomial.X
    else if i = 1 ∧ j = 0 then -Polynomial.X
    else if i = 1 ∧ j = 1 then -1
    else 0

/- ## ODE System for `(J_0, J_0')` -/

/-- The power series pair `bG = (J_0, J_0')` satisfies `X y' = 0 + bA2 * y`. -/
theorem bessel_pair_ode (i : Fin 2) :
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (bG i) =
      (((0 : Fin 2 → ℚ[X]) i : ℚ[X]) : ℚ⟦X⟧) + ∑ j, (bA2 i j : ℚ⟦X⟧) * bG j := by
  fin_cases i
  · simp [bG, bA2, Fin.sum_univ_two, Polynomial.coe_X]
  · simp only [bG, bA2, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply, Polynomial.coe_zero,
      zero_add, Fin.isValue]
    norm_num
    linear_combination besselJ0PS_ode

/- ## Node S5a: Strict E-Function Property for `bG` -/

private lemma besselJ0PS_efun_term (N j : ℕ) (hj : j ≤ N) :
    ∃ z : ℤ, ((4 ^ N : ℕ) : ℚ) * ((j.factorial : ℚ) * PowerSeries.coeff j besselJ0PS) = z ∧
      |z| ≤ (4 : ℤ) ^ N := by
  by_cases hj_even : Even j
  · rcases hj_even with ⟨m, hm⟩
    have hj_eq : j = 2 * m := by omega
    have hm_le : m ≤ N := by omega
    have hdiv : j / 2 = m := by omega
    have hev : Even j := ⟨m, hm⟩
    let z : ℤ := (-1 : ℤ) ^ m * (4 : ℤ) ^ (N - m) * ((2 * m).choose m : ℤ)
    refine ⟨z, ?_, ?_⟩
    · simp only [besselJ0PS, PowerSeries.coeff_mk, hev, ↓reduceIte, hdiv]
      have hbinom : ((2 * m).factorial : ℚ) = ((2 * m).choose m : ℚ) * (m.factorial : ℚ) ^ 2 := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        rw [show 2 * m - m = m by omega] at h
        exact_mod_cast (show (2 * m).factorial = (2 * m).choose m * m.factorial ^ 2 by
          rw [← h, sq]; ring)
      have hpow4 : (4 : ℚ) ^ N = (4 : ℚ) ^ (N - m) * (4 : ℚ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      have hmf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h4m_ne : (4 : ℚ) ^ m ≠ 0 := by positivity
      dsimp [z]
      rw [hj_eq, hbinom]
      push_cast
      rw [hpow4]
      field_simp [hmf_ne, h4m_ne]
    · have hchoose_le : (2 * m).choose m ≤ 4 ^ m := by
        calc (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
          _ = 4 ^ m := by rw [pow_mul]; norm_num
      have hnat_le : 4 ^ (N - m) * (2 * m).choose m ≤ 4 ^ N := by
        calc 4 ^ (N - m) * (2 * m).choose m ≤ 4 ^ (N - m) * 4 ^ m :=
              Nat.mul_le_mul_left _ hchoose_le
          _ = 4 ^ N := by rw [← pow_add, Nat.sub_add_cancel hm_le]
      dsimp [z]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, show |(4 : ℤ)| = 4 by decide, Int.abs_natCast]
      exact_mod_cast hnat_le
  · refine ⟨0, ?_, by simp⟩
    simp [besselJ0PS, hj_even]

/-- Both components of `bG = (J_0, J_0')` satisfy the strict rational E-function growth bound. -/
theorem isEFunQ_bG (i : Fin 2) : IsEFunQ (bG i) := by
  refine ⟨4, fun n => ⟨4 ^ (n + 1), by positivity, le_rfl, fun k hk => ?_⟩⟩
  fin_cases i
  · change ∃ z : ℤ, ((4 ^ (n + 1) : ℕ) : ℚ) *
        ((k.factorial : ℚ) * PowerSeries.coeff k besselJ0PS) = z ∧ |z| ≤ (4 : ℤ) ^ (n + 1)
    exact besselJ0PS_efun_term (n + 1) k (by omega)
  · change ∃ z : ℤ, ((4 ^ (n + 1) : ℕ) : ℚ) *
        ((k.factorial : ℚ) * PowerSeries.coeff k (PowerSeries.derivative besselJ0PS)) = z ∧
        |z| ≤ (4 : ℤ) ^ (n + 1)
    have hcoeff : (k.factorial : ℚ) * PowerSeries.coeff k (PowerSeries.derivative besselJ0PS) =
        ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1) besselJ0PS := by
      rw [PowerSeries.coeff_derivative, Nat.factorial_succ]
      push_cast
      ring
    rw [hcoeff]
    exact besselJ0PS_efun_term (n + 1) (k + 1) (by omega)

/- ## Node S5b: Evaluation at `z : ℂ` Matching `Complex.besselJ` -/

private lemma regularizedHGFunCoeff_zero_singleton_nat (r k : ℕ) :
    Complex.regularizedHGFunCoeff 0 {((r : ℂ) + 1)} k =
      1 / ((k.factorial : ℂ) * ((r + k).factorial : ℂ)) := by
  have hgamma : Complex.Gamma (((r : ℂ) + 1) + (k : ℂ)) = (((r + k).factorial : ℕ) : ℂ) := by
    have harg : ((r : ℂ) + 1) + (k : ℂ) = (((r + k : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [harg, Complex.Gamma_nat_eq_factorial]
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, hgamma, one_div]

/-- Evaluation of `bG 0 = J_0` at `z : ℂ` equals `Complex.besselJ 0 z`. -/
theorem evalC_bG_zero (z : ℂ) : evalC (bG 0) z = Complex.besselJ 0 z := by
  change evalC besselJ0PS z = Complex.besselJ 0 z
  unfold evalC
  have hsupp : Function.support (fun k : ℕ => ((PowerSeries.coeff k besselJ0PS : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun k : ℕ => 2 * k) := fun k hk => by
    by_contra hnot
    exact hk (by simp [besselJ0PS, show ¬ Even k by rintro ⟨m, hm⟩; exact hnot ⟨m, (by dsimp; omega)⟩])
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp]
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_zero, one_mul, zero_add]
  simp only [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  refine tsum_congr fun k => ?_
  have hev : Even (2 * k) := ⟨k, by omega⟩
  simp only [besselJ0PS, PowerSeries.coeff_mk, hev, ↓reduceIte, show (2 * k) / 2 = k by omega]
  have hcoeff := regularizedHGFunCoeff_zero_singleton_nat 0 k
  simp only [Nat.cast_zero, zero_add] at hcoeff
  rw [hcoeff]
  push_cast
  rw [show -((z / 2) ^ 2) = (-1 : ℂ) * (z ^ 2) / 4 by ring, mul_div_assoc, mul_pow, div_pow,
    pow_mul z 2 k]
  ring

/-- Evaluation of `bG 1 = J_0'` at `z : ℂ` equals `-Complex.besselJ 1 z`. -/
theorem evalC_bG_one (z : ℂ) : evalC (bG 1) z = -Complex.besselJ 1 z := by
  change evalC (PowerSeries.derivative besselJ0PS) z = -Complex.besselJ 1 z
  unfold evalC
  have hsupp : Function.support (fun k : ℕ =>
      ((PowerSeries.coeff k (PowerSeries.derivative besselJ0PS) : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun k : ℕ => 2 * k + 1) := fun k hk => by
    by_contra hnot
    exact hk (by simp [PowerSeries.coeff_derivative, besselJ0PS,
      show ¬ Even (k + 1) by rintro ⟨m, hm⟩; exact hnot ⟨m - 1, (by dsimp; omega)⟩])
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega) hsupp]
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_one, one_add_one_eq_two]
  simp only [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [← neg_mul, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
  rw [PowerSeries.coeff_derivative]
  simp only [besselJ0PS, PowerSeries.coeff_mk, hev, ↓reduceIte,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have hcoeff := regularizedHGFunCoeff_zero_singleton_nat 1 k
  simp only [Nat.cast_one, one_add_one_eq_two] at hcoeff
  rw [hcoeff]
  have hfac_cast : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_ne : ((k : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4k_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast
  rw [show (2 * (k : ℂ) + 1 + 1) = 2 * ((k : ℂ) + 1) by ring,
    show -((z / 2) ^ 2) = (-1 : ℂ) * (z ^ 2) / 4 by ring, mul_div_assoc, mul_pow, div_pow,
    pow_succ (-1 : ℂ) k, pow_succ (4 : ℂ) k, pow_succ' z (2 * k), pow_mul z 2 k,
    show (1 + k : ℕ) = k + 1 by omega, hfac_cast]
  field_simp [hk_ne, hkf_ne, h4k_ne]
  ring

/- ## Node S5c: Algebraic Independence of `bG` over `ℚ[X]` -/

private def AbsSummableC (f : ℚ⟦X⟧) (z : ℂ) : Prop :=
  Summable (fun k : ℕ => ‖((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k‖)

private lemma absSummableC_of_isEFunQ {f : ℚ⟦X⟧} (hf : IsEFunQ f) (z : ℂ) :
    AbsSummableC f z := by
  obtain ⟨C, hC⟩ := hf
  have hbound : ∀ k : ℕ, ‖((PowerSeries.coeff k f : ℚ) : ℂ) * z ^ k‖ ≤
      (C : ℝ) * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
    intro k
    obtain ⟨d, hd_pos, _, hk⟩ := hC k
    obtain ⟨m, hm_eq, hm_abs⟩ := hk k le_rfl
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hfac_posR : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hcoeff_eq : ((PowerSeries.coeff k f : ℚ) : ℝ) = (m : ℝ) / ((d : ℝ) * (k.factorial : ℝ)) := by
      have hm_eqR : (d : ℝ) * ((k.factorial : ℝ) * ((PowerSeries.coeff k f : ℚ) : ℝ)) = (m : ℝ) := by
        exact_mod_cast hm_eq
      rw [eq_div_iff (mul_ne_zero hd_posR.ne' hfac_posR.ne')]
      linarith
    have hm_leR : |(m : ℝ)| ≤ (C : ℝ) ^ (k + 1) := by exact_mod_cast hm_abs
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hcoeff_norm : ‖((PowerSeries.coeff k f : ℚ) : ℂ)‖ ≤ (C : ℝ) ^ (k + 1) / (k.factorial : ℝ) := by
      rw [Complex.norm_ratCast, hcoeff_eq, abs_div,
        abs_of_pos (mul_pos hd_posR hfac_posR)]
      calc |(m : ℝ)| / ((d : ℝ) * (k.factorial : ℝ))
          ≤ (C : ℝ) ^ (k + 1) / ((1 : ℝ) * (k.factorial : ℝ)) := by gcongr
        _ = (C : ℝ) ^ (k + 1) / (k.factorial : ℝ) := by rw [one_mul]
    rw [norm_mul, norm_pow]
    calc ‖((PowerSeries.coeff k f : ℚ) : ℂ)‖ * ‖z‖ ^ k
        ≤ ((C : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * ‖z‖ ^ k := by gcongr
      _ = (C : ℝ) * (((C : ℝ) * ‖z‖) ^ k / (k.factorial : ℝ)) := by
          rw [pow_succ', mul_pow]; ring
  exact ((Real.summable_pow_div_factorial ((C : ℝ) * ‖z‖)).mul_left (C : ℝ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hbound

private lemma absSummableC_zero (z : ℂ) : AbsSummableC 0 z := by
  simp [AbsSummableC]

private lemma evalC_zero (z : ℂ) : evalC 0 z = 0 := by
  simp [evalC]

private lemma absSummableC_add {f g : ℚ⟦X⟧} {z : ℂ}
    (hf : AbsSummableC f z) (hg : AbsSummableC g z) : AbsSummableC (f + g) z :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    rw [map_add, Rat.cast_add, add_mul]
    exact norm_add_le _ _

private lemma evalC_add {f g : ℚ⟦X⟧} {z : ℂ}
    (hf : AbsSummableC f z) (hg : AbsSummableC g z) :
    evalC (f + g) z = evalC f z + evalC g z := by
  unfold evalC
  rw [← hf.of_norm.tsum_add hg.of_norm]
  exact tsum_congr fun k => by rw [map_add, Rat.cast_add, add_mul]

private lemma absSummableC_mul {f g : ℚ⟦X⟧} {z : ℂ}
    (hf : AbsSummableC f z) (hg : AbsSummableC g z) : AbsSummableC (f * g) z := by
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  have hterm : ((PowerSeries.coeff k (f * g) : ℚ) : ℂ) * z ^ k =
      ∑ kl ∈ Finset.antidiagonal k,
        (((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * z ^ kl.1) *
          (((PowerSeries.coeff kl.2 g : ℚ) : ℂ) * z ^ kl.2) := by
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hk : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
    rw [Rat.cast_mul]
    calc ((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * ((PowerSeries.coeff kl.2 g : ℚ) : ℂ) * z ^ k
        = ((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * ((PowerSeries.coeff kl.2 g : ℚ) : ℂ) *
            (z ^ kl.1 * z ^ kl.2) := by rw [← pow_add, hk]
      _ = (((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * z ^ kl.1) *
            (((PowerSeries.coeff kl.2 g : ℚ) : ℂ) * z ^ kl.2) := by ring
  rw [hterm]

private lemma evalC_mul {f g : ℚ⟦X⟧} {z : ℂ}
    (hf : AbsSummableC f z) (hg : AbsSummableC g z) :
    evalC (f * g) z = evalC f z * evalC g z := by
  unfold evalC
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine tsum_congr fun k => ?_
  rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hk : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
  rw [Rat.cast_mul]
  calc ((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * ((PowerSeries.coeff kl.2 g : ℚ) : ℂ) * z ^ k
      = ((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * ((PowerSeries.coeff kl.2 g : ℚ) : ℂ) *
          (z ^ kl.1 * z ^ kl.2) := by rw [← pow_add, hk]
    _ = (((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * z ^ kl.1) *
          (((PowerSeries.coeff kl.2 g : ℚ) : ℂ) * z ^ kl.2) := by ring

private lemma absSummableC_coe (p : ℚ[X]) (z : ℂ) : AbsSummableC (p : ℚ⟦X⟧) z := by
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  simp

private lemma evalC_coe (p : ℚ[X]) (z : ℂ) :
    evalC (p : ℚ⟦X⟧) z = Polynomial.aeval z p := by
  unfold evalC
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_coe, Algebra.smul_def, eq_ratCast]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    simp

private def polyToMv3Q : ℚ[X] →+* MvPolynomial (Fin 3) ℚ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private def toMv3Q : MvPolynomial (Fin 2) ℚ[X] →+* MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.eval₂Hom polyToMv3Q (fun i : Fin 2 => if i = 0 then MvPolynomial.X 1 else -MvPolynomial.X 2)

private def fromMv3Q : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 2) ℚ[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (fun i : Fin 3 => if i = 0 then MvPolynomial.C Polynomial.X else if i = 1 then MvPolynomial.X 0 else -MvPolynomial.X 1)

private lemma fromMv3Q_polyToMv3Q (p : ℚ[X]) : fromMv3Q (polyToMv3Q p) = MvPolynomial.C p := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [polyToMv3Q, fromMv3Q, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n a ih =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
      map_mul, map_mul, ih]
    simp [polyToMv3Q, fromMv3Q]

private lemma fromMv3Q_toMv3Q (P : MvPolynomial (Fin 2) ℚ[X]) :
    fromMv3Q (toMv3Q P) = P := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [toMv3Q, MvPolynomial.eval₂Hom_C]
    exact fromMv3Q_polyToMv3Q p
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    · simp [toMv3Q, fromMv3Q]
    · simp [toMv3Q, fromMv3Q]

private lemma eval_polyToMv3Q (p : ℚ[X]) (z : ℂ)
    (v : Fin 3 → ℂ) (hv0 : v 0 = z) :
    MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℂ) (polyToMv3Q p)) = Polynomial.aeval z p := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [polyToMv3Q, eq_ratCast]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n a ih =>
    rw [show Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring,
      map_mul polyToMv3Q, map_mul (MvPolynomial.map (algebraMap ℚ ℂ)),
      map_mul (MvPolynomial.eval v), map_mul (Polynomial.aeval z), ih]
    simp [polyToMv3Q, hv0]

private lemma evalC_aeval_bG (P : MvPolynomial (Fin 2) ℚ[X]) (z : ℂ) :
    AbsSummableC (MvPolynomial.aeval bG P) z ∧
      evalC (MvPolynomial.aeval bG P) z =
        MvPolynomial.eval
          (fun i : Fin 3 =>
            if i = 0 then z else if i = 1 then Complex.besselJ 0 z else Complex.besselJ 1 z)
          (MvPolynomial.map (algebraMap ℚ ℂ) (toMv3Q P)) := by
  let v : Fin 3 → ℂ := fun i =>
    if i = 0 then z else if i = 1 then Complex.besselJ 0 z else Complex.besselJ 1 z
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C]
    have hcoe : algebraMap ℚ[X] ℚ⟦X⟧ p = (p : ℚ⟦X⟧) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]; rfl
    rw [hcoe]
    refine ⟨absSummableC_coe p z, ?_⟩
    rw [evalC_coe]
    simp only [toMv3Q, MvPolynomial.eval₂Hom_C]
    exact (eval_polyToMv3Q p z v rfl).symm
  | add p q hp hq =>
    rw [map_add]
    refine ⟨absSummableC_add hp.1 hq.1, ?_⟩
    rw [evalC_add hp.1 hq.1, hp.2, hq.2, map_add, map_add, MvPolynomial.eval_add]
  | mul_X p i hp =>
    have hbGi : AbsSummableC (bG i) z := absSummableC_of_isEFunQ (isEFunQ_bG i) z
    rw [map_mul, MvPolynomial.aeval_X]
    refine ⟨absSummableC_mul hp.1 hbGi, ?_⟩
    rw [evalC_mul hp.1 hbGi, hp.2]
    rw [map_mul, map_mul, MvPolynomial.eval_mul]
    congr 1
    fin_cases i
    · dsimp
      rw [evalC_bG_zero]
      simp [toMv3Q]
    · dsimp
      rw [evalC_bG_one]
      simp [toMv3Q]

/-- Node `S5c`: the power series pair `bG = (J_0, J_0')` is algebraically independent over `ℚ[X]`. -/
theorem bG_algIndep : AlgebraicIndependent ℚ[X] bG := by
  rw [algebraicIndependent_iff]
  intro P hP
  have hvan : ∀ z : ℂ,
      MvPolynomial.eval
        (fun i : Fin 3 =>
          if i = 0 then z else if i = 1 then Complex.besselJ 0 z else Complex.besselJ 1 z)
        (MvPolynomial.map (algebraMap ℚ ℂ) (toMv3Q P)) = 0 := by
    intro z
    have h := (evalC_aeval_bG P z).2.symm
    rw [hP, evalC_zero] at h
    exact h
  have hmap_zero : MvPolynomial.map (algebraMap ℚ ℂ) (toMv3Q P) = 0 := by
    by_contra hnz
    obtain ⟨z, hz⟩ := bessel_function_algIndep _ hnz
    exact hz (hvan z)
  have hto_zero : toMv3Q P = 0 :=
    MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rwa [map_zero])
  have hfrom := congrArg fromMv3Q hto_zero
  rwa [fromMv3Q_toMv3Q, map_zero] at hfrom

/- ## Nodes S5d, S5e, S5f and O3 Control -/

/-- Flipping the sign of the second coordinate preserves algebraic independence over `ℚ`. -/
theorem algebraicIndependent_neg_snd {x y : ℂ}
    (h : AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then x else -y)) :
    AlgebraicIndependent ℚ (Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty)) := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    fun i => if i = 0 then MvPolynomial.X 0 else -MvPolynomial.X 1
  have hcomp : (fun i : Fin 2 =>
      MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then x else -y) (f i)) =
      Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty) := by
    ext i
    fin_cases i <;> simp [f]
  rw [← hcomp]
  apply h.aeval_of_algebraicIndependent
  rw [algebraicIndependent_iff]
  intro P hP
  let g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval f
  have hgg : ∀ Q : MvPolynomial (Fin 2) ℚ, g (g Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [g]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      fin_cases i <;> simp [g, f]
  have hP0 : g P = 0 := hP
  have hres := congrArg g hP0
  rwa [hgg, map_zero] at hres

private lemma algClosure_linear_combination_eq_zero {x₀ x₁ a b c : ℂ}
    (hind : AlgebraicIndependent ℚ (Matrix.vecCons x₀ (Matrix.vecCons x₁ Matrix.vecEmpty)))
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c)
    (heq : a * x₀ + b * x₁ = c) :
    a = 0 ∧ b = 0 := by
  let S := Subalgebra.algebraicClosure ℚ ℂ
  let aS : S := ⟨a, ha⟩
  let bS : S := ⟨b, hb⟩
  let cS : S := ⟨c, hc⟩
  let P : MvPolynomial (Fin 2) S :=
    MvPolynomial.C aS * MvPolynomial.X 0 + MvPolynomial.C bS * MvPolynomial.X 1 - MvPolynomial.C cS
  have hS_ind := (algebraicIndependent_iff.mp hind.subalgebraAlgebraicClosure) P
  have haeval : MvPolynomial.aeval (Matrix.vecCons x₀ (Matrix.vecCons x₁ Matrix.vecEmpty)) P = 0 := by
    simp only [P, map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    change a * x₀ + b * x₁ - c = 0
    rw [heq, sub_self]
  have hP0 : P = 0 := hS_ind haeval
  have hc0 := congrArg (fun R : MvPolynomial (Fin 2) S => R.coeff (Finsupp.single 0 1)) hP0
  have hc1 := congrArg (fun R : MvPolynomial (Fin 2) S => R.coeff (Finsupp.single 1 1)) hP0
  have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at this
  have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hne1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp only [P, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
    AddMonoidAlgebra.coeff_zero, hne01, hne01.symm, hne0, hne1, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, sub_zero] at hc0 hc1
  exact ⟨congrArg Subtype.val hc0, congrArg Subtype.val hc1⟩

/-- Node `S5d`: algebraic independence of `(J_0(α), J_1(α))` over `ℚ` implies transcendence
of the ratio `J_1(α) / J_0(α)`. -/
theorem transcendental_besselJ_ratio_of_algIndep (α : ℂ)
    (hind : AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.besselJ 0 α)
        (Matrix.vecCons (Complex.besselJ 1 α) Matrix.vecEmpty))) :
    Transcendental ℚ (Complex.besselJ 1 α / Complex.besselJ 0 α) := by
  intro halg
  have hJ0_ne : Complex.besselJ 0 α ≠ 0 := (hind.transcendental 0).ne_zero
  have heq : (Complex.besselJ 1 α / Complex.besselJ 0 α) * Complex.besselJ 0 α +
      (-1 : ℂ) * Complex.besselJ 1 α = 0 := by
    rw [div_mul_cancel₀ _ hJ0_ne]
    ring
  have hzero := algClosure_linear_combination_eq_zero hind halg isAlgebraic_one.neg
    isAlgebraic_zero heq
  norm_num at hzero

private def besselRecA (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n + 2 => 2 * ((n : ℂ) + 1) * w * besselRecA w (n + 1) - besselRecA w n

private def besselRecB (w : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * ((n : ℂ) + 1) * w * besselRecB w (n + 1) - besselRecB w n

private lemma besselRec_det (w : ℂ) (n : ℕ) :
    besselRecA w n * besselRecB w (n + 1) - besselRecB w n * besselRecA w (n + 1) = 1 := by
  induction n with
  | zero => simp [besselRecA, besselRecB]
  | succ n ih =>
    simp only [besselRecA, besselRecB]
    linear_combination ih

private lemma besselJ_nat_eq_besselRec (α : ℂ) (hα0 : α ≠ 0) (n : ℕ) :
    Complex.besselJ (n : ℂ) α =
      besselRecA α⁻¹ n * Complex.besselJ 0 α + besselRecB α⁻¹ n * Complex.besselJ 1 α := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [besselRecA, besselRecB]
    | 1 => simp [besselRecA, besselRecB]
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hrec := Complex.two_mul_self_mul_besselJ ((k : ℂ) + 1) α
      have hsub : ((k : ℂ) + 1) - 1 = (k : ℂ) := by ring
      have hadd : ((k : ℂ) + 1) + 1 = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
      have hk1_cast : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      rw [hsub, hadd] at hrec
      have hJk2 : Complex.besselJ ((k + 2 : ℕ) : ℂ) α =
          2 * ((k : ℂ) + 1) * α⁻¹ * Complex.besselJ ((k + 1 : ℕ) : ℂ) α -
            Complex.besselJ (k : ℂ) α := by
        rw [hk1_cast]
        rw [eq_sub_iff_add_eq]
        calc Complex.besselJ ((k + 2 : ℕ) : ℂ) α + Complex.besselJ (k : ℂ) α
            = α⁻¹ * (α * Complex.besselJ (k : ℂ) α +
                α * Complex.besselJ ((k + 2 : ℕ) : ℂ) α) := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul, one_mul, add_comm]
          _ = α⁻¹ * (2 * ((k : ℂ) + 1) * Complex.besselJ ((k : ℂ) + 1) α) := by rw [← hrec]
          _ = 2 * ((k : ℂ) + 1) * α⁻¹ * Complex.besselJ ((k : ℂ) + 1) α := by ring
      rw [hJk2, hk0, hk1]
      simp only [besselRecA, besselRecB]
      ring

private lemma isAlgebraic_besselRec (w : ℂ) (hw : IsAlgebraic ℚ w) (n : ℕ) :
    IsAlgebraic ℚ (besselRecA w n) ∧ IsAlgebraic ℚ (besselRecB w n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨isAlgebraic_one, isAlgebraic_zero⟩
    | 1 => exact ⟨isAlgebraic_zero, isAlgebraic_one⟩
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hc : IsAlgebraic ℚ (2 * ((k : ℂ) + 1) * w) :=
        (((isAlgebraic_natCast 2).mul ((isAlgebraic_natCast k).add isAlgebraic_one)).mul hw)
      exact ⟨(hc.mul hk1.1).sub hk0.1, (hc.mul hk1.2).sub hk0.2⟩

/-- Node `S5e`: for every `n : ℕ` and nonzero algebraic `α`, algebraic independence of
`(J_0(α), J_1(α))` over `ℚ` implies transcendence of `J_n(α)` over `ℚ`. -/
theorem transcendental_besselJ_nat_of_algIndep (n : ℕ) (α : ℂ) (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α)
    (hind : AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.besselJ 0 α)
        (Matrix.vecCons (Complex.besselJ 1 α) Matrix.vecEmpty))) :
    Transcendental ℚ (Complex.besselJ n α) := by
  intro hJn
  have hw : IsAlgebraic ℚ α⁻¹ := hα.inv
  have hrec_alg := isAlgebraic_besselRec α⁻¹ hw n
  have heq : besselRecA α⁻¹ n * Complex.besselJ 0 α + besselRecB α⁻¹ n * Complex.besselJ 1 α =
      Complex.besselJ (n : ℂ) α := (besselJ_nat_eq_besselRec α hα0 n).symm
  have hzero := algClosure_linear_combination_eq_zero hind hrec_alg.1 hrec_alg.2 hJn heq
  have hdet := besselRec_det α⁻¹ n
  rw [hzero.1, hzero.2, zero_mul, zero_mul, sub_self] at hdet
  exact one_ne_zero hdet.symm

/-- Node `S5f`: algebraic independence over `ℚ` of `(J_0(x), J_1(x))` in `ℂ` descends to
their real parts in `ℝ` for every `x : ℝ`. -/
theorem bessel_real_algIndep_of_algIndep (x : ℝ)
    (hind : AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.besselJ 0 (x : ℂ))
        (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)) Matrix.vecEmpty))) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.besselJ 0 (x : ℂ)).re
        (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)).re Matrix.vecEmpty)) := by
  have him0 : (Complex.besselJ 0 (x : ℂ)).im = 0 := by
    have h := besselJ_nat_real_eq 0 x
    simp only [Nat.cast_zero, pow_zero, one_mul] at h
    rw [h, Complex.ofReal_im]
  have him1 : (Complex.besselJ 1 (x : ℂ)).im = 0 := by
    have h := besselJ_nat_real_eq 1 x
    simp only [Nat.cast_one, pow_one] at h
    rw [h, Complex.ofReal_im]
  have hcomp : Complex.ofRealHom ∘
      Matrix.vecCons (Complex.besselJ 0 (x : ℂ)).re
        (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)).re Matrix.vecEmpty) =
      Matrix.vecCons (Complex.besselJ 0 (x : ℂ))
        (Matrix.vecCons (Complex.besselJ 1 (x : ℂ)) Matrix.vecEmpty) := by
    ext i
    fin_cases i <;> simp [Complex.ext_iff, him0, him1]
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom
    (by rwa [hcomp]) Function.injective_id (by ext q; simp)

/-- O3 control: algebraic independence of `(J_0(α), J_1(α))` fails at `α = 0` because
`J_0(0) = 1` is algebraic over `ℚ`. -/
theorem o3_bessel_algIndep_needs_ne_zero :
    ¬ AlgebraicIndependent ℚ
        (Matrix.vecCons (Complex.besselJ 0 0)
          (Matrix.vecCons (Complex.besselJ 1 0) Matrix.vecEmpty)) := by
  intro hind
  have htr := hind.transcendental (0 : Fin 2)
  have hval : (Matrix.vecCons (Complex.besselJ 0 0)
      (Matrix.vecCons (Complex.besselJ 1 0) Matrix.vecEmpty)) 0 = 1 := by
    simp [Complex.besselJ_zero]
  rw [hval] at htr
  exact htr isAlgebraic_one

end PiTower.Staging.W27S5BesselEFunAndCorollaries
