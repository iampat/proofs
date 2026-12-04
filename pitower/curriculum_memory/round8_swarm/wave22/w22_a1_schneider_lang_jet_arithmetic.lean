import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8PolynomialVectorFieldJets
import PiTower.Verified.Round8SchneiderJetArithmetic
import PiTower.Verified.Round8SchneiderTauJetArithmetic
import PiTower.Verified.SchneiderEngine

/-
# Schneider-Lang Jet Arithmetic

Formalizes vector-valued polynomial scaling over `NumberField.RingOfIntegers`,
the general multivariate Schneider-Lang jet arithmetic construction for polynomial ODEs,
and O3 necessity and consistency controls.
-/

namespace PiTower.Staging.W22A1SchneiderLangJetArithmetic

open scoped NumberField
open Complex Filter Topology
open PiTower.Round8PolynomialVectorFieldJets
  (vecFieldD mvL1 mvL1_nonneg mvL1_monomial_le hasDerivAt_aeval_vecFieldD
   iteratedDeriv_aeval_vecFieldD vecFieldD_iterate_degree_and_l1_bound o3_vecFieldD_exp_example)
open PiTower.Round8SchneiderJetArithmetic
  (mon2 mon2_0 mon2_1 polyFromGrid polyFromGrid_coeff polyFromGrid_support_bounds
   polyFromGrid_sum_support)
open PiTower.Round8SchneiderTauJetArithmetic (tauE0 tauE1)
open PiTower.SchneiderEngine
  (exists_pos_nat_mul_isIntegral one_le_norm_algebraNorm_of_ne_zero exists_siegel_const_numberField)

/-- General Schneider-Lang jet arithmetic along a polynomial vector field at `S` points. -/
def SchneiderLangJetArithmetic : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N S : ℕ), 1 ≤ S →
    ∀ (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ) (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ),
      IsOpen U →
      (∀ z ∈ U, ∀ i : Fin (N + 2),
        HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z) →
      ∀ w : Fin S → ℂ, (∀ r : Fin S, w r ∈ U) →
        (∀ (r : Fin S) (i : Fin (N + 2)), f i (w r) ∈ K) →
        ∃ C : ℝ, 1 ≤ C ∧
          ∀ n M : ℕ, 1 ≤ M → 2 * S * M ≤ (n + 1) * (n + 1) →
            ∃ P : MvPolynomial (Fin 2) ℂ,
              P ≠ 0 ∧ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ n ∧
              (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M ∧
              (∀ r : Fin S, ∀ t < M,
                iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0) ∧
              ∀ (r : Fin S) (t : ℕ),
                iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0 ∨
                1 ≤ ‖iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r)‖ *
                  tauE1 C n M t ^ (Module.finrank ℚ K)

section Stage1Gate

private noncomputable def evalScaledVec {K : Type*} [Field K] [NumberField K] {N : ℕ}
    (D : ℕ) (α : Fin N → 𝓞 K) (degB : ℕ) (P : MvPolynomial (Fin N) ℤ) : 𝓞 K :=
  ∑ a ∈ P.support, (P.coeff a : 𝓞 K) *
    (D : 𝓞 K) ^ (degB - a.sum (fun _ e => e)) *
    ∏ i : Fin N, α i ^ a i

private lemma house_finset_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : NumberField.house (1 : K) = 1 := by
      simpa using NumberField.house_intCast (K := K) 1
    simp [h1]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine (NumberField.house_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _)

private lemma evalScaledVec_map {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (N D : ℕ) (α : Fin N → 𝓞 K) (pt : Fin N → ℂ)
    (hα : ∀ i : Fin N, ι ((algebraMap (𝓞 K) K) (α i)) = (D : ℂ) * pt i)
    (degB : ℕ) (P : MvPolynomial (Fin N) ℤ) (hdeg : P.totalDegree ≤ degB) :
    ι ((algebraMap (𝓞 K) K) (evalScaledVec D α degB P)) =
      (D : ℂ) ^ degB * MvPolynomial.aeval pt P := by
  unfold evalScaledVec
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsum_eq : a.sum (fun _ e => e) = ∑ i : Fin N, a i :=
    Finsupp.sum_fintype a _ (fun _ => rfl)
  have hsum_le : ∑ i : Fin N, a i ≤ degB :=
    (hsum_eq ▸ MvPolynomial.le_totalDegree ha).trans hdeg
  have hmon : MvPolynomial.aeval pt (MvPolynomial.monomial a (P.coeff a)) =
      (P.coeff a : ℂ) * ∏ i : Fin N, pt i ^ a i := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [eq_intCast]
  rw [hmon]
  simp only [map_mul, map_pow, map_intCast, map_natCast, map_prod]
  have hprod_α : (∏ i : Fin N, ι ((algebraMap (𝓞 K) K) (α i)) ^ a i) =
      (D : ℂ) ^ (∑ i : Fin N, a i) * ∏ i : Fin N, pt i ^ a i := by
    calc (∏ i : Fin N, ι ((algebraMap (𝓞 K) K) (α i)) ^ a i)
        = ∏ i : Fin N, ((D : ℂ) * pt i) ^ a i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hα i]
      _ = ∏ i : Fin N, ((D : ℂ) ^ a i * pt i ^ a i) := by
          refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      _ = (∏ i : Fin N, (D : ℂ) ^ a i) * ∏ i : Fin N, pt i ^ a i :=
          Finset.prod_mul_distrib
      _ = (D : ℂ) ^ (∑ i : Fin N, a i) * ∏ i : Fin N, pt i ^ a i := by
          rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod_α, hsum_eq]
  have hDexp : (D : ℂ) ^ (degB - ∑ i : Fin N, a i) * (D : ℂ) ^ (∑ i : Fin N, a i) =
      (D : ℂ) ^ degB := by
    rw [← pow_add, Nat.sub_add_cancel hsum_le]
  calc (P.coeff a : ℂ) * (D : ℂ) ^ (degB - ∑ i : Fin N, a i) *
        ((D : ℂ) ^ (∑ i : Fin N, a i) * ∏ i : Fin N, pt i ^ a i)
      = (P.coeff a : ℂ) *
          ((D : ℂ) ^ (degB - ∑ i : Fin N, a i) * (D : ℂ) ^ (∑ i : Fin N, a i)) *
          ∏ i : Fin N, pt i ^ a i := by ring
    _ = (D : ℂ) ^ degB * ((P.coeff a : ℂ) * ∏ i : Fin N, pt i ^ a i) := by
        rw [hDexp]
        ring

private lemma evalScaledVec_house_le {K : Type*} [Field K] [NumberField K]
    (N D : ℕ) (α : Fin N → 𝓞 K) (degB : ℕ) (P : MvPolynomial (Fin N) ℤ)
    (hdeg : P.totalDegree ≤ degB)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) (hD : (D : ℝ) ≤ H₀)
    (hα : ∀ i : Fin N, NumberField.house ((algebraMap (𝓞 K) K) (α i)) ≤ H₀) :
    NumberField.house ((algebraMap (𝓞 K) K) (evalScaledVec D α degB P)) ≤
      (mvL1 P : ℝ) * H₀ ^ degB := by
  unfold evalScaledVec
  rw [map_sum]
  refine (NumberField.house_sum_le_sum_house _ _).trans ?_
  have hH₀_nn : 0 ≤ H₀ := by linarith
  have hnn : ∀ x : K, 0 ≤ NumberField.house x := NumberField.house_nonneg
  have hterm : ∀ a ∈ P.support,
      NumberField.house ((algebraMap (𝓞 K) K)
        ((P.coeff a : 𝓞 K) * (D : 𝓞 K) ^ (degB - a.sum (fun _ e => e)) *
          ∏ i : Fin N, α i ^ a i)) ≤
      |(P.coeff a : ℝ)| * H₀ ^ degB := by
    intro a ha
    have hsum_eq : a.sum (fun _ e => e) = ∑ i : Fin N, a i :=
      Finsupp.sum_fintype a _ (fun _ => rfl)
    have hsum_le : ∑ i : Fin N, a i ≤ degB :=
      (hsum_eq ▸ MvPolynomial.le_totalDegree ha).trans hdeg
    simp only [map_mul, map_pow, map_intCast, map_natCast, map_prod]
    have hmul_bd :
        NumberField.house (((P.coeff a : ℤ) : K) * ((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e)) *
          ∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i) ≤
        NumberField.house ((P.coeff a : ℤ) : K) *
          NumberField.house (((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e))) *
          NumberField.house (∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i) := by
      have m1 := NumberField.house_mul_le
        (((P.coeff a : ℤ) : K) * ((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e)))
        (∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i)
      have m2 := NumberField.house_mul_le
        ((P.coeff a : ℤ) : K)
        (((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e)))
      exact m1.trans (mul_le_mul_of_nonneg_right m2 (hnn _))
    have hc : NumberField.house ((P.coeff a : ℤ) : K) = |(P.coeff a : ℝ)| := by simp
    have hD_house : NumberField.house ((D : ℕ) : K) = (D : ℝ) := by
      have h1 : NumberField.house ((D : ℤ) : K) = |(D : ℝ)| := by
        simpa using NumberField.house_intCast (K := K) (D : ℤ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)] at h1
      simpa using h1
    have hD_bd : NumberField.house (((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e))) ≤
        H₀ ^ (degB - ∑ i : Fin N, a i) := by
      rw [NumberField.house_pow, hD_house, hsum_eq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD _
    have hprod_bd :
        NumberField.house (∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i) ≤
          H₀ ^ (∑ i : Fin N, a i) := by
      calc NumberField.house (∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i)
          ≤ ∏ i : Fin N, NumberField.house (((algebraMap (𝓞 K) K) (α i)) ^ a i) :=
            house_finset_prod_le Finset.univ _
        _ = ∏ i : Fin N, NumberField.house ((algebraMap (𝓞 K) K) (α i)) ^ a i := by
            refine Finset.prod_congr rfl fun i _ => NumberField.house_pow _ _
        _ ≤ ∏ i : Fin N, H₀ ^ a i := by
            refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hnn _) _) fun i _ => ?_
            exact pow_le_pow_left₀ (hnn _) (hα i) _
        _ = H₀ ^ (∑ i : Fin N, a i) := Finset.prod_pow_eq_pow_sum Finset.univ a H₀
    have hHpow : H₀ ^ (degB - ∑ i : Fin N, a i) * H₀ ^ (∑ i : Fin N, a i) = H₀ ^ degB := by
      rw [← pow_add, Nat.sub_add_cancel hsum_le]
    calc NumberField.house (((P.coeff a : ℤ) : K) * ((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e)) *
          ∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i)
        ≤ NumberField.house ((P.coeff a : ℤ) : K) *
            NumberField.house (((D : ℕ) : K) ^ (degB - a.sum (fun _ e => e))) *
            NumberField.house (∏ i : Fin N, ((algebraMap (𝓞 K) K) (α i)) ^ a i) := hmul_bd
      _ ≤ |(P.coeff a : ℝ)| * H₀ ^ (degB - ∑ i : Fin N, a i) * H₀ ^ (∑ i : Fin N, a i) := by
          rw [hc]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hD_bd (abs_nonneg _))
            hprod_bd (hnn _) (mul_nonneg (abs_nonneg _) (pow_nonneg hH₀_nn _))
      _ = |(P.coeff a : ℝ)| * (H₀ ^ (degB - ∑ i : Fin N, a i) * H₀ ^ (∑ i : Fin N, a i)) := by ring
      _ = |(P.coeff a : ℝ)| * H₀ ^ degB := by rw [hHpow]
  calc ∑ a ∈ P.support, NumberField.house ((algebraMap (𝓞 K) K)
        ((P.coeff a : 𝓞 K) * (D : 𝓞 K) ^ (degB - a.sum (fun _ e => e)) *
          ∏ i : Fin N, α i ^ a i))
      ≤ ∑ a ∈ P.support, |(P.coeff a : ℝ)| * H₀ ^ degB := Finset.sum_le_sum hterm
    _ = (∑ a ∈ P.support, |(P.coeff a : ℝ)|) * H₀ ^ degB := (Finset.sum_mul _ _ _).symm
    _ = (mvL1 P : ℝ) * H₀ ^ degB := by
        unfold mvL1
        push_cast
        rfl

/-- Scaling a multivariate integer polynomial by `D ^ degB` turns denominator-cleared evaluations
into algebraic integers with house controlled by `mvL1 P * H₀ ^ degB`. -/
theorem evalScaledVec_exists :
    ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (N : ℕ) (D : ℕ)
      (α : Fin N → NumberField.RingOfIntegers K) (pt : Fin N → ℂ),
      (∀ i : Fin N, ι ((algebraMap (NumberField.RingOfIntegers K) K) (α i)) = (D : ℂ) * pt i) →
      ∀ (degB : ℕ) (P : MvPolynomial (Fin N) ℤ), P.totalDegree ≤ degB →
      ∃ η : NumberField.RingOfIntegers K,
        ι ((algebraMap (NumberField.RingOfIntegers K) K) η) = (D : ℂ) ^ degB * MvPolynomial.aeval pt P ∧
        ∀ H₀ : ℝ, 1 ≤ H₀ → (D : ℝ) ≤ H₀ →
          (∀ i : Fin N, NumberField.house ((algebraMap (NumberField.RingOfIntegers K) K) (α i)) ≤ H₀) →
          NumberField.house ((algebraMap (NumberField.RingOfIntegers K) K) η) ≤ (mvL1 P : ℝ) * H₀ ^ degB := by
  intro K _ _ ι N D α pt hα degB P hdeg
  exact ⟨evalScaledVec D α degB P, evalScaledVec_map ι N D α pt hα degB P hdeg,
    fun H₀ hH₀ hD hα_house => evalScaledVec_house_le N D α degB P hdeg hH₀ hD hα_house⟩

end Stage1Gate

section Stage2Helpers

private lemma iteratedDeriv_eval_eq_sum_vecFieldD
    (N : ℕ) (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ)
    (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i : Fin (N + 2),
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z)
    (P : MvPolynomial (Fin 2) ℂ) (t : ℕ) (z : ℂ) (hz : z ∈ U) :
    iteratedDeriv t
        (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 w else f 1 w) P) z =
      ∑ a ∈ P.support, P.coeff a *
        MvPolynomial.aeval (fun j : Fin (N + 2) => f j z)
          ((vecFieldD Q)^[t]
            ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1)) := by
  induction t generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [Fin.prod_univ_two]
    simp
  | succ t ih =>
    rw [iteratedDeriv_succ]
    have hev :
        iteratedDeriv t
          (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 w else f 1 w) P) =ᶠ[𝓝 z]
        fun w => ∑ a ∈ P.support, P.coeff a *
          MvPolynomial.aeval (fun j : Fin (N + 2) => f j w)
            ((vecFieldD Q)^[t]
              ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a 0 *
                MvPolynomial.X 1 ^ a 1)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hsum :
        HasDerivAt
          (fun w => ∑ a ∈ P.support, P.coeff a *
            MvPolynomial.aeval (fun j : Fin (N + 2) => f j w)
              ((vecFieldD Q)^[t]
                ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a 0 *
                  MvPolynomial.X 1 ^ a 1)))
          (∑ a ∈ P.support, P.coeff a *
            MvPolynomial.aeval (fun j : Fin (N + 2) => f j z)
              (vecFieldD Q ((vecFieldD Q)^[t]
                ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a 0 *
                  MvPolynomial.X 1 ^ a 1))))
          z := by
      refine HasDerivAt.fun_sum fun a _ => ?_
      exact (hasDerivAt_aeval_vecFieldD (N + 2) Q f U hf _ hz).const_mul (P.coeff a)
    rw [hsum.deriv]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.iterate_succ_apply']

private lemma exists_common_denom_isIntegral
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ι : Type*} [Fintype ι]
    (x : ι → K) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ i : ι, IsIntegral ℤ ((D : K) * x i) := by
  classical
  have hsingle : ∀ i : ι, ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : K) * x i) := by
    intro i
    have hx_alg : IsAlgebraic ℚ (x i : ℂ) :=
      ((IsIntegral.of_finite ℚ (x i)).map K.val).isAlgebraic
    exact exists_pos_nat_mul_isIntegral (x i) hx_alg
  let q : ι → ℕ := fun i => Classical.choose (hsingle i)
  have hq_spec : ∀ i : ι, 1 ≤ q i ∧ IsIntegral ℤ ((q i : K) * x i) :=
    fun i => Classical.choose_spec (hsingle i)
  let D : ℕ := ∏ i : ι, q i
  have hD_ge1 : 1 ≤ D := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (hq_spec i).1)
  refine ⟨D, hD_ge1, fun i => ?_⟩
  have hD_eq : D = (∏ j ∈ Finset.univ.erase i, q j) * q i :=
    (Finset.prod_erase_mul Finset.univ q (Finset.mem_univ i)).symm
  have hmul_eq : (D : K) * x i =
      (((∏ j ∈ Finset.univ.erase i, q j : ℕ) : K) * ((q i : K) * x i)) := by
    rw [hD_eq]
    push_cast
    ring
  rw [hmul_eq]
  exact IsIntegral.mul (isIntegral_natCast _) (hq_spec i).2

private lemma vecFieldD_mon_bounds
    {N : ℕ} (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ)
    (δ H n a b t : ℕ) (hδ2 : 2 ≤ δ) (hH1 : 1 ≤ H)
    (hdeg : ∀ i : Fin (N + 2), (Q i).totalDegree ≤ δ + 1)
    (hl1 : ∀ i : Fin (N + 2), mvL1 (Q i) ≤ (H : ℤ))
    (ha : a ≤ n) (hb : b ≤ n) :
    ((vecFieldD Q)^[t]
      ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b)).totalDegree ≤
      δ * (n + t) ∧
    (mvL1 ((vecFieldD Q)^[t]
      ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b)) : ℝ) ≤
      ((H * δ : ℕ) : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t := by
  let Mab : MvPolynomial (Fin (N + 2)) ℤ :=
    (MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b
  have hMab_deg : Mab.totalDegree ≤ 2 * n := by
    have h1 : ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a).totalDegree ≤ a := by
      have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) a
      have hx : (MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X 0
      rw [hx, mul_one] at hp
      exact hp
    have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin (N + 2)) ℤ) ^ b).totalDegree ≤ b := by
      have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X 1 : MvPolynomial (Fin (N + 2)) ℤ) b
      have hx : (MvPolynomial.X 1 : MvPolynomial (Fin (N + 2)) ℤ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X 1
      rw [hx, mul_one] at hp
      exact hp
    have hm := MvPolynomial.totalDegree_mul
      ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a)
      ((MvPolynomial.X 1 : MvPolynomial (Fin (N + 2)) ℤ) ^ b)
    exact hm.trans (by omega)
  have hMab_l1 : mvL1 Mab ≤ 1 := by
    have heq : Mab = MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (1 : ℤ) := by
      dsimp [Mab]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rw [heq]
    exact (mvL1_monomial_le _ _).trans (by norm_num)
  obtain ⟨hdeg_t, hl1_t⟩ :=
    vecFieldD_iterate_degree_and_l1_bound (N + 2) Q δ H hdeg hl1 Mab t
  refine ⟨?_, ?_⟩
  · have hmul : 2 * n ≤ δ * n := Nat.mul_le_mul_right n hδ2
    calc ((vecFieldD Q)^[t] Mab).totalDegree
        ≤ Mab.totalDegree + t * δ := hdeg_t
      _ ≤ 2 * n + t * δ := Nat.add_le_add_right hMab_deg _
      _ ≤ δ * n + t * δ := Nat.add_le_add_right hmul _
      _ = δ * (n + t) := by ring
  · have hprod_bd :
        (∏ s ∈ Finset.range t, ((H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ))) ≤
          (((H * δ : ℕ) : ℤ) * ((n + t : ℕ) : ℤ)) ^ t := by
      have hterm_nonneg : ∀ s ∈ Finset.range t,
          (0 : ℤ) ≤ (H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ) :=
        fun _ _ => by positivity
      have hterm_le : ∀ s ∈ Finset.range t,
          (H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ) ≤
            ((H * δ : ℕ) : ℤ) * ((n + t : ℕ) : ℤ) := by
        intro s hs
        have hs_lt : s < t := Finset.mem_range.mp hs
        have hnat : Mab.totalDegree + s * δ ≤ δ * (n + t) := by
          have h1 : 2 * n ≤ δ * n := Nat.mul_le_mul_right n hδ2
          have h2 : s * δ ≤ t * δ := Nat.mul_le_mul_right δ hs_lt.le
          have h3 : δ * n + t * δ = δ * (n + t) := by ring
          omega
        have hcast : ((Mab.totalDegree + s * δ : ℕ) : ℤ) ≤ ((δ * (n + t) : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hnat
        calc (H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ)
            ≤ (H : ℤ) * ((δ * (n + t) : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_left hcast (Int.natCast_nonneg H)
          _ = ((H * δ : ℕ) : ℤ) * ((n + t : ℕ) : ℤ) := by
              push_cast
              ring
      calc (∏ s ∈ Finset.range t, ((H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ)))
          ≤ ∏ _s ∈ Finset.range t, (((H * δ : ℕ) : ℤ) * ((n + t : ℕ) : ℤ)) :=
            Finset.prod_le_prod₀ hterm_nonneg hterm_le
        _ = (((H * δ : ℕ) : ℤ) * ((n + t : ℕ) : ℤ)) ^ t := by
            rw [Finset.prod_const, Finset.card_range]
    have hprod_nonneg :
        (0 : ℤ) ≤ ∏ s ∈ Finset.range t, ((H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hl1_Z : mvL1 ((vecFieldD Q)^[t] Mab) ≤
        ((H * δ : ℕ) : ℤ) ^ t * ((n + t : ℕ) : ℤ) ^ t := by
      calc mvL1 ((vecFieldD Q)^[t] Mab)
          ≤ mvL1 Mab * ∏ s ∈ Finset.range t, ((H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ)) :=
            hl1_t
        _ ≤ 1 * ∏ s ∈ Finset.range t, ((H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right hMab_l1 hprod_nonneg
        _ = ∏ s ∈ Finset.range t, ((H : ℤ) * ((Mab.totalDegree + s * δ : ℕ) : ℤ)) := one_mul _
        _ ≤ (((H * δ : ℕ) : ℤ) * ((n + t : ℕ) : ℤ)) ^ t := hprod_bd
        _ = ((H * δ : ℕ) : ℤ) ^ t * ((n + t : ℕ) : ℤ) ^ t := mul_pow _ _ _
    have hl1_R : (mvL1 ((vecFieldD Q)^[t] Mab) : ℝ) ≤
        ((((H * δ : ℕ) : ℤ) ^ t * ((n + t : ℕ) : ℤ) ^ t : ℤ) : ℝ) :=
      Int.cast_le.mpr hl1_Z
    simpa [Mab] using hl1_R

private lemma nat_add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := nat_add_one_le_two_pow m
    rw [pow_succ']
    omega

private lemma one_le_nat_add_pow (a b : ℕ) : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by
  by_cases hb : b = 0
  · subst hb
    simp
  · refine one_le_pow₀ ?_
    have : 1 ≤ a + b := by omega
    exact_mod_cast this

end Stage2Helpers

section MainTheorem

/-- General Schneider-Lang jet arithmetic along any polynomial vector field over a number field. -/
theorem schneider_lang_jet_arithmetic : SchneiderLangJetArithmetic := by
  classical
  intro K _ N S hS Q f U hU hf w hwU hfK
  have : NumberField K := NumberField.mk
  let ι_C : K →+* ℂ := K.val.toRingHom
  let d : ℕ := Module.finrank ℚ K
  have hd_ge1 : 1 ≤ d := Module.finrank_pos
  let valsK : Fin S × Fin (N + 2) → K := fun p => ⟨f p.2 (w p.1), hfK p.1 p.2⟩
  obtain ⟨D, hD_ge1, hD_int⟩ := exists_common_denom_isIntegral valsK
  let α : Fin S → Fin (N + 2) → 𝓞 K := fun r i => ⟨(D : K) * valsK (r, i), hD_int (r, i)⟩
  have hα_map : ∀ (r : Fin S) (i : Fin (N + 2)),
      ι_C ((algebraMap (𝓞 K) K) (α r i)) = (D : ℂ) * f i (w r) := by
    intro r i
    change ((D : ℂ) * f i (w r)) = (D : ℂ) * f i (w r)
    rfl
  let δ : ℕ := max 2 (Finset.univ.sup fun i : Fin (N + 2) => (Q i).totalDegree)
  have hδ2 : 2 ≤ δ := le_max_left _ _
  have hQ_deg : ∀ i : Fin (N + 2), (Q i).totalDegree ≤ δ + 1 := by
    intro i
    have hsup : (Q i).totalDegree ≤ Finset.univ.sup fun j : Fin (N + 2) => (Q j).totalDegree :=
      Finset.le_sup (f := fun j : Fin (N + 2) => (Q j).totalDegree) (Finset.mem_univ i)
    exact hsup.trans ((le_max_right _ _).trans (Nat.le_succ δ))
  let H : ℕ := max 1 (Finset.univ.sup fun i : Fin (N + 2) => (mvL1 (Q i)).toNat)
  have hH1 : 1 ≤ H := le_max_left _ _
  have hQ_l1 : ∀ i : Fin (N + 2), mvL1 (Q i) ≤ (H : ℤ) := by
    intro i
    have hnn : 0 ≤ mvL1 (Q i) := mvL1_nonneg (Q i)
    have hsup : (mvL1 (Q i)).toNat ≤ Finset.univ.sup fun j : Fin (N + 2) => (mvL1 (Q j)).toNat :=
      Finset.le_sup (f := fun j : Fin (N + 2) => (mvL1 (Q j)).toNat) (Finset.mem_univ i)
    have hle : (mvL1 (Q i)).toNat ≤ H := hsup.trans (le_max_right _ _)
    have hcast : ((mvL1 (Q i)).toNat : ℤ) ≤ (H : ℤ) := Int.ofNat_le.mpr hle
    rwa [Int.toNat_of_nonneg hnn] at hcast
  let p₀ : Fin S × Fin (N + 2) := (⟨0, hS⟩, 0)
  let houseMax : ℝ := Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩
    (fun p : Fin S × Fin (N + 2) => NumberField.house ((algebraMap (𝓞 K) K) (α p.1 p.2)))
  let H₀ : ℝ := max 1 (max (D : ℝ) houseMax)
  have hH₀_ge1 : 1 ≤ H₀ := le_max_left _ _
  have hD_le_H₀ : (D : ℝ) ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hhα_le : ∀ (r : Fin S) (i : Fin (N + 2)),
      NumberField.house ((algebraMap (𝓞 K) K) (α r i)) ≤ H₀ := by
    intro r i
    have hsup : NumberField.house ((algebraMap (𝓞 K) K) (α r i)) ≤ houseMax :=
      Finset.le_sup'
        (f := fun p : Fin S × Fin (N + 2) => NumberField.house ((algebraMap (𝓞 K) K) (α p.1 p.2)))
        (Finset.mem_univ (r, i))
    exact hsup.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C_K, hCK_ge1, hSiegel⟩ := exists_siegel_const_numberField K
  let B : ℝ := ((H * δ : ℕ) : ℝ) * H₀ ^ δ
  have hHδ_ge1 : (1 : ℝ) ≤ ((H * δ : ℕ) : ℝ) := by
    have : 1 ≤ H * δ := Nat.mul_pos hH1 (by omega)
    exact_mod_cast this
  have hB_ge1 : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le hHδ_ge1 (one_le_pow₀ hH₀_ge1)
  let C : ℝ := 16 * C_K ^ 2 * B
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
    dsimp [C]
    nlinarith
  refine ⟨C, hC_ge1, ?_⟩
  intro n M hM hcount
  let entry : Fin S → ℕ → ℕ → ℕ → 𝓞 K := fun r t a b =>
    evalScaledVec D (α r) (δ * (n + t))
      ((vecFieldD Q)^[t]
        ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b))
  have hentry_map : ∀ (r : Fin S) (t a b : ℕ), a ≤ n → b ≤ n →
      ι_C ((algebraMap (𝓞 K) K) (entry r t a b)) =
        (D : ℂ) ^ (δ * (n + t)) *
          MvPolynomial.aeval (fun j : Fin (N + 2) => f j (w r))
            ((vecFieldD Q)^[t]
              ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b)) := by
    intro r t a b ha hb
    have hdeg := (vecFieldD_mon_bounds Q δ H n a b t hδ2 hH1 hQ_deg hQ_l1 ha hb).1
    exact evalScaledVec_map ι_C (N + 2) D (α r) (fun j => f j (w r)) (hα_map r)
      (δ * (n + t)) _ hdeg
  have hentry_house : ∀ (r : Fin S) (t a b : ℕ), a ≤ n → b ≤ n →
      NumberField.house ((algebraMap (𝓞 K) K) (entry r t a b)) ≤
        B ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
    intro r t a b ha hb
    obtain ⟨hdeg, hl1⟩ := vecFieldD_mon_bounds Q δ H n a b t hδ2 hH1 hQ_deg hQ_l1 ha hb
    have hbase := evalScaledVec_house_le (N + 2) D (α r) (δ * (n + t))
      ((vecFieldD Q)^[t]
        ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b))
      hdeg hH₀_ge1 hD_le_H₀ (hhα_le r)
    have hHδ_pow : ((H * δ : ℕ) : ℝ) ^ t ≤ ((H * δ : ℕ) : ℝ) ^ (n + t) :=
      pow_le_pow_right₀ hHδ_ge1 (Nat.le_add_left t n)
    have hH₀_pow : H₀ ^ (δ * (n + t)) = (H₀ ^ δ) ^ (n + t) := pow_mul H₀ δ (n + t)
    calc NumberField.house ((algebraMap (𝓞 K) K) (entry r t a b))
        ≤ (mvL1 ((vecFieldD Q)^[t]
            ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a * MvPolynomial.X 1 ^ b)) : ℝ) *
            H₀ ^ (δ * (n + t)) := hbase
      _ ≤ (((H * δ : ℕ) : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t) * H₀ ^ (δ * (n + t)) := by
          gcongr
      _ = ((H * δ : ℕ) : ℝ) ^ t * (H₀ ^ δ) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
          rw [hH₀_pow]
          ring
      _ ≤ ((H * δ : ℕ) : ℝ) ^ (n + t) * (H₀ ^ δ) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
          gcongr
      _ = B ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
          dsimp [B]
          rw [mul_pow]
  let mat : Matrix (Fin S × Fin M) (Fin (n + 1) × Fin (n + 1)) (𝓞 K) :=
    fun rt ab => entry rt.1 rt.2.1 ab.1.1 ab.2.1
  have hmat_ne : mat ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (⟨0, hS⟩, ⟨0, hM⟩))
      (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩)
    have hval := congrArg (fun x : 𝓞 K => ι_C ((algebraMap (𝓞 K) K) x)) h00
    have hm := hentry_map ⟨0, hS⟩ 0 0 0 (Nat.zero_le n) (Nat.zero_le n)
    simp only [mat, Matrix.zero_apply, map_zero, pow_zero, mul_one,
      Function.iterate_zero, id_eq, map_one] at hval hm
    rw [hm] at hval
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero _ hD_ne hval
  let A_bd : ℝ := B ^ (n + M) * ((n + M : ℕ) : ℝ) ^ M
  have hA_ge1 : 1 ≤ A_bd := by
    have h1 : 1 ≤ B ^ (n + M) := one_le_pow₀ hB_ge1
    have h2 : (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) ^ M := one_le_nat_add_pow n M
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have habs_mat : ∀ rt ab, NumberField.house ((algebraMap (𝓞 K) K) (mat rt ab)) ≤ A_bd := by
    intro rt ab
    have hbd := hentry_house rt.1 rt.2.1 ab.1.1 ab.2.1
      (Nat.lt_succ_iff.mp ab.1.isLt) (Nat.lt_succ_iff.mp ab.2.isLt)
    have h1 : B ^ (n + rt.2.1) ≤ B ^ (n + M) :=
      pow_le_pow_right₀ hB_ge1 (by have := rt.2.isLt; omega)
    have h2 : ((n + rt.2.1 : ℕ) : ℝ) ^ rt.2.1 ≤ ((n + M : ℕ) : ℝ) ^ M := by
      have hbase : ((n + rt.2.1 : ℕ) : ℝ) ≤ ((n + M : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by have := rt.2.isLt; omega)
      have hge1 : (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) := by
        have : 1 ≤ n + M := by omega
        exact_mod_cast this
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase rt.2.1).trans
        (pow_le_pow_right₀ hge1 rt.2.isLt.le)
    calc NumberField.house ((algebraMap (𝓞 K) K) (mat rt ab))
        ≤ B ^ (n + rt.2.1) * ((n + rt.2.1 : ℕ) : ℝ) ^ rt.2.1 := hbd
      _ ≤ B ^ (n + M) * ((n + M : ℕ) : ℝ) ^ M := by gcongr
  have hSM_pos : 0 < S * M := Nat.mul_pos hS hM
  have hpq : S * M < (n + 1) * (n + 1) := by
    have h2 : 2 * (S * M) ≤ (n + 1) * (n + 1) := by simpa [mul_assoc] using hcount
    linarith [hSM_pos]
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_bd⟩ := hSiegel mat hmat_ne (p := S * M) (q := (n + 1) * (n + 1))
    hSM_pos hpq (by simp) (by simp) hA_ge1 habs_mat
  have hξ_house : ∀ ab,
      NumberField.house ((algebraMap (𝓞 K) K) (ξ ab)) ≤
        C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := by
    intro ab
    have hq_ge1 : (1 : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by
      have : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      exact_mod_cast this
    have hbase_ge1 : 1 ≤ C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCK_ge1 hq_ge1) hA_ge1
    have hexp_le :
        ((S * M : ℕ) : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ)) ≤ 1 := by
      have hden_pos : (0 : ℝ) < (((n + 1) * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ) := by
        have hlt : ((S * M : ℕ) : ℝ) < (((n + 1) * (n + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hpq
        linarith
      rw [div_le_one hden_pos]
      have hle_nat : 2 * (S * M) ≤ (n + 1) * (n + 1) := by nlinarith
      have hle_R : (2 : ℝ) * ((S * M : ℕ) : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hpow_le :
        (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^
            (((S * M : ℕ) : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ))) ≤
          C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := by
      calc (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^
              (((S * M : ℕ) : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ)))
          ≤ (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        _ = C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := Real.rpow_one _
    calc NumberField.house ((algebraMap (𝓞 K) K) (ξ ab))
        ≤ C_K * (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^
            (((S * M : ℕ) : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ))) := hξ_bd ab
      _ ≤ C_K * (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) := by gcongr
      _ = C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := by ring
  have habsorb :
      (((n + 1) * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ≤
        tauE0 C n M := by
    have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
    have hsq_le : (((n + 1) * (n + 1) : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ (n + M) := by
      have h1 : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
        have hnat : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn_pow hn_pow
        have hR : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ ((2 ^ n * 2 ^ n : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        calc (((n + 1) * (n + 1) : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by simpa using hR
          _ = ((2 : ℝ) * 2) ^ n := (mul_pow 2 2 n).symm
          _ = (4 : ℝ) ^ n := by norm_num
      have h2 : (((n + 1) * (n + 1) : ℕ) : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have h3 : ((4 : ℝ) ^ n) ^ 2 = (16 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h4 : (16 : ℝ) ^ n ≤ (16 : ℝ) ^ (n + M) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n M)
      linarith
    have hCK_pow : C_K ^ 2 ≤ (C_K ^ 2) ^ (n + M) :=
      le_self_pow₀ (one_le_pow₀ hCK_ge1) (by omega)
    have hpowC : (16 : ℝ) ^ (n + M) * (C_K ^ 2) ^ (n + M) * B ^ (n + M) = C ^ (n + M) := by
      rw [← mul_pow, ← mul_pow]
    calc (((n + 1) * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd)
        = C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) ^ 2 * A_bd := by ring
      _ ≤ (C_K ^ 2) ^ (n + M) * (16 : ℝ) ^ (n + M) * A_bd := by gcongr
      _ = ((16 : ℝ) ^ (n + M) * (C_K ^ 2) ^ (n + M) * B ^ (n + M)) *
            ((n + M : ℕ) : ℝ) ^ M := by dsimp [A_bd]; ring
      _ = tauE0 C n M := by rw [hpowC]; rfl
  let cP : Fin (n + 1) × Fin (n + 1) → ℂ := fun ab => ι_C ((algebraMap (𝓞 K) K) (ξ ab))
  let P : MvPolynomial (Fin 2) ℂ := polyFromGrid cP
  have hP_ne : P ≠ 0 := by
    have hex : ∃ ab, ξ ab ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hξ_ne (funext hall)
    rcases hex with ⟨ab, hab⟩
    intro hP0
    have hc0 := congrArg (fun Q0 : MvPolynomial (Fin 2) ℂ => Q0.coeff (mon2 ab.1.1 ab.2.1)) hP0
    rw [AddMonoidAlgebra.coeff_zero] at hc0
    change (polyFromGrid cP).coeff (mon2 ab.1.1 ab.2.1) = 0 at hc0
    rw [polyFromGrid_coeff] at hc0
    have hK0 : ((algebraMap (𝓞 K) K) (ξ ab)) = 0 := ι_C.injective (by simpa [cP] using hc0)
    exact hab (Subtype.ext hK0)
  have hP_deg0 : P.degreeOf 0 ≤ n := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro a ha
    have hbd := (polyFromGrid_support_bounds cP a ha).1
    omega
  have hP_deg1 : P.degreeOf 1 ≤ n := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro a ha
    have hbd := (polyFromGrid_support_bounds cP a ha).2
    omega
  have hP_norm : (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M := by
    change (∑ a ∈ (polyFromGrid cP).support, ‖(polyFromGrid cP).coeff a‖) ≤ tauE0 C n M
    rw [polyFromGrid_sum_support cP (fun _ z => ‖z‖) (fun _ => norm_zero)]
    calc ∑ ab : Fin (n + 1) × Fin (n + 1), ‖cP ab‖
        ≤ ∑ ab : Fin (n + 1) × Fin (n + 1), NumberField.house ((algebraMap (𝓞 K) K) (ξ ab)) :=
          Finset.sum_le_sum fun ab _ =>
            NumberField.norm_embedding_le_house ((algebraMap (𝓞 K) K) (ξ ab)) ι_C
      _ ≤ ∑ _ab : Fin (n + 1) × Fin (n + 1), C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd :=
          Finset.sum_le_sum fun ab _ => hξ_house ab
      _ = (((n + 1) * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ tauE0 C n M := habsorb
  let η : Fin S → ℕ → 𝓞 K := fun r t =>
    ∑ ab : Fin (n + 1) × Fin (n + 1), ξ ab * entry r t ab.1.1 ab.2.1
  have hη_map : ∀ (r : Fin S) (t : ℕ),
      ι_C ((algebraMap (𝓞 K) K) (η r t)) =
        (D : ℂ) ^ (δ * (n + t)) *
          iteratedDeriv t
            (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
            (w r) := by
    intro r t
    rw [iteratedDeriv_eval_eq_sum_vecFieldD N Q f U hU hf P t (w r) (hwU r)]
    change ι_C ((algebraMap (𝓞 K) K) (η r t)) =
      (D : ℂ) ^ (δ * (n + t)) *
        ∑ a ∈ (polyFromGrid cP).support, (polyFromGrid cP).coeff a *
          MvPolynomial.aeval (fun j : Fin (N + 2) => f j (w r))
            ((vecFieldD Q)^[t]
              ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1))
    rw [polyFromGrid_sum_support cP
      (fun a c => c * MvPolynomial.aeval (fun j : Fin (N + 2) => f j (w r))
        ((vecFieldD Q)^[t]
          ((MvPolynomial.X 0 : MvPolynomial (Fin (N + 2)) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1)))
      (fun _ => zero_mul _)]
    simp only [η, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [mon2_0, mon2_1, cP]
    rw [hentry_map r t ab.1.1 ab.2.1 (Nat.lt_succ_iff.mp ab.1.isLt) (Nat.lt_succ_iff.mp ab.2.isLt)]
    ring
  have hvan : ∀ (r : Fin S) (t : ℕ), t < M →
      iteratedDeriv t
        (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
        (w r) = 0 := by
    intro r t ht
    have hrow := congrFun hξ_mul (r, ⟨t, ht⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hη_zero : η r t = 0 := by
      have hcomm : ∀ ab : Fin (n + 1) × Fin (n + 1),
          ξ ab * entry r t ab.1.1 ab.2.1 = mat (r, ⟨t, ht⟩) ab * ξ ab :=
        fun ab => mul_comm _ _
      simp only [η, hcomm]
      exact hrow
    have hm := hη_map r t
    rw [hη_zero, map_zero, map_zero] at hm
    have hD_ne : (D : ℂ) ^ (δ * (n + t)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hm.symm).resolve_left hD_ne
  have hliouville : ∀ (r : Fin S) (t : ℕ),
      iteratedDeriv t
        (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
        (w r) = 0 ∨
      1 ≤ ‖iteratedDeriv t
          (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
          (w r)‖ * tauE1 C n M t ^ d := by
    intro r t
    by_cases hval :
        iteratedDeriv t
          (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
          (w r) = 0
    · exact Or.inl hval
    · right
      have hη_K_ne : ((algebraMap (𝓞 K) K) (η r t)) ≠ 0 := by
        intro h0
        have h1 := congrArg ι_C h0
        rw [map_zero, hη_map r t] at h1
        have hD_ne : (D : ℂ) ^ (δ * (n + t)) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        exact hval ((mul_eq_zero.mp h1).resolve_left hD_ne)
      have hliouv := (one_le_norm_algebraNorm_of_ne_zero (η r t) hη_K_ne).trans
        (NumberField.norm_norm_le_norm_mul_house_pow ((algebraMap (𝓞 K) K) (η r t)) ι_C)
      have hnorm_η : ‖ι_C ((algebraMap (𝓞 K) K) (η r t))‖ =
          (D : ℝ) ^ (δ * (n + t)) *
            ‖iteratedDeriv t
              (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
              (w r)‖ := by
        rw [hη_map r t, norm_mul, norm_pow, Complex.norm_natCast]
      have hBC : B ≤ C := by
        have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
        have h2 : 0 ≤ B := by linarith
        dsimp [C]
        nlinarith only [h1, h2]
      have hhouse_η :
          NumberField.house ((algebraMap (𝓞 K) K) (η r t)) ≤ tauE1 C n M t := by
        let E_t : ℝ := B ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t
        have hE_t_nn : 0 ≤ E_t := by dsimp [E_t]; positivity
        have hpowC : B ^ (n + t) ≤ C ^ (n + t) := pow_le_pow_left₀ (by linarith) hBC _
        calc NumberField.house ((algebraMap (𝓞 K) K) (η r t))
            ≤ ∑ ab : Fin (n + 1) × Fin (n + 1),
                NumberField.house ((algebraMap (𝓞 K) K) (ξ ab * entry r t ab.1.1 ab.2.1)) := by
              dsimp [η]
              rw [map_sum]
              exact NumberField.house_sum_le_sum_house _ _
          _ ≤ ∑ ab : Fin (n + 1) × Fin (n + 1),
                NumberField.house ((algebraMap (𝓞 K) K) (ξ ab)) *
                  NumberField.house ((algebraMap (𝓞 K) K) (entry r t ab.1.1 ab.2.1)) := by
              refine Finset.sum_le_sum fun ab _ => ?_
              rw [map_mul]
              exact NumberField.house_mul_le _ _
          _ ≤ ∑ _ab : Fin (n + 1) × Fin (n + 1),
                (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) * E_t := by
              refine Finset.sum_le_sum fun ab _ => ?_
              exact mul_le_mul (hξ_house ab)
                (hentry_house r t ab.1.1 ab.2.1 (Nat.lt_succ_iff.mp ab.1.isLt)
                  (Nat.lt_succ_iff.mp ab.2.isLt))
                (NumberField.house_nonneg _) (by positivity)
          _ = (((n + 1) * (n + 1) : ℕ) : ℝ) *
                (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) * E_t := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ tauE0 C n M * E_t := mul_le_mul_of_nonneg_right habsorb hE_t_nn
          _ ≤ tauE0 C n M * (C ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t) := by
              have htau0_nn : 0 ≤ tauE0 C n M := by dsimp [tauE0]; positivity
              refine mul_le_mul_of_nonneg_left ?_ htau0_nn
              dsimp [E_t]
              gcongr
          _ = tauE1 C n M t := by dsimp [tauE1]; ring
      have hD_le_tauE1 : (D : ℝ) ^ (δ * (n + t)) ≤ tauE1 C n M t := by
        have hDpow_C : (D : ℝ) ^ δ ≤ C := by
          have h1 : (D : ℝ) ^ δ ≤ H₀ ^ δ := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_H₀ δ
          have h2 : H₀ ^ δ ≤ B := by
            have hnn : 0 ≤ H₀ ^ δ := pow_nonneg (by linarith) δ
            calc H₀ ^ δ = 1 * H₀ ^ δ := (one_mul _).symm
              _ ≤ ((H * δ : ℕ) : ℝ) * H₀ ^ δ := mul_le_mul_of_nonneg_right hHδ_ge1 hnn
              _ = B := rfl
          exact h1.trans (h2.trans hBC)
        have hDpow : (D : ℝ) ^ (δ * (n + t)) ≤ C ^ (n + t) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _) hDpow_C (n + t)
        have hE0_ge1 : 1 ≤ tauE0 C n M := by
          dsimp [tauE0]
          exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_ge1) (one_le_nat_add_pow n M)
        have hT_ge1 : (1 : ℝ) ≤ ((n + t : ℕ) : ℝ) ^ t := one_le_nat_add_pow n t
        calc (D : ℝ) ^ (δ * (n + t))
            ≤ C ^ (n + t) := hDpow
          _ = C ^ (n + t) * 1 * 1 := by ring
          _ ≤ C ^ (n + t) * tauE0 C n M * ((n + t : ℕ) : ℝ) ^ t := by gcongr
          _ = tauE1 C n M t := rfl
      rw [hnorm_η] at hliouv
      calc (1 : ℝ)
          ≤ ((D : ℝ) ^ (δ * (n + t)) *
              ‖iteratedDeriv t
                (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
                (w r)‖) *
              NumberField.house ((algebraMap (𝓞 K) K) (η r t)) ^ (d - 1) := hliouv
        _ ≤ (tauE1 C n M t *
              ‖iteratedDeriv t
                (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
                (w r)‖) *
              tauE1 C n M t ^ (d - 1) := by
            have hpow_house :
                NumberField.house ((algebraMap (𝓞 K) K) (η r t)) ^ (d - 1) ≤
                  tauE1 C n M t ^ (d - 1) :=
              pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_η (d - 1)
            have hmul_left :
                (D : ℝ) ^ (δ * (n + t)) *
                  ‖iteratedDeriv t
                    (fun z => MvPolynomial.eval
                      (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
                    (w r)‖ ≤
                  tauE1 C n M t *
                    ‖iteratedDeriv t
                      (fun z => MvPolynomial.eval
                        (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
                      (w r)‖ :=
              mul_le_mul_of_nonneg_right hD_le_tauE1 (norm_nonneg _)
            exact mul_le_mul hmul_left hpow_house
              (pow_nonneg (NumberField.house_nonneg _) _)
              (mul_nonneg (by dsimp [tauE1, tauE0]; positivity) (norm_nonneg _))
        _ = ‖iteratedDeriv t
              (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
              (w r)‖ * (tauE1 C n M t * tauE1 C n M t ^ (d - 1)) := by ring
        _ = ‖iteratedDeriv t
              (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P)
              (w r)‖ * tauE1 C n M t ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd_ge1]
  exact ⟨P, hP_ne, hP_deg0, hP_deg1, hP_norm, hvan, hliouville⟩

end MainTheorem

section O3Controls

/-- O3 control: a constant polynomial with a small non-arithmetic coefficient has a nonzero
jet of order `0` that violates the Liouville alternative at any budget `E`. -/
theorem o3_constant_poly_violates_liouville_alternative :
    ∀ (f₀ f₁ : ℂ → ℂ) (w : ℂ) (E : ℝ), 0 < E → iteratedDeriv 0 (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) (MvPolynomial.C ((1 / (2 * E) : ℝ) : ℂ))) w ≠ 0 ∧ ¬ (1 ≤ ‖iteratedDeriv 0 (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) (MvPolynomial.C ((1 / (2 * E) : ℝ) : ℂ))) w‖ * E) := by
  intro f₀ f₁ w E hE
  have hpos : (0 : ℝ) < 1 / (2 * E) := by positivity
  simp only [iteratedDeriv_zero, MvPolynomial.eval_C]
  refine ⟨by exact_mod_cast hpos.ne', ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have : 1 / (2 * E) * E = 1 / 2 := by field_simp
  rw [this]
  norm_num

/-- O3 control: iterated derivatives of `w * Complex.exp w` via `vecFieldD` on `(1, X 1)`. -/
theorem o3_iteratedDeriv_mul_exp :
    ∀ (t : ℕ) (z : ℂ), iteratedDeriv t (fun w : ℂ => w * Complex.exp w) z = (z + (t : ℂ)) * Complex.exp z := by
  intro t z
  let Q : Fin 2 → MvPolynomial (Fin 2) ℤ := fun i => if i = 0 then 1 else MvPolynomial.X 1
  let f : Fin 2 → ℂ → ℂ := fun i w => if i = 0 then w else Complex.exp w
  have hf : ∀ u ∈ (Set.univ : Set ℂ), ∀ i : Fin 2,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin 2 => f j u) (Q i)) u := by
    intro u _ i
    fin_cases i
    · simpa [f, Q] using (hasDerivAt_id' u : HasDerivAt (fun w : ℂ => w) 1 u)
    · simpa [f, Q] using Complex.hasDerivAt_exp u
  have hfun : (fun w : ℂ => w * Complex.exp w) =
      fun w => MvPolynomial.aeval (fun j : Fin 2 => f j w)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1) := by
    ext w
    simp [f]
  have hid := iteratedDeriv_aeval_vecFieldD 2 Q f Set.univ isOpen_univ hf
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1) t z (Set.mem_univ z)
  rw [hfun, hid, o3_vecFieldD_exp_example t]
  simp [f]

end O3Controls

end PiTower.Staging.W22A1SchneiderLangJetArithmetic
