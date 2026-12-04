import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8KesselEFunAndOde
import PiTower.Verified.Round8SiegelShidlovskiiAndBessel
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfMonomialAndBaseChange
import PiTower.Verified.Round8ExpKesselAlgIndepFun

/-
# Wave 36 Leaf W36-F2: Mixed Exponential-Kessel Functional Independence and O3 Controls

This staging module proves the six pinned theorems of Round 8 Strike 7 leaf W36-F2:
1. `siegel_shidlovskii_alg_indep_K_rat_consistency`: consistency of `evalK` at `K = ℚ` with `evalC`.
2. `mixed_exp_kessel_algIndep_fun_K`: functional algebraic independence over `K[X]` of
   `expMulPS (b j)` and `kesselG lam` for a number field `K`.
3. `algIndep_exp_sqrt_two_besselJ_zero_one_at_one`: algebraic independence over `ℚ` of
   `Complex.exp (Real.sqrt 2)`, `Complex.besselJ 0 1`, and `Complex.besselJ 1 1`.
4. `o3_alg_indep_K_needs_fun_indep`: O3 control showing `exp(b z)` and `exp(-b z)` are dependent.
5. `o3_mixed_needs_lin_indep`: O3 control showing `ℚ`-linear independence of exponents is needed.
6. `o3_mixed_fails_at_half`: O3 control showing half-integer parameters yield an exponential relation.
-/

noncomputable section

namespace PiTower.Staging.W36F2MixedExpKesselFunAndO3

open scoped Polynomial PowerSeries NumberField
open PiTower.Round8EFunAlgebra (evalC IsEFunQ isEFunQ_coe evalC_add evalC_mul evalC_coe)
open PiTower.Round8KesselEFunAndOde (kesselPS kesselG kesselA kesselC kesselDerivC kessel_pair_ode
  isEFunQ_kesselG kesselC_zero_eq_besselJ0 kesselDerivC_zero_eq_neg_besselJ1 o3_kessel_half_eq_sinc)
open PiTower.Round8SiegelShidlovskiiAndBessel (siegel_shidlovskii_alg_indep)
open PiTower.Round8NfEFunAlgebra (IsEFunK evalK expMulPS evalK_expMulPS evalK_map_rat
  derivative_expMulPS)
open PiTower.Round8ExpKesselAlgIndepFun (exp_kessel_algIndep_fun)

/- ## Section 1: Consistency with the Rational Evaluation -/

/-- Consistency: the rational evaluation `evalC` agrees with `evalK (algebraMap ℚ ℂ)`. -/
theorem siegel_shidlovskii_alg_indep_K_rat_consistency {r : ℕ} (f : Fin r → ℚ⟦X⟧) (z : ℂ) :
    (fun i => evalK (algebraMap ℚ ℂ) (f i) z) = fun i => evalC (f i) z := by
  funext i
  unfold evalK evalC
  simp only [eq_ratCast]

/- ## Section 2: Shared Helpers for Mapped Kummer-Bessel Series and Unit Scaling -/

private lemma powerSeries_map_derivative {F L : Type*} [Field F] [Field L] (ψ : F →+* L)
    (f : F⟦X⟧) :
    PowerSeries.map ψ (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map ψ f) := by
  ext n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]

private lemma kesselPS_mapped_const_ne_zero (lam : ℚ) :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℂ) (kesselPS lam)) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  simp [kesselPS]

private lemma kesselPS_mapped_ode (lam : ℚ) (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) :
    PowerSeries.X *
        PowerSeries.derivative
          (PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) (kesselPS lam))) +
      PowerSeries.C ((algebraMap ℚ ℂ) (2 * lam + 1)) *
        PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) (kesselPS lam)) +
      PowerSeries.X * PowerSeries.map (algebraMap ℚ ℂ) (kesselPS lam) = 0 := by
  have hodeQ :
      PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative (kesselPS lam)) +
        PowerSeries.C (2 * lam + 1) * PowerSeries.derivative (kesselPS lam) +
        PowerSeries.X * kesselPS lam = 0 := by
    have h := kessel_pair_ode lam hlam_neg 1
    simp [kesselG, kesselA, Fin.sum_univ_two, Polynomial.coe_neg, Polynomial.coe_C,
      Polynomial.coe_X] at h
    have hC : (PowerSeries.C (2 * lam + 1) : ℚ⟦X⟧) =
        PowerSeries.C 2 * PowerSeries.C lam + 1 := by
      rw [map_add, map_mul, map_one]
    rw [hC]
    linear_combination h
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hodeQ
  simpa only [map_add, map_mul, map_zero, PowerSeries.map_X, PowerSeries.map_C,
    powerSeries_map_derivative] using hmap

private lemma algebraicIndependent_mul_unit_third {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {f : Fin 3 → A} (hf : AlgebraicIndependent R f) (u v : R) (huv : u * v = 1) :
    AlgebraicIndependent R
      (fun i : Fin 3 => if i = 2 then algebraMap R A u * f 2 else f i) := by
  let p : Fin 3 → MvPolynomial (Fin 3) R :=
    fun i => if i = 2 then MvPolynomial.C u * MvPolynomial.X 2 else MvPolynomial.X i
  let q : Fin 3 → MvPolynomial (Fin 3) R :=
    fun i => if i = 2 then MvPolynomial.C v * MvPolynomial.X 2 else MvPolynomial.X i
  have hcomp : (fun i : Fin 3 => MvPolynomial.aeval f (p i)) =
      fun i : Fin 3 => if i = 2 then algebraMap R A u * f 2 else f i := by
    funext i
    fin_cases i <;> simp [p, Algebra.algebraMap_eq_smul_one]
  rw [← hcomp]
  refine hf.aeval_of_algebraicIndependent ?_
  rw [algebraicIndependent_iff]
  intro P hP
  have hqp : ∀ Q : MvPolynomial (Fin 3) R,
      MvPolynomial.aeval q (MvPolynomial.aeval p Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add r s hr hs => rw [map_add, map_add, hr, hs]
    | mul_X r i hr =>
      rw [map_mul, map_mul, hr]
      fin_cases i
      · simp [p, q]
      · simp [p, q]
      · have hp2 : p 2 = MvPolynomial.C u * MvPolynomial.X 2 := rfl
        have hq2 : q 2 = MvPolynomial.C v * MvPolynomial.X 2 := rfl
        change r * MvPolynomial.aeval q (MvPolynomial.aeval p (MvPolynomial.X 2)) =
          r * MvPolynomial.X 2
        rw [MvPolynomial.aeval_X, hp2, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hq2,
          MvPolynomial.algebraMap_eq]
        calc
          r * (MvPolynomial.C u * (MvPolynomial.C v * MvPolynomial.X 2))
              = r * (MvPolynomial.C (u * v) * MvPolynomial.X 2) := by
                rw [map_mul]; ring
          _ = r * MvPolynomial.X 2 := by rw [huv, map_one, one_mul]
  have hres := congrArg (MvPolynomial.aeval q) hP
  rwa [hqp, map_zero] at hres

/- ## Section 3: Mixed Exponential-Kessel Functional Algebraic Independence over `K[X]` -/

/-- Functional algebraic independence over `K[X]` for `expMulPS (b j)` and the mapped
Kummer-Bessel pair `kesselG lam` when `b` is `ℚ`-linearly independent and `lam` avoids negative
integers and half-odd integers. -/
theorem mixed_exp_kessel_algIndep_fun_K {K : Type*} [Field K] [NumberField K] {k : ℕ} (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (b : Fin k → K) (hb : LinearIndependent ℚ b) :
    AlgebraicIndependent K[X]
      (Sum.elim (fun j : Fin k => expMulPS (b j))
        (fun i : Fin 2 => PowerSeries.map (algebraMap ℚ K) (kesselG lam i))) := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let Kf : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ) (kesselPS lam)
  have hcomp :
      (PowerSeries.map φ) ∘
          (Sum.elim (fun j : Fin k => expMulPS (b j))
            (fun i : Fin 2 => PowerSeries.map (algebraMap ℚ K) (kesselG lam i))) =
        Sum.elim (fun j : Fin k => expMulPS (φ (b j)))
          (fun i : Fin 2 => if i = 0 then Kf else PowerSeries.derivative Kf) := by
    funext x
    rcases x with j | i
    · ext n
      simp [expMulPS, PowerSeries.coeff_map]
    · have hφq : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
      fin_cases i
      · change PowerSeries.map φ (PowerSeries.map (algebraMap ℚ K) (kesselPS lam)) = Kf
        ext n
        simp only [PowerSeries.coeff_map, Kf]
        exact RingHom.congr_fun hφq _
      · change PowerSeries.map φ
            (PowerSeries.map (algebraMap ℚ K) (PowerSeries.derivative (kesselPS lam))) =
          PowerSeries.derivative Kf
        rw [powerSeries_map_derivative, powerSeries_map_derivative]
        congr 1
        ext n
        simp only [PowerSeries.coeff_map, Kf]
        exact RingHom.congr_fun hφq _
  have hc : ∀ n : ℤ, (algebraMap ℚ ℂ) (2 * lam + 1) ≠ 2 * (n : ℂ) := by
    intro n hn
    apply hlam_half (n - 1)
    have h2 : ((2 * lam + 1 : ℚ) : ℂ) = ((2 * (n : ℚ) : ℚ) : ℂ) := by
      push_cast
      simpa [eq_ratCast] using hn
    have h3 : (2 * lam + 1 : ℚ) = 2 * (n : ℚ) := Rat.cast_injective h2
    push_cast
    linarith
  have hbC : LinearIndependent ℚ (fun j : Fin k => φ (b j)) :=
    hb.map' φ.toRatAlgHom.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)
  have H := exp_kessel_algIndep_fun ((algebraMap ℚ ℂ) (2 * lam + 1)) hc
    (kesselPS_mapped_const_ne_zero lam) (kesselPS_mapped_ode lam hlam_neg)
    (fun j => φ (b j)) hbC
  rw [← hcomp] at H
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (Polynomial.mapRingHom φ)
    (PowerSeries.map φ) H (Polynomial.map_injective φ φ.injective) ?_
  apply Polynomial.ringHom_ext
  · intro a
    simp [PowerSeries.algebraMap_apply']
  · simp [PowerSeries.algebraMap_apply']

/- ## Section 4: Algebraic Independence of `exp(√2)`, `J_0(1)`, `J_1(1)` -/

private def sqrtTwoBesselPS : ℚ⟦X⟧ :=
  PowerSeries.mk fun k =>
    if Even k then (-1 : ℚ) ^ (k / 2) / (((k / 2).factorial : ℚ) ^ 2 * (8 : ℚ) ^ (k / 2))
    else 0

private def mixedTriple : Fin 3 → ℚ⟦X⟧ :=
  fun i =>
    if i = 0 then expMulPS (1 : ℚ)
    else if i = 1 then sqrtTwoBesselPS
    else PowerSeries.derivative sqrtTwoBesselPS

private def mixedTripleA : Matrix (Fin 3) (Fin 3) ℚ[X] :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then Polynomial.X
    else if i = 1 ∧ j = 2 then Polynomial.X
    else if i = 2 ∧ j = 1 then -Polynomial.C (1 / 2 : ℚ) * Polynomial.X
    else if i = 2 ∧ j = 2 then -1
    else 0

private lemma isEFunQ_expMulPS_one : IsEFunQ (expMulPS (1 : ℚ)) := by
  refine ⟨1, fun _ => ⟨1, one_pos, by simp, fun k _ => ?_⟩⟩
  have hfact0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  refine ⟨1, ?_, by simp⟩
  rw [expMulPS, PowerSeries.coeff_mk, one_pow, Nat.cast_one, one_mul, mul_div_cancel₀ _ hfact0,
    Int.cast_one]

private lemma isEFunQ_sqrtTwoBesselPS : IsEFunQ sqrtTwoBesselPS := by
  refine ⟨8, fun n => ⟨8 ^ (n + 1), by positivity, le_rfl, fun k hk => ?_⟩⟩
  by_cases hk_even : Even k
  · rcases hk_even with ⟨m, hm⟩
    have hk_eq : k = 2 * m := by omega
    have hm_le : m ≤ n + 1 := by omega
    have hdiv : k / 2 = m := by omega
    have hev : Even k := ⟨m, hm⟩
    let z : ℤ := (-1 : ℤ) ^ m * (8 : ℤ) ^ (n + 1 - m) * ((2 * m).choose m : ℤ)
    refine ⟨z, ?_, ?_⟩
    · simp only [sqrtTwoBesselPS, PowerSeries.coeff_mk, hev, ↓reduceIte, hdiv]
      have hbinom : ((2 * m).factorial : ℚ) = ((2 * m).choose m : ℚ) * (m.factorial : ℚ) ^ 2 := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        rw [show 2 * m - m = m by omega] at h
        exact_mod_cast (show (2 * m).factorial = (2 * m).choose m * m.factorial ^ 2 by
          rw [← h, sq]; ring)
      have hpow8 : (8 : ℚ) ^ (n + 1) = (8 : ℚ) ^ (n + 1 - m) * (8 : ℚ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      have hmf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h8m_ne : (8 : ℚ) ^ m ≠ 0 := by positivity
      dsimp [z]
      rw [hk_eq, hbinom]
      push_cast
      rw [hpow8]
      field_simp [hmf_ne, h8m_ne]
    · have hchoose_le : (2 * m).choose m ≤ 8 ^ m := by
        calc
          (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
          _ = 4 ^ m := by rw [pow_mul]; norm_num
          _ ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have hnat_le : 8 ^ (n + 1 - m) * (2 * m).choose m ≤ 8 ^ (n + 1) := by
        calc
          8 ^ (n + 1 - m) * (2 * m).choose m ≤ 8 ^ (n + 1 - m) * 8 ^ m :=
            Nat.mul_le_mul_left _ hchoose_le
          _ = 8 ^ (n + 1) := by rw [← pow_add, Nat.sub_add_cancel hm_le]
      dsimp [z]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, show |(8 : ℤ)| = 8 by decide, Int.abs_natCast]
      exact_mod_cast hnat_le
  · refine ⟨0, ?_, by simp⟩
    simp [sqrtTwoBesselPS, hk_even]

private lemma isEFunQ_mixedTriple (i : Fin 3) : IsEFunQ (mixedTriple i) := by
  fin_cases i
  · simpa [mixedTriple] using isEFunQ_expMulPS_one
  · simpa [mixedTriple] using isEFunQ_sqrtTwoBesselPS
  · simpa [mixedTriple] using isEFunQ_sqrtTwoBesselPS.derivative

private lemma sqrtTwoBesselPS_ode :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative sqrtTwoBesselPS) +
      PowerSeries.derivative sqrtTwoBesselPS +
      PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.X * sqrtTwoBesselPS) = 0 := by
  ext n
  cases n with
  | zero =>
    rw [map_add, map_add, map_zero, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    simp [sqrtTwoBesselPS]
  | succ k =>
    rw [map_add, map_add, map_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    by_cases hk : Even k
    · rcases hk with ⟨r, hr⟩
      have hk2 : k + 2 = (r + 1) + (r + 1) := by omega
      have hev1 : Even k := ⟨r, hr⟩
      have hev2 : Even (k + 2) := ⟨r + 1, hk2⟩
      have hdiv1 : k / 2 = r := by omega
      have hdiv2 : (k + 2) / 2 = r + 1 := by omega
      simp only [sqrtTwoBesselPS, PowerSeries.coeff_mk, hev1, hev2, ↓reduceIte, hdiv1, hdiv2]
      have hfact : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfact_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hr1_ne : (r : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero r
      have h8r_ne : (8 : ℚ) ^ r ≠ 0 := by positivity
      have hk_cast : (k : ℚ) = 2 * (r : ℚ) := by
        have hk_eq : k = 2 * r := by omega
        exact_mod_cast hk_eq
      rw [hfact, pow_succ (-1 : ℚ) r, pow_succ (8 : ℚ) r]
      push_cast
      rw [hk_cast]
      field_simp [hfact_ne, hr1_ne, h8r_ne]
      ring
    · have hk2 : ¬ Even (k + 2) := by
        rintro ⟨r, hr⟩
        exact hk ⟨r - 1, by omega⟩
      simp [sqrtTwoBesselPS, hk, hk2]

private lemma mixedTriple_ode (i : Fin 3) :
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (mixedTriple i) =
      (((0 : Fin 3 → ℚ[X]) i : ℚ[X]) : ℚ⟦X⟧) +
        ∑ j : Fin 3, (mixedTripleA i j : ℚ⟦X⟧) * mixedTriple j := by
  fin_cases i
  · simp [mixedTriple, mixedTripleA, Fin.sum_univ_three, derivative_expMulPS, Polynomial.coe_X]
  · simp [mixedTriple, mixedTripleA, Fin.sum_univ_three, Polynomial.coe_X]
  · simp [mixedTriple, mixedTripleA, Fin.sum_univ_three, Polynomial.coe_neg, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
    rw [← one_div]
    linear_combination sqrtTwoBesselPS_ode

private lemma prod_one_add_range (m : ℕ) :
    ∏ j ∈ Finset.range m, ((0 : ℚ) + 1 + (j : ℚ)) = (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma rescale_derivative (c : ℂ) (hc : c ≠ 0) (f : ℂ⟦X⟧) :
    PowerSeries.rescale c (PowerSeries.derivative f) =
      PowerSeries.C c⁻¹ * PowerSeries.derivative (PowerSeries.rescale c f) := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  rw [pow_succ']
  field_simp [hc]

private lemma mixedTriple_algIndep : AlgebraicIndependent ℚ[X] mixedTriple := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 2 := by
    dsimp [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  let Kf : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ) (kesselPS 0)
  have hb_li : LinearIndependent ℚ (fun _ : Fin 1 => s) :=
    linearIndependent_unique_iff.mpr hs_ne
  have hc : ∀ n : ℤ, (1 : ℂ) ≠ 2 * (n : ℂ) := by
    intro n hn
    have hz : (1 : ℤ) = 2 * n := by
      exact_mod_cast (show ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) by simpa using hn)
    omega
  have hode0 :
      PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative Kf) +
        PowerSeries.C (1 : ℂ) * PowerSeries.derivative Kf + PowerSeries.X * Kf = 0 := by
    have h := kesselPS_mapped_ode 0 (fun m => by positivity)
    simpa [Kf] using h
  have H := exp_kessel_algIndep_fun (1 : ℂ) hc (kesselPS_mapped_const_ne_zero 0) hode0
    (fun _ : Fin 1 => s) hb_li
  let idx : Fin 3 → Fin 1 ⊕ Fin 2 := fun i =>
    if i = 0 then Sum.inl 0 else if i = 1 then Sum.inr 0 else Sum.inr 1
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
  have H3 := H.comp idx hidx_inj
  have H3_simp :
      AlgebraicIndependent ℂ[X]
        (fun i : Fin 3 => if i = 0 then expMulPS s else if i = 1 then Kf else PowerSeries.derivative Kf) := by
    convert H3 using 1
    funext i
    fin_cases i <;> simp [idx, Kf]
  have H_scaled := algebraicIndependent_mul_unit_third H3_simp (Polynomial.C s⁻¹) (Polynomial.C s)
    (by rw [← map_mul, inv_mul_cancel₀ hs_ne, map_one])
  have H_scaled' :
      AlgebraicIndependent ℂ[X]
        (fun i : Fin 3 =>
          if i = 0 then expMulPS s
          else if i = 1 then Kf
          else algebraMap ℂ[X] ℂ⟦X⟧ (Polynomial.C s⁻¹) * PowerSeries.derivative Kf) := by
    convert H_scaled using 2 with i
    fin_cases i <;> simp
  have hC_alg : ∀ c : ℂ, algebraMap ℂ[X] ℂ⟦X⟧ (Polynomial.C c) = PowerSeries.C c := by
    intro c
    rw [PowerSeries.algebraMap_apply']
    simp
  let φ : ℚ[X] →+* ℂ[X] :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap ℚ ℂ)) (Polynomial.C s * Polynomial.X)
  let ψ : ℚ⟦X⟧ →+* ℂ⟦X⟧ :=
    (PowerSeries.rescale s).comp (PowerSeries.map (algebraMap ℚ ℂ))
  have hφ_coeff : ∀ (p : ℚ[X]) (n : ℕ), (φ p).coeff n = s ^ n * ((p.coeff n : ℚ) : ℂ) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro n
      rw [map_add, Polynomial.coeff_add, hp n, hq n, Polynomial.coeff_add, Rat.cast_add]
      ring
    | monomial k a =>
      intro n
      have hm : φ (Polynomial.monomial k a) =
          Polynomial.C (((a : ℚ) : ℂ) * s ^ k) * Polynomial.X ^ k := by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply, mul_pow,
          ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, eq_ratCast]
      rw [hm, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial_apply]
      by_cases hnk : n = k
      · subst hnk; simp [mul_comm]
      · simp [hnk, Ne.symm hnk]
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    ext n
    have hcoeff : (φ p).coeff n = (φ q).coeff n := congrArg (fun r => r.coeff n) hpq
    rw [hφ_coeff, hφ_coeff] at hcoeff
    have hpow_ne : s ^ n ≠ 0 := pow_ne_zero n hs_ne
    have hrat : ((p.coeff n : ℚ) : ℂ) = ((q.coeff n : ℚ) : ℂ) := mul_left_cancel₀ hpow_ne hcoeff
    exact Rat.cast_injective hrat
  have hcomm :
      (algebraMap ℂ[X] ℂ⟦X⟧).comp φ = ψ.comp (algebraMap ℚ[X] ℚ⟦X⟧) := by
    refine RingHom.ext fun p => PowerSeries.ext fun n => ?_
    simp only [RingHom.comp_apply, PowerSeries.algebraMap_apply', Polynomial.coeff_coe, ψ,
      PowerSeries.coeff_rescale, PowerSeries.coeff_map, eq_ratCast]
    exact hφ_coeff p n
  have hcomp_mixed :
      ψ ∘ mixedTriple =
        (fun i : Fin 3 =>
          if i = 0 then expMulPS s
          else if i = 1 then Kf
          else algebraMap ℂ[X] ℂ⟦X⟧ (Polynomial.C s⁻¹) * PowerSeries.derivative Kf) := by
    funext i
    have h1 : ψ (sqrtTwoBesselPS) = Kf := by
      ext n
      simp only [ψ, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        sqrtTwoBesselPS, Kf, kesselPS, PowerSeries.coeff_mk]
      by_cases hn : Even n
      · rcases hn with ⟨m, hm⟩
        have hev : Even n := ⟨m, hm⟩
        have hdiv : n / 2 = m := by omega
        have hn_eq : n = 2 * m := by omega
        have hprod := prod_one_add_range m
        have hs2m : s ^ n = (2 : ℂ) ^ m := by
          rw [hn_eq, pow_mul, hs_sq]
        simp only [hev, ↓reduceIte, hdiv]
        rw [hprod]
        simp only [eq_ratCast]
        push_cast
        rw [hs2m, show (8 : ℂ) ^ m = (2 : ℂ) ^ m * (4 : ℂ) ^ m by rw [← mul_pow]; norm_num]
        have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have h4m_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        field_simp [hmf_ne, h2m_ne, h4m_ne]
      · simp [hn]
    fin_cases i
    · simp only [Function.comp_apply, mixedTriple, ψ, RingHom.comp_apply]
      ext n
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_map, expMulPS, div_eq_mul_inv]
    · change ψ sqrtTwoBesselPS = Kf
      exact h1
    · change PowerSeries.rescale s
          (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.derivative sqrtTwoBesselPS)) =
        algebraMap ℂ[X] ℂ⟦X⟧ (Polynomial.C s⁻¹) * PowerSeries.derivative Kf
      rw [powerSeries_map_derivative, rescale_derivative s hs_ne]
      have h1' : PowerSeries.rescale s (PowerSeries.map (algebraMap ℚ ℂ) sqrtTwoBesselPS) = Kf := h1
      rw [h1', hC_alg]
  refine AlgebraicIndependent.of_ringHom_of_comp_eq φ ψ ?_ hφ_inj hcomm
  rw [hcomp_mixed]
  exact H_scaled'

private lemma evalC_mixedTriple_zero (s : ℂ) :
    evalC (mixedTriple 0) s = Complex.exp s := by
  have h := congrFun (siegel_shidlovskii_alg_indep_K_rat_consistency mixedTriple s) 0
  rw [← h]
  have h1 : mixedTriple 0 = expMulPS (1 : ℚ) := rfl
  rw [h1, evalK_expMulPS]
  simp

private lemma evalC_mixedTriple_one :
    evalC (mixedTriple 1) ((Real.sqrt 2 : ℝ) : ℂ) = Complex.besselJ 0 1 := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 2 := by
    dsimp [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← kesselC_zero_eq_besselJ0 1]
  change evalC sqrtTwoBesselPS s = evalC (kesselPS 0) 1
  unfold evalC
  refine tsum_congr fun k => ?_
  by_cases hk : Even k
  · rcases hk with ⟨m, hm⟩
    have hev : Even k := ⟨m, hm⟩
    have hdiv : k / 2 = m := by omega
    have hk_eq : k = 2 * m := by omega
    have hsk : s ^ k = (2 : ℂ) ^ m := by
      rw [hk_eq, pow_mul, hs_sq]
    simp only [sqrtTwoBesselPS, kesselPS, PowerSeries.coeff_mk, hev, ↓reduceIte, hdiv]
    rw [prod_one_add_range m]
    push_cast
    rw [hsk, one_pow, mul_one,
      show (8 : ℂ) ^ m = (2 : ℂ) ^ m * (4 : ℂ) ^ m by rw [← mul_pow]; norm_num]
    have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have h4m_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hmf_ne, h2m_ne, h4m_ne]
  · simp [sqrtTwoBesselPS, kesselPS, hk]

private lemma evalC_mixedTriple_two :
    evalC (mixedTriple 2) ((Real.sqrt 2 : ℝ) : ℂ) =
      (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (-Complex.besselJ 1 1) := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 2 := by
    dsimp [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [← kesselDerivC_zero_eq_neg_besselJ1 1]
  change evalC (PowerSeries.derivative sqrtTwoBesselPS) s =
    s⁻¹ * evalC (PowerSeries.derivative (kesselPS 0)) 1
  unfold evalC
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  by_cases hk : Even (k + 1)
  · rcases hk with ⟨m, hm⟩
    have hev : Even (k + 1) := ⟨m, hm⟩
    have hdiv : (k + 1) / 2 = m := by omega
    have hk_eq : k + 1 = 2 * m := by omega
    have hsk : s * s ^ k = (2 : ℂ) ^ m := by
      rw [← pow_succ', hk_eq, pow_mul, hs_sq]
    have hsk' : s ^ k = s⁻¹ * (2 : ℂ) ^ m := by
      calc
        s ^ k = s⁻¹ * (s * s ^ k) := by rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
        _ = s⁻¹ * (2 : ℂ) ^ m := by rw [hsk]
    simp only [sqrtTwoBesselPS, kesselPS, PowerSeries.coeff_mk, hev, ↓reduceIte, hdiv]
    rw [prod_one_add_range m]
    push_cast
    rw [hsk', one_pow, mul_one,
      show (8 : ℂ) ^ m = (2 : ℂ) ^ m * (4 : ℂ) ^ m by rw [← mul_pow]; norm_num]
    have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have h4m_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hs_ne, hmf_ne, h2m_ne, h4m_ne]
  · simp [sqrtTwoBesselPS, kesselPS, hk]

/-- The values `exp(Real.sqrt 2)`, `Complex.besselJ 0 1`, and `Complex.besselJ 1 1` are
algebraically independent over `ℚ`. -/
theorem algIndep_exp_sqrt_two_besselJ_zero_one_at_one :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.exp ((Real.sqrt 2 : ℝ) : ℂ))
        (Matrix.vecCons (Complex.besselJ 0 1)
          (Matrix.vecCons (Complex.besselJ 1 1) Matrix.vecEmpty))) := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 2 := by
    dsimp [s]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_alg : IsAlgebraic ℚ s := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ), ?_, ?_⟩
    · intro h0
      have h2 := congrArg (fun p : ℚ[X] => p.eval 0) h0
      norm_num at h2
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
      rw [hs_sq]
      norm_num
  have hss := siegel_shidlovskii_alg_indep mixedTriple isEFunQ_mixedTriple Polynomial.X
    mixedTripleA 0 mixedTriple_ode mixedTriple_algIndep s hs_alg hs_ne (by simpa using hs_ne)
  have hS := hss.subalgebraAlgebraicClosure
  let S := Subalgebra.algebraicClosure ℚ ℂ
  let u : S := ⟨-s, hs_alg.neg⟩
  let v : S := ⟨-s⁻¹, hs_alg.inv.neg⟩
  have huv : u * v = 1 := by
    apply Subtype.ext
    change (-s) * (-s⁻¹) = 1
    rw [neg_mul_neg, mul_inv_cancel₀ hs_ne]
  have hS_scaled := algebraicIndependent_mul_unit_third hS u v huv
  have hvec :
      (fun i : Fin 3 =>
        if i = 2 then algebraMap S ℂ u * evalC (mixedTriple 2) s else evalC (mixedTriple i) s) =
      Matrix.vecCons (Complex.exp s)
        (Matrix.vecCons (Complex.besselJ 0 1)
          (Matrix.vecCons (Complex.besselJ 1 1) Matrix.vecEmpty)) := by
    funext i
    fin_cases i
    · simpa using evalC_mixedTriple_zero s
    · simpa using evalC_mixedTriple_one
    · change algebraMap S ℂ u * evalC (mixedTriple 2) s = Complex.besselJ 1 1
      rw [evalC_mixedTriple_two]
      change (-s) * (s⁻¹ * (-Complex.besselJ 1 1)) = Complex.besselJ 1 1
      calc
        (-s) * (s⁻¹ * (-Complex.besselJ 1 1)) = (s * s⁻¹) * Complex.besselJ 1 1 := by ring
        _ = Complex.besselJ 1 1 := by rw [mul_inv_cancel₀ hs_ne, one_mul]
  rw [hvec] at hS_scaled
  exact AlgebraicIndependent.of_ringHom_of_comp_eq (algebraMap ℚ S) (RingHom.id ℂ)
    hS_scaled (algebraMap ℚ S).injective (by ext q; rfl)

/- ## Section 5: O3 Sharpness Controls -/

/-- Functional independence is needed, and it can fail over `K` for series that look unrelated
over `ℚ`: `exp(b z)` and `exp(-b z)` have product `1`. -/
theorem o3_alg_indep_K_needs_fun_indep {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (b : K) (z : ℂ) :
    ¬ AlgebraicIndependent ℚ
      (fun i : Fin 2 => evalK φ (expMulPS (if i = 0 then b else -b)) z) := by
  intro hind
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have haeval : MvPolynomial.aeval
      (fun i : Fin 2 => evalK φ (expMulPS (if i = 0 then b else -b)) z) P = 0 := by
    simp only [P, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ↓reduceIte, Fin.isValue,
      one_ne_zero]
    rw [evalK_expMulPS, evalK_expMulPS, map_neg, neg_mul, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, sub_self]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P haeval
  have hev0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hP0
  simp only [P, map_sub, map_mul, map_one, map_zero, MvPolynomial.eval_X, Pi.zero_apply,
    mul_zero, zero_sub] at hev0
  norm_num at hev0

/-- `ℚ`-linear independence of the exponents is needed in the mixed corollary. -/
theorem o3_mixed_needs_lin_indep (α : ℂ) :
    ¬ AlgebraicIndependent ℚ
      (Sum.elim (fun j : Fin 2 => Complex.exp ((((j : ℕ) : ℂ) + 1) * ((Real.sqrt 2 : ℝ) : ℂ)))
        (fun i : Fin 2 => if i = 0 then kesselC 0 α else kesselDerivC 0 α)) := by
  intro hind
  let P : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ :=
    MvPolynomial.X (Sum.inl 0) ^ 2 - MvPolynomial.X (Sum.inl 1)
  have haeval : MvPolynomial.aeval
      (Sum.elim (fun j : Fin 2 => Complex.exp ((((j : ℕ) : ℂ) + 1) * ((Real.sqrt 2 : ℝ) : ℂ)))
        (fun i : Fin 2 => if i = 0 then kesselC 0 α else kesselDerivC 0 α)) P = 0 := by
    simp only [P, map_sub, map_pow, MvPolynomial.aeval_X, Sum.elim_inl]
    rw [sq, ← Complex.exp_add]
    have hexp :
        ((((0 : Fin 2) : ℕ) : ℂ) + 1) * ((Real.sqrt 2 : ℝ) : ℂ) +
            ((((0 : Fin 2) : ℕ) : ℂ) + 1) * ((Real.sqrt 2 : ℝ) : ℂ) =
          ((((1 : Fin 2) : ℕ) : ℂ) + 1) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [Fin.val_zero, Fin.val_one]
      push_cast
      ring
    rw [hexp, sub_self]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P haeval
  have hev := congrArg
    (MvPolynomial.eval fun x : Fin 2 ⊕ Fin 2 => if x = Sum.inl 1 then (1 : ℚ) else 0) hP0
  simp only [P, map_sub, map_pow, map_zero, MvPolynomial.eval_X, Sum.inl.injEq, Fin.isValue,
    zero_ne_one, ↓reduceIte] at hev
  norm_num at hev

private lemma kessel_half_denom (m : ℕ) :
    (m.factorial : ℚ) * (∏ j ∈ Finset.range m, ((1 / 2 : ℚ) + 1 + (j : ℚ))) * (4 : ℚ) ^ m =
      ((2 * m + 1).factorial : ℚ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    have hfac2 : ((2 * (m + 1) + 1).factorial : ℚ) =
        ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2)) * ((2 * m + 1).factorial : ℚ) := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac2, ← ih]
    push_cast
    ring

private lemma kesselPS_half_coeff (k : ℕ) :
    PowerSeries.coeff k (kesselPS (1 / 2)) =
      if Even k then (-1 : ℚ) ^ (k / 2) / (((k + 1).factorial : ℚ)) else 0 := by
  by_cases hk : Even k
  · rcases hk with ⟨m, hm⟩
    have hk_eq : k = 2 * m := by omega
    have hdiv : k / 2 = m := by omega
    have hev : Even k := ⟨m, hm⟩
    rw [kesselPS, PowerSeries.coeff_mk, ite_eq_left hev, ite_eq_left hev, hdiv]
    dsimp only
    rw [kessel_half_denom m, hk_eq]
  · rw [kesselPS, PowerSeries.coeff_mk, ite_eq_right hk, ite_eq_right hk]

private lemma kessel_half_cos (α : ℂ) :
    kesselC (1 / 2) α + α * kesselDerivC (1 / 2) α = Complex.cos α := by
  let F : ℚ⟦X⟧ :=
    ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.derivative (kesselPS (1 / 2)) + kesselPS (1 / 2)
  have hF_coeff : ∀ k : ℕ, PowerSeries.coeff k F =
      if Even k then (-1 : ℚ) ^ (k / 2) / (k.factorial : ℚ) else 0 := by
    intro k
    dsimp [F]
    rw [map_add]
    cases k with
    | zero =>
      rw [Polynomial.coe_X, PowerSeries.coeff_zero_X_mul, zero_add, kesselPS_half_coeff 0]
      norm_num
    | succ k =>
      rw [Polynomial.coe_X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      by_cases hk : Even (k + 1)
      · rw [kesselPS_half_coeff (k + 1), ite_eq_left hk, ite_eq_left hk]
        have hfac : ((k + 1 + 1).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfac_ne : ((k + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        have hk2_ne : (k : ℚ) + 2 ≠ 0 := by positivity
        rw [hfac]
        field_simp [hfac_ne, hk2_ne]
        ring
      · rw [kesselPS_half_coeff (k + 1), ite_eq_right hk, ite_eq_right hk]
        ring
  have hefun0 : IsEFunQ (kesselPS (1 / 2)) := isEFunQ_kesselG (1 / 2) (fun m => by positivity) 0
  have hefun1 : IsEFunQ (PowerSeries.derivative (kesselPS (1 / 2))) :=
    isEFunQ_kesselG (1 / 2) (fun m => by positivity) 1
  have hefunX : IsEFunQ ((Polynomial.X : ℚ[X]) : ℚ⟦X⟧) := isEFunQ_coe Polynomial.X
  have heval : evalC F α = kesselC (1 / 2) α + α * kesselDerivC (1 / 2) α := by
    dsimp [F, kesselDerivC, kesselC]
    rw [evalC_add (hefunX.mul hefun1) hefun0 α, evalC_mul hefunX hefun1 α, evalC_coe]
    simp only [Polynomial.aeval_X]
    ring
  rw [← heval]
  unfold evalC
  have hsupp : Function.support
      (fun k : ℕ => ((PowerSeries.coeff k F : ℚ) : ℂ) * α ^ k) ⊆
      Set.range (fun m : ℕ => 2 * m) := fun k hk => by
    by_contra hnot
    have hodd : ¬ Even k := by
      rintro ⟨m, hm⟩
      exact hnot ⟨m, by dsimp; omega⟩
    exact hk (by dsimp only; rw [hF_coeff k, ite_eq_right hodd]; simp)
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp,
    ← (Complex.hasSum_cos α).tsum_eq]
  refine tsum_congr fun m => ?_
  have hev : Even (2 * m) := ⟨m, by omega⟩
  rw [hF_coeff (2 * m), ite_eq_left hev, show (2 * m) / 2 = m by omega]
  push_cast
  ring

/-- The half-integer parameters must be excluded in the mixed corollary: at `lam = 1/2`,
`e^{i α} = K(α) + α K'(α) + i α K(α)`. -/
theorem o3_mixed_fails_at_half (α : ℂ) :
    Complex.exp (Complex.I * α) =
      kesselC (1 / 2) α + α * kesselDerivC (1 / 2) α + Complex.I * α * kesselC (1 / 2) α := by
  rw [mul_comm Complex.I α, Complex.exp_mul_I, ← kessel_half_cos α, ← o3_kessel_half_eq_sinc α]
  ring

end PiTower.Staging.W36F2MixedExpKesselFunAndO3

end
