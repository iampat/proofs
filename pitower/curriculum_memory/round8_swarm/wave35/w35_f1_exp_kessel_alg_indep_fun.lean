import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8RiccatiInfinityTranscendence
import PiTower.Verified.Round8SiegelKesselRationalParameter

/-
# Exponentials with a Bessel pair: functional algebraic independence

Staging module for Strike 7, leaf W35-F1.

Main result, `exp_kessel_algIndep_fun`. Let `K` be a power series solution of
`z K'' + c K' + z K = 0` with `K(0) ≠ 0`, `c` not an even integer, and let `b_1, …, b_k` be complex
numbers linearly independent over `ℚ`. Then the series `exp(b_1 z), …, exp(b_k z), K, K'` are
algebraically independent over `ℂ[z]`.

Proof. Put `u = K'/K`. Every polynomial in `K`, `K'` over `ℂ[z]` is the value at `T = u`, `Y = K`
of an element of `S = ℂ[z][T][Y]`, and `z d/dz` lifts to the map `SD` on `S` with `SD T` given by
the Riccati field and `SD Y = z T Y`. The evaluation is injective on `S` (the transcendence of `u`
and of `K` over `ℂ[z][u]`, as in `Round8SiegelKesselRationalParameter`).

A relation among the exponentials with coefficients in `ℂ[z][K, K']` is a vanishing sum
`∑ ev(F_i) e_i` with `e_i' = g_i e_i` and distinct `g_i`. By induction on the number of terms: if
the first coefficient `F_0` is not zero, applying `z d/dz` and eliminating the first term gives a
shorter sum whose coefficients are `F_0 (SD F_i + g_i z F_i) - (SD F_0 + g_0 z F_0) F_i`. These
vanish by induction, as identities in `S`. The coefficient of the top power of `Y` reads

  `B (ricc A + m z T A) = (ricc B + N z T B + (g_0 - g_i) z B) A`

for the leading coefficients `A`, `B` in `ℂ[z][T]`, and `riccField_wronskian_twist` gives
`g_0 = g_i`, so `F_i = 0`. The sum then has one term, which is excluded by injectivity.

`riccField_wronskian_twist` is proved at the two points at infinity `T = ± i + …`: the coefficient
of `w⁻¹` in the logarithmic derivative of a Laurent series in `w = 1/z` is zero, and here it is
`(m - N)(± i) - γ`. It generalises `riccField_wronskian_exponent_eq` (the case `γ = 0`).

Control, `o3_twist_holds_at_half`: at `c = 2` (where `z K = sin z` and
`exp(i z) = K (z T + 1 + i z)`) the twisted relation holds with `γ = i`.

The helper lemmas on `eulerW`, on the evaluation at infinity, and on `Xd`, `rho0`, `SD`, `evK`
are copies of the corresponding internal lemmas of `Round8RiccatiInfinityTranscendence` and
`Round8SiegelKesselRationalParameter`. `expMulPS` is replicated from the Strike 7 pins and is to
be merged with the copy of leaf W35-E1 at promotion.
-/

namespace PiTower.Staging.W35F1ExpKesselAlgIndepFun

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8RiccatiInfinityTranscendence
open PiTower.Round8SiegelKesselRationalParameter (bessel_pair_algIndep)

/-- The series `exp(b X) = ∑ b^n X^n / fact(n)`. -/
def expMulPS {K : Type*} [Field K] (b : K) : K⟦X⟧ :=
  PowerSeries.mk fun n => b ^ n / (n.factorial : K)

section LaurentSide

open HahnSeries

@[simp] private theorem coeff_eulerW (a : LaurentW) (n : ℤ) : (eulerW a).coeff n = (n : ℂ) * a.coeff n := rfl

private theorem eulerW_add (a b : LaurentW) : eulerW (a + b) = eulerW a + eulerW b := by
  ext n; simp [mul_add]

private theorem support_eulerW_subset (a : LaurentW) : (eulerW a).support ⊆ a.support := by
  intro k hk
  simp only [mem_support, coeff_eulerW] at hk ⊢
  exact right_ne_zero_of_mul hk

private theorem eulerW_mul (a b : LaurentW) : eulerW (a * b) = eulerW a * b + a * eulerW b := by
  ext n
  rw [coeff_add, coeff_eulerW, coeff_mul,
    coeff_mul_left' a.isPWO_support (support_eulerW_subset a),
    coeff_mul_right' b.isPWO_support (support_eulerW_subset b), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.mp hij
  rw [coeff_eulerW, coeff_eulerW, ← h]
  push_cast
  ring

private theorem eulerW_single (k : ℤ) (r : ℂ) : eulerW (single k r) = single k ((k : ℂ) * r) := by
  ext n
  rw [coeff_eulerW, coeff_single, coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private theorem eulerW_C (r : ℂ) : eulerW (HahnSeries.C r : LaurentW) = 0 := by
  rw [HahnSeries.C_apply, eulerW_single]
  simp

private theorem algebraMap_eq_C (r : ℂ) : algebraMap ℂ LaurentW r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem eulerW_pow (a : LaurentW) (k : ℕ) :
    eulerW (a ^ (k + 1)) = HahnSeries.C ((k : ℂ) + 1) * (a ^ k * eulerW a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : (HahnSeries.C (((k + 1 : ℕ) : ℂ) + 1) : LaurentW) = HahnSeries.C ((k : ℂ) + 1) + 1 := by
      push_cast
      rw [map_add, map_one]
    rw [pow_succ, eulerW_mul, ih, pow_succ, hC]
    ring

private theorem coeff_zAtInf_mul (a : LaurentW) (n : ℤ) : (zAtInf * a).coeff n = a.coeff (n + 1) := by
  rw [zAtInf, coeff_single_mul, one_mul, sub_neg_eq_add]

/-- Order lemma: if `a ≠ 0` and `eulerW a = κ * a` then `κ` has no negative-index coefficients and
its constant coefficient is the order of `a`. -/
private theorem eulerW_eigen_coeff {a κ : LaurentW} (ha : a ≠ 0) (h : eulerW a = κ * a) :
    (∀ n : ℤ, n < 0 → κ.coeff n = 0) ∧ κ.coeff 0 = (a.order : ℂ) := by
  have hap : a.coeff a.order ≠ 0 := by
    rw [← leadingCoeff_eq]; exact leadingCoeff_ne_zero.mpr ha
  by_cases hκ : κ = 0
  · subst hκ
    refine ⟨fun n _ => by simp, ?_⟩
    rw [zero_mul] at h
    have h1 := congrArg (fun x : LaurentW => x.coeff a.order) h
    simp only [coeff_eulerW, coeff_zero] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · simp [h2]
    · exact absurd h2 hap
  · have hκq : κ.coeff κ.order ≠ 0 := by
      rw [← leadingCoeff_eq]; exact leadingCoeff_ne_zero.mpr hκ
    have hlead : (κ * a).coeff (κ.order + a.order) = κ.coeff κ.order * a.coeff a.order := by
      rw [coeff_mul_order_add_order, leadingCoeff_eq, leadingCoeff_eq]
    have hθ : (eulerW a).coeff (κ.order + a.order) = κ.coeff κ.order * a.coeff a.order := by
      rw [h, hlead]
    have hq0 : 0 ≤ κ.order := by
      by_contra hneg
      push Not at hneg
      rw [coeff_eulerW, coeff_eq_zero_of_lt_order (by linarith), mul_zero] at hθ
      exact (mul_ne_zero hκq hap) hθ.symm
    refine ⟨fun n hn => coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hq0), ?_⟩
    rcases eq_or_lt_of_le hq0 with hq | hq
    · rw [← hq, zero_add, coeff_eulerW] at hθ
      have : ((a.order : ℂ) - κ.coeff 0) * a.coeff a.order = 0 := by
        linear_combination hθ
      rcases mul_eq_zero.mp this with h2 | h2
      · linear_combination -h2
      · exact absurd h2 hap
    · have hκ0 : κ.coeff 0 = 0 := coeff_eq_zero_of_lt_order hq
      have hprod : (κ * a).coeff a.order = 0 := by
        apply coeff_eq_zero_of_lt_order
        rw [order_mul hκ ha]
        linarith
      have h1 := congrArg (fun x : LaurentW => x.coeff a.order) h
      simp only [coeff_eulerW, hprod] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · rw [hκ0, h2]
      · exact absurd h2 hap

/-- Polynomials in `z` evaluated at `zAtInf = w⁻¹`. -/
private def pz (p : Polynomial ℂ) : LaurentW := Polynomial.aeval zAtInf p

private theorem pz_monomial (k : ℕ) (r : ℂ) : pz (Polynomial.monomial k r) = single (-(k : ℤ)) r := by
  rw [pz, Polynomial.aeval_monomial, zAtInf, single_pow, one_pow, algebraMap_eq_C,
    HahnSeries.C_apply, single_mul_single]
  simp

private theorem pz_mul (p q : Polynomial ℂ) : pz (p * q) = pz p * pz q := by rw [pz, map_mul]; rfl

private theorem pz_add (p q : Polynomial ℂ) : pz (p + q) = pz p + pz q := by rw [pz, map_add]; rfl

private theorem pz_X : pz Polynomial.X = zAtInf := by rw [pz, Polynomial.aeval_X]

private theorem pz_C (r : ℂ) : pz (Polynomial.C r) = HahnSeries.C r := by
  rw [pz, Polynomial.aeval_C, algebraMap_eq_C]

private theorem eulerW_pz (p : Polynomial ℂ) :
    eulerW (pz p) = -pz (Polynomial.X * Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [pz_add, eulerW_add, hp, hq, Polynomial.derivative_add, mul_add, pz_add, neg_add]
  | monomial j r =>
    rw [pz_monomial, eulerW_single, Polynomial.derivative_monomial]
    rcases j with _ | j
    · simp [pz]
    · have : (Polynomial.X : Polynomial ℂ) * Polynomial.monomial (j + 1 - 1) (r * ((j + 1 : ℕ) : ℂ))
          = Polynomial.monomial (j + 1) (r * ((j + 1 : ℕ) : ℂ)) := by
        rw [Nat.add_sub_cancel, Polynomial.X_mul_monomial]
      rw [this, pz_monomial]
      ext n
      simp only [coeff_single, coeff_neg]
      split_ifs with h
      · push_cast; ring
      · simp

end LaurentSide

section RiccatiSide

open Polynomial

private theorem evalRiccInf_C (V : LaurentW) (a : Polynomial ℂ) : evalRiccInf V (C a) = pz a := by
  simp [evalRiccInf, pz]

private theorem evalRiccInf_X (V : LaurentW) : evalRiccInf V X = V := by
  simp [evalRiccInf]

private theorem evalRiccInf_monomial (V : LaurentW) (k : ℕ) (a : Polynomial ℂ) : evalRiccInf V (monomial k a) = pz a * V ^ k := by
  simp [evalRiccInf, pz]

/-- Chain rule: `eulerW` of an evaluation at a Riccati point is minus the evaluation of `riccField`. -/
private theorem eulerW_evalRiccInf (c : ℂ) {V : LaurentW} (hV : IsRiccInf c V) (f : RiccPoly) :
    eulerW (evalRiccInf V f) = -evalRiccInf V (riccField c f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eulerW_add, hp, hq, riccField_add, map_add, neg_add]
  | monomial k a =>
    have hXa : pz (X * derivative a) = zAtInf * pz (derivative a) := by rw [pz_mul, pz_X]
    rcases k with _ | k
    · have h0 : derivative (monomial 0 a : RiccPoly) = 0 := by
        rw [derivative_monomial]; simp
      rw [riccField_monomial, h0, mul_zero, sub_zero, map_mul, evalRiccInf_C, evalRiccInf_monomial, evalRiccInf_monomial,
        pow_zero, mul_one, mul_one, eulerW_pz, hXa, pz_X]
    · obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (k : ℂ) + 1 := ⟨_, rfl⟩
      have h1 : derivative (monomial (k + 1) a : RiccPoly) = monomial k (a * C r) := by
        rw [derivative_monomial, Nat.add_sub_cancel, hr]
        congr 1
        push_cast
        simp
      rw [riccField_monomial, h1]
      simp only [map_sub, map_mul, map_add, evalRiccInf_C, evalRiccInf_X, evalRiccInf_monomial, pz_mul, pz_X, pz_C]
      rw [eulerW_mul, eulerW_pz, hXa, eulerW_pow, hV, ← hr]
      ring

private theorem coeff_C_mul' (r : ℂ) (a : LaurentW) (n : ℤ) : (HahnSeries.C r * a).coeff n = r * a.coeff n := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

/- ### The twisted relation at the points at infinity -/

private theorem twist_coeff (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) (ε : ℂ) (hε : ε ^ 2 = -1)
    {A B : RiccPoly} (hA : A ≠ 0) (hB : B ≠ 0) (m N : ℕ) (γ : ℂ)
    (h : B * (riccField c A + C (C (m : ℂ)) * (C X * X) * A) =
      (riccField c B + C (C (N : ℂ)) * (C X * X) * B + C (C γ * X) * B) * A) :
    ((m : ℂ) - (N : ℂ)) * ε - γ = 0 := by
  obtain ⟨hU, hne⟩ := riccati_infinity_transcendental c hc ε hε
  set U : LaurentW := riccInf c ε
  set α : LaurentW := evalRiccInf U A with hα
  set β : LaurentW := evalRiccInf U B with hβ
  have hα0 : α ≠ 0 := hne A hA
  have hβ0 : β ≠ 0 := hne B hB
  have H : β * (-eulerW α + HahnSeries.C (m : ℂ) * (zAtInf * U) * α) =
      (-eulerW β + HahnSeries.C (N : ℂ) * (zAtInf * U) * β + HahnSeries.C γ * zAtInf * β) * α := by
    have h2 := congrArg (evalRiccInf U) h
    simp only [map_mul, map_add, evalRiccInf_C, evalRiccInf_X, pz_C, pz_X] at h2
    rw [hα, hβ, eulerW_evalRiccInf c hU.ricc A, eulerW_evalRiccInf c hU.ricc B]
    linear_combination h2
  have hβi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have keyβ : eulerW β = (eulerW β * β⁻¹) * β := by
    linear_combination (-eulerW β) * hβi
  have keyα : eulerW α = (eulerW β * β⁻¹ +
      (HahnSeries.C (m : ℂ) - HahnSeries.C (N : ℂ)) * (zAtInf * U) - HahnSeries.C γ * zAtInf) * α := by
    linear_combination (-β⁻¹) * H -
      (eulerW α - (HahnSeries.C (m : ℂ) - HahnSeries.C (N : ℂ)) * (zAtInf * U) * α
        + HahnSeries.C γ * zAtInf * α) * hβi
  obtain ⟨hnegβ, -⟩ := eulerW_eigen_coeff hβ0 keyβ
  obtain ⟨hnegα, -⟩ := eulerW_eigen_coeff hα0 keyα
  have h3 := hnegα (-1) (by norm_num)
  have hCC : (HahnSeries.C (m : ℂ) - HahnSeries.C (N : ℂ) : LaurentW) =
      HahnSeries.C ((m : ℂ) - (N : ℂ)) := (map_sub _ _ _).symm
  have hzc : (zAtInf : LaurentW).coeff (-1) = 1 := by
    rw [zAtInf, HahnSeries.coeff_single_same]
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, hnegβ (-1) (by norm_num), zero_add, hCC,
    coeff_C_mul', coeff_zAtInf_mul, coeff_C_mul', hzc] at h3
  have hz : U.coeff (-1 + 1) = ε := by
    rw [show (-1 + 1 : ℤ) = 0 by norm_num]; exact hU.zero
  rw [hz] at h3
  linear_combination h3

/-- **Twisted Wronskian exponent.** If `c` is not an even integer and nonzero `A`, `B` in
`ℂ[z][T]` satisfy `B (ricc A + m z T A) = (ricc B + N z T B + γ z B) A`, then `γ = 0` and
`m = N`. This is the relation between the leading coefficients in `Y` of two elements of
`ℂ[z][T][Y]` whose quotient has logarithmic derivative `γ`; so no nonzero element of
`ℂ(z)(K, K')` has logarithmic derivative `γ ≠ 0` (see `exp_kessel_algIndep_fun`). -/
theorem riccField_wronskian_twist (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) {A B : RiccPoly}
    (hA : A ≠ 0) (hB : B ≠ 0) (m N : ℕ) (γ : ℂ)
    (h : B * (riccField c A + C (C (m : ℂ)) * (C X * X) * A) =
      (riccField c B + C (C (N : ℂ)) * (C X * X) * B + C (C γ * X) * B) * A) :
    γ = 0 ∧ m = N := by
  have e1 := twist_coeff c hc Complex.I Complex.I_sq hA hB m N γ h
  have e2 := twist_coeff c hc (-Complex.I) (by rw [neg_sq]; exact Complex.I_sq) hA hB m N γ h
  have hmN : ((m : ℂ) - (N : ℂ)) * Complex.I = 0 := by linear_combination (e1 - e2) / 2
  have hmN' : (m : ℂ) = (N : ℂ) := by
    rcases mul_eq_zero.mp hmN with h4 | h4
    · linear_combination h4
    · exact absurd h4 Complex.I_ne_zero
  refine ⟨?_, by exact_mod_cast hmN'⟩
  rw [hmN'] at e1
  linear_combination -e1

/-- O3 control (true negative at `c = 2`, i.e. `lam = 1/2`, where `z K = sin z` and
`e^{i z} = K (z T + 1 + i z)`): with `A = z T + 1 + i z`, `B = 1`, `m = 1`, `N = 0` the twisted
relation holds with `γ = i ≠ 0`. So the hypothesis that `c` is not an even integer cannot be
dropped. -/
theorem o3_twist_holds_at_half :
    ∃ A B : RiccPoly, A ≠ 0 ∧ B ≠ 0 ∧ ∃ γ : ℂ, γ ≠ 0 ∧
      B * (riccField 2 A + C (C ((1 : ℕ) : ℂ)) * (C X * X) * A) =
        (riccField 2 B + C (C ((0 : ℕ) : ℂ)) * (C X * X) * B + C (C γ * X) * B) * A := by
  refine ⟨C X * X + C (1 + C Complex.I * X), 1, ?_, one_ne_zero, Complex.I, Complex.I_ne_zero, ?_⟩
  · intro h
    have h1 : (C X * X + C (1 + C Complex.I * X) : RiccPoly).coeff 1 = X := by
      rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
    rw [h, coeff_zero] at h1
    exact X_ne_zero h1.symm
  · have hr : riccField 2 (C X * X + C (1 + C Complex.I * X) : RiccPoly) =
        C X * X + C (C Complex.I * X) -
          (C X * (X * X) + C (C 2) * X + C X) * C X := by
      rw [riccField_add]
      have h1 : (C X * X : RiccPoly) = monomial 1 (X : Polynomial ℂ) := by
        rw [← C_mul_X_eq_monomial]
      have h2 : (C (1 + C Complex.I * X) : RiccPoly) = monomial 0 (1 + C Complex.I * X) := by
        rw [monomial_zero_left]
      rw [h1, h2, riccField_monomial, riccField_monomial]
      simp
      ring
    have h1 : riccField 2 (1 : RiccPoly) = 0 := by
      have h2 : (1 : RiccPoly) = monomial 0 (1 : Polynomial ℂ) := by
        rw [monomial_zero_left, map_one]
      rw [h2, riccField_monomial]
      simp
    have h22 : (C (C (2 : ℂ)) : RiccPoly) = 2 := by
      rw [show (C (2 : ℂ) : Polynomial ℂ) = 2 from map_ofNat C 2]
      exact map_ofNat C 2
    rw [hr, h1, h22]
    simp only [Nat.cast_one, Nat.cast_zero, map_one, map_zero, map_add, map_mul]
    have hI : (C (C Complex.I) : RiccPoly) * C (C Complex.I) = -1 := by
      rw [← map_mul, ← map_mul, Complex.I_mul_I]
      simp
    linear_combination (-(C X * C X) : RiccPoly) * hI

end RiccatiSide

section ZeroSide

open Polynomial

/-- Coefficientwise extensionality for polynomials. -/
private theorem poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.coeff_inj.mp (Finsupp.ext h)

/-- `z d/dz` on power series in `z`. -/
private def Xd (a : PowerSeries ℂ) : PowerSeries ℂ := PowerSeries.X * PowerSeries.derivative a

private theorem Xd_zero : Xd 0 = 0 := by simp [Xd]

private theorem Xd_one : Xd 1 = 0 := by simp [Xd]

private theorem Xd_add (a b : PowerSeries ℂ) : Xd (a + b) = Xd a + Xd b := by
  simp only [Xd, map_add]; ring

private theorem Xd_mul (a b : PowerSeries ℂ) : Xd (a * b) = Xd a * b + a * Xd b := by
  simp only [Xd, Derivation.leibniz, smul_eq_mul]; ring

private theorem Xd_pow_succ (a : PowerSeries ℂ) (k : ℕ) :
    Xd (a ^ (k + 1)) = PowerSeries.C ((k : ℂ) + 1) * (a ^ k * Xd a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : (PowerSeries.C (((k + 1 : ℕ) : ℂ) + 1) : PowerSeries ℂ) =
        PowerSeries.C ((k : ℂ) + 1) + 1 := by
      push_cast
      rw [map_add, map_one]
    rw [pow_succ, Xd_mul, ih, pow_succ, hC]
    ring

private theorem Xd_coe (p : Polynomial ℂ) :
    Xd (p : PowerSeries ℂ) = ((X * derivative p : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [Xd, PowerSeries.derivative_coe, Polynomial.coe_mul, Polynomial.coe_X]

/-- A Riccati point at zero: `z u' = -(z u^2 + c u + z)`. -/
private def IsRicc0 (c : ℂ) (u : PowerSeries ℂ) : Prop :=
  Xd u = -(PowerSeries.X * u ^ 2 + PowerSeries.C c * u + PowerSeries.X)

/-- Evaluation of `ℂ[z][T]` at `z`, `T = u` in `ℂ⟦z⟧`. -/
private def rho0 (u : PowerSeries ℂ) : RiccPoly →+* PowerSeries ℂ :=
  eval₂RingHom (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) u

private theorem rho0_C (u : PowerSeries ℂ) (a : Polynomial ℂ) : rho0 u (C a) = (a : PowerSeries ℂ) := by
  simp [rho0]

private theorem rho0_X (u : PowerSeries ℂ) : rho0 u X = u := by
  simp [rho0]

private theorem rho0_monomial (u : PowerSeries ℂ) (k : ℕ) (a : Polynomial ℂ) :
    rho0 u (monomial k a) = (a : PowerSeries ℂ) * u ^ k := by
  simp [rho0]

/-- Chain rule at zero. -/
private theorem Xd_rho0 (c : ℂ) {u : PowerSeries ℂ} (hu : IsRicc0 c u) (f : RiccPoly) :
    Xd (rho0 u f) = rho0 u (riccField c f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Xd_add, hp, hq, riccField_add, map_add]
  | monomial k a =>
    rcases k with _ | k
    · have h0 : derivative (monomial 0 a : RiccPoly) = 0 := by
        rw [derivative_monomial]; simp
      rw [riccField_monomial, h0, mul_zero, sub_zero, map_mul, rho0_C, rho0_monomial, rho0_monomial,
        pow_zero, mul_one, mul_one, Xd_coe, Polynomial.coe_mul]
    · obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (k : ℂ) + 1 := ⟨_, rfl⟩
      have h1 : derivative (monomial (k + 1) a : RiccPoly) = monomial k (a * C r) := by
        rw [derivative_monomial, Nat.add_sub_cancel, hr]
        congr 1
        push_cast
        simp
      rw [riccField_monomial, h1]
      simp only [map_sub, map_mul, map_add, rho0_C, rho0_X, rho0_monomial, Polynomial.coe_mul,
        Polynomial.coe_X, Polynomial.coe_C]
      rw [Xd_mul, Xd_coe, Xd_pow_succ, ← hr, Polynomial.coe_mul, Polynomial.coe_X]
      rw [IsRicc0] at hu
      linear_combination ((a : PowerSeries ℂ) * PowerSeries.C r * u ^ k) * hu

/-- **`u = K'/K` is transcendental over `ℂ[z]`.** -/
private theorem rho0_ne_zero (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) {u : PowerSeries ℂ}
    (hu : IsRicc0 c u) :
    ∀ n : ℕ, ∀ f : RiccPoly, f ≠ 0 → f.natDegree ≤ n → rho0 u f ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hdeg
    have hne : f.coeff 0 ≠ 0 := by
      intro h; apply hf; rw [hfC, h, map_zero]
    rw [hfC, rho0_C]
    exact fun h => hne (Polynomial.coe_eq_zero_iff.mp h)
  | succ n IH =>
    intro f hf hdeg h0
    rcases Nat.lt_or_ge f.natDegree (n + 1) with hlt | hge
    · exact IH f hf (by omega) h0
    have hdeg' : f.natDegree = n + 1 := le_antisymm hdeg hge
    set N : ℕ := n + 1 with hN
    set S : RiccPoly := riccField c f + C (C (N : ℂ)) * (C X * X) * f with hS_def
    have hSdeg : S.natDegree ≤ N := natDegree_riccField_add_le c f N (le_of_eq hdeg')
    have hSrho : rho0 u S = 0 := by
      rw [hS_def, map_add, map_mul, h0, mul_zero, add_zero, ← Xd_rho0 c hu f, h0, Xd_zero]
    set R : RiccPoly := C (f.coeff N) * S - C (S.coeff N) * f with hR_def
    have hRdeg : R.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hR_def, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases Nat.lt_or_ge N k with hk' | hk'
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hSdeg hk'),
          coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)]
        simp
      · have : k = N := by omega
        subst this
        ring
    have hRrho : rho0 u R = 0 := by
      rw [hR_def, map_sub, map_mul, map_mul, hSrho, h0, mul_zero, mul_zero, sub_zero]
    have hR0 : R = 0 := by
      by_contra hR
      exact IH R hR hRdeg hRrho
    have hCS : C (f.coeff N) * S = C (S.coeff N) * f := sub_eq_zero.mp hR0
    have hfN : f.coeff N ≠ 0 := by
      rw [← hdeg', coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hf
    have hN0 := riccField_eigen_degree_eq_zero c hc hf hfN hCS
    exact Nat.succ_ne_zero n (hN.symm.trans hN0)

/-- `z d/dz` on polynomials in `Y` over `ℂ[z][T]`, along `Y' = T Y`. -/
private def SD (c : ℂ) (S : Polynomial RiccPoly) : Polynomial RiccPoly :=
  ∑ m ∈ S.support, monomial m (riccField c (S.coeff m) + C (C (m : ℂ)) * (C X * X) * S.coeff m)

private theorem coeff_SD (c : ℂ) (S : Polynomial RiccPoly) (m : ℕ) :
    (SD c S).coeff m = riccField c (S.coeff m) + C (C (m : ℂ)) * (C X * X) * S.coeff m := by
  rw [SD, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, riccField_zero, mul_zero, add_zero]

private theorem SD_add (c : ℂ) (S T : Polynomial RiccPoly) : SD c (S + T) = SD c S + SD c T := by
  refine poly_ext fun k => ?_
  rw [coeff_add, coeff_SD, coeff_SD, coeff_SD, coeff_add, riccField_add]
  ring

private theorem SD_monomial (c : ℂ) (m : ℕ) (A : RiccPoly) :
    SD c (monomial m A) = monomial m (riccField c A + C (C (m : ℂ)) * (C X * X) * A) := by
  refine poly_ext fun k => ?_
  rw [coeff_SD, coeff_monomial_apply, coeff_monomial_apply]
  split_ifs with h
  · rw [h]
  · rw [riccField_zero, mul_zero, add_zero]

/-- Evaluation of `ℂ[z][T][Y]` at `T = u`, `Y = K`. -/
private def evK (u K : PowerSeries ℂ) : Polynomial RiccPoly →+* PowerSeries ℂ :=
  eval₂RingHom (rho0 u) K

private theorem evK_C (u K : PowerSeries ℂ) (A : RiccPoly) : evK u K (C A) = rho0 u A := by
  simp [evK]

private theorem evK_monomial (u K : PowerSeries ℂ) (m : ℕ) (A : RiccPoly) :
    evK u K (monomial m A) = rho0 u A * K ^ m := by
  simp [evK]

private theorem evK_SD (c : ℂ) {u K : PowerSeries ℂ} (hu : IsRicc0 c u)
    (hK : PowerSeries.derivative K = u * K) (S : Polynomial RiccPoly) :
    evK u K (SD c S) = Xd (evK u K S) := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [SD_add, map_add, map_add, Xd_add, hp, hq]
  | monomial m A =>
    rw [SD_monomial, evK_monomial, evK_monomial, Xd_mul, Xd_rho0 c hu]
    rcases m with _ | m
    · simp [Xd_one]
    · have hXK : Xd K = PowerSeries.X * (u * K) := by rw [Xd, hK]
      have hcast : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
      rw [Xd_pow_succ, hXK, hcast]
      generalize (m : ℂ) + 1 = r
      simp only [map_add, map_mul, rho0_C, rho0_X, Polynomial.coe_X, Polynomial.coe_C]
      ring

/-- **`K` is transcendental over `ℂ[z][u]`.** -/
private theorem evK_ne_zero (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) {u K : PowerSeries ℂ}
    (hu : IsRicc0 c u) (hK : PowerSeries.derivative K = u * K) (hK0 : K ≠ 0) :
    ∀ n : ℕ, ∀ S : Polynomial RiccPoly, S ≠ 0 → S.natDegree ≤ n → evK u K S ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro S hS hdeg
    have hSC : S = C (S.coeff 0) := eq_C_of_natDegree_le_zero hdeg
    have hne : S.coeff 0 ≠ 0 := by
      intro h; apply hS; rw [hSC, h, map_zero]
    rw [hSC, evK_C]
    exact rho0_ne_zero c hc hu _ _ hne le_rfl
  | succ n IH =>
    intro S hS hdeg h0
    rcases Nat.lt_or_ge S.natDegree (n + 1) with hlt | hge
    · exact IH S hS (by omega) h0
    have hdeg' : S.natDegree = n + 1 := le_antisymm hdeg hge
    set N : ℕ := n + 1 with hN
    set T : Polynomial RiccPoly := SD c S with hT_def
    have hTdeg : T.natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hT_def, coeff_SD, coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < k), riccField_zero,
        mul_zero, add_zero]
    have hTev : evK u K T = 0 := by
      rw [hT_def, evK_SD c hu hK, h0, Xd_zero]
    set R : Polynomial RiccPoly := C (S.coeff N) * T - C (T.coeff N) * S with hR_def
    have hRdeg : R.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hR_def, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases Nat.lt_or_ge N k with hk' | hk'
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hTdeg hk'),
          coeff_eq_zero_of_natDegree_lt (by omega : S.natDegree < k)]
        simp
      · have : k = N := by omega
        subst this
        ring
    have hRev : evK u K R = 0 := by
      rw [hR_def, map_sub, map_mul, map_mul, hTev, h0, mul_zero, mul_zero, sub_zero]
    have hR0 : R = 0 := by
      by_contra hR
      exact IH R hR hRdeg hRev
    have hcoef : ∀ m : ℕ, S.coeff N * T.coeff m = T.coeff N * S.coeff m := by
      intro m
      have := congrArg (fun p : Polynomial RiccPoly => p.coeff m) hR0
      simp only [hR_def, coeff_sub, coeff_C_mul, coeff_zero] at this
      exact sub_eq_zero.mp this
    have hSN : S.coeff N ≠ 0 := by
      rw [← hdeg', coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hS
    have hex : ∃ m : ℕ, m < N ∧ S.coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      have hmono : S = monomial N (S.coeff N) := by
        refine poly_ext fun k => ?_
        rw [coeff_monomial_apply]
        split_ifs with hk
        · rw [hk]
        · rcases Nat.lt_or_ge k N with hk' | hk'
          · exact hall k hk'
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hmono, evK_monomial] at h0
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact rho0_ne_zero c hc hu _ _ hSN le_rfl h1
      · exact hK0 (pow_eq_zero_iff (Nat.succ_ne_zero n) |>.mp h1)
    obtain ⟨m, hmN, hSm⟩ := hex
    have hid := hcoef m
    rw [hT_def, coeff_SD, coeff_SD] at hid
    have := riccField_wronskian_exponent_eq c hc hSm hSN m N hid
    omega

/-- The logarithmic derivative of a power series solution of `z K'' + c K' + z K = 0` with
`K(0) ≠ 0` is a Riccati point at zero. -/
private theorem isRicc0_of_ode (c : ℂ) {K : PowerSeries ℂ} (hK0 : PowerSeries.constantCoeff K ≠ 0)
    (hode : PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative K) +
      PowerSeries.C c * PowerSeries.derivative K + PowerSeries.X * K = 0) :
    IsRicc0 c (PowerSeries.derivative K * K⁻¹) ∧
      PowerSeries.derivative K = (PowerSeries.derivative K * K⁻¹) * K := by
  set Ki : PowerSeries ℂ := K⁻¹
  have hinv : K * Ki = 1 := PowerSeries.mul_inv_cancel K hK0
  set a : PowerSeries ℂ := PowerSeries.derivative K with ha
  have hDi : PowerSeries.derivative Ki = -a * Ki ^ 2 := by
    have h1 := congrArg (fun x : PowerSeries ℂ => PowerSeries.derivative x) hinv
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h1' : K * PowerSeries.derivative Ki + Ki * a = 0 := by
      rw [← ha] at h1
      simpa using h1
    linear_combination Ki * h1' - (PowerSeries.derivative Ki) * hinv
  refine ⟨?_, ?_⟩
  · rw [IsRicc0, Xd]
    simp only [Derivation.leibniz, smul_eq_mul, hDi]
    linear_combination Ki * hode - PowerSeries.X * hinv
  · linear_combination (-a) * hinv

/-- The substitution `Y_0 ↦ Y`, `Y_1 ↦ T Y` from `ℂ[z][Y_0, Y_1]` to `ℂ[z][T][Y]`. -/
private def toNested : MvPolynomial (Fin 2) (Polynomial ℂ) →+* Polynomial RiccPoly :=
  MvPolynomial.eval₂Hom ((C : RiccPoly →+* Polynomial RiccPoly).comp (C : Polynomial ℂ →+* RiccPoly))
    (fun i : Fin 2 => if i = 0 then (X : Polynomial RiccPoly) else C (X : RiccPoly) * X)

private theorem evK_toNested (u K : PowerSeries ℂ) (P : MvPolynomial (Fin 2) (Polynomial ℂ)) :
    evK u K (toNested P) =
      MvPolynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
        (fun i : Fin 2 => if i = 0 then K else u * K) P := by
  have h : (evK u K).comp toNested =
      MvPolynomial.eval₂Hom (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
        (fun i : Fin 2 => if i = 0 then K else u * K) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [toNested, evK, rho0]
    · intro i
      fin_cases i <;> simp [toNested, evK, rho0]
  have h2 := congrArg (fun φ : MvPolynomial (Fin 2) (Polynomial ℂ) →+* PowerSeries ℂ => φ P) h
  simpa using h2

/- ### Elements of `ℂ[z][K, K']` as values of `evK` -/

private theorem exists_evK_eq (u K : PowerSeries ℂ) (hKu : PowerSeries.derivative K = u * K)
    (a : PowerSeries ℂ)
    (ha : a ∈ Algebra.adjoin (Polynomial ℂ)
      (Set.range fun i : Fin 2 => if i = 0 then K else PowerSeries.derivative K)) :
    ∃ F : Polynomial RiccPoly, evK u K F = a := by
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, hP⟩ := ha
  refine ⟨toNested P, ?_⟩
  rw [evK_toNested]
  have hRH : algebraMap (Polynomial ℂ) (PowerSeries ℂ) =
      Polynomial.coeToPowerSeries.ringHom (R := ℂ) := by
    refine RingHom.ext fun p => ?_
    rw [PowerSeries.algebraMap_apply']
    simp
  have hfun : (fun i : Fin 2 => if i = 0 then K else u * K) =
      fun i : Fin 2 => if i = 0 then K else PowerSeries.derivative K := by
    funext i
    split_ifs
    · rfl
    · exact hKu.symm
  rw [hfun, ← hRH, ← MvPolynomial.aeval_def]
  exact hP

/- ### The top coefficient in `Y` -/

private theorem natDegree_SD_le (c : ℂ) (S : Polynomial RiccPoly) :
    (SD c S).natDegree ≤ S.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_SD, coeff_eq_zero_of_natDegree_lt hk, riccField_zero, mul_zero, add_zero]

/-- Two nonzero elements of `ℂ[z][T][Y]` whose twisted Wronskian relation holds with constants
`g₀`, `g` have `g₀ = g`. -/
private theorem twisted_relation_imp_eq (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ))
    {F₀ F : Polynomial RiccPoly} (hF₀ : F₀ ≠ 0) (hF : F ≠ 0) (g₀ g : ℂ)
    (h : F₀ * (SD c F + C (C (C g * X)) * F) = (SD c F₀ + C (C (C g₀ * X)) * F₀) * F) :
    g₀ = g := by
  have hd1 : (SD c F + C (C (C g * X)) * F).natDegree ≤ F.natDegree :=
    (natDegree_add_le _ _).trans (max_le (natDegree_SD_le c F) (natDegree_C_mul_le _ _))
  have hd0 : (SD c F₀ + C (C (C g₀ * X)) * F₀).natDegree ≤ F₀.natDegree :=
    (natDegree_add_le _ _).trans (max_le (natDegree_SD_le c F₀) (natDegree_C_mul_le _ _))
  have h1 : (F₀ * (SD c F + C (C (C g * X)) * F)).coeff (F₀.natDegree + F.natDegree) =
      ((SD c F₀ + C (C (C g₀ * X)) * F₀) * F).coeff (F₀.natDegree + F.natDegree) := by rw [h]
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl hd1, coeff_mul_add_eq_of_natDegree_le hd0 le_rfl,
    coeff_add, coeff_add, coeff_SD, coeff_SD, coeff_C_mul, coeff_C_mul] at h1
  have hA : F.coeff F.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hF
  have hB : F₀.coeff F₀.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hF₀
  have hsplit : (C (C (g₀ - g) * X) : RiccPoly) = C (C g₀ * X) - C (C g * X) := by
    rw [map_sub, sub_mul, map_sub]
  have key := riccField_wronskian_twist c hc hA hB F.natDegree F₀.natDegree (g₀ - g) (by
    rw [hsplit]
    linear_combination h1)
  linear_combination key.1

/- ### Exponential sums with coefficients in the image of `evK` -/

/-- A vanishing sum `∑ evK(F_i) e_i`, where the `e_i` are nonzero and have pairwise different
constant logarithmic derivatives, has all `F_i = 0`. -/
private theorem exp_sum_eq_zero_imp (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) {u K : PowerSeries ℂ}
    (hu : IsRicc0 c u) (hK : PowerSeries.derivative K = u * K) (hK0 : K ≠ 0)
    {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (hg : Function.Injective g) (e : ι → PowerSeries ℂ)
    (he : ∀ i, PowerSeries.derivative (e i) = PowerSeries.C (g i) * e i) (he0 : ∀ i, e i ≠ 0)
    (s : Finset ι) :
    ∀ F : ι → Polynomial RiccPoly, ∑ i ∈ s, evK u K (F i) * e i = 0 → ∀ i ∈ s, F i = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro F _ i hi
    exact absurd hi (Finset.notMem_empty i)
  | insert i₀ t hi₀ IH =>
    intro F hsum
    by_cases h0 : F i₀ = 0
    · rw [Finset.sum_insert hi₀, h0, map_zero, zero_mul, zero_add] at hsum
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact h0
      · exact IH F hsum i hi'
    · exfalso
      obtain ⟨G, hG⟩ : ∃ G : ι → Polynomial RiccPoly, ∀ i, G i =
          F i₀ * (SD c (F i) + C (C (C (g i) * X)) * F i) -
            (SD c (F i₀) + C (C (C (g i₀) * X)) * F i₀) * F i := ⟨_, fun _ => rfl⟩
      have hevC : ∀ r : ℂ, evK u K (C (C (C r))) = PowerSeries.C r := by
        intro r
        rw [evK_C, rho0_C, Polynomial.coe_C]
      have hevX : evK u K (C (C X)) = PowerSeries.X := by
        rw [evK_C, rho0_C, Polynomial.coe_X]
      have hXd : ∀ i, Xd (evK u K (F i) * e i) =
          (Xd (evK u K (F i)) + PowerSeries.C (g i) * PowerSeries.X * evK u K (F i)) * e i := by
        intro i
        have hXe : Xd (e i) = PowerSeries.C (g i) * PowerSeries.X * e i := by
          rw [Xd, he i]
          ring
        rw [Xd_mul, hXe]
        ring
      have hsum' : ∑ i ∈ insert i₀ t,
          (Xd (evK u K (F i)) + PowerSeries.C (g i) * PowerSeries.X * evK u K (F i)) * e i = 0 := by
        calc ∑ i ∈ insert i₀ t,
              (Xd (evK u K (F i)) + PowerSeries.C (g i) * PowerSeries.X * evK u K (F i)) * e i
            = Xd (∑ i ∈ insert i₀ t, evK u K (F i) * e i) := by
              rw [Xd, map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [← hXd i, Xd]
          _ = 0 := by rw [hsum, Xd_zero]
      have hGsum : ∑ i ∈ insert i₀ t, evK u K (G i) * e i = 0 := by
        have h2 : ∀ i, evK u K (G i) * e i =
            evK u K (F i₀) *
              ((Xd (evK u K (F i)) + PowerSeries.C (g i) * PowerSeries.X * evK u K (F i)) * e i) -
            (Xd (evK u K (F i₀)) + PowerSeries.C (g i₀) * PowerSeries.X * evK u K (F i₀)) *
              (evK u K (F i) * e i) := by
          intro i
          rw [hG i]
          simp only [map_sub, map_mul, map_add, hevC, hevX, evK_SD c hu hK]
          ring
        rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hsum, hsum', mul_zero, mul_zero, sub_zero]
      have hG0 : G i₀ = 0 := by
        rw [hG i₀]
        ring
      rw [Finset.sum_insert hi₀, hG0, map_zero, zero_mul, zero_add] at hGsum
      have hGt := IH G hGsum
      have hFt : ∀ i ∈ t, F i = 0 := by
        intro i hi
        by_contra hFi
        have h3 := hGt i hi
        rw [hG i] at h3
        have h5 := twisted_relation_imp_eq c hc h0 hFi (g i₀) (g i) (sub_eq_zero.mp h3)
        have h6 : i₀ = i := hg h5
        exact hi₀ (h6 ▸ hi)
      rw [Finset.sum_insert hi₀,
        Finset.sum_eq_zero (fun i hi => by rw [hFt i hi, map_zero, zero_mul]), add_zero] at hsum
      rcases mul_eq_zero.mp hsum with h7 | h7
      · exact evK_ne_zero c hc hu hK hK0 _ (F i₀) h0 le_rfl h7
      · exact he0 i₀ h7

/- ### Exponential monomials -/

private theorem logDeriv_expMulPS (b : ℂ) :
    PowerSeries.derivative (expMulPS b) = PowerSeries.C b * expMulPS b := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, expMulPS, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, Nat.factorial_succ]
  have h1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  push_cast
  field_simp
  ring

private theorem expMulPS_ne_zero (b : ℂ) : expMulPS b ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 0) h
  simp [expMulPS] at h1

private theorem logDeriv_pow {e : PowerSeries ℂ} {g : ℂ}
    (h : PowerSeries.derivative e = PowerSeries.C g * e) (n : ℕ) :
    PowerSeries.derivative (e ^ n) = PowerSeries.C ((n : ℂ) * g) * e ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hC : (PowerSeries.C (((n + 1 : ℕ) : ℂ) * g) : PowerSeries ℂ) =
        PowerSeries.C ((n : ℂ) * g) + PowerSeries.C g := by
      rw [← map_add]
      congr 1
      push_cast
      ring
    rw [pow_succ, Derivation.leibniz, ih, h, hC]
    simp only [smul_eq_mul]
    ring

private theorem logDeriv_prod {k : ℕ} (b : Fin k → ℂ) (n : Fin k → ℕ) (s : Finset (Fin k)) :
    PowerSeries.derivative (∏ j ∈ s, expMulPS (b j) ^ n j) =
      PowerSeries.C (∑ j ∈ s, (n j : ℂ) * b j) * ∏ j ∈ s, expMulPS (b j) ^ n j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih,
      logDeriv_pow (logDeriv_expMulPS (b a)), map_add]
    simp only [smul_eq_mul]
    ring

private theorem exponent_injective {k : ℕ} (b : Fin k → ℂ) (hb : LinearIndependent ℚ b) :
    Function.Injective fun n : Fin k →₀ ℕ => ∑ j, (n j : ℂ) * b j := by
  intro n n' h
  have h' : ∑ j, (n j : ℂ) * b j = ∑ j, (n' j : ℂ) * b j := h
  have h1 : ∑ j, ((n j : ℚ) - (n' j : ℚ)) • b j = 0 := by
    have hterm : ∀ j, ((n j : ℚ) - (n' j : ℚ)) • b j = (n j : ℂ) * b j - (n' j : ℂ) * b j := by
      intro j
      rw [Rat.smul_def]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, h', sub_self]
  have h2 := Fintype.linearIndependent_iff.mp hb _ h1
  ext j
  have h3 : (n j : ℚ) = (n' j : ℚ) := sub_eq_zero.mp (h2 j)
  exact_mod_cast h3

/- ### The theorem -/

/-- For a power series solution `Kf` of `z K'' + c K' + z K = 0` with `Kf(0) ≠ 0`, `c` not an even
integer, and `ℚ`-linearly independent `b_1, …, b_k`, the series `exp(b_j z)`, `Kf`, `Kf'` are
algebraically independent over `ℂ[z]`. -/
theorem exp_kessel_algIndep_fun {k : ℕ} (c : ℂ) (hc : ∀ n : ℤ, c ≠ 2 * (n : ℂ))
    {Kf : PowerSeries ℂ} (hK0 : PowerSeries.constantCoeff Kf ≠ 0)
    (hode : PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative Kf) +
      PowerSeries.C c * PowerSeries.derivative Kf + PowerSeries.X * Kf = 0)
    (b : Fin k → ℂ) (hb : LinearIndependent ℚ b) :
    AlgebraicIndependent (Polynomial ℂ)
      (Sum.elim (fun j : Fin k => expMulPS (b j))
        (fun i : Fin 2 => if i = 0 then Kf else PowerSeries.derivative Kf)) := by
  classical
  obtain ⟨hu, hKu⟩ := isRicc0_of_ode c hK0 hode
  have hK : Kf ≠ 0 := by
    intro h
    rw [h] at hK0
    simp at hK0
  refine (bessel_pair_algIndep c hc hK0 hode).sumElim ?_
  rw [algebraicIndependent_iff]
  intro Q hQ
  have hlift : ∀ a : Algebra.adjoin (Polynomial ℂ)
      (Set.range fun i : Fin 2 => if i = 0 then Kf else PowerSeries.derivative Kf),
      ∃ F : Polynomial RiccPoly,
        evK (PowerSeries.derivative Kf * Kf⁻¹) Kf F = (a : PowerSeries ℂ) :=
    fun a => exists_evK_eq _ Kf hKu a a.2
  choose F hF using hlift
  have hsum : ∑ n ∈ Q.support, evK (PowerSeries.derivative Kf * Kf⁻¹) Kf (F (Q.coeff n)) *
      ∏ j, expMulPS (b j) ^ n j = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hQ
    rw [← hQ]
    exact Finset.sum_congr rfl fun n _ => by rw [hF]; rfl
  have hall := exp_sum_eq_zero_imp c hc hu hKu hK
    (fun n : Fin k →₀ ℕ => ∑ j, (n j : ℂ) * b j) (exponent_injective b hb)
    (fun n => ∏ j, expMulPS (b j) ^ n j) (fun n => logDeriv_prod b n Finset.univ)
    (fun n => Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (expMulPS_ne_zero (b j)))
    Q.support (fun n => F (Q.coeff n)) hsum
  by_contra hQ0
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp hQ0
  have h1 := hall n (MvPolynomial.mem_support_iff.mpr hn)
  apply hn
  apply Subtype.ext
  rw [← hF, h1, map_zero]
  rfl

end ZeroSide

end

end PiTower.Staging.W35F1ExpKesselAlgIndepFun
