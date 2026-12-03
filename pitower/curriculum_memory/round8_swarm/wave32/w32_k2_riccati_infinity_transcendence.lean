import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
# Transcendence of the formal Riccati solutions at infinity

Setting. `c : ℂ`, and the Riccati equation `z (u' + u^2) + c u + z = 0` of the Bessel-type
equation `z y'' + c y' + z y = 0` (`u = y'/y`; `c = 2 lam + 1` for Siegel's `K_lam`).

* `LaurentW`, `eulerW`, `zAtInf`: Laurent series in `w = 1 / z`, the Euler operator `w d/dw`,
  and the image `w⁻¹` of `z`.
* `riccField c`: the Riccati vector field `z ∂_z - (z T^2 + c T + z) ∂_T` on `ℂ[z][T]`.
* `RiccPt c ε V`: `V` is a formal Riccati solution at infinity with constant term `ε`.
  `riccInf c ε` is that solution (built from Hankel's formal series), for `ε^2 = -1`.
* `ricc_inf_ne_zero`, `riccati_infinity_transcendental`: if `c` is not an even integer, no nonzero
  polynomial in `ℂ[z][T]` vanishes at a Riccati point at infinity.
* `riccField_eigen_degree_eq_zero`, `riccField_wronskian_exponent_eq`: the two consequences, stated
  purely in `ℂ[z][T]`, that are used on the side at `z = 0`.
* `o3_riccati_infinity_rational_at_half`: at `c = 2` the solution at infinity is `ε - 1/z`, so the
  hypothesis on `c` cannot be dropped.

Proof of the main lemma. A vanishing polynomial `g` of minimal `T`-degree `N` can be taken
primitive, and is then an eigenvector of `riccField` with eigenvalue `ν(z) - N z T`. The order
statement for `eulerW` at `w = 0`, applied at both points at infinity, forces `N ≤ 2`. For `N = 2`
the `T`-derivative of `g` evaluates to a monomial, which gives a vanishing polynomial of degree
one. For `N = 1` the leading and trailing coefficients of the linear system force `c` to be an
even integer.
-/

namespace PiTower.Staging.W32K2RiccatiInfinityTranscendence

noncomputable section

section LaurentSide

open HahnSeries

/-- Formal Laurent series in `w = 1 / z` over `ℂ`. -/
abbrev LaurentW : Type := HahnSeries ℤ ℂ

/-- Euler operator `w d/dw`: multiplies the coefficient of `w ^ n` by `n`. -/
def eulerW (a : LaurentW) : LaurentW :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => (n : ℂ) * a.coeff n) (by
    refine ⟨a.order, fun x h => ?_⟩
    by_contra hlt
    push Not at hlt
    apply h
    change (x : ℂ) * a.coeff x = 0
    rw [coeff_eq_zero_of_lt_order hlt, mul_zero])

@[simp] private theorem coeff_eulerW (a : LaurentW) (n : ℤ) : (eulerW a).coeff n = (n : ℂ) * a.coeff n := rfl

private theorem eulerW_zero : eulerW 0 = 0 := by
  ext n; simp

private theorem eulerW_add (a b : LaurentW) : eulerW (a + b) = eulerW a + eulerW b := by
  ext n; simp [mul_add]

private theorem eulerW_neg (a : LaurentW) : eulerW (-a) = -eulerW a := by
  ext n; simp

private theorem eulerW_sub (a b : LaurentW) : eulerW (a - b) = eulerW a - eulerW b := by
  ext n; simp [mul_sub]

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

private theorem eulerW_one : eulerW (1 : LaurentW) = 0 := by
  have := eulerW_C 1
  rwa [map_one] at this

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

/-- The image of `z`: `zAtInf = w⁻¹`. -/
def zAtInf : LaurentW := single (-1 : ℤ) (1 : ℂ)

private theorem eulerW_zAtInf : eulerW zAtInf = -zAtInf := by
  rw [zAtInf, eulerW_single]
  ext n
  simp [coeff_single]

private theorem zAtInf_mul_single_one : zAtInf * single (1 : ℤ) (1 : ℂ) = 1 := by
  rw [zAtInf, single_mul_single]
  simp

private theorem coeff_zAtInf_mul (a : LaurentW) (n : ℤ) : (zAtInf * a).coeff n = a.coeff (n + 1) := by
  rw [zAtInf, coeff_single_mul, one_mul, sub_neg_eq_add]

private theorem zAtInf_ne_zero : zAtInf ≠ 0 := by
  intro h
  have := congrArg (fun x : LaurentW => x.coeff (-1)) h
  simp [zAtInf] at this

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

/-- If `eulerW a = r * a` for a constant `r`, then `a` is a monomial. -/
private theorem eq_single_of_eulerW_eq_const_mul {a : LaurentW} (ha : a ≠ 0) {r : ℂ}
    (h : eulerW a = HahnSeries.C r * a) : a = single a.order (a.coeff a.order) := by
  have hr : r = (a.order : ℂ) := by
    have := (eulerW_eigen_coeff ha h).2
    simpa using this
  ext n
  have h1 := congrArg (fun x : LaurentW => x.coeff n) h
  simp only [coeff_eulerW, HahnSeries.C_apply, coeff_single_zero_mul] at h1
  rw [coeff_single]
  split_ifs with hn
  · rw [hn]
  · have h2 : ((n : ℂ) - r) * a.coeff n = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      apply hn
      have : (n : ℂ) = (a.order : ℂ) := by rw [← hr]; linear_combination h3
      exact_mod_cast this
    · exact h3

/-- Polynomials in `z` evaluated at `zAtInf = w⁻¹`. -/
private def pz (p : Polynomial ℂ) : LaurentW := Polynomial.aeval zAtInf p

private theorem pz_monomial (k : ℕ) (r : ℂ) : pz (Polynomial.monomial k r) = single (-(k : ℤ)) r := by
  rw [pz, Polynomial.aeval_monomial, zAtInf, single_pow, one_pow, algebraMap_eq_C,
    HahnSeries.C_apply, single_mul_single]
  simp

private theorem coeff_pz_neg (p : Polynomial ℂ) (k : ℕ) : (pz p).coeff (-(k : ℤ)) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [pz, map_add, coeff_add, Polynomial.coeff_add, ← hp, ← hq]; rfl
  | monomial j r =>
    rw [pz_monomial, coeff_single, Polynomial.coeff_monomial]
    by_cases h : j = k
    · subst h; simp
    · have : (-(k : ℤ)) ≠ -(j : ℤ) := by omega
      simp [h, this]

private theorem coeff_pz_pos (p : Polynomial ℂ) {n : ℤ} (hn : 0 < n) : (pz p).coeff n = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [pz, map_add, coeff_add]; rw [pz] at hp hq; rw [hp, hq, add_zero]
  | monomial j r =>
    rw [pz_monomial, coeff_single]
    have : n ≠ -(j : ℤ) := by omega
    simp [this]

private theorem pz_injective : Function.Injective pz := by
  intro p q h
  ext k
  rw [← coeff_pz_neg, ← coeff_pz_neg, h]

private theorem pz_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) : pz p ≠ 0 := by
  intro h
  apply hp
  apply pz_injective
  rw [h, pz, map_zero]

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

section RiccatiFieldSide

open Polynomial

/-- `ℂ[z][T]`: inner variable `z = C X`, outer variable `T = X`. -/
abbrev RiccPoly : Type := Polynomial (Polynomial ℂ)

/-- Coefficientwise extensionality for polynomials. -/
private theorem poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.coeff_inj.mp (Finsupp.ext h)

/-- Coefficientwise `d/dz`. -/
private def dz (f : RiccPoly) : RiccPoly :=
  ∑ k ∈ f.support, monomial k (derivative (f.coeff k))

@[simp] private theorem coeff_dz (f : RiccPoly) (k : ℕ) : (dz f).coeff k = derivative (f.coeff k) := by
  rw [dz, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem dz_add (f g : RiccPoly) : dz (f + g) = dz f + dz g := by
  refine poly_ext fun k => ?_
  simp

private theorem dz_monomial (k : ℕ) (a : Polynomial ℂ) : dz (monomial k a) = monomial k (derivative a) := by
  refine poly_ext fun j => ?_
  rw [coeff_dz, coeff_monomial_apply, coeff_monomial_apply]
  split_ifs <;> simp

private theorem derivative_dz (f : RiccPoly) : derivative (dz f) = dz (derivative f) := by
  refine poly_ext fun k => ?_
  rw [coeff_derivative, coeff_dz, coeff_dz, coeff_derivative, derivative_mul]
  have : derivative ((k : Polynomial ℂ) + 1) = 0 := by
    rw [derivative_add, derivative_natCast, derivative_one, add_zero]
  rw [this, mul_zero, add_zero]

/-- The Riccati vector field `z ∂_z - (z T^2 + c T + z) ∂_T` on `ℂ[z][T]`. -/
def riccField (c : ℂ) (f : RiccPoly) : RiccPoly :=
  C X * dz f - (C X * (X * X) + C (C c) * X + C X) * derivative f

/-- The Riccati field is additive. -/
theorem riccField_add (c : ℂ) (f g : RiccPoly) : riccField c (f + g) = riccField c f + riccField c g := by
  simp only [riccField, dz_add, derivative_add]; ring

/-- The Riccati field vanishes at zero. -/
theorem riccField_zero (c : ℂ) : riccField c 0 = 0 := by
  simp [riccField, dz]

/-- The Riccati field on a monomial `a(z) T^k`. -/
theorem riccField_monomial (c : ℂ) (k : ℕ) (a : Polynomial ℂ) :
    riccField c (monomial k a) =
      C X * monomial k (derivative a) -
        (C X * (X * X) + C (C c) * X + C X) * derivative (monomial k a) := by
  rw [riccField, dz_monomial]

private theorem coeff_riccField_zero (c : ℂ) (f : RiccPoly) :
    (riccField c f).coeff 0 = X * derivative (f.coeff 0) - X * f.coeff 1 := by
  have h : (C X * (X * X) + C (C c) * X + C X) * derivative f =
      X * (C X * X * derivative f) + X * (C (C c) * derivative f) + C X * derivative f := by ring
  rw [riccField, coeff_sub, coeff_C_mul, coeff_dz, h, coeff_add, coeff_add, coeff_X_mul_zero,
    coeff_X_mul_zero, coeff_C_mul, coeff_derivative]
  simp

private theorem coeff_riccField_succ (c : ℂ) (f : RiccPoly) (k : ℕ) :
    (riccField c f).coeff (k + 1) = X * derivative (f.coeff (k + 1)) -
      ((k : Polynomial ℂ) * (X * f.coeff k) + C c * (((k : Polynomial ℂ) + 1) * f.coeff (k + 1)) +
        ((k : Polynomial ℂ) + 2) * (X * f.coeff (k + 2))) := by
  have h : (C X * (X * X) + C (C c) * X + C X) * derivative f =
      X * (X * (C X * derivative f)) + X * (C (C c) * derivative f) + C X * derivative f := by ring
  rw [riccField, coeff_sub, coeff_C_mul, coeff_dz, h, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul,
    coeff_C_mul, coeff_C_mul, coeff_derivative, coeff_derivative]
  rcases k with _ | k
  · rw [coeff_X_mul_zero]
    push_cast
    ring
  · rw [coeff_X_mul, coeff_C_mul, coeff_derivative]
    push_cast
    ring

/-- Evaluation of `ℂ[z][T]` at `z = zAtInf`, `T = V`. -/
def evalRiccInf (V : LaurentW) : RiccPoly →+* LaurentW :=
  eval₂RingHom ((aeval zAtInf : Polynomial ℂ →ₐ[ℂ] LaurentW) : Polynomial ℂ →+* LaurentW) V

private theorem evalRiccInf_C (V : LaurentW) (a : Polynomial ℂ) : evalRiccInf V (C a) = pz a := by
  simp [evalRiccInf, pz]

private theorem evalRiccInf_X (V : LaurentW) : evalRiccInf V X = V := by
  simp [evalRiccInf]

private theorem evalRiccInf_monomial (V : LaurentW) (k : ℕ) (a : Polynomial ℂ) : evalRiccInf V (monomial k a) = pz a * V ^ k := by
  simp [evalRiccInf, pz]

private theorem evalRiccInf_eq_sum_range (V : LaurentW) (f : RiccPoly) {n : ℕ} (hn : f.natDegree < n) :
    evalRiccInf V f = ∑ i ∈ Finset.range n, pz (f.coeff i) * V ^ i := by
  have := eval₂_eq_sum_range' ((aeval zAtInf : Polynomial ℂ →ₐ[ℂ] LaurentW) : Polynomial ℂ →+* LaurentW) hn V
  simpa [evalRiccInf, pz] using this

/-- A Riccati point at infinity. -/
def IsRiccInf (c : ℂ) (V : LaurentW) : Prop :=
  eulerW V = zAtInf * (V ^ 2 + 1) + HahnSeries.C c * V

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
      rw [riccField, dz_monomial, h0, mul_zero, sub_zero, map_mul, evalRiccInf_C, evalRiccInf_monomial, evalRiccInf_monomial,
        pow_zero, mul_one, mul_one, eulerW_pz, hXa, pz_X]
    · obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (k : ℂ) + 1 := ⟨_, rfl⟩
      have h1 : derivative (monomial (k + 1) a : RiccPoly) = monomial k (a * C r) := by
        rw [derivative_monomial, Nat.add_sub_cancel, hr]
        congr 1
        push_cast
        simp
      rw [riccField, dz_monomial, h1]
      simp only [map_sub, map_mul, map_add, evalRiccInf_C, evalRiccInf_X, evalRiccInf_monomial, pz_mul, pz_X, pz_C]
      rw [eulerW_mul, eulerW_pz, hXa, eulerW_pow, hV, ← hr]
      ring

/-- Commutator of `riccField` with `∂_T`. -/
private theorem derivative_riccField (c : ℂ) (f : RiccPoly) :
    derivative (riccField c f) =
      riccField c (derivative f) - (C (C 2) * C X * X + C (C c)) * derivative f := by
  have h2 : (C (C (2 : ℂ)) : RiccPoly) = 2 := by
    rw [show (C (2 : ℂ) : Polynomial ℂ) = 2 from map_ofNat C 2,
      show (C (2 : Polynomial ℂ) : RiccPoly) = 2 from map_ofNat C 2]
  simp only [riccField, derivative_sub, derivative_mul, derivative_add, derivative_C, derivative_X,
    derivative_dz, h2]
  ring

/-- A Riccati point at infinity with constant term `ε`. -/
structure RiccPt (c ε : ℂ) (V : LaurentW) : Prop where
  neg : ∀ n : ℤ, n < 0 → V.coeff n = 0
  zero : V.coeff 0 = ε
  ricc : IsRiccInf c V

private theorem coeff_C_mul' (r : ℂ) (a : LaurentW) (n : ℤ) : (HahnSeries.C r * a).coeff n = r * a.coeff n := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

private theorem coeff_C_of_ne (r : ℂ) {n : ℤ} (hn : n ≠ 0) : (HahnSeries.C r : LaurentW).coeff n = 0 := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]

/-- Eigen-relation along a point, from a Darboux relation. -/
private theorem eig_evalRiccInf (c : ℂ) {V : LaurentW} (hV : IsRiccInf c V) {g : RiccPoly} {ν : Polynomial ℂ} {N : ℕ}
    (hE : riccField c g = C ν * g - C (C (N : ℂ)) * (C X * X) * g) :
    eulerW (evalRiccInf V g) = (HahnSeries.C (N : ℂ) * (zAtInf * V) - pz ν) * evalRiccInf V g := by
  rw [eulerW_evalRiccInf c hV, hE]
  simp only [map_sub, map_mul, evalRiccInf_C, evalRiccInf_X, pz_C, pz_X]
  ring

/-- Eigen-relation for `∂_T g` along a point where `g` vanishes. -/
private theorem eig_evalRiccInf_deriv (c : ℂ) {V : LaurentW} (hV : IsRiccInf c V) {g : RiccPoly} {ν : Polynomial ℂ} {N : ℕ}
    (hE : riccField c g = C ν * g - C (C (N : ℂ)) * (C X * X) * g) (h0 : evalRiccInf V g = 0) :
    eulerW (evalRiccInf V (derivative g)) =
      (HahnSeries.C ((N : ℂ) - 2) * (zAtInf * V) - pz ν - HahnSeries.C c) * evalRiccInf V (derivative g) := by
  have hD : riccField c (derivative g) =
      derivative (riccField c g) + (C (C 2) * C X * X + C (C c)) * derivative g := by
    rw [derivative_riccField]; ring
  have hC : (HahnSeries.C ((N : ℂ) - 2) : LaurentW) = HahnSeries.C (N : ℂ) - HahnSeries.C 2 :=
    map_sub _ _ _
  rw [eulerW_evalRiccInf c hV, hD, hE, hC]
  simp only [derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, map_add, map_sub, map_mul, evalRiccInf_C, evalRiccInf_X, pz_C, pz_X, h0, mul_zero]
  ring

/-- For `g` of `T`-degree at most `N`, the combination `riccField c g + N z T g` has `T`-degree at most `N`:
the terms of degree `N + 1` cancel. -/
theorem natDegree_riccField_add_le (c : ℂ) (g : RiccPoly) (N : ℕ) (hg : g.natDegree ≤ N) :
    (riccField c g + C (C (N : ℂ)) * (C X * X) * g).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hre : C (C (N : ℂ)) * (C X * X) * g = X * (C (C (N : ℂ) * X) * g) := by
    rw [C_mul (a := C (N : ℂ))]; ring
  have h1 : g.coeff (j + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : g.coeff (j + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add, coeff_riccField_succ, hre, coeff_X_mul, coeff_C_mul, h1, h2]
  rcases Nat.lt_or_ge N j with hj | hj
  · have h0 : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]; simp
  · have hjN : j = N := by omega
    subst hjN
    rw [← C_eq_natCast]
    simp only [derivative_zero, mul_zero, add_zero]
    ring

/-- Darboux step: a vanishing polynomial of minimal `T`-degree can be replaced by one that is an
eigenvector of `riccField` with eigenvalue `ν(z) - N z T`. -/
private theorem exists_darboux (c : ℂ) {U : LaurentW} (hU : IsRiccInf c U) (n : ℕ)
    (IH : ∀ f : RiccPoly, f ≠ 0 → f.natDegree ≤ n → evalRiccInf U f ≠ 0)
    {f : RiccPoly} (hf : f ≠ 0) (hdeg : f.natDegree = n + 1) (h0 : evalRiccInf U f = 0) :
    ∃ (g : RiccPoly) (ν : Polynomial ℂ), g.natDegree = n + 1 ∧ evalRiccInf U g = 0 ∧
      riccField c g = C ν * g - C (C ((n + 1 : ℕ) : ℂ)) * (C X * X) * g := by
  classical
  set g : RiccPoly := f.primPart with hg_def
  have hfg : f = C f.content * g := f.eq_C_content_mul_primPart
  have hcont : f.content ≠ 0 := by rwa [Ne, content_eq_zero_iff]
  have hgprim : g.IsPrimitive := f.isPrimitive_primPart
  have hgdeg : g.natDegree = n + 1 := by rw [hg_def, natDegree_primPart, hdeg]
  have hg0 : evalRiccInf U g = 0 := by
    have h := h0
    rw [hfg, map_mul, evalRiccInf_C] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (pz_ne_zero hcont)
    · exact h1
  set N : ℕ := n + 1
  set S : RiccPoly := riccField c g + C (C (N : ℂ)) * (C X * X) * g with hS_def
  have hSdeg : S.natDegree ≤ N := natDegree_riccField_add_le c g N (le_of_eq hgdeg)
  have hSrho : evalRiccInf U S = 0 := by
    rw [hS_def, map_add, map_mul, hg0, mul_zero, add_zero]
    have := eulerW_evalRiccInf c hU g
    rw [hg0, eulerW_zero] at this
    exact neg_eq_zero.mp this.symm
  set R : RiccPoly := C (g.coeff N) * S - C (S.coeff N) * g with hR_def
  have hRdeg : R.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hR_def, coeff_sub, coeff_C_mul, coeff_C_mul]
    rcases Nat.lt_or_ge N k with hk' | hk'
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hSdeg hk'),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k)]
      simp
    · have : k = N := by omega
      subst this
      ring
  have hRrho : evalRiccInf U R = 0 := by
    rw [hR_def, map_sub, map_mul, map_mul, hSrho, hg0, mul_zero, mul_zero, sub_zero]
  have hR0 : R = 0 := by
    by_contra hR
    exact IH R hR hRdeg hRrho
  have hCS : C (g.coeff N) * S = C (S.coeff N) * g := sub_eq_zero.mp hR0
  have hgN : g.coeff N ≠ 0 := by
    have hg_ne : g ≠ 0 := hgprim.ne_zero
    rw [← hgdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hg_ne
  have hdvd : g.coeff N ∣ S.coeff N := by
    have hc1 := congrArg content hCS
    rw [content_C_mul, content_C_mul, hgprim.content_eq_one, mul_one] at hc1
    have h1 : g.coeff N ∣ normalize (g.coeff N) * S.content :=
      Dvd.dvd.mul_right (dvd_normalize_iff.mpr dvd_rfl) _
    rw [hc1] at h1
    exact dvd_normalize_iff.mp h1
  obtain ⟨ν, hν⟩ := hdvd
  have hSg : S = C ν * g := by
    have h2 : C (g.coeff N) * S = C (g.coeff N) * (C ν * g) := by
      rw [hCS, hν, C_mul]; ring
    exact mul_left_cancel₀ (C_ne_zero.mpr hgN) h2
  refine ⟨g, ν, hgdeg, hg0, ?_⟩
  rw [← hSg, hS_def]
  ring

/-- Constraints on `ν` from a point where `g` vanishes and `∂_T g` does not. -/
private theorem nu_of_deriv_ne_zero {c ε : ℂ} {V : LaurentW} (hV : RiccPt c ε V) {g : RiccPoly} {ν : Polynomial ℂ}
    {N : ℕ} (hE : riccField c g = C ν * g - C (C (N : ℂ)) * (C X * X) * g) (h0 : evalRiccInf V g = 0)
    (h1 : evalRiccInf V (derivative g) ≠ 0) :
    ν.coeff 1 = ((N : ℂ) - 2) * ε ∧ ∀ j : ℕ, ν.coeff (j + 2) = 0 := by
  obtain ⟨hneg, -⟩ := eulerW_eigen_coeff h1 (eig_evalRiccInf_deriv c hV.ricc hE h0)
  constructor
  · have h := hneg (-((1 : ℕ) : ℤ)) (by norm_num)
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_C_mul', coeff_zAtInf_mul, coeff_pz_neg,
      coeff_C_of_ne c (by norm_num)] at h
    have hz : V.coeff (-((1 : ℕ) : ℤ) + 1) = ε := by
      rw [show (-((1 : ℕ) : ℤ) + 1) = 0 by norm_num]; exact hV.zero
    rw [hz] at h
    linear_combination -h
  · intro j
    have hlt : (-((j + 2 : ℕ) : ℤ)) < 0 := by
      have : (0 : ℤ) < ((j + 2 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos (j + 1)
      linarith
    have h := hneg (-((j + 2 : ℕ) : ℤ)) hlt
    have hne : (-((j + 2 : ℕ) : ℤ)) ≠ 0 := ne_of_lt hlt
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_C_mul', coeff_zAtInf_mul, coeff_pz_neg,
      coeff_C_of_ne c hne] at h
    have hz : V.coeff (-((j + 2 : ℕ) : ℤ) + 1) = 0 := by
      apply hV.neg
      push_cast
      linarith
    rw [hz] at h
    linear_combination -h

/-- Constraint on `ν` from a point where `g` does not vanish. -/
private theorem nu_of_ne_zero {c ε : ℂ} {V : LaurentW} (hV : RiccPt c ε V) {g : RiccPoly} {ν : Polynomial ℂ}
    {N : ℕ} (hE : riccField c g = C ν * g - C (C (N : ℂ)) * (C X * X) * g) (h1 : evalRiccInf V g ≠ 0) :
    ν.coeff 1 = (N : ℂ) * ε := by
  obtain ⟨hneg, -⟩ := eulerW_eigen_coeff h1 (eig_evalRiccInf c hV.ricc hE)
  have h := hneg (-((1 : ℕ) : ℤ)) (by norm_num)
  rw [HahnSeries.coeff_sub, coeff_C_mul', coeff_zAtInf_mul, coeff_pz_neg] at h
  have hz : V.coeff (-((1 : ℕ) : ℤ) + 1) = ε := by
    rw [show (-((1 : ℕ) : ℤ) + 1) = 0 by norm_num]; exact hV.zero
  rw [hz] at h
  linear_combination -h

private theorem eq_C_add_C_mul_X {ν : Polynomial ℂ} (h : ∀ j : ℕ, ν.coeff (j + 2) = 0) :
    ν = C (ν.coeff 0) + X * C (ν.coeff 1) := by
  refine poly_ext fun k => ?_
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [h k, coeff_add, coeff_C, coeff_X_mul, coeff_C]
    simp

/-- Degree two is impossible. -/
private theorem no_degree_two (c : ℂ) {ε : ℂ} {U : LaurentW} (hU : RiccPt c ε U)
    (IH : ∀ f : RiccPoly, f ≠ 0 → f.natDegree ≤ 1 → evalRiccInf U f ≠ 0)
    {g : RiccPoly} {ν : Polynomial ℂ} (hgdeg : g.natDegree = 2) (h0 : evalRiccInf U g = 0)
    (hE : riccField c g = C ν * g - C (C ((2 : ℕ) : ℂ)) * (C X * X) * g)
    (hν1 : ν.coeff 1 = 0) (hν2 : ∀ j : ℕ, ν.coeff (j + 2) = 0) : False := by
  set ψ : LaurentW := evalRiccInf U (derivative g) with hψ_def
  have hg2 : g.coeff 2 ≠ 0 := by
    have hg_ne : g ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hgdeg; omega
    rw [← hgdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hg_ne
  have hdeg' : (derivative g).natDegree ≤ 1 := by
    have := natDegree_derivative_le g
    omega
  have hd1 : (derivative g).coeff 1 = g.coeff 2 * 2 := by
    rw [coeff_derivative]; norm_num
  have hd0 : (derivative g).coeff 0 = g.coeff 1 := by
    rw [coeff_derivative]; simp
  have hder_ne : derivative g ≠ 0 := by
    intro h
    have := congrArg (fun p : RiccPoly => p.coeff 1) h
    simp only [hd1, coeff_zero] at this
    exact (mul_ne_zero hg2 two_ne_zero) this
  have hψ : ψ ≠ 0 := IH _ hder_ne hdeg'
  -- ν is constant
  have hνC : ν = C (ν.coeff 0) := by
    have := eq_C_add_C_mul_X hν2
    rw [hν1, C_0, mul_zero, add_zero] at this
    exact this
  have heig := eig_evalRiccInf_deriv c hU.ricc hE h0
  have hκ : (HahnSeries.C (((2 : ℕ) : ℂ) - 2) * (zAtInf * U) - pz ν - HahnSeries.C c : LaurentW) =
      HahnSeries.C (-(ν.coeff 0 + c)) := by
    rw [hνC, pz_C]
    simp
    ring
  rw [hκ] at heig
  have hmono := eq_single_of_eulerW_eq_const_mul hψ heig
  set p : ℤ := ψ.order with hp
  set s : ℂ := ψ.coeff p with hs
  have hs0 : s ≠ 0 := by
    rw [hs, hp, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hψ
  -- explicit forms
  have hsum : pz (g.coeff 0) + pz (g.coeff 1) * U + pz (g.coeff 2) * U ^ 2 = 0 := by
    have := evalRiccInf_eq_sum_range U g (n := 3) (by omega)
    rw [h0] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at this
    exact this.symm
  have hψ_eq : ψ = pz (g.coeff 1) + 2 * pz (g.coeff 2) * U := by
    have := evalRiccInf_eq_sum_range U (derivative g) (n := 2) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, hd0, hd1] at this
    rw [hψ_def, this, pz_mul]
    have h2 : pz (2 : Polynomial ℂ) = 2 := by rw [pz]; exact map_ofNat (aeval zAtInf) 2
    rw [h2]; ring
  have hsq : ψ ^ 2 = pz (g.coeff 1 ^ 2 - 4 * g.coeff 0 * g.coeff 2) := by
    have hpz : pz (g.coeff 1 ^ 2 - 4 * g.coeff 0 * g.coeff 2) =
        pz (g.coeff 1) ^ 2 - 4 * pz (g.coeff 0) * pz (g.coeff 2) := by
      simp only [pz, map_sub, map_mul, map_pow, map_ofNat]
    rw [hpz, hψ_eq]
    linear_combination (4 * pz (g.coeff 2)) * hsum
  have hp0 : p ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 := congrArg (fun x : LaurentW => x.coeff (2 • p)) hsq
    rw [hmono, HahnSeries.single_pow, HahnSeries.coeff_single_same,
      coeff_pz_pos _ (nsmul_pos hpos (by norm_num))] at h1
    exact (pow_ne_zero 2 hs0) h1
  set q : Polynomial ℂ := monomial (-p).toNat s with hq
  have hpzq : pz q = ψ := by
    rw [hq, pz_monomial, Int.toNat_of_nonneg (by omega), neg_neg]
    exact hmono.symm
  set h : RiccPoly := derivative g - C q with hh
  have hrho : evalRiccInf U h = 0 := by
    rw [hh, map_sub, evalRiccInf_C, hpzq]
    exact sub_self _
  have hh_ne : h ≠ 0 := by
    intro h'
    have := congrArg (fun p : RiccPoly => p.coeff 1) h'
    simp only [hh, coeff_sub, hd1, coeff_C_succ, sub_zero, coeff_zero] at this
    exact (mul_ne_zero hg2 two_ne_zero) this
  have hh_deg : h.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le hdeg' ?_)
    rw [natDegree_C]; omega
  exact IH h hh_ne hh_deg hrho

/-- Degree one is impossible when `c` is not an even integer (pure polynomial analysis:
leading and trailing coefficients of the linear Darboux system). -/
private theorem no_degree_one (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ))
    {g : RiccPoly} {ν : Polynomial ℂ} (hgdeg : g.natDegree = 1)
    (hE : riccField c g = C ν * g - C (C ((1 : ℕ) : ℂ)) * (C X * X) * g)
    (hν1 : ν.coeff 1 ^ 2 = -1) (hν2 : ∀ j : ℕ, ν.coeff (j + 2) = 0) : False := by
  set β : Polynomial ℂ := g.coeff 1 with hβ
  set α : Polynomial ℂ := g.coeff 0 with hα
  set ν0 : ℂ := ν.coeff 0 with hν0
  set ν1 : ℂ := ν.coeff 1 with hν1'
  have hβ0 : β ≠ 0 := by
    have hg_ne : g ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hgdeg; omega
    rw [hβ, ← hgdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hg_ne
  have hg2 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hνeq : ν = C ν0 + X * C ν1 := eq_C_add_C_mul_X hν2
  have hre : C (C ((1 : ℕ) : ℂ)) * (C X * X) * g = X * (C X * g) := by
    simp only [Nat.cast_one, map_one]; ring
  -- the two polynomial identities
  have hI1 : X * derivative β - C c * β = ν * β - X * α := by
    have h := congrArg (fun p : RiccPoly => p.coeff (0 + 1)) hE
    rw [coeff_riccField_succ, hre, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_C_mul] at h
    simp only [zero_add, hg2, Nat.cast_zero, zero_mul, mul_zero, add_zero] at h
    rw [← hβ, ← hα] at h
    linear_combination h
  have hI2 : X * derivative α - X * β = ν * α := by
    have h := congrArg (fun p : RiccPoly => p.coeff 0) hE
    rw [coeff_riccField_zero, hre, coeff_sub, coeff_X_mul_zero, coeff_C_mul, sub_zero] at h
    rw [← hβ, ← hα] at h
    exact h
  -- scalar coefficient identities
  have hA : ∀ k : ℕ, β.coeff (k + 1) * ((k : ℂ) + 1) - c * β.coeff (k + 1) =
      ν0 * β.coeff (k + 1) + ν1 * β.coeff k - α.coeff k := by
    intro k
    have h := congrArg (fun p : Polynomial ℂ => p.coeff (k + 1)) hI1
    rw [hνeq] at h
    have hmul : (C ν0 + X * C ν1) * β = C ν0 * β + X * (C ν1 * β) := by ring
    rw [hmul, coeff_sub, coeff_sub, coeff_add, coeff_X_mul, coeff_X_mul, coeff_X_mul,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_derivative] at h
    exact h
  have hA0 : -(c * β.coeff 0) = ν0 * β.coeff 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hI1
    rw [hνeq] at h
    have hmul : (C ν0 + X * C ν1) * β = C ν0 * β + X * (C ν1 * β) := by ring
    rw [hmul, coeff_sub, coeff_sub, coeff_add, coeff_X_mul_zero, coeff_X_mul_zero,
      coeff_X_mul_zero, coeff_C_mul, coeff_C_mul] at h
    linear_combination h
  have hB : ∀ k : ℕ, α.coeff (k + 1) * ((k : ℂ) + 1) - β.coeff k =
      ν0 * α.coeff (k + 1) + ν1 * α.coeff k := by
    intro k
    have h := congrArg (fun p : Polynomial ℂ => p.coeff (k + 1)) hI2
    rw [hνeq] at h
    have hmul : (C ν0 + X * C ν1) * α = C ν0 * α + X * (C ν1 * α) := by ring
    rw [hmul, coeff_sub, coeff_add, coeff_X_mul, coeff_X_mul, coeff_X_mul,
      coeff_C_mul, coeff_C_mul, coeff_derivative] at h
    exact h
  have hB0 : 0 = ν0 * α.coeff 0 := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hI2
    rw [hνeq] at h
    have hmul : (C ν0 + X * C ν1) * α = C ν0 * α + X * (C ν1 * α) := by ring
    rw [hmul, coeff_sub, coeff_add, coeff_X_mul_zero, coeff_X_mul_zero,
      coeff_X_mul_zero, coeff_C_mul] at h
    linear_combination h
  have hν1_ne : ν1 ≠ 0 := by
    intro h; rw [h] at hν1; norm_num at hν1
  -- top analysis
  set D : ℕ := β.natDegree with hD
  have hβD : β.coeff D ≠ 0 := by
    rw [hD, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hβ0
  have hβhi : ∀ k : ℕ, D < k → β.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt hk
  have hαD : α.coeff D = ν1 * β.coeff D := by
    have h := hA D
    rw [hβhi (D + 1) (by omega)] at h
    linear_combination h
  have hαD1 : α.coeff (D + 1) = 0 := by
    have h := hA (D + 1)
    rw [hβhi (D + 2) (by omega), hβhi (D + 1) (by omega)] at h
    linear_combination h
  have htop : 2 * ν0 = 2 * (D : ℂ) - c := by
    rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · -- D = 0
      have hα0 : α.coeff 0 = ν1 * β.coeff 0 := by rw [hD0] at hαD; exact hαD
      have hβ00 : β.coeff 0 ≠ 0 := by rw [hD0] at hβD; exact hβD
      have hν00 : ν0 = 0 := by
        have h := hB0
        rw [hα0] at h
        have h3 : ν0 * (ν1 * β.coeff 0) = 0 := h.symm
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact absurd h4 (mul_ne_zero hν1_ne hβ00)
      have hc0 : c = 0 := by
        have h := hA0
        rw [hν00, zero_mul] at h
        rcases mul_eq_zero.mp (neg_eq_zero.mp h) with h4 | h4
        · exact h4
        · exact absurd h4 hβ00
      rw [hν00, hD0, hc0]; simp
    · obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
      have h1 := hA d
      have h2 := hB d
      rw [← hd] at h1 h2
      have hcast : (D : ℂ) = (d : ℂ) + 1 := by rw [hd]; push_cast; ring
      have hkey : ν1 * β.coeff D * (2 * (D : ℂ) - 2 * ν0 - c) = 0 := by
        rw [hαD] at h2
        linear_combination h2 + ν1 * h1 + β.coeff d * hν1 + (2 * ν1 * β.coeff D) * hcast
      rcases mul_eq_zero.mp hkey with h3 | h3
      · exact absurd h3 (mul_ne_zero hν1_ne hβD)
      · linear_combination -h3
  -- bottom analysis
  set e : ℕ := β.natTrailingDegree with he
  have hβe : β.coeff e ≠ 0 := by
    rw [he]; exact (trailingCoeff_ne_zero.mpr hβ0)
  have hβlo : ∀ k : ℕ, k < e → β.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_lt_natTrailingDegree hk
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · -- e = 0
    have hβ00 : β.coeff 0 ≠ 0 := by rw [he0] at hβe; exact hβe
    have hν : ν0 = -c := by
      have h := hA0
      have h3 : (ν0 + c) * β.coeff 0 = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linear_combination h4
      · exact absurd h4 hβ00
    apply hc (-(D : ℤ))
    push_cast
    rw [hν] at htop
    linear_combination -htop
  · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hcast : (e : ℂ) = (e' : ℂ) + 1 := by rw [he']; push_cast; ring
    have hαe' : α.coeff e' = (ν0 + c - (e : ℂ)) * β.coeff e := by
      have h := hA e'
      rw [← he', hβlo e' (by omega)] at h
      linear_combination h + β.coeff e * hcast
    have hprod : ((e' : ℂ) - ν0) * α.coeff e' = 0 := by
      rcases Nat.eq_zero_or_pos e' with h0 | hpos
      · rw [h0]
        have h := hB0
        simp only [Nat.cast_zero]
        linear_combination h
      · obtain ⟨e'', he''⟩ : ∃ e'', e' = e'' + 1 := ⟨e' - 1, by omega⟩
        have hα'' : α.coeff e'' = 0 := by
          have h := hA e''
          rw [← he'', hβlo e' (by omega), hβlo e'' (by omega)] at h
          linear_combination h
        have h := hB e''
        rw [← he'', hβlo e'' (by omega), hα''] at h
        have hc2 : (e' : ℂ) = (e'' : ℂ) + 1 := by rw [he'']; push_cast; ring
        linear_combination h + α.coeff e' * hc2
    rcases mul_eq_zero.mp hprod with h3 | h3
    · -- ν0 = e - 1
      apply hc ((D : ℤ) - (e : ℤ) + 1)
      push_cast
      linear_combination htop + 2 * h3 + 2 * hcast
    · -- α_{e-1} = 0
      rw [hαe'] at h3
      rcases mul_eq_zero.mp h3 with h4 | h4
      · apply hc ((e : ℤ) - (D : ℤ))
        push_cast
        linear_combination -htop + 2 * h4
      · exact absurd h4 hβe

/-- **Lemma T.** If `c` is not an even integer, no nonzero polynomial in `ℂ[z][T]` vanishes at a
Riccati point at infinity. -/
theorem ricc_inf_ne_zero (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) :
    ∀ n : ℕ, ∀ (ε : ℂ) (U U' : LaurentW), ε ^ 2 = -1 → RiccPt c ε U → RiccPt c (-ε) U' →
      ∀ f : RiccPoly, f ≠ 0 → f.natDegree ≤ n → evalRiccInf U f ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro ε U U' _ _ _ f hf hdeg
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_le_zero hdeg
    have hne : f.coeff 0 ≠ 0 := by
      intro h; apply hf; rw [hfC, h, map_zero]
    rw [hfC, evalRiccInf_C]
    exact pz_ne_zero hne
  | succ n IH =>
    intro ε U U' hε hU hU' f hf hdeg h0
    rcases Nat.lt_or_ge f.natDegree (n + 1) with hlt | hge
    · exact IH ε U U' hε hU hU' f hf (by omega) h0
    have hdeg' : f.natDegree = n + 1 := le_antisymm hdeg hge
    have hε0 : ε ≠ 0 := by
      intro h; rw [h] at hε; norm_num at hε
    obtain ⟨g, ν, hgdeg, hg0, hE⟩ :=
      exists_darboux c hU.ricc n (IH ε U U' hε hU hU') hf hdeg' h0
    -- the derivative of g is nonzero of degree ≤ n
    have hg_ne : g ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hgdeg; omega
    have hlead : g.coeff (n + 1) ≠ 0 := by
      rw [← hgdeg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hg_ne
    have hder_ne : derivative g ≠ 0 := by
      intro h
      have := congrArg (fun p : RiccPoly => p.coeff n) h
      simp only [coeff_derivative, coeff_zero] at this
      have hn1 : ((n : Polynomial ℂ) + 1) ≠ 0 := by
        rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      exact (mul_ne_zero hlead hn1) this
    have hder_deg : (derivative g).natDegree ≤ n := by
      have := natDegree_derivative_le g
      omega
    have hψ : evalRiccInf U (derivative g) ≠ 0 := IH ε U U' hε hU hU' _ hder_ne hder_deg
    obtain ⟨hν1, hν2⟩ := nu_of_deriv_ne_zero hU hE hg0 hψ
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · -- degree one
      subst hn0
      refine no_degree_one c hc hgdeg hE ?_ hν2
      rw [hν1]
      push_cast
      linear_combination hε
    · -- degree at least two
      have hg0' : evalRiccInf U' g = 0 := by
        by_contra hne
        have h1 := nu_of_ne_zero hU' hE hne
        rw [hν1] at h1
        have h2 : (2 * ((n + 1 : ℕ) : ℂ) - 2) * ε = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h2 with h3 | h3
        · have h4 : ((n + 1 : ℕ) : ℂ) = 1 := by linear_combination h3 / 2
          have h5 : n + 1 = 1 := by exact_mod_cast h4
          omega
        · exact hε0 h3
      have hU'' : RiccPt c (-(-ε)) U := by rwa [neg_neg]
      have hε' : (-ε) ^ 2 = -1 := by rw [neg_sq]; exact hε
      have hψ' : evalRiccInf U' (derivative g) ≠ 0 :=
        IH (-ε) U' U hε' hU' hU'' _ hder_ne hder_deg
      obtain ⟨hν1', -⟩ := nu_of_deriv_ne_zero hU' hE hg0' hψ'
      have hN2 : ((n + 1 : ℕ) : ℂ) = 2 := by
        rw [hν1] at hν1'
        have h2 : (((n + 1 : ℕ) : ℂ) - 2) * (2 * ε) = 0 := by linear_combination hν1'
        rcases mul_eq_zero.mp h2 with h3 | h3
        · linear_combination h3
        · exact absurd h3 (mul_ne_zero two_ne_zero hε0)
      have hn1 : n = 1 := by
        have : n + 1 = 2 := by exact_mod_cast hN2
        omega
      subst hn1
      refine no_degree_two c hU (IH ε U U' hε hU hU') hgdeg hg0 hE ?_ hν2
      rw [hν1]
      push_cast
      ring

end RiccatiFieldSide

section InfinitySide

open PowerSeries

/-- Hankel coefficients. -/
private def hankelCoeff (c ε : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => ((k : ℂ) ^ 2 + k + c * (2 - c) / 4) / (2 * ε * ((k : ℂ) + 1)) * hankelCoeff c ε k

/-- Hankel's formal series at infinity. -/
private def hankel (c ε : ℂ) : PowerSeries ℂ := PowerSeries.mk (hankelCoeff c ε)

private theorem hankelCoeff_rec (c ε : ℂ) (hε : ε ≠ 0) (k : ℕ) :
    2 * ε * ((k : ℂ) + 1) * hankelCoeff c ε (k + 1) =
      ((k : ℂ) ^ 2 + k + c * (2 - c) / 4) * hankelCoeff c ε k := by
  have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [hankelCoeff]
  field_simp

private theorem hankel_ode (c ε : ℂ) (hε : ε ≠ 0) :
    X * (X * derivative (derivative (hankel c ε))) + C 2 * (X * derivative (hankel c ε)) +
        C (c * (2 - c) / 4) * hankel c ε = C (2 * ε) * derivative (hankel c ε) := by
  ext n
  rcases n with _ | _ | j
  · have h := hankelCoeff_rec c ε hε 0
    simp only [map_add, coeff_zero_X_mul, coeff_C_mul, coeff_derivative, hankel, coeff_mk]
    simp only [Nat.cast_zero] at h ⊢
    linear_combination -h
  · have h := hankelCoeff_rec c ε hε 1
    simp only [map_add, coeff_succ_X_mul, coeff_zero_X_mul, coeff_C_mul, coeff_derivative, hankel,
      coeff_mk]
    simp only [Nat.cast_one] at h ⊢
    linear_combination -h
  · have h := hankelCoeff_rec c ε hε (j + 2)
    simp only [map_add, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, hankel, coeff_mk]
    push_cast at h ⊢
    linear_combination -h

/-- The formal Riccati solution at infinity with constant term `ε`, as a power series in `w`. -/
private def riccInfPS (c ε : ℂ) : PowerSeries ℂ :=
  C ε - C (c / 2) * X - X ^ 2 * derivative (hankel c ε) * (hankel c ε)⁻¹

private theorem constantCoeff_hankel (c ε : ℂ) : constantCoeff (hankel c ε) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hankel, coeff_mk, hankelCoeff]

private theorem riccInfPS_ode (c ε : ℂ) (hε : ε ^ 2 = -1) :
    X ^ 2 * derivative (riccInfPS c ε) =
      riccInfPS c ε ^ 2 + C c * X * riccInfPS c ε + 1 := by
  have hε0 : ε ≠ 0 := by
    intro h; rw [h] at hε; norm_num at hε
  set h : PowerSeries ℂ := hankel c ε with hh
  set hi : PowerSeries ℂ := h⁻¹ with hhi
  have hinv : h * hi = 1 :=
    PowerSeries.mul_inv_cancel h (by rw [hh, constantCoeff_hankel]; exact one_ne_zero)
  have hstar := hankel_ode c ε hε0
  rw [← hh] at hstar
  set a : PowerSeries ℂ := derivative h with ha
  set b : PowerSeries ℂ := derivative a with hb
  have hDi : derivative hi = -a * hi ^ 2 := by
    have h1 := congrArg (fun x : PowerSeries ℂ => derivative x) hinv
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h1' : h * derivative hi + hi * a = 0 := by
      rw [← ha] at h1
      simpa using h1
    linear_combination hi * h1' - (derivative hi) * hinv
  have hεC : (C ε : PowerSeries ℂ) ^ 2 = -1 := by
    rw [← map_pow, hε, map_neg, map_one]
  have hDu : derivative (riccInfPS c ε) =
      -C (c / 2) - (C 2 * X * a * hi + X ^ 2 * b * hi - X ^ 2 * a ^ 2 * hi ^ 2) := by
    have hX2 : derivative (X ^ 2 : PowerSeries ℂ) = C 2 * X := by
      rw [pow_two, Derivation.leibniz, derivative_X]
      simp only [smul_eq_mul, mul_one]
      have : (C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat C 2
      rw [this]; ring
    rw [riccInfPS, ← hh, ← hhi, ← ha]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, derivative_C, derivative_X, hX2, hDi,
      mul_zero, mul_one, add_zero, ← hb]
    ring
  have hκ : (C (c * (2 - c) / 4) : PowerSeries ℂ) = C (c / 2) - C (c / 2) ^ 2 := by
    rw [← map_pow, ← map_sub]; congr 1; ring
  have hc2 : (C c : PowerSeries ℂ) = C 2 * C (c / 2) := by
    rw [← map_mul]; congr 1; ring
  have h2 : (C (2 * ε) : PowerSeries ℂ) = C 2 * C ε := map_mul _ _ _
  rw [hκ, h2] at hstar
  rw [hDu, riccInfPS, ← hh, ← hhi, ← ha, hc2]
  have h22 : (C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat C 2
  rw [h22] at hstar ⊢
  linear_combination (-X ^ 2 * hi) * hstar +
    ((C (c / 2) - C (c / 2) ^ 2) * X ^ 2) * hinv - hεC

/-- The Riccati point at infinity with constant term `ε`, as a Laurent series. -/
def riccInf (c ε : ℂ) : LaurentW := HahnSeries.ofPowerSeries ℤ ℂ (riccInfPS c ε)

private theorem coeff_ofPowerSeries_neg (f : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ f).coeff n = 0 := by
  have := PowerSeries.coeff_coe f n
  simp only [hn, ↓reduceIte] at this
  exact this

private theorem eulerW_ofPowerSeries (f : PowerSeries ℂ) :
    eulerW (HahnSeries.ofPowerSeries ℤ ℂ f) =
      HahnSeries.ofPowerSeries ℤ ℂ (X * derivative f) := by
  ext n
  rw [coeff_eulerW]
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeff_ofPowerSeries_neg f hn, coeff_ofPowerSeries_neg _ hn, mul_zero]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring

/-- `riccInf c ε` is a Riccati point at infinity with constant term `ε` whenever `ε^2 = -1`. -/
theorem riccInf_riccPt (c ε : ℂ) (hε : ε ^ 2 = -1) : RiccPt c ε (riccInf c ε) := by
  refine ⟨fun n hn => coeff_ofPowerSeries_neg _ hn, ?_, ?_⟩
  · have h := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (riccInfPS c ε) 0
    rw [riccInf]
    rw [Nat.cast_zero] at h
    rw [h, riccInfPS]
    simp [pow_two, mul_assoc]
  · have hode := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (riccInfPS_ode c ε hε)
    simp only [map_mul, map_pow, map_add, map_one, HahnSeries.ofPowerSeries_X,
      HahnSeries.ofPowerSeries_C] at hode
    have hθ := eulerW_ofPowerSeries (riccInfPS c ε)
    rw [map_mul, HahnSeries.ofPowerSeries_X] at hθ
    have hz := zAtInf_mul_single_one
    rw [IsRiccInf]
    change eulerW (HahnSeries.ofPowerSeries ℤ ℂ (riccInfPS c ε)) =
      zAtInf * (HahnSeries.ofPowerSeries ℤ ℂ (riccInfPS c ε) ^ 2 + 1) +
        HahnSeries.C c * HahnSeries.ofPowerSeries ℤ ℂ (riccInfPS c ε)
    set V : LaurentW := HahnSeries.ofPowerSeries ℤ ℂ (riccInfPS c ε)
    set W : LaurentW := HahnSeries.ofPowerSeries ℤ ℂ (derivative (riccInfPS c ε))
    set w : LaurentW := HahnSeries.single (1 : ℤ) (1 : ℂ)
    rw [hθ]
    linear_combination zAtInf * hode + (-w * W + HahnSeries.C c * V) * hz

/-- **Capstone of leaves K2-K3.** For `c` not an even integer, the two formal Riccati solutions at
infinity exist and no nonzero polynomial in `ℂ[z][T]` vanishes at either of them. -/
theorem riccati_infinity_transcendental (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) (ε : ℂ)
    (hε : ε ^ 2 = -1) :
    RiccPt c ε (riccInf c ε) ∧ ∀ f : RiccPoly, f ≠ 0 → evalRiccInf (riccInf c ε) f ≠ 0 := by
  have hU := riccInf_riccPt c ε hε
  have hε' : (-ε) ^ 2 = -1 := by rw [neg_sq]; exact hε
  have hU' := riccInf_riccPt c (-ε) hε'
  exact ⟨hU, fun f hf => ricc_inf_ne_zero c hc f.natDegree ε _ _ hε hU hU' f hf le_rfl⟩

/-- O3 control: at `c = 2` (`lam = 1/2`) the Riccati point at infinity is the rational function
`ε - 1/z`, so the nonzero polynomial `z T - (ε z - 1)` vanishes there: the hypothesis that `c` is not an
even integer cannot be dropped from `riccati_infinity_transcendental`. -/
theorem o3_riccati_infinity_rational_at_half (ε : ℂ) (hε : ε ^ 2 = -1) :
    RiccPt 2 ε (riccInf 2 ε) ∧ ∃ f : RiccPoly, f ≠ 0 ∧ evalRiccInf (riccInf 2 ε) f = 0 := by
  refine ⟨riccInf_riccPt 2 ε hε, ?_⟩
  have hcoeff : ∀ k : ℕ, hankelCoeff 2 ε (k + 1) = 0 := by
    intro k
    induction k with
    | zero => simp [hankelCoeff]
    | succ k ih => rw [hankelCoeff, ih, mul_zero]
  have hh : hankel 2 ε = 1 := by
    ext n
    rcases n with _ | n
    · simp [hankel, hankelCoeff]
    · rw [hankel, coeff_mk, hcoeff n, coeff_one]
      simp
  have hu : riccInfPS 2 ε = C ε - X := by
    rw [riccInfPS, hh]
    simp
  refine ⟨Polynomial.C Polynomial.X * Polynomial.X -
      Polynomial.C (Polynomial.C ε * Polynomial.X - 1), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p : RiccPoly => p.coeff (0 + 1)) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_one, mul_one, sub_zero, Polynomial.coeff_zero] at h1
    exact Polynomial.X_ne_zero h1
  · rw [map_sub, map_mul, evalRiccInf_C, evalRiccInf_C, evalRiccInf_X, pz_X, riccInf, hu]
    simp only [pz, map_sub, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, algebraMap_eq_C]
    have hz := zAtInf_mul_single_one
    linear_combination -hz

end InfinitySide

section PolynomialConsequences

open Polynomial

/-- At infinity: a relation `C a * (riccField f + N z T f) = C b * f` pins the `w⁻¹`-coefficient of
`b(zAtInf) / a(zAtInf)` to `N ε`, for each of the two signs `ε`. -/
private theorem inf_coeff_of_SR (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) (ε : ℂ) (hε : ε ^ 2 = -1)
    {f : RiccPoly} (hf : f ≠ 0) {N : ℕ} {a b : Polynomial ℂ} (ha : a ≠ 0)
    (h : C a * (riccField c f + C (C (N : ℂ)) * (C X * X) * f) = C b * f) :
    (pz b * (pz a)⁻¹ : LaurentW).coeff (-1) = (N : ℂ) * ε := by
  obtain ⟨hU, hne⟩ := riccati_infinity_transcendental c hc ε hε
  set U : LaurentW := riccInf c ε
  set φ : LaurentW := evalRiccInf U f with hφ
  have hφ0 : φ ≠ 0 := hne f hf
  have hpa : pz a ≠ 0 := pz_ne_zero ha
  have h1 : pz a * (-eulerW φ + HahnSeries.C (N : ℂ) * (zAtInf * U) * φ) = pz b * φ := by
    have h2 := congrArg (evalRiccInf U) h
    simp only [map_mul, map_add, evalRiccInf_C, evalRiccInf_X, pz_C, pz_X] at h2
    rw [← h2, hφ, eulerW_evalRiccInf c hU.ricc f]
    ring
  have hinv : pz a * (pz a)⁻¹ = 1 := mul_inv_cancel₀ hpa
  have key : eulerW φ = (HahnSeries.C (N : ℂ) * (zAtInf * U) - pz b * (pz a)⁻¹) * φ := by
    linear_combination (-(pz a)⁻¹) * h1 - (eulerW φ - HahnSeries.C (N : ℂ) * (zAtInf * U) * φ) * hinv
  obtain ⟨hneg, -⟩ := eulerW_eigen_coeff hφ0 key
  have h3 := hneg (-1) (by norm_num)
  rw [HahnSeries.coeff_sub, coeff_C_mul', coeff_zAtInf_mul] at h3
  have hz : U.coeff (-1 + 1) = ε := by
    rw [show (-1 + 1 : ℤ) = 0 by norm_num]; exact hU.zero
  rw [hz] at h3
  linear_combination -h3

/-- **No eigen-relation of positive degree.** If `c` is not an even integer, a relation
`a(z) (riccField c f + N z T f) = b(z) f` with `f ≠ 0` and `a ≠ 0` forces `N = 0`: the two points
at infinity would give the `w⁻¹`-coefficient of `b / a` the two values `N i` and `-N i`. -/
theorem riccField_eigen_degree_eq_zero (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ))
    {f : RiccPoly} (hf : f ≠ 0) {N : ℕ} {a b : Polynomial ℂ} (ha : a ≠ 0)
    (h : C a * (riccField c f + C (C (N : ℂ)) * (C X * X) * f) = C b * f) : N = 0 := by
  have hI' : (-Complex.I) ^ 2 = -1 := by rw [neg_sq]; exact Complex.I_sq
  have e1 := inf_coeff_of_SR c hc Complex.I Complex.I_sq hf ha h
  have e2 := inf_coeff_of_SR c hc (-Complex.I) hI' hf ha h
  have h2 : (N : ℂ) * Complex.I = 0 := by
    rw [e1] at e2
    linear_combination e2 / 2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 Complex.I_ne_zero

/-- **Equal exponents.** If `c` is not an even integer and nonzero `A`, `B` in `ℂ[z][T]` satisfy
`B (riccField c A + m z T A) = (riccField c B + N z T B) A`, then `m = N`: at a point at infinity
the two sides differ by `(m - N) z T`, which has a pole at `w = 0`. -/
theorem riccField_wronskian_exponent_eq (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) {A B : RiccPoly} (hA : A ≠ 0)
    (hB : B ≠ 0) (m N : ℕ)
    (h : B * (riccField c A + C (C (m : ℂ)) * (C X * X) * A) =
      (riccField c B + C (C (N : ℂ)) * (C X * X) * B) * A) : m = N := by
  obtain ⟨hU, hne⟩ := riccati_infinity_transcendental c hc Complex.I Complex.I_sq
  set U : LaurentW := riccInf c Complex.I
  set α : LaurentW := evalRiccInf U A with hα
  set β : LaurentW := evalRiccInf U B with hβ
  have hα0 : α ≠ 0 := hne A hA
  have hβ0 : β ≠ 0 := hne B hB
  have H : β * (-eulerW α + HahnSeries.C (m : ℂ) * (zAtInf * U) * α) =
      (-eulerW β + HahnSeries.C (N : ℂ) * (zAtInf * U) * β) * α := by
    have h2 := congrArg (evalRiccInf U) h
    simp only [map_mul, map_add, evalRiccInf_C, evalRiccInf_X, pz_C, pz_X] at h2
    rw [hα, hβ, eulerW_evalRiccInf c hU.ricc A, eulerW_evalRiccInf c hU.ricc B]
    linear_combination h2
  have hβi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have keyβ : eulerW β = (eulerW β * β⁻¹) * β := by
    linear_combination (-eulerW β) * hβi
  have keyα : eulerW α = (eulerW β * β⁻¹ +
      (HahnSeries.C (m : ℂ) - HahnSeries.C (N : ℂ)) * (zAtInf * U)) * α := by
    linear_combination (-β⁻¹) * H -
      (eulerW α - (HahnSeries.C (m : ℂ) - HahnSeries.C (N : ℂ)) * (zAtInf * U) * α) * hβi
  obtain ⟨hnegβ, -⟩ := eulerW_eigen_coeff hβ0 keyβ
  obtain ⟨hnegα, -⟩ := eulerW_eigen_coeff hα0 keyα
  have h3 := hnegα (-1) (by norm_num)
  have hCC : (HahnSeries.C (m : ℂ) - HahnSeries.C (N : ℂ) : LaurentW) =
      HahnSeries.C ((m : ℂ) - (N : ℂ)) := (map_sub _ _ _).symm
  rw [HahnSeries.coeff_add, hnegβ (-1) (by norm_num), zero_add, hCC, coeff_C_mul',
    coeff_zAtInf_mul] at h3
  have hz : U.coeff (-1 + 1) = Complex.I := by
    rw [show (-1 + 1 : ℤ) = 0 by norm_num]; exact hU.zero
  rw [hz] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · have : (m : ℂ) = (N : ℂ) := by linear_combination h4
    exact_mod_cast this
  · exact absurd h4 Complex.I_ne_zero

end PolynomialConsequences

end

end PiTower.Staging.W32K2RiccatiInfinityTranscendence
