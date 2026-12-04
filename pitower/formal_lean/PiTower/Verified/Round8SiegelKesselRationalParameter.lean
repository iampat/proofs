import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8KesselEFunAndOde
import PiTower.Verified.Round8RiccatiInfinityTranscendence
import PiTower.Verified.Round8SiegelShidlovskiiAndBessel

/-
# Siegel's theorem for the Bessel function `K_lam` with a rational parameter

For a rational `lam` that is neither a negative integer nor half of an odd integer, and a nonzero algebraic
`α`, the values `K_lam(α)` and `K_lam'(α)` are algebraically independent over `ℚ`.

Contents.
* `bessel_pair_algIndep`: for any power series solution `K ∈ ℂ⟦z⟧` of `z K'' + c K' + z K = 0` with
  `K(0) ≠ 0`, and `c` not an even integer, `K` and `K'` are algebraically independent over `ℂ[z]`.
* `kesselG_algIndep`: the same over `ℚ[X]` for the pair `kesselG lam` (`c = 2 lam + 1`).
* `siegel_1929_kessel_algIndep`, `transcendental_kesselC_of_isAlgebraic_ne_zero`,
  `transcendental_kesselDerivC_of_isAlgebraic_ne_zero`, `siegel_1929_besselJ_ratio_transcendental`,
  `siegel_1929_kessel_real_algIndep`: the statements on values, through
  `Round8SiegelShidlovskiiAndBessel.siegel_shidlovskii_alg_indep`.
* `siegel_1929_kessel_quarter_algIndep`: the instance `lam = 1 / 4`.
* `o3_kessel_algIndep_needs_ne_zero`: the statement fails at `α = 0`.

Proof of `bessel_pair_algIndep`. Put `u = K'/K`, a power series solution of the Riccati equation.
First `u` is transcendental over `ℂ[z]`: a vanishing polynomial of minimal `T`-degree `N` gives a
relation `a (riccField c f + N z T f) = b f`, which
`Round8RiccatiInfinityTranscendence.riccField_eigen_degree_eq_zero` excludes. Then `K` is
transcendental over `ℂ[z][u]`: a vanishing polynomial in `Y` of minimal degree gives, from two of
its coefficients, the identity excluded by `riccField_wronskian_exponent_eq`. Finally the
substitution `Y_0 ↦ Y`, `Y_1 ↦ T Y` is injective, which turns a relation between `K` and `K'` into
a relation between `u` and `K`.
-/

namespace PiTower.Round8SiegelKesselRationalParameter

noncomputable section

open Polynomial
open PiTower.Round8RiccatiInfinityTranscendence
open PiTower.Round8EFunAlgebra (evalC)
open PiTower.Round8KesselEFunAndOde (kesselPS kesselG kesselA kesselC kesselDerivC kessel_pair_ode
  isEFunQ_kesselG besselJ_ratio_eq_neg_kessel_ratio)
open PiTower.Round8SiegelShidlovskiiAndBessel (siegel_shidlovskii_alg_indep)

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

private theorem toNested_monomial (s : Fin 2 →₀ ℕ) (r : Polynomial ℂ) :
    toNested (MvPolynomial.monomial s r) = monomial (s 0 + s 1) (monomial (s 1) r) := by
  rw [toNested, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two]
  simp only [RingHom.comp_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  rw [← C_mul_X_pow_eq_monomial (R := RiccPoly), ← C_mul_X_pow_eq_monomial (R := Polynomial ℂ),
    map_mul, map_pow]
  ring

private theorem coeff_toNested (P : MvPolynomial (Fin 2) (Polynomial ℂ)) (t : Fin 2 →₀ ℕ) :
    ((toNested P).coeff (t 0 + t 1)).coeff (t 1) = P.coeff t := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [toNested_monomial, coeff_monomial_apply, MvPolynomial.coeff_monomial]
    by_cases hst : s = t
    · subst hst
      simp
    · simp only [hst, ↓reduceIte]
      by_cases h1 : s 0 + s 1 = t 0 + t 1
      · simp only [h1, ↓reduceIte]
        rw [coeff_monomial_apply]
        by_cases h2 : s 1 = t 1
        · exfalso
          apply hst
          ext i
          fin_cases i
          · simp only [Fin.zero_eta]; omega
          · simpa using h2
        · simp only [h2, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        simp
  | add p q hp hq =>
    rw [RingHom.map_add toNested p q, coeff_add, coeff_add, hp, hq]
    simp

private theorem toNested_injective : Function.Injective toNested := by
  intro P Q h
  apply MvPolynomial.ext
  intro t
  rw [← coeff_toNested, ← coeff_toNested, h]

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

/-- **Functional algebraic independence.** For a power series solution `K` of
`z K'' + c K' + z K = 0` with `K(0) ≠ 0`, and `c` not an even integer, `K` and `K'` are
algebraically independent over `ℂ[z]`. -/
theorem bessel_pair_algIndep (c : ℂ) (hc : ∀ k : ℤ, c ≠ 2 * (k : ℂ)) {K : PowerSeries ℂ}
    (hK0 : PowerSeries.constantCoeff K ≠ 0)
    (hode : PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative K) +
      PowerSeries.C c * PowerSeries.derivative K + PowerSeries.X * K = 0) :
    AlgebraicIndependent (Polynomial ℂ)
      (fun i : Fin 2 => if i = 0 then K else PowerSeries.derivative K) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨hu, hKu⟩ := isRicc0_of_ode c hK0 hode
  have hK : K ≠ 0 := by
    intro h; rw [h] at hK0; simp at hK0
  have hN : toNested P ≠ 0 := fun h => hne (toNested_injective (by rw [h, map_zero]))
  apply evK_ne_zero c hc hu hKu hK _ (toNested P) hN le_rfl
  rw [evK_toNested]
  have hRH : algebraMap (Polynomial ℂ) (PowerSeries ℂ) =
      Polynomial.coeToPowerSeries.ringHom (R := ℂ) := by
    refine RingHom.ext fun p => ?_
    rw [PowerSeries.algebraMap_apply']
    simp
  have hfun : (fun i : Fin 2 =>
      if i = 0 then K else PowerSeries.derivative K * K⁻¹ * K) =
      fun i : Fin 2 => if i = 0 then K else PowerSeries.derivative K := by
    funext i
    split_ifs
    · rfl
    · exact hKu.symm
  rw [hfun, ← hRH, ← MvPolynomial.aeval_def]
  exact hP

/-- **Functional algebraic independence of `K_lam` and `K_lam'`.** For every rational `lam` that
is neither a negative integer nor half of an odd integer, the pair `kesselG lam` is algebraically
independent over `ℚ[X]`. -/
theorem kesselG_algIndep (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1) :
    AlgebraicIndependent (Polynomial ℚ) (kesselG lam) := by
  set φ : ℚ →+* ℂ := algebraMap ℚ ℂ with hφ
  set Kc : PowerSeries ℂ := PowerSeries.map φ (kesselPS lam) with hKc
  have hder : ∀ f : PowerSeries ℚ, PowerSeries.map φ (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map φ f) := by
    intro f
    ext n
    simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]
  have hcomp : (PowerSeries.map φ) ∘ kesselG lam =
      fun i : Fin 2 => if i = 0 then Kc else PowerSeries.derivative Kc := by
    funext i
    fin_cases i
    · simp [kesselG, hKc]
    · simp [kesselG, hKc, hder]
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = 2 * lam + 1 := ⟨_, rfl⟩
  have hodeQ : PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative (kesselPS lam)) +
      PowerSeries.C r * PowerSeries.derivative (kesselPS lam) +
      PowerSeries.X * kesselPS lam = 0 := by
    have h := kessel_pair_ode lam hlam_neg 1
    simp [kesselG, kesselA, Fin.sum_univ_two, Polynomial.coe_neg, Polynomial.coe_C,
      Polynomial.coe_X] at h
    have hC : (PowerSeries.C r : PowerSeries ℚ) = PowerSeries.C 2 * PowerSeries.C lam + 1 := by
      rw [hr, map_add, map_mul, map_one]
    rw [hC]
    linear_combination h
  have hodeC : PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative Kc) +
      PowerSeries.C (φ (2 * lam + 1)) * PowerSeries.derivative Kc + PowerSeries.X * Kc = 0 := by
    have h := congrArg (PowerSeries.map φ) hodeQ
    simp only [map_add, map_mul, map_zero, PowerSeries.map_X, PowerSeries.map_C, hder] at h
    rw [← hr]
    exact h
  have hK0 : PowerSeries.constantCoeff Kc ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hKc, PowerSeries.coeff_map]
    simp [kesselPS]
  have hc : ∀ k : ℤ, φ (2 * lam + 1) ≠ 2 * (k : ℂ) := by
    intro k h
    apply hlam_half (k - 1)
    have h2 : ((2 * lam + 1 : ℚ) : ℂ) = ((2 * (k : ℚ) : ℚ) : ℂ) := by
      push_cast
      rw [hφ] at h
      simpa using h
    have h3 : (2 * lam + 1 : ℚ) = 2 * (k : ℚ) := Rat.cast_injective h2
    push_cast
    linarith
  have H := bessel_pair_algIndep (φ (2 * lam + 1)) hc hK0 hodeC
  rw [← hcomp] at H
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (Polynomial.mapRingHom φ) (PowerSeries.map φ)
    H (Polynomial.map_injective φ φ.injective) ?_
  apply Polynomial.ringHom_ext
  · intro a
    simp [PowerSeries.algebraMap_apply']
  · simp [PowerSeries.algebraMap_apply']

/-- **Siegel (1929), rational parameter.** For every rational `lam` that is neither a negative
integer nor half of an odd integer and every nonzero algebraic `α`, the values `K_lam(α)` and `K_lam'(α)`
are algebraically independent over `ℚ`. -/
theorem siegel_1929_kessel_algIndep (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (kesselC lam α) (Matrix.vecCons (kesselDerivC lam α) Matrix.vecEmpty)) := by
  have h := siegel_shidlovskii_alg_indep (kesselG lam) (isEFunQ_kesselG lam hlam_neg) Polynomial.X
    (kesselA lam) 0 (kessel_pair_ode lam hlam_neg) (kesselG_algIndep lam hlam_neg hlam_half)
    α hα hα0 (by simpa using hα0)
  have e : (fun i : Fin 2 => evalC (kesselG lam i) α) =
      Matrix.vecCons (kesselC lam α) (Matrix.vecCons (kesselDerivC lam α) Matrix.vecEmpty) := by
    funext i
    fin_cases i <;> simp [kesselG, kesselC, kesselDerivC]
  rwa [e] at h

/-- `K_lam(α)` is transcendental for every nonzero algebraic `α`. -/
theorem transcendental_kesselC_of_isAlgebraic_ne_zero (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (kesselC lam α) :=
  (siegel_1929_kessel_algIndep lam hlam_neg hlam_half α hα0 hα).transcendental 0

/-- `K_lam'(α)` is transcendental for every nonzero algebraic `α`. -/
theorem transcendental_kesselDerivC_of_isAlgebraic_ne_zero (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (kesselDerivC lam α) :=
  (siegel_1929_kessel_algIndep lam hlam_neg hlam_half α hα0 hα).transcendental 1

/-- If `x`, `y` are algebraically independent over `ℚ` then `-y / x` is transcendental. -/
private theorem transcendental_neg_div_of_algIndep {x y : ℂ}
    (h : AlgebraicIndependent ℚ (Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty))) :
    Transcendental ℚ (-y / x) := by
  intro halg
  have hx : x ≠ 0 := (h.transcendental 0).ne_zero
  let S := Subalgebra.algebraicClosure ℚ ℂ
  let tS : S := ⟨-y / x, halg⟩
  let P : MvPolynomial (Fin 2) S :=
    MvPolynomial.C tS * MvPolynomial.X 0 + MvPolynomial.X 1
  have hS := (algebraicIndependent_iff.mp h.subalgebraAlgebraicClosure) P
  have haeval : MvPolynomial.aeval
      (Matrix.vecCons x (Matrix.vecCons y Matrix.vecEmpty)) P = 0 := by
    simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    change (-y / x) * x + y = 0
    field_simp
    ring
  have hP0 : P = 0 := hS haeval
  have hc1 := congrArg (fun R : MvPolynomial (Fin 2) S => R.coeff (Finsupp.single 1 1)) hP0
  have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
    intro h'
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h'
    simp at this
  simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero, hne01.symm, ↓reduceIte, mul_zero,
    zero_add] at hc1
  exact one_ne_zero hc1

/-- **Siegel (1929), rational parameter, ratio form.** For every rational `lam` that is neither a
negative integer nor half of an odd integer and every nonzero algebraic `α`, the ratio
`J_{lam+1}(α) / J_lam(α)` is transcendental. -/
theorem siegel_1929_besselJ_ratio_transcendental (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.besselJ ((lam : ℂ) + 1) α / Complex.besselJ (lam : ℂ) α) := by
  rw [besselJ_ratio_eq_neg_kessel_ratio lam hlam_neg α hα0]
  exact transcendental_neg_div_of_algIndep
    (siegel_1929_kessel_algIndep lam hlam_neg hlam_half α hα0 hα)

/-- A rational power series evaluated at a real point is real. -/
private theorem evalC_ofReal_im (f : PowerSeries ℚ) (x : ℝ) : (evalC f (x : ℂ)).im = 0 := by
  have h : evalC f (x : ℂ) =
      ((∑' k : ℕ, ((PowerSeries.coeff k f : ℚ) : ℝ) * x ^ k : ℝ) : ℂ) := by
    rw [evalC, Complex.ofReal_tsum]
    congr 1
    funext k
    push_cast
    rfl
  rw [h, Complex.ofReal_im]

/-- **Siegel (1929), rational parameter, real form.** For every rational `lam` that is neither a
negative integer nor half of an odd integer and every nonzero real algebraic `x`, the real numbers
`K_lam(x)` and `K_lam'(x)` are algebraically independent over `ℚ`. -/
theorem siegel_1929_kessel_real_algIndep (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (x : ℝ) (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (kesselC lam (x : ℂ)).re
        (Matrix.vecCons (kesselDerivC lam (x : ℂ)).re Matrix.vecEmpty)) := by
  have hind := siegel_1929_kessel_algIndep lam hlam_neg hlam_half (x : ℂ)
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ))
  have him0 : (kesselC lam (x : ℂ)).im = 0 := evalC_ofReal_im _ x
  have him1 : (kesselDerivC lam (x : ℂ)).im = 0 := evalC_ofReal_im _ x
  have hcomp : Complex.ofRealHom ∘
      Matrix.vecCons (kesselC lam (x : ℂ)).re
        (Matrix.vecCons (kesselDerivC lam (x : ℂ)).re Matrix.vecEmpty) =
      Matrix.vecCons (kesselC lam (x : ℂ))
        (Matrix.vecCons (kesselDerivC lam (x : ℂ)) Matrix.vecEmpty) := by
    ext i
    fin_cases i <;> simp [Complex.ext_iff, him0, him1]
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom
    (by rwa [hcomp]) Function.injective_id (by ext q; simp)

/-- The instance `lam = 1 / 4`, the smallest case in which the exponents at `z = 0` alone do not
exclude a relation: for every nonzero algebraic `α`, the values `K_{1/4}(α)` and `K_{1/4}'(α)` are
algebraically independent over `ℚ`. In particular the two hypotheses on `lam` hold together. -/
theorem siegel_1929_kessel_quarter_algIndep (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (kesselC (1 / 4) α)
        (Matrix.vecCons (kesselDerivC (1 / 4) α) Matrix.vecEmpty)) := by
  refine siegel_1929_kessel_algIndep (1 / 4) (fun m h => ?_) (fun n h => ?_) α hα0 hα
  · linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ (m : ℚ))]
  · have h2 : (4 * n + 1 : ℤ) = 0 := by
      have h3 : ((4 * n + 1 : ℤ) : ℚ) = 0 := by push_cast; linarith
      exact_mod_cast h3
    omega

/-- O3 control: the hypothesis `α ≠ 0` cannot be dropped. For every `lam`, `K_lam(0) = 1` is
algebraic, so the values at `α = 0` are not algebraically independent over `ℚ`. -/
theorem o3_kessel_algIndep_needs_ne_zero (lam : ℚ) :
    ¬ AlgebraicIndependent ℚ
      (Matrix.vecCons (kesselC lam 0) (Matrix.vecCons (kesselDerivC lam 0) Matrix.vecEmpty)) := by
  intro hind
  have htr : Transcendental ℚ (kesselC lam 0) := hind.transcendental (0 : Fin 2)
  have hval : kesselC lam 0 = 1 := by
    unfold kesselC evalC
    rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
    simp [kesselPS]
  rw [hval] at htr
  exact htr isAlgebraic_one

end

end PiTower.Round8SiegelKesselRationalParameter
