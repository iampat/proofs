import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8ExpBesselTripleAlgIndep
import PiTower.Verified.Round8GrowthTrick
import PiTower.Verified.Round8HomogeneousMonomialSystem
import PiTower.Verified.Round8MonomialSystemAndCount
import PiTower.Verified.Round8NfDependentRank
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfMonomialAndBaseChange
import PiTower.Verified.Round8NfSpecRelPrime
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Strike 8, track A: the lifting theorem over a number field and linear independence of values
# (leaf A5, Wave 40)

Scope. `E`-functions in the strict sense with coefficients in a number field `K` (`IsEFunK`),
solving a homogeneous linear system `T f' = A f` over `K[X]`; a point at which `T` does not vanish
and which is not `0`; and the hypothesis that some `f_j` does not vanish at the point.

Main statements.
* `lifting_K`: the lifting theorem (Beukers 2006) in the form "over a number field containing the
  point". For `a ≠ 0` in `K` with `T(a) ≠ 0`, every homogeneous polynomial over `K` vanishing at
  the values `f_i(a)` is the value at `X = a` of a homogeneous polynomial relation over `K[X]` of
  the same degree among the functions (`specRel`, from `Round8NfSpecRelPrime`).
* `linearIndependent_values_K`: functions linearly independent over `K[X]` have values at `a` that
  are linearly independent over `K`.
* `linearIndependent_values_algebraic`: the linear form over the algebraic numbers. At a nonzero
  algebraic point `α` with `T(α) ≠ 0`, the values are linearly independent over the algebraic
  numbers. It follows from the previous statement over a number field containing `K`, `α` and the
  coefficients of the relation.

Not proved here. The lifting statement for relations with coefficients outside `K` (over the
algebraic numbers only the linear case is given), `E`-functions in the wide sense, and the case
where all the `f_j` vanish at the point. The hypothesis "some `f_j` does not vanish" is
inherited from the rank theorem; it is a hypothesis of the method and no necessity is claimed.

Proof of `lifting_K`. By contradiction, with `P` of degree `e ≥ 1` vanishing at the values and not
a specialised relation. For each degree `n` let `S_n` be the homogeneous polynomials, `J_n` the
specialised relations and `I_n` the polynomials vanishing at the values, `J_n ≤ I_n ≤ S_n`, and
put `μ n = dim S_n - dim J_n`, `κ n = dim S_n - dim I_n`. Then
* `μ n ≤ [K:ℚ] κ n` (`finrank_sub_le`): in a free basis of the degree `n` part, `J_n` is the
  kernel of a map to `K^r`, the rank theorem for dependent families
  (`siegel_shidlovskii_rank_K_dependent`) bounds `r`, and values independent over `φ(K)` give
  monomials independent modulo `I_n`;
* `κ (n + e) + μ n ≤ μ (n + e)` (`finrank_add_le`): multiplication by `P` is injective, sends
  `S_n` into `I_(n+e)`, and meets `J_(n+e)` exactly in the image of `J_n`, by primality of the
  specialised relations (`specRel_mul_prime`);
* `μ 0 ≥ 1` and `μ n ≤ binom(n + m, m)`.
These contradict each other (`growth_trick`). The Hilbert polynomial is not used.

Controls. `o3_linearIndependent_values_needs_regular_point` (the hypothesis `T(a) ≠ 0`) and
`o3_specialised_relation_reducible_at_singular_point` (a relation whose value at a singular point
is a product; it shows only that). The point `0` must be excluded: see
`o3_lifting_needs_point_ne_zero` in `Round8NfShidlovskiiTrdegAndLifting`.
-/

namespace PiTower.Staging.W40A5LiftingK

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8NfEFunAlgebra (IsEFunK evalK)
open PiTower.Round8NfSpecRelPrime (specRel specRel_mul_prime)

/- ### Helpers ported from earlier leaves -/

private lemma algebraMap_poly {F : Type*} [Field F] (p : F[X]) :
    algebraMap F[X] F⟦X⟧ p = (p : F⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

private lemma isEFunK_aeval {K : Type*} [Field K] [NumberField K] {m : ℕ} (f : Fin m → K⟦X⟧)
    (hE : ∀ i, IsEFunK (f i)) (Q : MvPolynomial (Fin m) K[X]) :
    IsEFunK (MvPolynomial.aeval f Q) := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C, algebraMap_poly]
    exact PiTower.Round8NfEFunAlgebra.isEFunK_coe p
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hE i)

private lemma Rform_sub {K : Type*} [Field K] {r : ℕ} (h : Fin r → K⟦X⟧) (κ κ' : Fin r → K[X]) :
    Rform h (κ - κ') = Rform h κ - Rform h κ' := by
  unfold Rform
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply, Polynomial.coe_sub, sub_mul]

private lemma Rform_Rform {K : Type*} [Field K] {r s : ℕ} (h : Fin s → K⟦X⟧)
    (E : Fin r → Fin s → K[X])
    (c : Fin r → K[X]) :
    Rform (fun i => Rform h (E i)) c = Rform h (fun j => ∑ i, c i * E i j) := by
  unfold Rform
  have h1 : ∀ j, ((∑ i, c i * E i j : K[X]) : K⟦X⟧) = ∑ i, (c i : K⟦X⟧) * (E i j : K⟦X⟧) :=
    fun j => by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- A homogeneous polynomial is the sum of its monomials over an enumeration of the exponents of
its degree. -/
private lemma sum_monomial_coeff {R : Type*} [CommSemiring R] {m M δ : ℕ}
    (dμ : Fin M → (Fin m →₀ ℕ))
    (hdinj : Function.Injective dμ) (hdeg : ∀ μ, (dμ μ).degree = δ)
    (hdsurj : ∀ d : Fin m →₀ ℕ, d.degree = δ → ∃ μ, dμ μ = d) (P : MvPolynomial (Fin m) R)
    (hP : P.IsHomogeneous δ) :
    ∑ μ, MvPolynomial.monomial (dμ μ) (P.coeff (dμ μ)) = P := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hdd : d.degree = δ
  · obtain ⟨μ₀, hμ₀⟩ := hdsurj d hdd
    rw [Finset.sum_eq_single μ₀ (fun μ _ hμ => by
      have hne : ¬ dμ μ = d := fun h => hμ (hdinj (h.trans hμ₀.symm))
      simp only [hne, ↓reduceIte]) (fun h => absurd (Finset.mem_univ μ₀) h)]
    simp only [hμ₀, ↓reduceIte]
  · rw [hP.coeff_eq_zero hdd]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hne : ¬ dμ μ = d := fun h => hdd (by rw [← h]; exact hdeg μ)
    simp only [hne, ↓reduceIte]

/-- Evaluation at the functions of a sum of monomials. -/
private lemma aeval_sum_monomial {K : Type*} [Field K] {m M : ℕ} (f : Fin m → K⟦X⟧)
    (dμ : Fin M → (Fin m →₀ ℕ)) (ℓ : Fin M → K[X]) :
    MvPolynomial.aeval f (∑ μ, MvPolynomial.monomial (dμ μ) (ℓ μ)) =
      Rform (fun μ => ∏ i, f i ^ dμ μ i) ℓ := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, algebraMap_poly,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-- Value at `φ a` of a polynomial expression in strict `E`-functions. -/
private lemma evalK_aeval {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {r : ℕ}
    (u : Fin r → K⟦X⟧) (hE : ∀ j, IsEFunK (u j)) (a : K) (Q : MvPolynomial (Fin r) K[X]) :
    evalK φ (MvPolynomial.aeval u Q) (φ a) =
      MvPolynomial.eval₂ φ (fun j => evalK φ (u j) (φ a))
        (MvPolynomial.map (Polynomial.evalRingHom a) Q) := by
  rw [MvPolynomial.eval₂_map]
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C, algebraMap_poly, PiTower.Round8NfEFunAlgebra.evalK_coe,
      MvPolynomial.eval₂_C, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rfl
  | add p q hp hq =>
    rw [map_add, PiTower.Round8NfEFunAlgebra.evalK_add φ (isEFunK_aeval u hE p)
      (isEFunK_aeval u hE q), hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X, PiTower.Round8NfEFunAlgebra.evalK_mul φ
      (isEFunK_aeval u hE p) (hE j), hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

/-- The exponents of degree `n`, as finitely supported functions, along an enumeration. -/
private lemma exists_exponents {m M n : ℕ} (e : Fin M ≃ {v : Fin m → ℕ // ∑ i, v i = n}) :
    ∃ dμ : Fin M → (Fin m →₀ ℕ), (∀ μ i, dμ μ i = (e μ).1 i) ∧ (∀ μ, (dμ μ).degree = n) ∧
      Function.Injective dμ ∧ ∀ d : Fin m →₀ ℕ, d.degree = n → ∃ μ, dμ μ = d := by
  refine ⟨fun μ => Finsupp.equivFunOnFinite.symm (e μ).1, fun _ _ => rfl, fun μ => ?_,
    fun μ₁ μ₂ h => ?_, fun d hd => ?_⟩
  · rw [Finsupp.degree_eq_sum]
    exact (e μ).2
  · refine e.injective (Subtype.ext (funext fun i => ?_))
    exact DFunLike.congr_fun h i
  · refine ⟨e.symm ⟨⇑d, by rw [← Finsupp.degree_eq_sum]; exact hd⟩, ?_⟩
    ext i
    change (e (e.symm ⟨⇑d, _⟩)).1 i = d i
    rw [Equiv.apply_symm_apply]

/-- **Specialised relations in coordinates.** In a free basis `h_j = Rform g (Cc j)` of the span
of the monomials `g` of degree `n`, with `g_μ = Rform h (E μ)`, a homogeneous `P` of degree `n` is
a specialised relation at `a` if and only if its coefficient vector is killed by `E(a)`. -/
private lemma specRel_iff_coords {K : Type*} [Field K] {m M n r : ℕ} (f : Fin m → K⟦X⟧) (a : K)
    (dμ : Fin M → (Fin m →₀ ℕ)) (hdeg : ∀ μ, (dμ μ).degree = n) (hdinj : Function.Injective dμ)
    (hdsurj : ∀ d : Fin m →₀ ℕ, d.degree = n → ∃ μ, dμ μ = d)
    (Cc : Fin r → Fin M → K[X]) (E : Fin M → Fin r → K[X])
    (hgE : ∀ μ, (∏ i, f i ^ dμ μ i) =
      Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ dμ μ i) (Cc j)) (E μ))
    (hli : ∀ c : Fin r → K[X],
      Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ dμ μ i) (Cc j)) c = 0 → c = 0)
    (P : MvPolynomial (Fin m) K) (hP : P.IsHomogeneous n) :
    specRel f a n P ↔ ∀ j, ∑ μ, P.coeff (dμ μ) * (E μ j).eval a = 0 := by
  classical
  have hgfun : (fun μ : Fin M => ∏ i, f i ^ dμ μ i) =
      fun μ => Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ dμ μ i) (Cc j)) (E μ) :=
    funext hgE
  have hcoord : ∀ Q : MvPolynomial (Fin m) K[X], Q.IsHomogeneous n →
      MvPolynomial.aeval f Q =
        Rform (fun j => Rform (fun μ : Fin M => ∏ i, f i ^ dμ μ i) (Cc j))
          (fun j => ∑ μ, Q.coeff (dμ μ) * E μ j) := by
    intro Q hQ
    conv_lhs => rw [← sum_monomial_coeff dμ hdinj hdeg hdsurj Q hQ]
    rw [aeval_sum_monomial, ← Rform_Rform, ← hgfun]
  constructor
  · rintro ⟨Q, hQ, hQ0, hQP⟩ j
    have h1 := hli _ ((hcoord Q hQ).symm.trans hQ0)
    have h2 := congrArg (Polynomial.eval a) (congrFun h1 j)
    rw [Pi.zero_apply, Polynomial.eval_zero, Polynomial.eval_finsetSum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Polynomial.eval_mul, ← hQP, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom]
  · intro hpE
    refine ⟨∑ μ, MvPolynomial.monomial (dμ μ) (Polynomial.C (P.coeff (dμ μ)) -
      ∑ j, (∑ ν, Polynomial.C (P.coeff (dμ ν)) * E ν j) * Cc j μ), ?_, ?_, ?_⟩
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun μ _ =>
        MvPolynomial.isHomogeneous_monomial _ (hdeg μ)
    · rw [aeval_sum_monomial]
      have h3 : (fun μ => Polynomial.C (P.coeff (dμ μ)) -
          ∑ j, (∑ ν, Polynomial.C (P.coeff (dμ ν)) * E ν j) * Cc j μ) =
          (fun μ => Polynomial.C (P.coeff (dμ μ))) -
            fun μ => ∑ j, (∑ ν, Polynomial.C (P.coeff (dμ ν)) * E ν j) * Cc j μ := rfl
      rw [h3, Rform_sub, ← Rform_Rform, sub_eq_zero]
      conv_lhs => rw [hgfun]
      rw [Rform_Rform]
    · rw [map_sum]
      simp only [MvPolynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, hpE, zero_mul,
        Finset.sum_const_zero, sub_zero]
      exact sum_monomial_coeff dμ hdinj hdeg hdsurj P hP

/- ### The three graded pieces -/

/-- The specialised relations of degree `n`, as a `K`-subspace of the polynomials. -/
private def specSub {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (a : K) (n : ℕ) :
    Submodule K (MvPolynomial (Fin m) K) where
  carrier := {P | specRel f a n P}
  add_mem' := by
    rintro P P' ⟨Q, hQ, hQ0, rfl⟩ ⟨Q', hQ', hQ0', rfl⟩
    exact ⟨Q + Q', (MvPolynomial.homogeneousSubmodule _ _ n).add_mem hQ hQ',
      by rw [map_add, hQ0, hQ0', add_zero], map_add _ _ _⟩
  zero_mem' := ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _, map_zero _⟩
  smul_mem' := by
    rintro c P ⟨Q, hQ, hQ0, rfl⟩
    refine ⟨MvPolynomial.C (Polynomial.C c) * Q, ?_, ?_, ?_⟩
    · have h := (MvPolynomial.isHomogeneous_C (Fin m) (Polynomial.C c)).mul hQ
      rwa [zero_add] at h
    · rw [map_mul, hQ0, mul_zero]
    · rw [map_mul, MvPolynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        MvPolynomial.smul_eq_C_mul]

/-- The homogeneous polynomials of degree `n` vanishing at the point `w`, as a `K`-subspace. -/
private def valSub {K : Type*} [Field K] {m : ℕ} (φ : K →+* ℂ) (w : Fin m → ℂ) (n : ℕ) :
    Submodule K (MvPolynomial (Fin m) K) where
  carrier := {P | P.IsHomogeneous n ∧ MvPolynomial.eval₂ φ w P = 0}
  add_mem' := by
    rintro P P' ⟨hP, hP0⟩ ⟨hP', hP0'⟩
    exact ⟨(MvPolynomial.homogeneousSubmodule _ _ n).add_mem hP hP',
      by rw [MvPolynomial.eval₂_add, hP0, hP0', add_zero]⟩
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ _, MvPolynomial.eval₂_zero _ _⟩
  smul_mem' := by
    rintro c P ⟨hP, hP0⟩
    exact ⟨(MvPolynomial.homogeneousSubmodule _ _ n).smul_mem c hP,
      by rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, hP0, mul_zero]⟩

private lemma specRel_isHomogeneous {K : Type*} [Field K] {m : ℕ} {f : Fin m → K⟦X⟧} {a : K} {n : ℕ}
    {P : MvPolynomial (Fin m) K} (h : specRel f a n P) : P.IsHomogeneous n := by
  obtain ⟨Q, hQ, -, rfl⟩ := h
  exact hQ.map _

private lemma specSub_le_hom {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (a : K) (n : ℕ) :
    specSub f a n ≤ MvPolynomial.homogeneousSubmodule (Fin m) K n :=
  fun _ h => specRel_isHomogeneous h

private lemma valSub_le_hom {K : Type*} [Field K] {m : ℕ} (φ : K →+* ℂ) (w : Fin m → ℂ) (n : ℕ) :
    valSub φ w n ≤ MvPolynomial.homogeneousSubmodule (Fin m) K n :=
  fun _ h => h.1

/-- A specialised relation vanishes at the values. -/
private lemma specSub_le_valSub {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (a : K) (n : ℕ) :
    specSub f a n ≤ valSub φ (fun j => evalK φ (f j) (φ a)) n := by
  intro P hP
  refine ⟨specRel_isHomogeneous hP, ?_⟩
  obtain ⟨Q, -, hQ0, rfl⟩ := hP
  rw [← evalK_aeval φ f hE a Q, hQ0]
  simp [evalK]

/-- Multiplying a specialised relation by a homogeneous polynomial gives one. -/
private lemma specRel_mul_right {K : Type*} [Field K] {m : ℕ} {f : Fin m → K⟦X⟧} {a : K} {n e : ℕ}
    {R P : MvPolynomial (Fin m) K} (hR : specRel f a n R) (hP : P.IsHomogeneous e) :
    specRel f a (n + e) (R * P) := by
  obtain ⟨Q, hQ, hQ0, rfl⟩ := hR
  refine ⟨Q * MvPolynomial.map Polynomial.C P, hQ.mul (hP.map _), ?_, ?_⟩
  · rw [map_mul, hQ0, zero_mul]
  · rw [map_mul, MvPolynomial.map_map]
    congr 1
    have h1 : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id K :=
      RingHom.ext fun c => by simp
    rw [h1, MvPolynomial.map_id]

/-- The constant `1` is not a specialised relation of degree `0`. -/
private lemma not_specRel_zero_one {K : Type*} [Field K] {m : ℕ} (f : Fin m → K⟦X⟧) (a : K) :
    ¬ specRel f a 0 (1 : MvPolynomial (Fin m) K) := by
  rintro ⟨Q, hQ, hQ0, hQ1⟩
  have h1 : Q = MvPolynomial.C (Q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hQ.totalDegree_le)
  rw [h1, MvPolynomial.aeval_C, algebraMap_poly, Polynomial.coe_eq_zero_iff] at hQ0
  rw [h1, hQ0, map_zero, map_zero] at hQ1
  exact zero_ne_one hQ1

/- ### Dimension of the homogeneous part -/

/-- The homogeneous polynomials of degree `n` in `m` variables form a space of finite dimension
at most `binom(n + m, m)`. -/
private lemma finrank_homogeneous_le (K : Type*) [Field K] (m n : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin m) K n) ∧
      Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) ≤ (n + m).choose m := by
  classical
  have hcard := PiTower.Round8MonomialSystemAndCount.nat_card_monomials_le m n
  have hfin : Finite {v : Fin m → ℕ // ∑ i, v i ≤ n} :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard]
      exact (Nat.choose_pos (Nat.le_add_left m n)).ne')
  have hinj : Function.Injective
      (fun v : {v : Fin m → ℕ // ∑ i, v i = n} =>
        (⟨v.1, v.2.le⟩ : {v : Fin m → ℕ // ∑ i, v i ≤ n})) :=
    fun v₁ v₂ h => Subtype.ext (congrArg (fun x : {v : Fin m → ℕ // ∑ i, v i ≤ n} => x.1) h)
  have hfin' : Finite {v : Fin m → ℕ // ∑ i, v i = n} := Finite.of_injective _ hinj
  have hle : Nat.card {v : Fin m → ℕ // ∑ i, v i = n} ≤ (n + m).choose m := by
    rw [← hcard]
    exact Nat.card_le_card_of_injective _ hinj
  let _ : Fintype {v : Fin m → ℕ // ∑ i, v i = n} := Fintype.ofFinite _
  let b : {v : Fin m → ℕ // ∑ i, v i = n} → MvPolynomial (Fin m) K :=
    fun v => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v.1) 1
  have hspan : MvPolynomial.homogeneousSubmodule (Fin m) K n ≤
      Submodule.span K (Set.range b) := by
    intro P hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdd : d.degree = n := by
      by_contra hcon
      exact MvPolynomial.mem_support_iff.mp hd
        (MvPolynomial.IsHomogeneous.coeff_eq_zero hP hcon)
    have h1 : MvPolynomial.monomial d (P.coeff d) =
        P.coeff d • b ⟨⇑d, by rw [← Finsupp.degree_eq_sum]; exact hdd⟩ := by
      change _ = P.coeff d • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ⇑d) 1
      rw [Finsupp.equivFunOnFinite_symm_coe, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hfd : FiniteDimensional K (Submodule.span K (Set.range b)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range b)
  refine ⟨Submodule.finiteDimensional_of_le hspan, ?_⟩
  calc Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n)
      ≤ Module.finrank K (Submodule.span K (Set.range b)) := Submodule.finrank_mono hspan
    _ ≤ Fintype.card {v : Fin m → ℕ // ∑ i, v i = n} := finrank_range_le_card b
    _ = Nat.card {v : Fin m → ℕ // ∑ i, v i = n} := Nat.card_eq_fintype_card.symm
    _ ≤ (n + m).choose m := hle

/-- Rank and nullity on a subspace: the part of a subspace `S` outside the kernel of a map to
`K^r` has dimension at most `r`. -/
private lemma finrank_le_inf_ker_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}
    (S : Submodule K V) [FiniteDimensional K S] (Θ : V →ₗ[K] (Fin r → K)) :
    Module.finrank K S ≤ Module.finrank K ↥(S ⊓ LinearMap.ker Θ) + r := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Θ.domRestrict S)
  have h2 : Module.finrank K (LinearMap.range (Θ.domRestrict S)) ≤ r := by
    have h := Submodule.finrank_le (LinearMap.range (Θ.domRestrict S))
    rwa [Module.finrank_fin_fun] at h
  let ψ : LinearMap.ker (Θ.domRestrict S) →ₗ[K] ↥(S ⊓ LinearMap.ker Θ) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ : Function.Injective ψ := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(S ⊓ LinearMap.ker Θ) => (z : V)) h))
  have h3 := LinearMap.finrank_le_finrank_of_injective hψ
  omega

/- ### The two inequalities of the growth argument -/

/-- **Rank bound in degree `n`.** The codimension of the specialised relations in the homogeneous
part is at most `[K:ℚ]` times the codimension of the relations among the values. -/
private lemma finrank_sub_le {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (f j) (φ a) ≠ 0) (n : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) -
        Module.finrank K (specSub f a n) ≤
      Module.finrank ℚ K * (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) -
        Module.finrank K (valSub φ (fun j => evalK φ (f j) (φ a)) n)) := by
  classical
  obtain ⟨hfd, -⟩ := finrank_homogeneous_le K m n
  obtain ⟨M, e, AN, hsys⟩ :=
    PiTower.Round8HomogeneousMonomialSystem.homogeneous_monomial_system f T A hode n
  obtain ⟨dμ, hdμ, hdeg, hdinj, hdsurj⟩ := exists_exponents e
  have hsys' : ∀ μ : Fin M, (T : K⟦X⟧) * PowerSeries.derivative (∏ i, f i ^ dμ μ i) =
      ∑ μ' : Fin M, (AN μ μ' : K⟦X⟧) * ∏ i, f i ^ dμ μ' i := by
    intro μ
    simp only [hdμ]
    exact hsys μ
  obtain ⟨r, Cc, E, Ah, hgE, hli, -, -⟩ :=
    PiTower.Round8NfDependentRank.exists_free_basis_same_T
      (fun μ : Fin M => ∏ i, f i ^ dμ μ i) T AN hsys'
  have hgEF : ∀ μ : Fin M, IsEFunK (∏ i, f i ^ dμ μ i) := fun μ =>
    PiTower.Round8NfEFunAlgebra.IsEFunK.prod_pow hE _
  -- the specialised relations are the kernel of `p ↦ p E(a)` on the homogeneous part
  let Θ : MvPolynomial (Fin m) K →ₗ[K] (Fin r → K) :=
    LinearMap.pi fun j => ∑ μ, (E μ j).eval a • MvPolynomial.lcoeff K (dμ μ)
  have hΘ : ∀ P j, Θ P j = ∑ μ, P.coeff (dμ μ) * (E μ j).eval a := by
    intro P j
    simp only [Θ, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      MvPolynomial.lcoeff_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hJ : specSub f a n =
      MvPolynomial.homogeneousSubmodule (Fin m) K n ⊓ LinearMap.ker Θ := by
    ext P
    constructor
    · intro hP
      have hPh := specRel_isHomogeneous hP
      refine ⟨hPh, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext j
      rw [hΘ]
      exact (specRel_iff_coords f a dμ hdeg hdinj hdsurj Cc E hgE hli P hPh).mp hP j
    · rintro ⟨hPh, hPk⟩
      refine (specRel_iff_coords f a dμ hdeg hdinj hdsurj Cc E hgE hli P hPh).mpr fun j => ?_
      rw [← hΘ]
      exact congrFun (LinearMap.mem_ker.mp hPk) j
  have h1 : Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) ≤
      Module.finrank K (specSub f a n) + r := by
    rw [hJ]
    exact finrank_le_inf_ker_add _ Θ
  -- the rank theorem for dependent families
  have hvg : ∃ μ : Fin M, evalK φ (∏ i, f i ^ dμ μ i) (φ a) ≠ 0 := by
    obtain ⟨j, hj⟩ := hv
    obtain ⟨μ, hμ⟩ := hdsurj (Finsupp.single j n) (Finsupp.degree_single j n)
    refine ⟨μ, ?_⟩
    rw [PiTower.Round8NfEFunAlgebra.evalK_prod_pow φ hE, hμ,
      Fintype.prod_eq_single j (fun i hi => by
        rw [Finsupp.single_eq_of_ne hi, pow_zero]), Finsupp.single_eq_same]
    exact pow_ne_zero n hj
  have h2 := PiTower.Round8NfDependentRank.siegel_shidlovskii_rank_K_dependent φ
    (fun μ : Fin M => ∏ i, f i ^ dμ μ i) hgEF T AN hsys' a ha0 hTa hvg r Cc hli
  -- independent values give independent monomials outside the relations among the values
  have hv_eq : ∀ μ : Fin M, MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a))
      (MvPolynomial.monomial (dμ μ) (1 : K)) = evalK φ (∏ i, f i ^ dμ μ i) (φ a) := by
    intro μ
    rw [MvPolynomial.eval₂_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      PiTower.Round8NfEFunAlgebra.evalK_prod_pow φ hE]
  have hfsp : Module.Finite φ.fieldRange (Submodule.span φ.fieldRange
      (Set.range fun μ : Fin M => evalK φ (∏ i, f i ^ dμ μ i) (φ a))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  obtain ⟨b, hbmem, -, hbli⟩ := Submodule.exists_fun_fin_finrank_span_eq φ.fieldRange
    (Set.range fun μ : Fin M => evalK φ (∏ i, f i ^ dμ μ i) (φ a))
  choose μk hμk using hbmem
  have hμk' : ∀ k, evalK φ (∏ i, f i ^ dμ (μk k) i) (φ a) = b k := hμk
  let Lm : (Fin (Module.finrank φ.fieldRange (Submodule.span φ.fieldRange
      (Set.range fun μ : Fin M => evalK φ (∏ i, f i ^ dμ μ i) (φ a)))) → K) →ₗ[K]
      MvPolynomial (Fin m) K :=
    Fintype.linearCombination K (fun k => MvPolynomial.monomial (dμ (μk k)) (1 : K))
  have hLm : ∀ c, MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a)) (Lm c) =
      ∑ k, φ (c k) * b k := by
    intro c
    rw [Fintype.linearCombination_apply, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hv_eq, hμk']
  have hkey : ∀ c, MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a)) (Lm c) = 0 → c = 0 := by
    intro c hc
    rw [hLm] at hc
    have h3 := Fintype.linearIndependent_iff.mp hbli
      (fun k => (⟨φ (c k), RingHom.mem_fieldRange.mpr ⟨_, rfl⟩⟩ : φ.fieldRange)) hc
    funext k
    exact (map_eq_zero φ).mp (congrArg Subtype.val (h3 k))
  have hLinj : Function.Injective Lm := (injective_iff_map_eq_zero Lm).mpr fun c hc =>
    hkey c (by rw [hc]; exact MvPolynomial.eval₂_zero _ _)
  have hU : Module.finrank K (LinearMap.range Lm) = Module.finrank φ.fieldRange
      (Submodule.span φ.fieldRange
        (Set.range fun μ : Fin M => evalK φ (∏ i, f i ^ dμ μ i) (φ a))) := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_fin_fun]
  have hUS : LinearMap.range Lm ≤ MvPolynomial.homogeneousSubmodule (Fin m) K n := by
    rintro _ ⟨c, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (MvPolynomial.isHomogeneous_monomial _ (hdeg _))
  have hUI : LinearMap.range Lm ⊓ valSub φ (fun j => evalK φ (f j) (φ a)) n = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨c, rfl⟩, -, hx0⟩
    rw [hkey c hx0, map_zero]
    exact Submodule.zero_mem _
  have hfU : FiniteDimensional K (LinearMap.range Lm) := Submodule.finiteDimensional_of_le hUS
  have hfI : FiniteDimensional K (valSub φ (fun j => evalK φ (f j) (φ a)) n) :=
    Submodule.finiteDimensional_of_le (valSub_le_hom φ _ n)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Lm)
    (valSub φ (fun j => evalK φ (f j) (φ a)) n)
  rw [hUI, finrank_bot, add_zero, hU] at h4
  have h5 : Module.finrank K ↥(LinearMap.range Lm ⊔ valSub φ (fun j => evalK φ (f j) (φ a)) n) ≤
      Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) :=
    Submodule.finrank_mono (sup_le hUS (valSub_le_hom φ _ n))
  calc Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) -
        Module.finrank K (specSub f a n) ≤ r := by omega
    _ ≤ Module.finrank ℚ K * Module.finrank φ.fieldRange (Submodule.span φ.fieldRange
        (Set.range fun μ : Fin M => evalK φ (∏ i, f i ^ dμ μ i) (φ a))) := h2
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Multiplication by a form outside the specialised relations.** If `P` of degree `e` vanishes
at the values and is not a specialised relation, multiplication by `P` embeds the homogeneous part
of degree `δ` modulo specialised relations into the relations among the values of degree `δ + e`
modulo specialised relations. Primality of the specialised relations is used here. -/
private lemma finrank_add_le {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (a : K) (hTa : T.eval a ≠ 0) {e : ℕ} {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous e)
    (hP0 : MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a)) P = 0)
    (hPn : ¬ specRel f a e P) (δ : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K δ) +
        Module.finrank K (specSub f a (δ + e)) ≤
      Module.finrank K (valSub φ (fun j => evalK φ (f j) (φ a)) (δ + e)) +
        Module.finrank K (specSub f a δ) := by
  classical
  have hfS : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin m) K δ) :=
    (finrank_homogeneous_le K m δ).1
  have hfS' : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin m) K (δ + e)) :=
    (finrank_homogeneous_le K m (δ + e)).1
  have hfJ' : FiniteDimensional K (specSub f a (δ + e)) :=
    Submodule.finiteDimensional_of_le (specSub_le_hom f a (δ + e))
  have hfI' : FiniteDimensional K (valSub φ (fun j => evalK φ (f j) (φ a)) (δ + e)) :=
    Submodule.finiteDimensional_of_le (valSub_le_hom φ _ (δ + e))
  have hPne : P ≠ 0 := fun h => hPn (h ▸ (specSub f a e).zero_mem)
  have hMinj : Function.Injective (LinearMap.mulRight K P) := mul_left_injective₀ hPne
  have hU : Module.finrank K ((MvPolynomial.homogeneousSubmodule (Fin m) K δ).map
      (LinearMap.mulRight K P)) =
      Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K δ) :=
    (Submodule.equivMapOfInjective _ hMinj _).finrank_eq.symm
  have hJU : Module.finrank K ((specSub f a δ).map (LinearMap.mulRight K P)) =
      Module.finrank K (specSub f a δ) :=
    (Submodule.equivMapOfInjective _ hMinj _).finrank_eq.symm
  have hinf : (MvPolynomial.homogeneousSubmodule (Fin m) K δ).map (LinearMap.mulRight K P) ⊓
      specSub f a (δ + e) = (specSub f a δ).map (LinearMap.mulRight K P) := by
    ext x
    constructor
    · rintro ⟨⟨R, hR, rfl⟩, hx⟩
      rw [SetLike.mem_coe, LinearMap.mulRight_apply] at hx
      rcases specRel_mul_prime f hE T A hode a hTa hR hP hx with h | h
      · exact ⟨R, h, rfl⟩
      · exact absurd h hPn
    · rintro ⟨R, hR, rfl⟩
      exact ⟨⟨R, specRel_isHomogeneous hR, rfl⟩, specRel_mul_right hR hP⟩
  have hsup : (MvPolynomial.homogeneousSubmodule (Fin m) K δ).map (LinearMap.mulRight K P) ⊔
      specSub f a (δ + e) ≤ valSub φ (fun j => evalK φ (f j) (φ a)) (δ + e) := by
    refine sup_le ?_ (specSub_le_valSub φ f hE a (δ + e))
    rintro _ ⟨R, hR, rfl⟩
    exact ⟨MvPolynomial.IsHomogeneous.mul hR hP,
      by rw [LinearMap.mulRight_apply, MvPolynomial.eval₂_mul, hP0, mul_zero]⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    ((MvPolynomial.homogeneousSubmodule (Fin m) K δ).map (LinearMap.mulRight K P))
    (specSub f a (δ + e))
  rw [hinf, hJU, hU] at h1
  have h2 := Submodule.finrank_mono hsup
  omega

/-- **Lifting theorem (Beukers 2006) over a number field containing the point.** Let
`f_1, …, f_m` be strict `E`-functions over a number field `K` solving `T f' = A f`, and let
`a ≠ 0` in `K` with `T(a) ≠ 0` be a point at which some `f_j` does not vanish. Every homogeneous
polynomial `P` over `K` vanishing at the values `f_i(a)` is the value at `X = a` of a homogeneous
polynomial relation over `K[X]` of the same degree among the functions. -/
theorem lifting_K {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (f j) (φ a) ≠ 0)
    (δ : ℕ) (P : MvPolynomial (Fin m) K) (hP : P.IsHomogeneous δ)
    (hval : MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a)) P = 0) :
    specRel f a δ P := by
  classical
  by_contra hns
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · apply hns
    have h1 : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.totalDegree_le)
    rw [h1, MvPolynomial.eval₂_C] at hval
    rw [h1, (map_eq_zero φ).mp hval, map_zero]
    exact (specSub f a 0).zero_mem
  · refine PiTower.Round8GrowthTrick.growth_trick (Module.finrank ℚ K) δ m hδ
      (fun n => Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) -
        Module.finrank K (specSub f a n))
      (fun n => Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) -
        Module.finrank K (valSub φ (fun j => evalK φ (f j) (φ a)) n)) ?_ ?_ ?_ ?_
    · have hfd := (finrank_homogeneous_le K m 0).1
      have hlt : specSub f a 0 < MvPolynomial.homogeneousSubmodule (Fin m) K 0 :=
        lt_of_le_of_ne (specSub_le_hom f a 0) fun h =>
          not_specRel_zero_one f a
            (show (1 : MvPolynomial (Fin m) K) ∈ specSub f a 0 from
              h ▸ MvPolynomial.isHomogeneous_one (Fin m) K)
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      change 1 ≤ Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K 0) -
        Module.finrank K (specSub f a 0)
      omega
    · intro n
      exact (Nat.sub_le _ _).trans (finrank_homogeneous_le K m n).2
    · intro n
      exact finrank_sub_le φ f hE T A hode a ha0 hTa hv n
    · intro n
      have hfS := (finrank_homogeneous_le K m n).1
      have hfS' := (finrank_homogeneous_le K m (n + δ)).1
      have hfI' : FiniteDimensional K (valSub φ (fun j => evalK φ (f j) (φ a)) (n + δ)) :=
        Submodule.finiteDimensional_of_le (valSub_le_hom φ _ (n + δ))
      have h1 := finrank_add_le φ f hE T A hode a hTa hP hval hns n
      have h2 := Submodule.finrank_mono (specSub_le_hom f a n)
      have h3 := Submodule.finrank_mono (specSub_le_valSub φ f hE a (n + δ))
      have h4 := Submodule.finrank_mono (valSub_le_hom φ (fun j => evalK φ (f j) (φ a)) (n + δ))
      change (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K (n + δ)) -
          Module.finrank K (valSub φ (fun j => evalK φ (f j) (φ a)) (n + δ))) +
        (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K n) -
          Module.finrank K (specSub f a n)) ≤
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin m) K (n + δ)) -
          Module.finrank K (specSub f a (n + δ))
      omega

/- ### Linear independence of the values -/

/-- An exponent of degree `1` is a unit vector. -/
private lemma exists_single_of_degree_one {m : ℕ} (d : Fin m →₀ ℕ) (hd : d.degree = 1) :
    ∃ j, Finsupp.single j 1 = d := by
  classical
  rw [Finsupp.degree_eq_sum] at hd
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero fun i _ => hcon i] at hd
    exact zero_ne_one hd
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => d i) (Finset.mem_univ j)
  rw [hd] at hsplit
  have hrest : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  refine ⟨j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hij]
    exact (Finset.sum_eq_zero_iff.mp hrest i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).symm

/-- A monomial with a unit exponent vector is a variable. -/
private lemma prod_pow_single {R : Type*} [CommMonoid R] {m : ℕ} (g : Fin m → R) (j : Fin m) :
    ∏ i, g i ^ (Finsupp.single j 1 : Fin m →₀ ℕ) i = g j := by
  classical
  rw [Fintype.prod_eq_single j (fun i hi => by
    rw [Finsupp.single_eq_of_ne hi, pow_zero]), Finsupp.single_eq_same, pow_one]

/-- **Linear independence of the values over `K`.** Strict `E`-functions over a number field `K`
that are linearly independent over `K[X]` and solve `T f' = A f` have values at a point `a ≠ 0`
of `K` with `T(a) ≠ 0` that are linearly independent over `K` (some value being nonzero). This is
the degree one case of the lifting theorem. -/
theorem linearIndependent_values_K {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (hli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (f j) (φ a) ≠ 0)
    (c : Fin m → K) (hc : ∑ j, φ (c j) * evalK φ (f j) (φ a) = 0) : c = 0 := by
  classical
  have hdeg : ∀ j : Fin m, (Finsupp.single j 1 : Fin m →₀ ℕ).degree = 1 := fun j =>
    Finsupp.degree_single j 1
  have hdinj : Function.Injective (fun j : Fin m => (Finsupp.single j 1 : Fin m →₀ ℕ)) :=
    Finsupp.single_left_injective one_ne_zero
  have hPh : (∑ j, MvPolynomial.monomial (Finsupp.single j 1) (c j) :
      MvPolynomial (Fin m) K).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      MvPolynomial.isHomogeneous_monomial _ (hdeg j)
  have hval : MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a))
      (∑ j, MvPolynomial.monomial (Finsupp.single j 1) (c j)) = 0 := by
    rw [MvPolynomial.eval₂_sum, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      prod_pow_single]
  obtain ⟨Q, hQ, hQ0, hQP⟩ := lifting_K φ f hE T A hode a ha0 hTa hv 1 _ hPh hval
  have h1 : MvPolynomial.aeval f Q =
      Rform f (fun j => Q.coeff (Finsupp.single j 1)) := by
    conv_lhs => rw [← sum_monomial_coeff (fun j : Fin m => (Finsupp.single j 1 : Fin m →₀ ℕ))
      hdinj hdeg exists_single_of_degree_one Q hQ]
    rw [aeval_sum_monomial]
    congr 1
    funext j
    exact prod_pow_single f j
  have hq := hli _ (h1.symm.trans hQ0)
  funext j
  have h2 := congrArg (fun R : MvPolynomial (Fin m) K => R.coeff (Finsupp.single j 1)) hQP
  simp only [MvPolynomial.coeff_map, Polynomial.coe_evalRingHom, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial] at h2
  rw [congrFun hq j, Pi.zero_apply, Polynomial.eval_zero,
    Finset.sum_eq_single j (fun i _ hi => by
      have hne : ¬ (Finsupp.single i 1 : Fin m →₀ ℕ) = Finsupp.single j 1 :=
        fun h => hi (hdinj h)
      simp only [hne, ↓reduceIte]) (fun h => absurd (Finset.mem_univ j) h)] at h2
  simp only [↓reduceIte] at h2
  rw [Pi.zero_apply, ← h2]

/-- Mapping coefficients commutes with the embedding of polynomials into power series. -/
private lemma map_coe_poly {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (p : F[X]) :
    PowerSeries.map ψ (p : F⟦X⟧) = ((p.map ψ : L[X]) : L⟦X⟧) := by
  ext n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]

/-- Mapping coefficients commutes with the formal derivative. -/
private lemma map_derivative {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (g : F⟦X⟧) :
    PowerSeries.map ψ (PowerSeries.derivative g) =
      PowerSeries.derivative (PowerSeries.map ψ g) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast,
    map_one]

/-- **Beukers (2006), linear form.** Strict `E`-functions over a number field that are linearly
independent over `K[X]` and solve `T f' = A f` have values at a nonzero algebraic point `α` with
`T(α) ≠ 0` that are linearly independent over the algebraic numbers (some value being nonzero). -/
theorem linearIndependent_values_algebraic {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {m : ℕ} (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X])
    (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (hli : ∀ g : Fin m → K[X], Rform f g = 0 → g = 0)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : (T.map φ).eval α ≠ 0)
    (hv : ∃ j, evalK φ (f j) α ≠ 0)
    (c : Fin m → ℂ) (hc : ∀ j, IsAlgebraic ℚ (c j)) (h : ∑ j, c j * evalK φ (f j) α = 0) :
    c = 0 := by
  classical
  obtain ⟨L, hfd, ψ, hψ, hS⟩ :=
    PiTower.Round8NfMonomialAndBaseChange.exists_numberField_containing φ
      (insert α (Finset.univ.image c)) (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hα
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
          exact hc j)
  obtain ⟨a, ha⟩ := hS α (Finset.mem_insert_self _ _)
  choose γ hγ using fun j => hS (c j)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ j)))
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  have hcomp : (algebraMap L ℂ).comp ψ = φ := RingHom.ext fun x => hψ x
  have haα : algebraMap L ℂ a = α := ha
  have ha0 : a ≠ 0 := by
    intro h0
    apply hα0
    rw [← haα, h0, map_zero]
  have hTa : (T.map ψ).eval a ≠ 0 := by
    intro h0
    apply hTα
    have h1 := congrArg (algebraMap L ℂ) h0
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map,
      hcomp, haα] at h1
    exact h1
  have hodeL : ∀ i, ((T.map ψ : L[X]) : L⟦X⟧) * PowerSeries.derivative (PowerSeries.map ψ (f i)) =
      ∑ j, (((A.map (Polynomial.map ψ)) i j : L[X]) : L⟦X⟧) * PowerSeries.map ψ (f j) := by
    intro i
    have h1 := congrArg (PowerSeries.map ψ) (hode i)
    rw [map_mul, map_sum, map_coe_poly, map_derivative] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_coe_poly, Matrix.map_apply]
  have hev : ∀ j, evalK (algebraMap L ℂ) (PowerSeries.map ψ (f j)) (algebraMap L ℂ a) =
      evalK φ (f j) α := fun j => by
    rw [PiTower.Round8NfMonomialAndBaseChange.evalK_map, hcomp, haα]
  have key := linearIndependent_values_K (algebraMap L ℂ) (fun i => PowerSeries.map ψ (f i))
    (fun i => PiTower.Round8NfMonomialAndBaseChange.isEFunK_map ψ (hE i)) (T.map ψ)
    (A.map (Polynomial.map ψ)) hodeL
    (PiTower.Round8NfMonomialAndBaseChange.linear_independence_base_change_field ψ f hli)
    a ha0 hTa (by
      obtain ⟨j, hj⟩ := hv
      exact ⟨j, by rw [hev]; exact hj⟩) γ (by
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hev]
        congr 1
        exact hγ j)
  funext j
  rw [← hγ j, congrFun key j]
  rfl

/- ### O3 controls -/

/-- The exponential series is transcendental over `ℚ[X]`. -/
private lemma transcendental_exp : Transcendental ℚ[X] (PowerSeries.exp ℚ) := by
  have h2 : AlgebraicIndependent ℚ[X] (fun _ : Fin 1 => PowerSeries.exp ℚ) := by
    have h := PiTower.Round8ExpBesselTripleAlgIndep.exp_bessel_triple_algIndep_fun.comp
      (fun _ : Fin 1 => (0 : Fin 3)) (fun _ _ _ => Subsingleton.elim _ _)
    convert h using 1
    exact funext fun _ => rfl
  rw [algebraicIndependent_unique_type_iff] at h2
  exact h2

/-- **Control: a relation over `ℚ[X]` can specialise to a product at a singular point.** The
polynomial `Y₀ Y₁ - (X - 1) Y₂²` has value `Y₀ Y₁` at `X = 1`. It is a relation among
`((X - 1) exp X, exp (-X), 1)`, a family with a system singular at `1`; that fact is not proved
here, and neither is the failure of primality: this statement shows only the specialisation. -/
theorem o3_specialised_relation_reducible_at_singular_point :
    MvPolynomial.map (Polynomial.evalRingHom (1 : ℚ))
      (MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.C (Polynomial.X - 1) * MvPolynomial.X 2 ^ 2 :
        MvPolynomial (Fin 3) ℚ[X]) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp

/-- **Control: `T(a) ≠ 0` cannot be dropped in the linear independence of values.** The pair
`((X - 1) exp X, 1)` is linearly independent over `ℚ[X]`, the value of the second function at `1`
is nonzero, and the value of the first at `1` is `0`, so `c = (1, 0)` is a nontrivial relation
among the values. The pair solves `(X - 1) y' = diag(X, 0) y` with `T(1) = 0`; the first
component of that system and the fact that `(X - 1) exp X` is a strict `E`-function are
`o3_rank_needs_regular_point`, and the second component is the constant `1`. -/
theorem o3_linearIndependent_values_needs_regular_point :
    (∀ g : Fin 2 → ℚ[X],
      Rform (Matrix.vecCons (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ)
        (Matrix.vecCons (1 : ℚ⟦X⟧) Matrix.vecEmpty)) g = 0 → g = 0) ∧
      evalK (algebraMap ℚ ℂ) (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) 1 = 0 ∧
      evalK (algebraMap ℚ ℂ) (1 : ℚ⟦X⟧) 1 ≠ 0 := by
  refine ⟨fun g hg => ?_, PiTower.Round8NfDependentRank.o3_subfamily_value_vanishes.1, ?_⟩
  · have h1 : (g 0 : ℚ⟦X⟧) * (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) +
        (g 1 : ℚ⟦X⟧) = 0 := by
      have h := hg
      unfold Rform at h
      rw [Fin.sum_univ_two] at h
      simpa using h
    have hp : Polynomial.aeval (PowerSeries.exp ℚ)
        (Polynomial.C (g 1) + Polynomial.C (g 0 * (Polynomial.X - 1)) * Polynomial.X :
          Polynomial ℚ[X]) = 0 := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        algebraMap_poly, algebraMap_poly, Polynomial.coe_mul, ← h1]
      ring
    have hp0 := (transcendental_iff.mp transcendental_exp) _ hp
    have c0 : g 1 = 0 := by
      have h := congrArg (fun q : Polynomial ℚ[X] => q.coeff 0) hp0
      simpa using h
    have c1 : g 0 * (Polynomial.X - 1) = 0 := by
      have h := congrArg (fun q : Polynomial ℚ[X] => q.coeff 1) hp0
      simpa using h
    have hX : (Polynomial.X - 1 : ℚ[X]) ≠ 0 := by
      intro h
      have h2 := congrArg (Polynomial.eval (0 : ℚ)) h
      simp at h2
    have g0 : g 0 = 0 := (mul_eq_zero.mp c1).resolve_right hX
    funext j
    fin_cases j
    · exact g0
    · exact c0
  · rw [PiTower.Round8NfEFunAlgebra.evalK_one]
    exact one_ne_zero

end

end PiTower.Staging.W40A5LiftingK
