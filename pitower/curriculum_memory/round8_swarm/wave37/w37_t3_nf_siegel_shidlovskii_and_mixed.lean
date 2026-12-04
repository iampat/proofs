import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8KesselEFunAndOde
import PiTower.Verified.Round8MixedExpKesselFunAndO3
import PiTower.Verified.Round8MonomialSystemAndCount
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfMonomialAndBaseChange
import PiTower.Verified.Round8NfSiegelShidlovskiiRank
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# The Siegel-Shidlovskii theorem over a number field, and exponentials with a Bessel pair

Staging module for Strike 7, leaf W37-T3.

Scope. `E`-functions in the strict sense with coefficients in a number field `K` (`IsEFunK`), in
the algebraically independent case. The transcendence degree equality for dependent families,
full linear independence over `K` and the lifting of relations (Beukers 2006) are not proved here.

Main results.
* `siegel_shidlovskii_alg_indep_K_of_mem`: functions algebraically independent over `K[X]` and
  solving `T f' = b + A f` have algebraically independent values at every `a ≠ 0` in `K` with
  `T(a) ≠ 0`.
* `siegel_shidlovskii_alg_indep_K`: the same at every nonzero algebraic number `α` that is not a
  zero of `T`.
* `mixed_exp_kessel_values_algIndep`: for algebraic `β_1, …, β_k` linearly independent over `ℚ`,
  a rational `lam` that is neither a negative integer nor half of an odd integer, and a nonzero
  algebraic `α`, the numbers `e^{β_1}, …, e^{β_k}, K_lam(α), K_lam'(α)` are algebraically
  independent over `ℚ`; `trdeg_mixed_exp_kessel_ge` is the transcendence degree form.
* `algIndep_exp_sqrt_two_exp_sqrt_three_besselJ_sqrt_five`: `e^{√2}`, `e^{√3}`, `J_0(√5)`,
  `J_1(√5)` are algebraically independent over `ℚ`.
* Controls: `o3_mixed_needs_not_half` (the hypothesis on half-integers cannot be dropped),
  `o3_alg_indep_K_needs_alpha_ne_zero` (the point `0` must be excluded).

Proofs. The first theorem is the monomial lift of
`Round8SiegelShidlovskiiAndBessel.siegel_shidlovskii_alg_indep` on top of
`siegel_shidlovskii_relation_count_K`, with `d = [K:ℚ]`. For a point outside `φ(K)` the data are
moved to a number field `L ⊂ ℂ` containing `φ(K)` and `α` (`exists_numberField_containing`,
`isEFunK_map`, `algebraicIndependent_map_field`, `evalK_map`). For the mixed statement the
functions are `exp((β_j/α) z)`, `K_lam(z)`, `K_lam'(z)` over a number field containing the
quotients `β_j/α`, with `T = z`, evaluated at `z = α`; their functional independence is
`mixed_exp_kessel_algIndep_fun_K`.

The helpers `tfun`, `coeff_sum_monomial_of_injective`, `sum_coeff_mul_values`,
`monomial_forms_independent`, `relations_independent` are copies of the internal declarations of
`Round8SiegelShidlovskiiAndBessel` with the same names.
-/

namespace PiTower.Staging.W37T3NfSiegelShidlovskiiAndMixed

noncomputable section

open scoped Polynomial PowerSeries NumberField
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8EFunAlgebra (evalC IsEFunQ)
open PiTower.Round8NfEFunAlgebra (evalK IsEFunK expMulPS)
open PiTower.Round8KesselEFunAndOde (kesselPS kesselG kesselA kesselC kesselDerivC)

/- ### The monomial lift -/

/-- Exponent vector of the `μ`-th monomial as a finitely supported function. -/
private def tfun {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) (μ : Fin M) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (e μ).1

private theorem tfun_apply {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) (μ : Fin M)
    (i : Fin r) : tfun e μ i = (e μ).1 i := rfl

private theorem tfun_injective {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) :
    Function.Injective (tfun e) := fun _ _ h =>
  e.injective (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))

private theorem tfun_surj {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N}) (t : Fin r →₀ ℕ)
    (ht : ∑ i, t i ≤ N) : ∃ μ, tfun e μ = t := by
  refine ⟨e.symm ⟨fun i => t i, ht⟩, ?_⟩
  ext i
  rw [tfun_apply, Equiv.apply_symm_apply]

private theorem coeff_sum_monomial_of_injective {R ι σ : Type*} [CommSemiring R] [Fintype ι]
    (t : ι → (σ →₀ ℕ)) (ht : Function.Injective t) (c : ι → R) (μ : ι) :
    (∑ μ', MvPolynomial.monomial (t μ') (c μ')).coeff (t μ) = c μ := by
  classical
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
  · intro μ' _ hne
    have h' : t μ' ≠ t μ := fun h => hne (ht h)
    simp only [MvPolynomial.coeff_monomial, h', ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ μ) h

private theorem sum_coeff_mul_values {r N M : ℕ} (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (w : Fin r → ℂ) (P : MvPolynomial (Fin r) ℚ) (hP : P.totalDegree ≤ N) :
    ∑ μ, algebraMap ℚ ℂ (P.coeff (tfun e μ)) * ∏ i, w i ^ (e μ).1 i =
      MvPolynomial.aeval w P := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have h1 : ∑ μ, algebraMap ℚ ℂ (P.coeff (tfun e μ)) * ∏ i, w i ^ (e μ).1 i =
      ∑ t ∈ Finset.univ.image (tfun e), algebraMap ℚ ℂ (P.coeff t) * ∏ i, w i ^ t i := by
    rw [Finset.sum_image fun a _ b _ h => tfun_injective e h]
    rfl
  rw [h1]
  symm
  refine Finset.sum_subset (fun t ht => ?_) (fun t _ ht => ?_)
  · have hdeg : ∑ i, t i ≤ N := by
      have h2 := MvPolynomial.le_totalDegree ht
      rw [Finsupp.sum_fintype t (fun _ k => k) (fun _ => rfl)] at h2
      exact h2.trans hP
    obtain ⟨μ, hμ⟩ := tfun_surj e t hdeg
    exact Finset.mem_image.mpr ⟨μ, Finset.mem_univ _, hμ⟩
  · rw [MvPolynomial.notMem_support_iff.mp ht, map_zero, zero_mul]

private theorem relations_independent {K : Type*} [Field K] [Algebra ℚ K] {r N D M M₂ : ℕ}
    (hDN : D ≤ N) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (e₂ : Fin M₂ ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N - D}) (Q : MvPolynomial (Fin r) ℚ)
    (hQ : Q ≠ 0) (hQD : Q.totalDegree ≤ D) :
    LinearIndependent K (fun μ₂ : Fin M₂ => fun μ : Fin M =>
      algebraMap ℚ K ((Q * MvPolynomial.monomial (tfun e₂ μ₂) 1).coeff (tfun e μ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro lam hlam
  have hQK : MvPolynomial.map (algebraMap ℚ K) Q ≠ 0 := fun h => hQ
    (MvPolynomial.map_injective _ (algebraMap ℚ K).injective (by rw [h, map_zero]))
  have hdegR : (∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂)).totalDegree ≤ N - D := by
    refine MvPolynomial.totalDegree_finsetSum_le fun μ₂ _ => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (e₂ μ₂).2
  have hmapdeg : (MvPolynomial.map (algebraMap ℚ K) Q).totalDegree ≤ D :=
    (Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap ℚ K) Q)).trans hQD
  have hall : ∀ t : Fin r →₀ ℕ, (MvPolynomial.map (algebraMap ℚ K) Q *
      ∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂)).coeff t = 0 := by
    intro t
    by_cases ht : ∑ i, t i ≤ N
    · obtain ⟨μ, rfl⟩ := tfun_surj e t ht
      have h1 := congrFun hlam μ
      rw [Finset.sum_apply, Pi.zero_apply] at h1
      rw [← h1, Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun μ₂ _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul_monomial',
        MvPolynomial.coeff_mul_monomial']
      split_ifs
      · rw [MvPolynomial.coeff_map, mul_one, mul_comm]
      · rw [map_zero, mul_zero]
    · refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
      have h2 : (MvPolynomial.map (algebraMap ℚ K) Q *
          ∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂)).totalDegree ≤ D + (N - D) :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hmapdeg hdegR)
      have h3 : ∑ i ∈ t.support, t i = ∑ i, t i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
      omega
  have hprod : MvPolynomial.map (algebraMap ℚ K) Q *
      ∑ μ₂, MvPolynomial.monomial (tfun e₂ μ₂) (lam μ₂) = 0 :=
    MvPolynomial.ext _ _ fun t => by rw [hall t]; simp
  have hR := (mul_eq_zero.mp hprod).resolve_left hQK
  intro μ₂
  have h3 := coeff_sum_monomial_of_injective (tfun e₂) (tfun_injective e₂) lam μ₂
  rw [hR] at h3
  simpa using h3.symm

private theorem monomial_forms_independent {F : Type*} [Field F] {r N M : ℕ} (f : Fin r → F⟦X⟧)
    (hfun : AlgebraicIndependent F[X] f) (e : Fin M ≃ {v : Fin r → ℕ // ∑ i, v i ≤ N})
    (g : Fin M → F[X]) (hg : Rform (fun μ => ∏ i, f i ^ (e μ).1 i) g = 0) : g = 0 := by
  classical
  have hcoe : ∀ p : F[X], algebraMap F[X] F⟦X⟧ p = (p : F⟦X⟧) := fun p => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_def, mul_one]
    rfl
  have h1 : MvPolynomial.aeval f (∑ μ, MvPolynomial.monomial (tfun e μ) (g μ)) = 0 := by
    rw [map_sum, ← hg, Rform]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.aeval_monomial, hcoe, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    rfl
  have h2 := (algebraicIndependent_iff.mp hfun) _ h1
  funext μ
  have h3 := coeff_sum_monomial_of_injective (tfun e) (tfun_injective e) g μ
  rw [h2] at h3
  simpa using h3.symm

/- ### Algebraic independence at a point of `K` -/

/-- **Siegel-Shidlovskii theorem (1959) for strict `E`-functions over a number field, at a point
of the field.** If `f_1, …, f_r` are strict `E`-functions with coefficients in `K`, solve
`T f' = b + A f` and are algebraically independent over `K[X]`, then for every `a ≠ 0` in `K`
with `T(a) ≠ 0` the values `f_1(a), …, f_r(a)` are algebraically independent over `ℚ`. Scope:
the algebraically independent case only. -/
theorem siegel_shidlovskii_alg_indep_K_of_mem {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {r : ℕ} (f : Fin r → K⟦X⟧)
    (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin r) (Fin r) K[X]) (b : Fin r → K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : K⟦X⟧) + ∑ j, (A i j : K⟦X⟧) * f j)
    (hfun : AlgebraicIndependent K[X] f) (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) :
    AlgebraicIndependent ℚ (fun i => evalK φ (f i) (φ a)) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ0
  by_contra hQ
  have hconst : ∀ c : ℚ, Q ≠ MvPolynomial.C c := by
    intro c hc
    rw [hc, MvPolynomial.aeval_C] at hQ0
    have hc0 : c = 0 := (map_eq_zero (algebraMap ℚ ℂ)).mp hQ0
    exact hQ (by rw [hc, hc0, map_zero])
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      exact absurd (MvPolynomial.eq_C_of_isEmpty Q) (hconst _)
    · exact h0
  have hD : 1 ≤ Q.totalDegree := by
    rcases Nat.eq_zero_or_pos Q.totalDegree with h0 | h0
    · exact absurd (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0) (hconst _)
    · exact h0
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℚ K := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = Q.totalDegree := ⟨_, rfl⟩
  rw [← hd] at hd1
  rw [← hDdef] at hD
  have hDN : D ≤ d * D * r := by
    calc D = 1 * D * 1 := by ring
      _ ≤ d * D * r := Nat.mul_le_mul (Nat.mul_le_mul_right D hd1) hr
  obtain ⟨M, e, AN, hodeN⟩ :=
    PiTower.Round8NfMonomialAndBaseChange.monomial_system_field f T A b hode (d * D * r)
  obtain ⟨M₂, e₂, -, -⟩ :=
    PiTower.Round8NfMonomialAndBaseChange.monomial_system_field f T A b hode (d * D * r - D)
  have hM : M = (d * D * r + r).choose r := by
    rw [← PiTower.Round8MonomialSystemAndCount.nat_card_monomials_le r (d * D * r),
      ← Nat.card_congr e, Nat.card_fin]
  have hM₂ : M₂ = (d * D * r - D + r).choose r := by
    rw [← PiTower.Round8MonomialSystemAndCount.nat_card_monomials_le r (d * D * r - D),
      ← Nat.card_congr e₂, Nat.card_fin]
  have hEF : ∀ μ, IsEFunK (∏ i, f i ^ (e μ).1 i) := fun μ =>
    PiTower.Round8NfEFunAlgebra.IsEFunK.prod_pow hE _
  have hval : ∀ μ, evalK φ (∏ i, f i ^ (e μ).1 i) (φ a) =
      ∏ i, evalK φ (f i) (φ a) ^ (e μ).1 i := fun μ =>
    PiTower.Round8NfEFunAlgebra.evalK_prod_pow φ hE _ (φ a)
  have hv0 : evalK φ (∏ i, f i ^ (e (e.symm ⟨0, by simp⟩)).1 i) (φ a) ≠ 0 := by
    rw [hval, Equiv.apply_symm_apply]
    simp
  have hφ : ∀ c : ℚ, φ (algebraMap ℚ K c) = algebraMap ℚ ℂ c := fun c =>
    RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)) c
  have hrel : ∀ μ₂ : Fin M₂, ∑ μ, φ (algebraMap ℚ K
        ((Q * MvPolynomial.monomial (tfun e₂ μ₂) 1).coeff (tfun e μ))) *
          evalK φ (∏ i, f i ^ (e μ).1 i) (φ a) = 0 := by
    intro μ₂
    have hdeg : (Q * MvPolynomial.monomial (tfun e₂ μ₂) (1 : ℚ)).totalDegree ≤ d * D * r := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.monomial (tfun e₂ μ₂) (1 : ℚ)).totalDegree ≤ d * D * r - D := by
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact (e₂ μ₂).2
      omega
    have h2 := sum_coeff_mul_values e (fun i => evalK φ (f i) (φ a)) _ hdeg
    rw [map_mul, hQ0, zero_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hval, hφ]
  have h := PiTower.Round8NfSiegelShidlovskiiRank.siegel_shidlovskii_relation_count_K φ
    (fun μ => ∏ i, f i ^ (e μ).1 i) hEF T AN hodeN
    (monomial_forms_independent f hfun e) a ha0 hTa _ hv0 M₂ _
    (relations_independent hDN e e₂ Q hQ hDdef.ge) hrel
  have hcount := PiTower.Round8MonomialSystemAndCount.monomial_count r D d hr hD hd1
  rw [← hM, ← hM₂] at hcount
  rw [← hd] at h
  omega

/- ### Algebraic independence at an arbitrary algebraic point -/

private theorem map_coe_poly {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (p : F[X]) :
    PowerSeries.map ψ (p : F⟦X⟧) = ((p.map ψ : L[X]) : L⟦X⟧) := by
  ext n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]

private theorem map_derivative {F L : Type*} [Field F] [Field L] (ψ : F →+* L) (g : F⟦X⟧) :
    PowerSeries.map ψ (PowerSeries.derivative g) =
      PowerSeries.derivative (PowerSeries.map ψ g) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast,
    map_one]

/-- **Siegel-Shidlovskii theorem (1959) for strict `E`-functions over a number field.** Let `K`
be a number field with an embedding `φ` into `ℂ`. If `f_1, …, f_r` are strict `E`-functions with
coefficients in `K`, solve `T f' = b + A f` and are algebraically independent over `K[X]`, then
for every nonzero algebraic number `α` that is not a zero of `T` the values
`f_1(α), …, f_r(α)` are algebraically independent over `ℚ`. Scope: strict `E`-functions,
algebraically independent case. Linear independence over `K` of the values of linearly
independent functions and the lifting of relations (Beukers 2006) are not claimed. -/
theorem siegel_shidlovskii_alg_indep_K {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {r : ℕ} (f : Fin r → K⟦X⟧)
    (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin r) (Fin r) K[X]) (b : Fin r → K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : K⟦X⟧) + ∑ j, (A i j : K⟦X⟧) * f j)
    (hfun : AlgebraicIndependent K[X] f)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : (T.map φ).eval α ≠ 0) :
    AlgebraicIndependent ℚ (fun i => evalK φ (f i) α) := by
  classical
  obtain ⟨L, hfd, ψ, hψ, hS⟩ :=
    PiTower.Round8NfMonomialAndBaseChange.exists_numberField_containing φ {α}
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hα)
  obtain ⟨a, ha⟩ := hS α (Finset.mem_singleton_self α)
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  have hcomp : (algebraMap L ℂ).comp ψ = φ := RingHom.ext fun x => hψ x
  have haα : algebraMap L ℂ a = α := ha
  have ha0 : a ≠ 0 := by
    intro h
    apply hα0
    rw [← haα, h, map_zero]
  have hTa : (T.map ψ).eval a ≠ 0 := by
    intro h
    apply hTα
    have h1 := congrArg (algebraMap L ℂ) h
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map,
      hcomp, haα] at h1
    exact h1
  have hodeL : ∀ i, ((T.map ψ : L[X]) : L⟦X⟧) * PowerSeries.derivative (PowerSeries.map ψ (f i)) =
      (((b i).map ψ : L[X]) : L⟦X⟧) +
        ∑ j, (((A.map (Polynomial.map ψ)) i j : L[X]) : L⟦X⟧) * PowerSeries.map ψ (f j) := by
    intro i
    have h := congrArg (PowerSeries.map ψ) (hode i)
    rw [map_mul, map_add, map_sum, map_coe_poly, map_coe_poly, map_derivative] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_coe_poly, Matrix.map_apply]
  have h := siegel_shidlovskii_alg_indep_K_of_mem (algebraMap L ℂ)
    (fun i => PowerSeries.map ψ (f i))
    (fun i => PiTower.Round8NfMonomialAndBaseChange.isEFunK_map ψ (hE i)) (T.map ψ)
    (A.map (Polynomial.map ψ)) (fun i => (b i).map ψ) hodeL
    (PiTower.Round8NfMonomialAndBaseChange.algebraicIndependent_map_field ψ f hfun) a ha0 hTa
  have hev : (fun i => evalK (algebraMap L ℂ) (PowerSeries.map ψ (f i)) (algebraMap L ℂ a)) =
      fun i => evalK φ (f i) α := by
    funext i
    rw [PiTower.Round8NfMonomialAndBaseChange.evalK_map, hcomp, haα]
  rwa [hev] at h

/-- The same theorem for a family indexed by a finite type. -/
private theorem alg_indep_K_fintype {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (F : ι → K⟦X⟧) (hE : ∀ i, IsEFunK (F i)) (T : K[X])
    (A : Matrix ι ι K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (F i) =
      ((0 : K[X]) : K⟦X⟧) + ∑ j, (A i j : K⟦X⟧) * F j)
    (hfun : AlgebraicIndependent K[X] F)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : (T.map φ).eval α ≠ 0) :
    AlgebraicIndependent ℚ (fun i => evalK φ (F i) α) := by
  classical
  let e := Fintype.equivFin ι
  have h := siegel_shidlovskii_alg_indep_K φ (fun i => F (e.symm i)) (fun i => hE _) T
    (fun i j => A (e.symm i) (e.symm j)) (fun _ => 0)
    (fun i => by
      rw [hode]
      congr 1
      exact (Equiv.sum_comp e.symm (fun j => (A (e.symm i) j : K⟦X⟧) * F j)).symm)
    (hfun.comp e.symm e.symm.injective) α hα hα0 hTα
  have h2 := h.comp e e.injective
  have h3 : ((fun i => evalK φ (F (e.symm i)) α) ∘ e) = fun i => evalK φ (F i) α := by
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rwa [h3] at h2

/- ### Exponentials with a Bessel pair -/

private theorem mixed_values_K {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {k : ℕ}
    (lam : ℚ) (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (b : Fin k → K) (hb : LinearIndependent ℚ (fun j => φ (b j)))
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ
      (Sum.elim (fun j : Fin k => Complex.exp (φ (b j) * α))
        (fun i : Fin 2 => if i = 0 then kesselC lam α else kesselDerivC lam α)) := by
  classical
  have hbK : LinearIndependent ℚ b :=
    LinearIndependent.of_comp (φ.toRatAlgHom.toLinearMap) hb
  have hfun := PiTower.Round8MixedExpKesselFunAndO3.mixed_exp_kessel_algIndep_fun_K lam hlam_neg
    hlam_half b hbK
  have hE : ∀ x : Fin k ⊕ Fin 2, IsEFunK
      (Sum.elim (fun j : Fin k => expMulPS (b j))
        (fun i : Fin 2 => PowerSeries.map (algebraMap ℚ K) (kesselG lam i)) x) := by
    intro x
    rcases x with j | i
    · exact PiTower.Round8NfEFunAlgebra.isEFunK_expMulPS (b j)
    · exact PiTower.Round8NfEFunAlgebra.isEFunK_map_of_isEFunQ _
        (PiTower.Round8KesselEFunAndOde.isEFunQ_kesselG lam hlam_neg i)
  have hode : ∀ x : Fin k ⊕ Fin 2, ((Polynomial.X : K[X]) : K⟦X⟧) * PowerSeries.derivative
      (Sum.elim (fun j : Fin k => expMulPS (b j))
        (fun i : Fin 2 => PowerSeries.map (algebraMap ℚ K) (kesselG lam i)) x) =
      ((0 : K[X]) : K⟦X⟧) + ∑ y, ((Matrix.fromBlocks
          (Matrix.diagonal fun j : Fin k => Polynomial.C (b j) * Polynomial.X) 0 0
          ((kesselA lam).map (Polynomial.map (algebraMap ℚ K))) x y : K[X]) : K⟦X⟧) *
        Sum.elim (fun j : Fin k => expMulPS (b j))
          (fun i : Fin 2 => PowerSeries.map (algebraMap ℚ K) (kesselG lam i)) y := by
    intro x
    rw [Fintype.sum_sum_type]
    rcases x with j | i
    · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Polynomial.coe_zero, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]
      rw [Finset.sum_eq_single j, Matrix.diagonal_apply_eq,
        PiTower.Round8NfEFunAlgebra.derivative_expMulPS, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
      · ring
      · intro j' _ hj'
        rw [Matrix.diagonal_apply_ne _ hj'.symm, Polynomial.coe_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Polynomial.coe_zero, zero_mul, Finset.sum_const_zero, zero_add]
      have h := congrArg (PowerSeries.map (algebraMap ℚ K))
        (PiTower.Round8KesselEFunAndOde.kessel_pair_ode lam hlam_neg i)
      rw [map_mul, map_add, map_sum, map_coe_poly, map_coe_poly, map_derivative,
        Polynomial.map_X, Pi.zero_apply, Polynomial.map_zero, Polynomial.coe_zero, zero_add] at h
      rw [h]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [map_mul, map_coe_poly, Matrix.map_apply]
  have h := alg_indep_K_fintype φ _ hE Polynomial.X _ hode hfun α hα hα0
    (by rw [Polynomial.map_X, Polynomial.eval_X]; exact hα0)
  have hev : (fun x : Fin k ⊕ Fin 2 => evalK φ
      (Sum.elim (fun j : Fin k => expMulPS (b j))
        (fun i : Fin 2 => PowerSeries.map (algebraMap ℚ K) (kesselG lam i)) x) α) =
      Sum.elim (fun j : Fin k => Complex.exp (φ (b j) * α))
        (fun i : Fin 2 => if i = 0 then kesselC lam α else kesselDerivC lam α) := by
    funext x
    rcases x with j | i
    · exact PiTower.Round8NfEFunAlgebra.evalK_expMulPS φ (b j) α
    · simp only [Sum.elim_inr]
      rw [PiTower.Round8NfEFunAlgebra.evalK_map_rat]
      unfold kesselG kesselC kesselDerivC
      split_ifs <;> rfl
  rwa [hev] at h

/-- **Exponentials with a rational-parameter Bessel pair at independent algebraic points.** Let
`β_1, …, β_k` be algebraic numbers, linearly independent over `ℚ`, let `lam` be a rational number
that is neither a negative integer nor half of an odd integer, and let `α` be a nonzero algebraic
number. Then `e^{β_1}, …, e^{β_k}, K_lam(α), K_lam'(α)` are algebraically independent over `ℚ`. -/
theorem mixed_exp_kessel_values_algIndep {k : ℕ} (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (β : Fin k → ℂ) (hβ : ∀ j, IsAlgebraic ℚ (β j)) (hli : LinearIndependent ℚ β)
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    AlgebraicIndependent ℚ
      (Sum.elim (fun j : Fin k => Complex.exp (β j))
        (fun i : Fin 2 => if i = 0 then kesselC lam α else kesselDerivC lam α)) := by
  classical
  obtain ⟨L, hfd, -, -, hS⟩ :=
    PiTower.Round8NfMonomialAndBaseChange.exists_numberField_containing (algebraMap ℚ ℂ)
      (Finset.univ.image fun j => β j / α)
      (fun x hx => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact (hβ j).mul hα.inv)
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  choose bL hbL using fun j : Fin k =>
    hS (β j / α) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hbφ : (fun j => algebraMap L ℂ (bL j)) = fun j => β j / α := funext hbL
  have hb : LinearIndependent ℚ (fun j => algebraMap L ℂ (bL j)) := by
    rw [hbφ, Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.mp hli g ?_
    have h1 : (∑ j, g j • (β j / α)) * α = ∑ j, g j • β j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, div_mul_cancel₀ _ hα0]
    rw [← h1, hg, zero_mul]
  have h := mixed_values_K (algebraMap L ℂ) lam hlam_neg hlam_half bL hb α hα0 hα
  have hev : (fun j : Fin k => Complex.exp (algebraMap L ℂ (bL j) * α)) =
      fun j : Fin k => Complex.exp (β j) := by
    funext j
    have h2 : algebraMap L ℂ (bL j) = β j / α := hbL j
    rw [h2, div_mul_cancel₀ _ hα0]
  rwa [hev] at h

/-- Transcendence degree form of `mixed_exp_kessel_values_algIndep`: the field generated over `ℚ`
by `e^{β_1}, …, e^{β_k}, K_lam(α), K_lam'(α)` has transcendence degree at least `k + 2`. -/
theorem trdeg_mixed_exp_kessel_ge {k : ℕ} (lam : ℚ)
    (hlam_neg : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (hlam_half : ∀ n : ℤ, (2 : ℚ) * lam ≠ 2 * (n : ℚ) + 1)
    (β : Fin k → ℂ) (hβ : ∀ j, IsAlgebraic ℚ (β j)) (hli : LinearIndependent ℚ β)
    (α : ℂ) (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    ((k + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range
      (Sum.elim (fun j : Fin k => Complex.exp (β j))
        (fun i : Fin 2 => if i = 0 then kesselC lam α else kesselDerivC lam α)))) := by
  let M := IntermediateField.adjoin ℚ (Set.range
    (Sum.elim (fun j : Fin k => Complex.exp (β j))
      (fun i : Fin 2 => if i = 0 then kesselC lam α else kesselDerivC lam α)))
  let xM : Fin k ⊕ Fin 2 → M := fun x =>
    ⟨Sum.elim (fun j : Fin k => Complex.exp (β j))
      (fun i : Fin 2 => if i = 0 then kesselC lam α else kesselDerivC lam α) x,
      IntermediateField.subset_adjoin ℚ _ ⟨x, rfl⟩⟩
  have hai_C : AlgebraicIndependent ℚ (fun x : Fin k ⊕ Fin 2 => M.val (xM x)) :=
    mixed_exp_kessel_values_algIndep lam hlam_neg hlam_half β hβ hli α hα0 hα
  have hai_M : AlgebraicIndependent ℚ xM :=
    (AlgHom.algebraicIndependent_iff M.val Subtype.val_injective).mp hai_C
  have h := hai_M.cardinalMk_le_trdeg
  simpa [Cardinal.mk_fin] using h

/- ### Four numbers -/

private theorem algebraicIndependent_scale {ι : Type*} {x : ι → ℂ} (c : ι → ℚ)
    (hc : ∀ i, c i ≠ 0) (h : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => (c i : ℂ) * x i) := by
  rw [algebraicIndependent_iff]
  intro P hP
  have h1 : MvPolynomial.aeval x
      (MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i) P) = 0 := by
    have h2 : (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i)) =
        MvPolynomial.aeval (fun i => (c i : ℂ) * x i) := by
      rw [MvPolynomial.comp_aeval]
      congr 1
      funext i
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, eq_ratCast]
    have h3 := congrArg (fun g : MvPolynomial ι ℚ →ₐ[ℚ] ℂ => g P) h2
    simp only [AlgHom.comp_apply] at h3
    rw [h3, hP]
  have h4 := (algebraicIndependent_iff.mp h) _ h1
  have h5 : (MvPolynomial.aeval (fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)).comp
      (MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i)) =
      AlgHom.id ℚ (MvPolynomial ι ℚ) := by
    rw [MvPolynomial.comp_aeval]
    have h6 : (fun i => MvPolynomial.aeval (fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i)
        (MvPolynomial.C (c i) * MvPolynomial.X i)) = (MvPolynomial.X : ι → MvPolynomial ι ℚ) := by
      funext i
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
    rw [h6, MvPolynomial.aeval_X_left]
  have h7 := congrArg (fun g : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ => g P) h5
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at h7
  rw [← h7, h4, map_zero]

private theorem isAlgebraic_sqrt_nat (n : ℕ) : IsAlgebraic ℚ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (n : ℚ), Polynomial.X_pow_sub_C_ne_zero (by norm_num) _,
    ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  push_cast
  ring

private theorem irrational_sqrt_six : Irrational (Real.sqrt 6) := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨k, hk⟩
  have hk_lt : k < 4 := by nlinarith
  interval_cases k <;> omega

private theorem linearIndependent_sqrt_two_sqrt_three :
    LinearIndependent ℚ (fun j : Fin 2 =>
      if j = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else ((Real.sqrt 3 : ℝ) : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, Rat.smul_def] at hg
  have hR : (g 0 : ℝ) * Real.sqrt 2 + (g 1 : ℝ) * Real.sqrt 3 = 0 := by
    have h1 : (((g 0 : ℝ) * Real.sqrt 2 + (g 1 : ℝ) * Real.sqrt 3 : ℝ) : ℂ) = 0 := by
      push_cast
      exact hg
    exact_mod_cast h1
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hkey : 2 * (g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 6 = 0 := by
    rw [← h6]
    linear_combination Real.sqrt 2 * hR - (g 0 : ℝ) * h2
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hne' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast hne
    apply irrational_sqrt_six
    refine ⟨-(2 * g 0) / g 1, ?_⟩
    push_cast
    field_simp
    linear_combination -hkey
  have hg0 : g 0 = 0 := by
    rw [hg1] at hR
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3 : (g 0 : ℝ) * Real.sqrt 2 = 0 := by
      simpa using hR
    have h4 : (g 0 : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right hs
    exact_mod_cast h4
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- `e^{√2}`, `e^{√3}`, `J_0(√5)`, `J_1(√5)` are algebraically independent over `ℚ`. The two
exponents have an irrational ratio, so the functions `exp(√2 z / √5)`, `exp(√3 z / √5)` do not
have rational coefficients and the statement uses the theorem over a number field. -/
theorem algIndep_exp_sqrt_two_exp_sqrt_three_besselJ_sqrt_five :
    AlgebraicIndependent ℚ
      (Matrix.vecCons (Complex.exp ((Real.sqrt 2 : ℝ) : ℂ))
        (Matrix.vecCons (Complex.exp ((Real.sqrt 3 : ℝ) : ℂ))
          (Matrix.vecCons (Complex.besselJ 0 ((Real.sqrt 5 : ℝ) : ℂ))
            (Matrix.vecCons (Complex.besselJ 1 ((Real.sqrt 5 : ℝ) : ℂ)) Matrix.vecEmpty)))) := by
  have h2alg : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) := by
    simpa using isAlgebraic_sqrt_nat 2
  have h3alg : IsAlgebraic ℚ ((Real.sqrt 3 : ℝ) : ℂ) := by
    simpa using isAlgebraic_sqrt_nat 3
  have h5alg : IsAlgebraic ℚ ((Real.sqrt 5 : ℝ) : ℂ) := by
    simpa using isAlgebraic_sqrt_nat 5
  have h5ne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hneg : ∀ m : ℕ, (0 : ℚ) + 1 + (m : ℚ) ≠ 0 := fun m => by positivity
  have hhalf : ∀ n : ℤ, (2 : ℚ) * 0 ≠ 2 * (n : ℚ) + 1 := by
    intro n h
    have h1 : (0 : ℤ) = 2 * n + 1 := by
      have h2 : ((0 : ℤ) : ℚ) = ((2 * n + 1 : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    omega
  have h := mixed_exp_kessel_values_algIndep 0 hneg hhalf
    (fun j : Fin 2 => if j = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else ((Real.sqrt 3 : ℝ) : ℂ))
    (fun j => by
      split_ifs
      · exact h2alg
      · exact h3alg)
    linearIndependent_sqrt_two_sqrt_three ((Real.sqrt 5 : ℝ) : ℂ) h5ne h5alg
  let g : Fin 4 → Fin 2 ⊕ Fin 2 := fun i =>
    if i = 0 then Sum.inl 0 else if i = 1 then Sum.inl 1 else if i = 2 then Sum.inr 0
    else Sum.inr 1
  have hg : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [g] at hxy ⊢
  have h1 := algebraicIndependent_scale (fun i : Fin 4 => if i = 3 then (-1 : ℚ) else 1)
    (fun i => by split_ifs <;> norm_num) (h.comp g hg)
  have hvec : (fun i : Fin 4 => ((if i = 3 then (-1 : ℚ) else 1 : ℚ) : ℂ) *
      ((Sum.elim (fun j : Fin 2 => Complex.exp
          (if j = 0 then ((Real.sqrt 2 : ℝ) : ℂ) else ((Real.sqrt 3 : ℝ) : ℂ)))
        (fun i : Fin 2 => if i = 0 then kesselC 0 ((Real.sqrt 5 : ℝ) : ℂ)
          else kesselDerivC 0 ((Real.sqrt 5 : ℝ) : ℂ))) ∘ g) i) =
      Matrix.vecCons (Complex.exp ((Real.sqrt 2 : ℝ) : ℂ))
        (Matrix.vecCons (Complex.exp ((Real.sqrt 3 : ℝ) : ℂ))
          (Matrix.vecCons (Complex.besselJ 0 ((Real.sqrt 5 : ℝ) : ℂ))
            (Matrix.vecCons (Complex.besselJ 1 ((Real.sqrt 5 : ℝ) : ℂ)) Matrix.vecEmpty))) := by
    funext i
    fin_cases i
    · simp [g]
    · simp [g]
    · simp [g, PiTower.Round8KesselEFunAndOde.kesselC_zero_eq_besselJ0]
    · simp [g, PiTower.Round8KesselEFunAndOde.kesselDerivC_zero_eq_neg_besselJ1]
  rwa [hvec] at h1

/- ### Controls -/

/-- O3 control: the hypothesis on half-integers in `mixed_exp_kessel_values_algIndep` cannot be
dropped. At `lam = 1/2` (where `hlam_half` fails for `n = 0`), with the single exponent `β = i`
and the point `α = 1`, the three values satisfy `(e^{i} - K - K')^2 + K^2 = 0`. At this witness
the remaining hypotheses are satisfied (`i` is algebraic and nonzero, `1` is algebraic and
nonzero); they are not stated as lemmas in this module. -/
theorem o3_mixed_needs_not_half :
    ¬ AlgebraicIndependent ℚ
      (Sum.elim (fun _ : Fin 1 => Complex.exp Complex.I)
        (fun i : Fin 2 => if i = 0 then kesselC (1 / 2) 1 else kesselDerivC (1 / 2) 1)) := by
  intro hind
  let P : MvPolynomial (Fin 1 ⊕ Fin 2) ℚ :=
    (MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inr 1)) ^ 2 +
      MvPolynomial.X (Sum.inr 0) ^ 2
  have hrel := PiTower.Round8MixedExpKesselFunAndO3.o3_mixed_fails_at_half 1
  simp only [mul_one, one_mul] at hrel
  have haeval : MvPolynomial.aeval
      (Sum.elim (fun _ : Fin 1 => Complex.exp Complex.I)
        (fun i : Fin 2 => if i = 0 then kesselC (1 / 2) 1 else kesselDerivC (1 / 2) 1)) P = 0 := by
    simp only [P, map_add, map_sub, map_pow, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
      ↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hrel]
    linear_combination (kesselC (1 / 2) 1) ^ 2 * Complex.I_sq
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P haeval
  have hev0 := congrArg (MvPolynomial.eval
    (fun x : Fin 1 ⊕ Fin 2 => if x = Sum.inl 0 then (1 : ℚ) else 0)) hP0
  simp [P] at hev0

/-- O3 control: the point `0` must be excluded in `siegel_shidlovskii_alg_indep_K`. The value at
`0` of the single function `exp(z)` is `1`, which is algebraic. This function solves `y' = y`
with `T = 1`, so of the two hypotheses on the point only `α ≠ 0` fails at `α = 0`. -/
theorem o3_alg_indep_K_needs_alpha_ne_zero {K : Type*} [Field K] (φ : K →+* ℂ) :
    ¬ AlgebraicIndependent ℚ (fun _ : Fin 1 => evalK φ (expMulPS (1 : K)) 0) := by
  intro hind
  have hval : evalK φ (expMulPS (1 : K)) 0 = 1 := by
    rw [PiTower.Round8NfEFunAlgebra.o3_evalK_zero]
    simp [expMulPS]
  let P : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 - 1
  have haeval : MvPolynomial.aeval (fun _ : Fin 1 => evalK φ (expMulPS (1 : K)) 0) P = 0 := by
    simp only [P, map_sub, map_one, MvPolynomial.aeval_X]
    rw [hval, sub_self]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P haeval
  have hev0 := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) hP0
  simp [P] at hev0

end

end PiTower.Staging.W37T3NfSiegelShidlovskiiAndMixed
