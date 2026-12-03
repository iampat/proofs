import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Derivative
import PiTower.Verified.Round8ExpBesselTripleAlgIndep
import PiTower.Verified.Round8FinrankSpanMonomials
import PiTower.Verified.Round8HomogeneousMonomialSystem
import PiTower.Verified.Round8IndependentSubmonomials
import PiTower.Verified.Round8NfDependentRank
import PiTower.Verified.Round8NfDependentValues
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfMonomialAndBaseChange
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Strike 8, track B: transcendence degree of values for dependent families, and lifting of
# homogeneous relations when `[K:ℚ] = 1`

Round 8, Strike 8, leaves B5 and B7 (Wave 39).

Scope. `E`-functions in the strict sense with coefficients in a number field `K` (`IsEFunK`),
solving a linear system `T f' = b + A f` over `K[X]`. No independence hypothesis on the family.

Main statements.
* `shidlovskii_trdeg_values`: if `t` of the functions are algebraically independent over `K[X]`,
  then some `t` of the values at a point `a ≠ 0` of `K` with `T(a) ≠ 0` are algebraically
  independent over `ℚ`.
* `shidlovskii_trdeg_iff`: for every `t`, some `t` functions are algebraically independent over
  `K[X]` if and only if some `t` values at `a` are algebraically independent over `ℚ`. This is the
  equality of transcendence degrees (Shidlovskii 1959) in elementary form.
* `shidlovskii_trdeg_iff_algebraic`: the same at every nonzero algebraic number `α` with
  `T(α) ≠ 0`.
* `lifting_of_finrank_one`, `lifting_rat`: when `[K:ℚ] = 1`, every homogeneous polynomial over `K`
  vanishing at the values `f_i(a)` is the value at `X = a` of a homogeneous polynomial relation
  over `K[X]` among the functions (homogeneous system `T f' = A f`, some `f_j(a) ≠ 0`).

Not proved here. Relations with algebraic coefficients outside `K`, the lifting theorem of
Beukers (2006) over the algebraic numbers, and linear independence of values over a general number
field. The hypothesis "some `f_j(a) ≠ 0`" in the lifting statements is inherited from the rank
theorem; it is a hypothesis of the method and no necessity is claimed for it.

Proofs. The transcendence degree statement applies the rank bound for dependent families
(`siegel_shidlovskii_rank_K_dependent`) to the monomials of degree at most `N`
(`monomial_system_field`). The functions give `binom(N + t, t)` independent combinations
(`independent_submonomials`); if the values had fewer than `t` independent members, the monomials
in the values would span a space of dimension at most `c (N + 1)^(t - 1)`
(`finrank_span_monomials_le`), which fails for `N = fact(t) [K:ℚ] c`. The converse direction is
`not_algebraicIndependent_values_of_dependent`. A point outside `φ(K)` is reached through a
number field containing it (`exists_numberField_containing`). The lifting statement applies
`linear_relation_lifts_of_finrank_one` to the monomials of exact degree `δ`
(`homogeneous_monomial_system`).

Controls. `o3_trdeg_values_needs_regular_point` (the hypothesis `T(a) ≠ 0`, and the fact that the
independent values need not come from the chosen functions) and `o3_lifting_needs_point_ne_zero`
(the point `0` must be excluded in the lifting statement).
-/

namespace PiTower.Staging.W39B5ShidlovskiiTrdegAndLifting

noncomputable section

open scoped Polynomial PowerSeries
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8NfEFunAlgebra (IsEFunK evalK)

/- ### A maximal algebraically independent sub-family -/

/-- A finite family in a field extension has a sub-family, indexed by a finite set `S`, that is
algebraically independent and over which every member of the family is algebraic. -/
private lemma exists_maximal_indep {F L : Type*} [Field F] [Field L] [Algebra F L] {m : ℕ}
    (x : Fin m → L) :
    ∃ S : Finset (Fin m), AlgebraicIndependent F (fun s : S => x s) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin F (x '' (S : Set (Fin m)))) (x i) := by
  classical
  have h0 : AlgebraicIndependent F (fun s : (∅ : Finset (Fin m)) => x s) :=
    algebraicIndependent_empty_type
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset (Fin m) => AlgebraicIndependent F (fun s : S => x s))
    Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hSind : AlgebraicIndependent F (fun s : S => x s) := (Finset.mem_filter.mp hS).2
  refine ⟨S, hSind, fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact isAlgebraic_algebraMap (⟨x i, IntermediateField.subset_adjoin F _ ⟨i, hi, rfl⟩⟩ :
      IntermediateField.adjoin F (x '' (S : Set (Fin m))))
  · by_contra hT
    have hT' : Transcendental (Algebra.adjoin F (x '' (S : Set (Fin m)))) (x i) :=
      fun h => hT (IntermediateField.isAlgebraic_adjoin_iff.mpr h)
    have hSon : AlgebraicIndepOn F x (S : Set (Fin m)) :=
      hSind.comp (fun s : (S : Set (Fin m)) => (⟨s.1, s.2⟩ : S))
        (fun s₁ s₂ h => Subtype.ext (congrArg (fun s : S => (s : Fin m)) h))
    have hins : AlgebraicIndepOn F x (insert i (S : Set (Fin m))) := hSon.insert hT'
    have hins' : AlgebraicIndependent F (fun s : (insert i S : Finset (Fin m)) => x s) :=
      hins.comp (fun s : (insert i S : Finset (Fin m)) =>
          (⟨s.1, Finset.mem_insert.mp s.2⟩ : (insert i (S : Set (Fin m)) : Set (Fin m))))
        (fun s₁ s₂ h => Subtype.ext (congrArg
          (fun s : (insert i (S : Set (Fin m)) : Set (Fin m)) => (s : Fin m)) h))
    have h1 := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins'⟩)
    rw [Finset.card_insert_of_notMem hi] at h1
    omega

/- ### Transcendence degree of the values -/

/-- **Transcendence degree of the values, dependent families.** Let `f_1, …, f_m` be strict
`E`-functions over a number field `K` solving `T f' = b + A f`, and let `a ≠ 0` in `K` with
`T(a) ≠ 0`. If `t` of the functions are algebraically independent over `K[X]`, then some `t` of
the values `f_i(a)` are algebraically independent over `ℚ`. The values of the chosen functions
themselves need not be independent. -/
theorem shidlovskii_trdeg_values {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (b : Fin m → K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : K⟦X⟧) + ∑ j, (A i j : K⟦X⟧) * f j)
    {t : ℕ} (ι : Fin t → Fin m) (hι : Function.Injective ι)
    (hu : AlgebraicIndependent K[X] (fun s => f (ι s)))
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) :
    ∃ κ : Fin t → Fin m, Function.Injective κ ∧
      AlgebraicIndependent ℚ (fun s => evalK φ (f (κ s)) (φ a)) := by
  classical
  obtain ⟨S, hS, halg⟩ := exists_maximal_indep (F := φ.fieldRange)
    (fun i => evalK φ (f i) (φ a))
  by_cases hcard : t ≤ S.card
  · -- enough independent values: pick `t` of them
    let g : Fin t → S := fun s => S.equivFin.symm (Fin.castLE hcard s)
    have hg : Function.Injective g :=
      S.equivFin.symm.injective.comp (Fin.castLE_injective hcard)
    refine ⟨fun s => (g s : Fin m), fun s₁ s₂ h => hg (Subtype.ext h), ?_⟩
    have h1 : AlgebraicIndependent φ.fieldRange
        (fun s : Fin t => evalK φ (f (g s : Fin m)) (φ a)) := hS.comp g hg
    exact AlgebraicIndependent.of_ringHom_of_comp_eq (algebraMap ℚ φ.fieldRange)
      (RingHom.id ℂ) h1 (algebraMap ℚ φ.fieldRange).injective (Subsingleton.elim _ _)
  · -- too few: the count of monomials gives a contradiction
    exfalso
    obtain ⟨c, hc⟩ := PiTower.Round8FinrankSpanMonomials.finrank_span_monomials_le
      (F := φ.fieldRange) (fun i => evalK φ (f i) (φ a)) S halg
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = t.factorial * (Module.finrank ℚ K * c) := ⟨_, rfl⟩
    obtain ⟨M, e, AN, hsys⟩ :=
      PiTower.Round8NfMonomialAndBaseChange.monomial_system_field f T A b hode N
    have hgE : ∀ μ : Fin M, IsEFunK (∏ i, f i ^ (e μ).1 i) := fun μ =>
      PiTower.Round8NfEFunAlgebra.IsEFunK.prod_pow hE _
    have hval : (fun μ : Fin M => evalK φ (∏ i, f i ^ (e μ).1 i) (φ a)) =
        fun μ => ∏ i, evalK φ (f i) (φ a) ^ (e μ).1 i :=
      funext fun μ => PiTower.Round8NfEFunAlgebra.evalK_prod_pow φ hE _ _
    have hv : ∃ μ : Fin M, evalK φ (∏ i, f i ^ (e μ).1 i) (φ a) ≠ 0 := by
      refine ⟨e.symm ⟨0, by simp⟩, ?_⟩
      rw [PiTower.Round8NfEFunAlgebra.evalK_prod_pow φ hE, Equiv.apply_symm_apply]
      simp
    obtain ⟨D, hD⟩ :=
      PiTower.Round8IndependentSubmonomials.independent_submonomials f ι hι hu N M e
    have h1 := PiTower.Round8NfDependentRank.siegel_shidlovskii_rank_K_dependent φ
      (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) hgE T AN hsys a ha0 hTa hv _ D hD
    rw [hval] at h1
    have h2 := hc N M e
    have h3 : (N + 1) ^ t ≤ t.factorial * (N + t).choose t := by
      have h := Nat.pow_sub_le_descFactorial (N + t) t
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h
      have e1 : N + t + 1 - t = N + 1 := by omega
      rwa [e1] at h
    have h4 : (N + 1) ^ t ≤ N * (N + 1) ^ S.card := by
      calc (N + 1) ^ t ≤ t.factorial * (N + t).choose t := h3
        _ ≤ t.factorial * (Module.finrank ℚ K * (c * (N + 1) ^ S.card)) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
        _ = N * (N + 1) ^ S.card := by rw [hN]; ring
    have h5 : (N + 1) ^ (S.card + 1) ≤ (N + 1) ^ t :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : N * (N + 1) ^ S.card < (N + 1) ^ (S.card + 1) := by
      have hp : 0 < (N + 1) ^ S.card := by positivity
      have e2 : (N + 1) ^ (S.card + 1) = N * (N + 1) ^ S.card + (N + 1) ^ S.card := by ring
      rw [e2]
      exact Nat.lt_add_of_pos_right hp
    omega

/-- **Shidlovskii (1959), equality of transcendence degrees**, in elementary form: for every `t`,
some `t` of the functions are algebraically independent over `K[X]` if and only if some `t` of the
values at `a` are algebraically independent over `ℚ`. Here `a ≠ 0` lies in `K` and `T(a) ≠ 0`. -/
theorem shidlovskii_trdeg_iff {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (b : Fin m → K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : K⟦X⟧) + ∑ j, (A i j : K⟦X⟧) * f j)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (t : ℕ) :
    (∃ ι : Fin t → Fin m, Function.Injective ι ∧
      AlgebraicIndependent K[X] (fun s => f (ι s))) ↔
    (∃ κ : Fin t → Fin m, Function.Injective κ ∧
      AlgebraicIndependent ℚ (fun s => evalK φ (f (κ s)) (φ a))) := by
  constructor
  · rintro ⟨ι, hι, hu⟩
    exact shidlovskii_trdeg_values φ f hE T A b hode ι hι hu a ha0 hTa
  · rintro ⟨κ, hκ, hval⟩
    refine ⟨κ, hκ, ?_⟩
    by_contra hdep
    exact PiTower.Round8NfDependentValues.not_algebraicIndependent_values_of_dependent φ
      (fun s => f (κ s)) (fun s => hE (κ s)) hdep a hval

/- ### An arbitrary algebraic point -/

/-- The embedding of a polynomial into power series is its image under the structure map. -/
private lemma algebraMap_poly {F : Type*} [Field F] (p : F[X]) :
    algebraMap F[X] F⟦X⟧ p = (p : F⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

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

/-- Algebraic independence over the polynomial ring descends along a field embedding: if the
mapped family is independent over `L[X]`, the family is independent over `F[X]`. -/
private lemma algebraicIndependent_of_map_field {F L : Type*} [Field F] [Field L] (ψ : F →+* L)
    {r : ℕ} (u : Fin r → F⟦X⟧)
    (h : AlgebraicIndependent L[X] (fun i => PowerSeries.map ψ (u i))) :
    AlgebraicIndependent F[X] u := by
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (Polynomial.mapRingHom ψ)
    (PowerSeries.map ψ) h (Polynomial.map_injective ψ ψ.injective) (RingHom.ext fun p => ?_)
  change algebraMap L[X] L⟦X⟧ (p.map ψ) = PowerSeries.map ψ (algebraMap F[X] F⟦X⟧ p)
  rw [algebraMap_poly, algebraMap_poly, map_coe_poly]

/-- **Equality of transcendence degrees at an algebraic point.** The same statement at every
nonzero algebraic number `α` that is not a zero of `T`. -/
theorem shidlovskii_trdeg_iff_algebraic {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {m : ℕ} (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X])
    (A : Matrix (Fin m) (Fin m) K[X]) (b : Fin m → K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) =
      (b i : K⟦X⟧) + ∑ j, (A i j : K⟦X⟧) * f j)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : (T.map φ).eval α ≠ 0) (t : ℕ) :
    (∃ ι : Fin t → Fin m, Function.Injective ι ∧
      AlgebraicIndependent K[X] (fun s => f (ι s))) ↔
    (∃ κ : Fin t → Fin m, Function.Injective κ ∧
      AlgebraicIndependent ℚ (fun s => evalK φ (f (κ s)) α)) := by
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
  have key := shidlovskii_trdeg_iff (algebraMap L ℂ) (fun i => PowerSeries.map ψ (f i))
    (fun i => PiTower.Round8NfMonomialAndBaseChange.isEFunK_map ψ (hE i)) (T.map ψ)
    (A.map (Polynomial.map ψ)) (fun i => (b i).map ψ) hodeL a ha0 hTa t
  have hev : ∀ i, evalK (algebraMap L ℂ) (PowerSeries.map ψ (f i)) (algebraMap L ℂ a) =
      evalK φ (f i) α := fun i => by
    rw [PiTower.Round8NfMonomialAndBaseChange.evalK_map, hcomp, haα]
  simp only [hev] at key
  rw [← key]
  exact exists_congr fun ι => and_congr_right fun _ =>
    ⟨fun h => PiTower.Round8NfMonomialAndBaseChange.algebraicIndependent_map_field ψ
      (fun s => f (ι s)) h,
     fun h => algebraicIndependent_of_map_field ψ (fun s => f (ι s)) h⟩

/- ### Lifting of homogeneous relations when `[K:ℚ] = 1` -/

/-- **Lifting of homogeneous relations when `[K:ℚ] = 1`.** Let `f_1, …, f_m` be strict
`E`-functions over `K` with `[K:ℚ] = 1` solving `T f' = A f`, and let `a ≠ 0` in `K` with
`T(a) ≠ 0` be a point at which some `f_j` does not vanish. Every homogeneous polynomial `P` over
`K` vanishing at the values `f_i(a)` is the value at `X = a` of a homogeneous polynomial `Q` over
`K[X]` of the same degree vanishing at the functions `f_i`. Relations with coefficients outside
`K` are not covered. -/
theorem lifting_of_finrank_one {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) (φ : K →+* ℂ) {m : ℕ}
    (f : Fin m → K⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : K[X]) (A : Matrix (Fin m) (Fin m) K[X])
    (hode : ∀ i, (T : K⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : K⟦X⟧) * f j)
    (a : K) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0) (hv : ∃ j, evalK φ (f j) (φ a) ≠ 0)
    (δ : ℕ) (P : MvPolynomial (Fin m) K) (hP : P.IsHomogeneous δ)
    (hval : MvPolynomial.eval₂ φ (fun j => evalK φ (f j) (φ a)) P = 0) :
    ∃ Q : MvPolynomial (Fin m) K[X], Q.IsHomogeneous δ ∧ MvPolynomial.aeval f Q = 0 ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P := by
  classical
  obtain ⟨M, e, AN, hsys⟩ :=
    PiTower.Round8HomogeneousMonomialSystem.homogeneous_monomial_system f T A hode δ
  -- the exponents of degree `δ` as finitely supported functions
  obtain ⟨dμ, hdμ⟩ : ∃ dμ : Fin M → (Fin m →₀ ℕ), ∀ μ i, dμ μ i = (e μ).1 i :=
    ⟨fun μ => Finsupp.equivFunOnFinite.symm (e μ).1, fun _ _ => rfl⟩
  have hdeg : ∀ μ, (dμ μ).degree = δ := fun μ => by
    rw [Finsupp.degree_eq_sum]
    simp only [hdμ]
    exact (e μ).2
  have hdinj : Function.Injective dμ := fun μ₁ μ₂ h =>
    e.injective (Subtype.ext (funext fun i => by rw [← hdμ μ₁ i, ← hdμ μ₂ i, h]))
  have hdsurj : ∀ d : Fin m →₀ ℕ, d.degree = δ → ∃ μ, dμ μ = d := fun d hd => by
    refine ⟨e.symm ⟨⇑d, by rw [← Finsupp.degree_eq_sum]; exact hd⟩, ?_⟩
    ext i
    rw [hdμ, Equiv.apply_symm_apply]
  have hgE : ∀ μ : Fin M, IsEFunK (∏ i, f i ^ (e μ).1 i) := fun μ =>
    PiTower.Round8NfEFunAlgebra.IsEFunK.prod_pow hE _
  have hgv : ∀ μ : Fin M, evalK φ (∏ i, f i ^ (e μ).1 i) (φ a) =
      ∏ i, evalK φ (f i) (φ a) ^ dμ μ i := fun μ => by
    rw [PiTower.Round8NfEFunAlgebra.evalK_prod_pow φ hE]
    simp only [hdμ]
  -- a monomial with a nonzero value
  have hv' : ∃ μ : Fin M, evalK φ (∏ i, f i ^ (e μ).1 i) (φ a) ≠ 0 := by
    obtain ⟨j, hj⟩ := hv
    obtain ⟨μ, hμ⟩ := hdsurj (Finsupp.single j δ) (by
      rw [Finsupp.degree_eq_sum]
      simp [Finsupp.single_apply])
    refine ⟨μ, ?_⟩
    rw [hgv, hμ, Fintype.prod_eq_single j (fun i hi => by
      rw [Finsupp.single_eq_of_ne hi, pow_zero]), Finsupp.single_eq_same]
    exact pow_ne_zero δ hj
  -- the relation among the values, in the monomial coordinates
  have hc : ∑ μ, φ (P.coeff (dμ μ)) * evalK φ (∏ i, f i ^ (e μ).1 i) (φ a) = 0 := by
    rw [MvPolynomial.eval₂_eq'] at hval
    rw [← hval]
    have hsub : P.support ⊆ Finset.univ.image dμ := by
      intro d hdP
      have hne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hdP
      have hdd : d.degree = δ := by
        by_contra hcon
        exact hne (hP.coeff_eq_zero hcon)
      obtain ⟨μ, hμ⟩ := hdsurj d hdd
      exact Finset.mem_image.mpr ⟨μ, Finset.mem_univ _, hμ⟩
    rw [Finset.sum_subset hsub (fun d _ hdP => by
      rw [MvPolynomial.notMem_support_iff.mp hdP, map_zero, zero_mul]),
      Finset.sum_image (fun μ₁ _ μ₂ _ h => hdinj h)]
    exact Finset.sum_congr rfl fun μ _ => by rw [hgv]
  obtain ⟨ℓ, hℓ0, hℓa⟩ :=
    PiTower.Round8NfDependentRank.linear_relation_lifts_of_finrank_one hd φ
      (fun μ : Fin M => ∏ i, f i ^ (e μ).1 i) hgE T AN hsys a ha0 hTa hv'
      (fun μ => P.coeff (dμ μ)) hc
  refine ⟨∑ μ, MvPolynomial.monomial (dμ μ) (ℓ μ), ?_, ?_, ?_⟩
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun μ _ =>
      MvPolynomial.isHomogeneous_monomial _ (hdeg μ)
  · rw [map_sum, ← hℓ0]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.aeval_monomial, algebraMap_poly,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [hdμ]
  · rw [map_sum]
    simp only [MvPolynomial.map_monomial, Polynomial.coe_evalRingHom, hℓa]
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

/-- **Lifting of homogeneous relations, rational case.** For strict `E`-functions with rational
coefficients solving `T f' = A f` and a rational point `a ≠ 0` with `T(a) ≠ 0` at which some
`f_j` does not vanish, every homogeneous polynomial with rational coefficients vanishing at the
values `f_i(a)` is the value at `X = a` of a homogeneous polynomial relation over `ℚ[X]` among the
functions. This is not the lifting theorem of Beukers (2006), which concerns relations with
algebraic coefficients at algebraic points. -/
theorem lifting_rat {m : ℕ} (f : Fin m → ℚ⟦X⟧) (hE : ∀ i, IsEFunK (f i)) (T : ℚ[X])
    (A : Matrix (Fin m) (Fin m) ℚ[X])
    (hode : ∀ i, (T : ℚ⟦X⟧) * PowerSeries.derivative (f i) = ∑ j, (A i j : ℚ⟦X⟧) * f j)
    (a : ℚ) (ha0 : a ≠ 0) (hTa : T.eval a ≠ 0)
    (hv : ∃ j, evalK (algebraMap ℚ ℂ) (f j) (algebraMap ℚ ℂ a) ≠ 0)
    (δ : ℕ) (P : MvPolynomial (Fin m) ℚ) (hP : P.IsHomogeneous δ)
    (hval : MvPolynomial.eval₂ (algebraMap ℚ ℂ)
      (fun j => evalK (algebraMap ℚ ℂ) (f j) (algebraMap ℚ ℂ a)) P = 0) :
    ∃ Q : MvPolynomial (Fin m) ℚ[X], Q.IsHomogeneous δ ∧ MvPolynomial.aeval f Q = 0 ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P :=
  lifting_of_finrank_one (Module.finrank_self ℚ) (algebraMap ℚ ℂ) f hE T A hode a ha0 hTa hv δ P
    hP hval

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

/-- **Control for the transcendence degree theorems.** The single function `(X - 1) exp X` is
algebraically independent over `ℚ[X]`, but its value at `1` is `0`, which is algebraic. With the
system `(X - 1) y' = X y` of `o3_rank_needs_regular_point` this shows that `T(a) ≠ 0` cannot be
dropped. Inside the pair `(exp X, (X - 1) exp X)`, which solves a system with `T = 1`, it shows
that the independent values need not be the values of the chosen independent functions (see
`o3_subfamily_value_vanishes`). -/
theorem o3_trdeg_values_needs_regular_point :
    AlgebraicIndependent ℚ[X]
        (fun _ : Fin 1 => ((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) ∧
      ¬ AlgebraicIndependent ℚ (fun _ : Fin 1 =>
        evalK (algebraMap ℚ ℂ) (((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) * PowerSeries.exp ℚ) 1) := by
  refine ⟨?_, fun h =>
    h.ne_zero 0 PiTower.Round8NfDependentRank.o3_subfamily_value_vanishes.1⟩
  rw [algebraicIndependent_unique_type_iff]
  intro halg
  have hne : ((Polynomial.X - 1 : ℚ[X]) : ℚ⟦X⟧) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff, sub_eq_zero]
    intro h
    have h2 := congrArg (Polynomial.eval (0 : ℚ)) h
    simp at h2
  refine transcendental_exp (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) ?_ halg)
  rw [← algebraMap_poly]
  exact isAlgebraic_algebraMap _

/-- **Control for the lifting theorem: the point `0` must be excluded.** The pair `(1, exp X)`
has rational coefficients and solves `y' = A y` with `A = diag(0, 1)` and `T = 1`, and both values
at `0` equal `1`. The linear form `Y₀ - Y₁` vanishes at these values, but no polynomial relation
over `ℚ[X]` among `1` and `exp X` has value `Y₀ - Y₁` at `X = 0`. -/
theorem o3_lifting_needs_point_ne_zero :
    MvPolynomial.eval₂ (algebraMap ℚ ℂ)
        (fun j : Fin 2 => evalK (algebraMap ℚ ℂ)
          (Matrix.vecCons (1 : ℚ⟦X⟧) (Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty) j)
          (algebraMap ℚ ℂ 0))
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 ∧
      ¬ ∃ Q : MvPolynomial (Fin 2) ℚ[X],
        MvPolynomial.aeval
            (Matrix.vecCons (1 : ℚ⟦X⟧) (Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty)) Q = 0 ∧
          MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ)) Q =
            MvPolynomial.X 0 - MvPolynomial.X 1 := by
  constructor
  · rw [map_zero, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
      PiTower.Round8NfEFunAlgebra.o3_evalK_zero, PiTower.Round8NfEFunAlgebra.o3_evalK_zero]
    simp
  · rintro ⟨Q, hQ, hmap⟩
    -- substitute `Y₀ = 1`, `Y₁ = Y`
    have hind : AlgebraicIndependent ℚ[X] (fun _ : Fin 1 => PowerSeries.exp ℚ) :=
      algebraicIndependent_unique_type_iff.mpr transcendental_exp
    have hsub : MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.exp ℚ)
        (MvPolynomial.bind₁ (Matrix.vecCons (1 : MvPolynomial (Fin 1) ℚ[X])
            (Matrix.vecCons (MvPolynomial.X 0) Matrix.vecEmpty)) Q) = 0 := by
      have hfun : (fun i => MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.exp ℚ)
          ((Matrix.vecCons (1 : MvPolynomial (Fin 1) ℚ[X])
            (Matrix.vecCons (MvPolynomial.X 0) Matrix.vecEmpty)) i)) =
          (Matrix.vecCons (1 : ℚ⟦X⟧) (Matrix.vecCons (PowerSeries.exp ℚ) Matrix.vecEmpty)) := by
        funext i
        fin_cases i <;> simp
      rw [MvPolynomial.aeval_bind₁, hfun, hQ]
    have h0 := hind.eq_zero_of_aeval_eq_zero _ hsub
    have h1 := congrArg (MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ))) h0
    rw [MvPolynomial.map_bind₁, hmap, map_zero, map_sub, MvPolynomial.bind₁_X_right,
      MvPolynomial.bind₁_X_right] at h1
    have h2 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h1
    simp at h2

end

end PiTower.Staging.W39B5ShidlovskiiTrdegAndLifting

